"""Split source documents into addressable segments and track which characters
of the source have been accounted for. Segmentation is deterministic, so an
agent cannot drop a clause by simply not mentioning it."""

import re
import unicodedata

ABBREVIATION = re.compile(
    r"(?:\b(?:e\.g|i\.e|etc|vs|cf|no|art|sec|inc|ltd|co|corp|mr|ms|dr|st|u\.s|u\.k)|\b[A-Z]|[「『(\[]\d{1,2})\.$",
    re.IGNORECASE,
)
SENTENCE_END = re.compile(r"[.!?。！？][\"'”’)\]*_]*(?=\s)")
BLOCK_START = re.compile(r"\s*(?:#{1,6}\s|[-*+•]\s|\d{1,3}[.)]\s|\(?[a-zA-Z가-힣]\)\s|\||>|제\s*\d+\s*조)")
ARTICLE = re.compile(r"\s*제\s*\d+\s*조(?:의\s*\d+)?\s*[(\[【][^)\]】]*[)\]】]\s*\Z")
LEAD_IN = re.compile(r"\s*(?:#{1,6}|[-*+•]|\d{1,3}[.)]|\(?[a-zA-Z가-힣]\)|>)\s+")


def meaningful(char):
    """Letters and digits, and symbols such as a cross in a table cell."""
    return char.isalnum() or (ord(char) > 127 and unicodedata.category(char) in ("So", "Sm"))


def _blocks(text):
    start = None
    position = 0
    for line in text.splitlines(keepends=True):
        blank = not line.strip()
        if start is not None and (blank or BLOCK_START.match(line)):
            yield start, position
            start = None
        if not blank and start is None:
            start = position
        position += len(line)
        if start is not None and (line.lstrip().startswith("#") or ARTICLE.match(line)):
            yield start, position
            start = None
    if start is not None:
        yield start, position


def _sentences(text, start, end):
    begin = start
    lead = LEAD_IN.match(text, start, end)
    search_from = lead.end() if lead else start
    for match in SENTENCE_END.finditer(text, search_from, end):
        if ABBREVIATION.search(text[max(begin, match.start() - 12):match.start() + 1]):
            continue
        yield begin, match.end()
        begin = match.end()
    yield begin, end


def segment(doc_id, text):
    """Return [{id, start, end, text}] covering every word of the document."""
    out = []
    if text.startswith("\ufeff"):  # byte-order mark; keep the positions
        text = " " + text[1:]
    for block in _blocks(text):
        for start, end in _sentences(text, *block):
            while start < end and text[start].isspace():
                start += 1
            while end > start and text[end - 1].isspace():
                end -= 1
            if any(meaningful(c) for c in text[start:end]):
                out.append({
                    "id": "%s-%03d" % (doc_id, len(out) + 1),
                    "start": start, "end": end, "text": text[start:end],
                })
    return out


def locate(segment_text, quote):
    """Spans of `quote` in the segment, ignoring differences in whitespace."""
    words = quote.split()
    if not words:
        return []
    pattern = r"\s+".join(re.escape(w) for w in words)
    return [m.span() for m in re.finditer(pattern, segment_text)]


def uncovered(segment_text, spans):
    """Wording that no span accounts for, as a list of strings."""
    used = [False] * len(segment_text)
    lead = LEAD_IN.match(segment_text)
    if lead:
        spans = list(spans) + [lead.span()]
    for start, end in spans:
        for i in range(start, end):
            used[i] = True
    rest, current = [], ""
    for char, done in zip(segment_text, used):
        if done:
            rest.append(current)
            current = ""
        else:
            current += char
    rest.append(current)
    return [r.strip() for r in rest if any(meaningful(c) for c in r)]
