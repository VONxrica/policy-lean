"""PolicyLean: turn a reviewed JSON reading of a policy into checked Lean."""

VERSION = "0.1.0"
SCHEMA = "policy-lean/v0.1"


class InputError(Exception):
    """The input is malformed. Carries one message per problem found."""

    def __init__(self, problems):
        self.problems = [problems] if isinstance(problems, str) else list(problems)
        super().__init__("; ".join(self.problems))
