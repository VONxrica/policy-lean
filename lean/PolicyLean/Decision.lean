import PolicyLean.Semantics

/-!
# Decision procedures and their soundness

Situations are infinite (elapsed time is unbounded), so "for every situation"
cannot be tested by enumeration directly. A `Frame` lists the conditions and
the time thresholds relevant to one question. Every situation behaves like one
of the finitely many situations built from the frame (`eval_project`), which
is what makes each `*_of_check` theorem below a statement about *all*
situations rather than about the sampled ones.
-/

namespace PolicyLean

/-! ## One situation -/

def forbidden (p : Policy) (ns : List Rule) (s : Situation) (x : Act) : Bool :=
  ns.any fun r => inForce p s r x

def performable (p : Policy) (ns : List Rule) (s : Situation) (o : Rule) : Bool :=
  o.demands.all fun g =>
    let c := candidates p s o g
    c.isEmpty || c.any fun x => !forbidden p ns s x

/-- Doing everything that is not forbidden is the best possible behaviour. -/
theorem compliant_iff (p : Policy) (ns os : List Rule) (s : Situation) :
    (∃ a, Compliant p ns os s a) ↔ os.all (performable p ns s) = true := by
  constructor
  · rintro ⟨a, hn, ho⟩
    simp only [List.all_eq_true, performable, Bool.or_eq_true, List.isEmpty_iff,
      List.any_eq_true, Bool.not_eq_true', forbidden, List.any_eq_false]
    intro o hoo g hg
    by_cases hc : candidates p s o g = []
    · exact Or.inl hc
    · obtain ⟨x, hx, hax⟩ := ho o hoo g hg hc
      refine Or.inr ⟨x, hx, fun r hr hf => ?_⟩
      have := hn r hr x hf
      simp [hax] at this
  · intro h
    refine ⟨fun x => !forbidden p ns s x, fun r hr x hf => ?_, fun o hoo g hg hc => ?_⟩
    · have : forbidden p ns s x = true := List.any_eq_true.mpr ⟨r, hr, hf⟩
      simp [this]
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp h o hoo) g hg
      simp only [Bool.or_eq_true, List.isEmpty_iff] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 hc
      · exact List.any_eq_true.mp h1

theorem compliant_one (p : Policy) (ns : List Rule) (s : Situation) (o : Rule) :
    (∃ a, Compliant p ns [o] s a) ↔ performable p ns s o = true := by
  simp [compliant_iff]

/-! ## Finitely many situations stand for all of them -/

/-- An event together with the thresholds at which some condition changes. -/
abbrev Clock := Nat × List Nat

/-- The largest threshold already passed. -/
def floorCut : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, n => if c ≤ n then max c (floorCut cs n) else floorCut cs n

theorem floorCut_mem (n : Nat) : ∀ cuts, floorCut cuts n = 0 ∨ floorCut cuts n ∈ cuts
  | [] => Or.inl rfl
  | c :: cs => by
    have ih := floorCut_mem n cs
    simp only [floorCut]
    split
    · rcases Nat.le_total c (floorCut cs n) with h | h
      · rw [Nat.max_eq_right h]
        exact ih.imp id (List.mem_cons_of_mem _)
      · rw [Nat.max_eq_left h]
        exact Or.inr List.mem_cons_self
    · exact ih.imp id (List.mem_cons_of_mem _)

theorem floorCut_le (n : Nat) : ∀ cuts, floorCut cuts n ≤ n
  | [] => Nat.zero_le _
  | c :: cs => by
    have ih := floorCut_le n cs
    simp only [floorCut]
    split <;> omega

theorem le_floorCut {c n : Nat} (hcn : c ≤ n) : ∀ cuts, c ∈ cuts → c ≤ floorCut cuts n
  | [], h => by cases h
  | d :: cs, h => by
    simp only [floorCut]
    rcases List.mem_cons.mp h with rfl | h
    · simp only [hcn, ite_true]; omega
    · have ih := le_floorCut hcn cs h
      split <;> omega

theorem ble_floorCut {c : Nat} {cuts : List Nat} (h : c = 0 ∨ c ∈ cuts) (n : Nat) :
    Nat.ble c (floorCut cuts n) = Nat.ble c n := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq]
  constructor
  · exact fun hc => Nat.le_trans hc (floorCut_le n cuts)
  · intro hc
    rcases h with rfl | h
    · exact Nat.zero_le _
    · exact le_floorCut hc cuts h

structure Frame where
  conds : List Nat
  clocks : List Clock

/-- `List.contains` and `List.lookup` on numbers, in a form the kernel
evaluates quickly. -/
def has (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with
    | true => true
    | false => has x ys

def find {β : Type} (x : Nat) : List (Nat × β) → Option β
  | [] => none
  | (y, b) :: ys => match Nat.beq x y with
    | true => some b
    | false => find x ys

theorem has_eq (x : Nat) : ∀ ys, has x ys = ys.contains x
  | [] => rfl
  | y :: ys => by
    simp only [has, List.contains_cons, has_eq x ys]
    cases h : Nat.beq x y with
    | true => simp [Nat.eq_of_beq_eq_true h]
    | false => simp [Nat.ne_of_beq_eq_false h]

theorem has_iff {x : Nat} {ys : List Nat} : has x ys = true ↔ x ∈ ys := by
  rw [has_eq, List.contains_iff_mem]

/-- The situation in which exactly `cs` hold and the clocks read `ts`. -/
def situation (cs : List Nat) (ts : List (Nat × Option Nat)) : Situation where
  holds c := has c cs
  elapsed e := match find e ts with
    | some t => t
    | none => none

def project (f : Frame) (s : Situation) : Situation :=
  situation (f.conds.filter s.holds).reverse
    (f.clocks.reverse.map fun k => (k.1, (s.elapsed k.1).map (floorCut k.2)))

def Cond.supported (f : Frame) : Cond → Bool
  | .always => true
  | .fact c => has c f.conds
  | .since e lo hi => match find e f.clocks.reverse with
    | none => false
    | some cuts => (Nat.beq lo 0 || has lo cuts) && match hi with
      | none => true
      | some h => has h cuts
  | .not a => a.supported f
  | .and a b => a.supported f && b.supported f
  | .or a b => a.supported f && b.supported f

theorem find_clocks (g : Nat → Option Nat) (e : Nat) : ∀ ks : List Clock,
    find e (ks.map fun k => (k.1, (g k.1).map (floorCut k.2)))
      = (find e ks).map fun cuts => (g e).map (floorCut cuts)
  | [] => rfl
  | (d, cuts) :: rest => by
    simp only [List.map_cons, find]
    cases h : Nat.beq e d with
    | true => simp [Nat.eq_of_beq_eq_true h]
    | false => exact find_clocks g e rest

theorem eval_project (f : Frame) (s : Situation) :
    ∀ c : Cond, c.supported f = true → c.eval (project f s) = c.eval s
  | .always, _ => rfl
  | .fact c, h => by
    simp only [Cond.supported, has_iff] at h
    simp only [Cond.eval, project, situation]
    rw [Bool.eq_iff_iff, has_iff, List.mem_reverse, List.mem_filter]
    exact ⟨fun x => x.2, fun x => ⟨h, x⟩⟩
  | .since e lo hi, h => by
    simp only [Cond.supported] at h
    simp only [Cond.eval, project, situation, find_clocks]
    cases hk : find e f.clocks.reverse with
    | none => simp [hk] at h
    | some cuts =>
      simp only [hk, Bool.and_eq_true, Bool.or_eq_true, has_iff] at h
      have hlo : lo = 0 ∨ lo ∈ cuts := h.1.imp Nat.eq_of_beq_eq_true id
      simp only [Option.map_some]
      cases s.elapsed e with
      | none => rfl
      | some n =>
        simp only [Option.map_some, inWindow, ble_floorCut hlo]
        cases hi with
        | none => rfl
        | some u =>
          have hu : u ∈ cuts := has_iff.mp h.2
          simp only [ble_floorCut (Or.inr hu)]
  | .not a, h => by
    simp only [Cond.eval, eval_project f s a h]
  | .and a b, h => by
    simp only [Cond.supported, Bool.and_eq_true] at h
    simp only [Cond.eval, eval_project f s a h.1, eval_project f s b h.2]
  | .or a b, h => by
    simp only [Cond.supported, Bool.and_eq_true] at h
    simp only [Cond.eval, eval_project f s a h.1, eval_project f s b h.2]

/-! ## Only rules that can touch the same acts matter -/

def meet (ps qs : List Part) : Bool := ps.any fun p => p.any fun a => inParts a qs

theorem meet_of_inParts {a : Nat} {ps qs : List Part} (hp : inParts a ps = true)
    (hq : inParts a qs = true) : meet ps qs = true := by
  obtain ⟨p, h1, h2⟩ := List.any_eq_true.mp hp
  exact List.any_eq_true.mpr ⟨p, h1, List.any_eq_true.mpr ⟨a, List.contains_iff_mem.mp h2, hq⟩⟩

def overlaps (o r : Rule) : Bool :=
  o.actor == r.actor && meet o.actions r.actions && meet o.data r.data &&
    meet o.purposes r.purposes && meet o.recipients r.recipients

theorem overlaps_of_covers {o r : Rule} {x : Act}
    (ho : o.covers x = true) (hr : r.covers x = true) : overlaps o r = true := by
  simp only [Rule.covers, Bool.and_eq_true, beq_iff_eq] at ho hr
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := ho
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hr
  simp only [overlaps, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨a1.trans b1.symm, meet_of_inParts a2 b2⟩, meet_of_inParts a3 b3⟩,
    meet_of_inParts a4 b4⟩, meet_of_inParts a5 b5⟩

def Rule.supported (f : Frame) (r : Rule) : Bool :=
  r.cond.supported f && r.exceptions.all (Cond.supported f)

theorem triggered_project (f : Frame) (s : Situation) (r : Rule) (h : r.supported f = true) :
    r.triggered (project f s) = r.triggered s := by
  simp only [Rule.supported, Bool.and_eq_true, List.all_eq_true] at h
  have hx : r.exceptions.any (Cond.eval (project f s)) = r.exceptions.any (Cond.eval s) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨c, hc, he⟩; exact ⟨c, hc, by rw [← eval_project f s c (h.2 c hc)]; exact he⟩
    · rintro ⟨c, hc, he⟩; exact ⟨c, hc, by rw [eval_project f s c (h.2 c hc)]; exact he⟩
  simp only [Rule.triggered, eval_project f s _ h.1, hx]

/-- Rules that exclude nothing and override nothing cannot influence others. -/
def Rule.influences (r : Rule) : Bool := r.excludes || !r.overrides.isEmpty

/-- The frame can express `o` and every rule that could influence an act
covered by `o`. -/
def framed (p : Policy) (f : Frame) (o : Rule) : Bool :=
  o.supported f && p.rules.all fun r => !(r.influences && overlaps o r) || r.supported f

theorem triggered_of_framed {p : Policy} {f : Frame} {o : Rule} (hf : framed p f o = true)
    (s : Situation) {r : Rule} (hr : r ∈ p.rules) (hi : r.influences = true) {x : Act}
    (hx : o.covers x = true) (hc : r.covers x = true) :
    r.triggered (project f s) = r.triggered s := by
  simp only [framed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hf
  rcases hf.2 r hr with h | h
  · rw [hi, overlaps_of_covers hx hc] at h; cases h
  · exact triggered_project f s r h

theorem overridden_project {p : Policy} {f : Frame} {o : Rule} (hf : framed p f o = true)
    (s : Situation) (r : Rule) {x : Act} (hx : o.covers x = true) :
    overridden p (project f s) r x = overridden p s r x := by
  have key : ∀ q ∈ p.rules, q.overrides.contains r.id = true → q.covers x = true →
      q.triggered (project f s) = q.triggered s := fun q hq ho hc => by
    refine triggered_of_framed hf s hq ?_ hx hc
    cases h : q.overrides with
    | nil => rw [h] at ho; cases ho
    | cons => simp [Rule.influences, h]
  rw [Bool.eq_iff_iff]
  simp only [overridden, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨q, hq, ⟨h1, h2⟩, h3⟩; exact ⟨q, hq, ⟨h1, h2⟩, by rw [← key q hq h1 h2]; exact h3⟩
  · rintro ⟨q, hq, ⟨h1, h2⟩, h3⟩; exact ⟨q, hq, ⟨h1, h2⟩, by rw [key q hq h1 h2]; exact h3⟩

theorem inForce_project {p : Policy} {f : Frame} {o : Rule} (hf : framed p f o = true)
    (s : Situation) {r : Rule} (hr : r = o ∨ (r ∈ p.rules ∧ r.excludes = true)) {x : Act} (hx : o.covers x = true) :
    inForce p (project f s) r x = inForce p s r x := by
  by_cases hc : r.covers x = true
  · have ht : r.triggered (project f s) = r.triggered s := by
      rcases hr with rfl | hr
      · rw [framed, Bool.and_eq_true] at hf
        exact triggered_project f s r hf.1
      · exact triggered_of_framed hf s hr.1 (by simp [Rule.influences, hr.2]) hx hc
    simp only [inForce, ht, overridden_project hf s r hx]
  · simp [inForce, hc]

theorem covers_of_demand {o : Rule} {g : List Act} (hg : g ∈ o.demands) {x : Act}
    (hx : x ∈ g) : o.covers x = true := by
  simp only [Rule.demands, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨ks, hks, ds, hds, us, hus, vs, hvs, rfl⟩ := hg
  simp only [actsOf, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨k, hk, d, hd, u, hu, v, hv, rfl⟩ := hx
  simp only [Rule.covers, inParts, Bool.and_eq_true, beq_self_eq_true, true_and,
    List.any_eq_true, List.contains_iff_mem]
  exact ⟨⟨⟨⟨ks, hks, hk⟩, ⟨ds, hds, hd⟩⟩, ⟨us, hus, hu⟩⟩, ⟨vs, hvs, hv⟩⟩

theorem performable_project {p : Policy} {f : Frame} {o : Rule} (hf : framed p f o = true)
    {ns : List Rule} (hns : ∀ r ∈ ns, r ∈ p.rules ∧ r.excludes = true) (s : Situation) :
    performable p ns (project f s) o = performable p ns s o := by
  have hc : ∀ g ∈ o.demands, candidates p (project f s) o g = candidates p s o g := by
    intro g hg
    exact List.filter_congr fun x hx =>
      inForce_project hf s (Or.inl rfl) (covers_of_demand hg hx)
  have hb : ∀ g ∈ o.demands, ∀ x ∈ g,
      forbidden p ns (project f s) x = forbidden p ns s x := by
    intro g hg x hx
    rw [Bool.eq_iff_iff]
    simp only [forbidden, List.any_eq_true]
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, by
        rw [← inForce_project hf s (Or.inr (hns r hr)) (covers_of_demand hg hx)]; exact h⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, by
        rw [inForce_project hf s (Or.inr (hns r hr)) (covers_of_demand hg hx)]; exact h⟩
  rw [Bool.eq_iff_iff]
  simp only [performable, List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff,
    List.any_eq_true, Bool.not_eq_true']
  constructor
  · intro h g hg
    rcases h g hg with h1 | ⟨x, hx, h2⟩
    · exact Or.inl (by rw [← hc g hg]; exact h1)
    · rw [hc g hg] at hx
      exact Or.inr ⟨x, hx, by rw [← hb g hg x (List.mem_filter.mp hx).1]; exact h2⟩
  · intro h g hg
    rcases h g hg with h1 | ⟨x, hx, h2⟩
    · exact Or.inl (by rw [hc g hg]; exact h1)
    · exact Or.inr ⟨x, by rw [hc g hg]; exact hx, by
        rw [hb g hg x (List.mem_filter.mp hx).1]; exact h2⟩

/-! ## Scanning a frame

The kernel evaluates lazily and does not share intermediate results well. The
functions here pass fully computed lists on to a continuation `k`, which keeps
large policies feasible. Their specifications follow each definition. -/

/-- Pass the elements satisfying `q` to `k`, in reverse order. -/
def keep {α : Type} (q : α → Bool) : List α → List α → (List α → Bool) → Bool
  | [], acc, k => k acc
  | x :: xs, acc, k => match q x with
    | true => keep q xs (x :: acc) k
    | false => keep q xs acc k

theorem keep_eq {α : Type} (q : α → Bool) (k : List α → Bool) : ∀ xs acc,
    keep q xs acc k = k ((xs.filter q).reverse ++ acc)
  | [], acc => by simp [keep]
  | x :: xs, acc => by
    simp only [keep]
    cases h : q x <;> simp [keep_eq q k xs, h]

def scanConds : List Nat → List Nat → (List Nat → Bool) → Bool
  | [], acc, k => k acc
  | c :: cs, acc, k => scanConds cs acc k && scanConds cs (c :: acc) k

theorem scanConds_sound (g : Nat → Bool) (k : List Nat → Bool) : ∀ cs acc,
    scanConds cs acc k = true → k ((cs.filter g).reverse ++ acc) = true
  | [], acc, h => by simpa [scanConds] using h
  | c :: cs, acc, h => by
    simp only [scanConds, Bool.and_eq_true] at h
    cases hc : g c with
    | true => simpa [hc] using scanConds_sound g k cs (c :: acc) h.2
    | false => simpa [hc] using scanConds_sound g k cs acc h.1

def scanClocks : List Clock → List (Nat × Option Nat) →
    (List (Nat × Option Nat) → Bool) → Bool
  | [], acc, k => k acc
  | (e, cuts) :: rest, acc, k =>
    scanClocks rest ((e, none) :: acc) k && scanClocks rest ((e, some 0) :: acc) k &&
      cuts.all fun c => scanClocks rest ((e, some c) :: acc) k

theorem scanClocks_sound (g : Nat → Option Nat) (k : List (Nat × Option Nat) → Bool) :
    ∀ ks acc, scanClocks ks acc k = true →
      k ((ks.map fun c => (c.1, (g c.1).map (floorCut c.2))).reverse ++ acc) = true
  | [], acc, h => by simpa [scanClocks] using h
  | (e, cuts) :: rest, acc, h => by
    simp only [scanClocks, Bool.and_eq_true, List.all_eq_true] at h
    have key : scanClocks rest ((e, (g e).map (floorCut cuts)) :: acc) k = true := by
      cases g e with
      | none => exact h.1.1
      | some n =>
        rcases floorCut_mem n cuts with h0 | h0
        · simpa [h0] using h.1.2
        · exact h.2 _ h0
    simpa using scanClocks_sound g k rest _ key

/-- `q` holds in every situation of the frame that satisfies the facts the
frame can express. Leaving out the other facts only means checking more. -/
def scan (p : Policy) (f : Frame) (q : Situation → Bool) : Bool :=
  keep (Cond.supported f) p.facts [] fun facts =>
    scanConds f.conds [] fun cs => scanClocks f.clocks [] fun ts =>
      match facts.all (Cond.eval (situation cs ts)) with
      | true => q (situation cs ts)
      | false => true

theorem scan_sound {p : Policy} {f : Frame} {q : Situation → Bool} (h : scan p f q = true)
    {s : Situation} (hs : Admissible p s) : q (project f s) = true := by
  rw [scan, keep_eq] at h
  have h1 := scanClocks_sound s.elapsed _ _ _ (scanConds_sound s.holds _ _ _ h)
  simp only [List.append_nil, ← List.map_reverse] at h1
  have h2 : (p.facts.filter (Cond.supported f)).reverse.all
      (Cond.eval (project f s)) = true := by
    simp only [List.all_eq_true, List.mem_reverse, List.mem_filter]
    rintro c ⟨hc, hsup⟩
    rw [eval_project f s c hsup]
    exact hs c hc
  rw [project] at h2 ⊢
  rw [h2] at h1
  exact h1

/-! ## A faster `performable` -/

def hasIn (x : Nat) : List Part → Bool
  | [] => false
  | p :: ps => match has x p with
    | true => true
    | false => hasIn x ps

theorem hasIn_eq (x : Nat) : ∀ ps, hasIn x ps = inParts x ps
  | [] => rfl
  | p :: ps => by
    simp only [hasIn, inParts, List.any_cons, has_eq, hasIn_eq x ps]
    cases p.contains x <;> rfl

def Rule.coversFast (r : Rule) (x : Act) : Bool :=
  match Nat.beq r.actor x.actor with
  | false => false
  | true => match hasIn x.action r.actions with
    | false => false
    | true => match hasIn x.data r.data with
      | false => false
      | true => match hasIn x.purpose r.purposes with
        | false => false
        | true => hasIn x.recipient r.recipients

theorem coversFast_eq (r : Rule) (x : Act) : r.coversFast x = r.covers x := by
  have hb : Nat.beq r.actor x.actor = (r.actor == x.actor) := rfl
  simp only [Rule.coversFast, Rule.covers, hasIn_eq, hb]
  cases r.actor == x.actor <;> cases inParts x.action r.actions <;>
    cases inParts x.data r.data <;> cases inParts x.purpose r.purposes <;> rfl

/-- `qs` are the triggered rules that override something. -/
def outranked (qs : List Rule) (r : Rule) (x : Act) : Bool :=
  qs.any fun q => match has r.id q.overrides with
    | true => q.coversFast x
    | false => false

/-- Some act of the group is live and free, or none is live. -/
def groupOk (ns qs : List Rule) (o : Rule) : List Act → Bool → Bool
  | [], live => !live
  | x :: xs, live => match outranked qs o x with
    | true => groupOk ns qs o xs live
    | false => match ns.any fun r => r.coversFast x && !outranked qs r x with
      | true => groupOk ns qs o xs true
      | false => true

theorem groupOk_eq (ns qs : List Rule) (o : Rule) : ∀ g live,
    groupOk ns qs o g live =
      let c := g.filter fun x => !outranked qs o x
      ((c.isEmpty && !live) || c.any fun x =>
        !(ns.any fun r => r.coversFast x && !outranked qs r x))
  | [], live => by simp [groupOk]
  | x :: xs, live => by
    simp only [groupOk]
    cases h1 : outranked qs o x with
    | true => simp [groupOk_eq ns qs o xs, h1]
    | false =>
      cases h2 : ns.any fun r => r.coversFast x && !outranked qs r x with
      | true => simp [groupOk_eq ns qs o xs, h1, h2]
      | false => simp [h1, h2]

def performableFast (ns qs : List Rule) (o : Rule) (s : Situation) : Bool :=
  match o.triggered s with
  | false => true
  | true => keep (fun r => r.triggered s) ns [] fun ns => keep (fun q => q.triggered s) qs []
      fun qs => o.demands.all fun g => groupOk ns qs o g false

def mayOutrank (o q : Rule) : Bool := !q.overrides.isEmpty && overlaps o q

theorem outranked_eq {p : Policy} {s : Situation} {o : Rule} (r : Rule) {x : Act}
    (hx : o.covers x = true) :
    outranked (((p.rules.filter (mayOutrank o)).reverse.filter
      fun q => q.triggered s).reverse ++ []) r x = overridden p s r x := by
  rw [Bool.eq_iff_iff]
  simp only [outranked, overridden, List.any_eq_true, List.append_nil, List.mem_reverse,
    List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨q, ⟨⟨hq, _⟩, ht⟩, h⟩
    cases hm : has r.id q.overrides with
    | false => simp [hm] at h
    | true =>
      simp only [hm, coversFast_eq] at h
      exact ⟨q, hq, ⟨by rw [← has_eq]; exact hm, h⟩, ht⟩
  · rintro ⟨q, hq, ⟨hm, hc⟩, ht⟩
    refine ⟨q, ⟨⟨hq, ?_⟩, ht⟩, by rw [has_eq, hm, coversFast_eq]; exact hc⟩
    have hne : q.overrides.isEmpty = false := by
      cases ho : q.overrides with
      | nil => rw [ho] at hm; cases hm
      | cons => rfl
    simp [mayOutrank, hne, overlaps_of_covers hx hc]

/-- The triggered rules of `qs`, as the fast checks compute them. -/
abbrev nowIn (s : Situation) (qs : List Rule) : List Rule :=
  (qs.filter fun q => q.triggered s).reverse ++ []

theorem candidates_fast {p : Policy} {s : Situation} {o : Rule} (ht : o.triggered s = true)
    {g : List Act} (hg : g ∈ o.demands) :
    (g.filter fun x => !outranked (nowIn s (p.rules.filter (mayOutrank o)).reverse) o x)
      = candidates p s o g := by
  refine List.filter_congr fun x hx => ?_
  have hc := covers_of_demand hg hx
  rw [outranked_eq o hc]
  simp [inForce, hc, ht]

theorem forbidden_fast {p : Policy} {ns : List Rule} {s : Situation} {o : Rule} {x : Act}
    (hc : o.covers x = true) :
    ((nowIn s (ns.filter (overlaps o)).reverse).any fun r => r.coversFast x &&
      !outranked (nowIn s (p.rules.filter (mayOutrank o)).reverse) r x) = forbidden p ns s x := by
  rw [Bool.eq_iff_iff]
  simp only [forbidden, List.any_eq_true, List.append_nil, List.mem_reverse, List.mem_filter,
    Bool.and_eq_true, coversFast_eq, inForce]
  constructor
  · rintro ⟨r, ⟨⟨hr, _⟩, h3⟩, h4, h5⟩
    refine ⟨r, hr, ⟨h4, h3⟩, ?_⟩
    have := outranked_eq (p := p) (s := s) r hc
    rw [List.append_nil] at this
    rw [← this]; exact h5
  · rintro ⟨r, hr, ⟨h4, h3⟩, h5⟩
    refine ⟨r, ⟨⟨hr, overlaps_of_covers hc h4⟩, h3⟩, h4, ?_⟩
    have := outranked_eq (p := p) (s := s) r hc
    rw [List.append_nil] at this
    rw [this]; exact h5

theorem performableFast_eq (p : Policy) (ns : List Rule) (o : Rule) (s : Situation) :
    performableFast (ns.filter (overlaps o)).reverse
      (p.rules.filter (mayOutrank o)).reverse o s = performable p ns s o := by
  simp only [performableFast]
  cases ht : o.triggered s with
  | false =>
    simp [performable, candidates, inForce, ht]
  | true =>
    simp only [keep_eq, performable]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun g => forall_congr' fun hg => ?_
    rw [groupOk_eq]
    simp only [candidates_fast ht hg, Bool.not_false, Bool.and_true, Bool.or_eq_true,
      List.any_eq_true, Bool.not_eq_true']
    refine or_congr Iff.rfl (exists_congr fun x => and_congr_right fun hx => ?_)
    rw [forbidden_fast (covers_of_demand hg (List.mem_filter.mp hx).1)]

/-! ### One act for all acts that no rule tells apart

A demand such as "we store it" ranges over every purpose and recipient the
documents mention. Most of those are the same to every rule that matters, so
one representative per dimension decides for all of them. -/

/-- Which of these sets contain `x`, as the digits of a number. -/
def mark (x : Nat) : List (List Part) → Nat
  | [] => 0
  | ps :: rest => match hasIn x ps with
    | true => Nat.add (Nat.mul 2 (mark x rest)) 1
    | false => Nat.mul 2 (mark x rest)

theorem mark_inj {x y : Nat} : ∀ {sets : List (List Part)}, mark x sets = mark y sets →
    ∀ ps ∈ sets, hasIn x ps = hasIn y ps
  | [], _, _, h => by cases h
  | qs :: rest, h, ps, hm => by
    have key : hasIn x qs = hasIn y qs ∧ mark x rest = mark y rest := by
      simp only [mark] at h
      cases hx : hasIn x qs <;> cases hy : hasIn y qs <;> rw [hx, hy] at h <;>
        simp only [Nat.add_eq, Nat.mul_eq] at h <;>
        first
        | exact ⟨rfl, by omega⟩
        | (exfalso; omega)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact key.1
    · exact mark_inj key.2 ps hm

def reps (sets : List (List Part)) : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, seen => match has (mark x sets) seen with
    | true => reps sets xs seen
    | false => x :: reps sets xs (mark x sets :: seen)

theorem reps_sub (sets : List (List Part)) : ∀ xs seen, ∀ y ∈ reps sets xs seen, y ∈ xs
  | [], _, _, h => by cases h
  | x :: xs, seen, y, h => by
    simp only [reps] at h
    cases hs : has (mark x sets) seen with
    | true => rw [hs] at h; exact List.mem_cons_of_mem _ (reps_sub sets xs seen y h)
    | false =>
      rw [hs] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (reps_sub sets xs _ y h)

theorem reps_full (sets : List (List Part)) : ∀ xs seen, ∀ x ∈ xs,
    mark x sets ∈ seen ∨ ∃ y ∈ reps sets xs seen, mark x sets = mark y sets
  | [], _, _, h => by cases h
  | z :: xs, seen, x, h => by
    simp only [reps]
    cases hs : has (mark z sets) seen with
    | true =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (has_iff.mp hs)
      · exact reps_full sets xs seen x h
    | false =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
      · rcases reps_full sets xs (mark z sets :: seen) x h with h | ⟨y, hy, he⟩
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr ⟨z, List.mem_cons_self, h⟩
          · exact Or.inl h
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, he⟩

/-- `o` with each part cut down to representatives as far as `rs` can tell. -/
def shrunk (rs : List Rule) (o : Rule) : Rule :=
  { o with
    actions := o.actions.map fun p => reps (rs.map Rule.actions) p []
    data := o.data.map fun p => reps (rs.map Rule.data) p []
    purposes := o.purposes.map fun p => reps (rs.map Rule.purposes) p []
    recipients := o.recipients.map fun p => reps (rs.map Rule.recipients) p [] }

/-- The rules in `rs` cover the same acts of both groups. -/
def Alike (rs : List Rule) (g g' : List Act) : Prop :=
  (∀ x ∈ g, ∃ y ∈ g', ∀ r ∈ rs, r.coversFast x = r.coversFast y) ∧
  (∀ y ∈ g', ∃ x ∈ g, ∀ r ∈ rs, r.coversFast x = r.coversFast y)

theorem any_alike {rs : List Rule} {g g' : List Act} (h : Alike rs g g') {q : Act → Bool}
    (hq : ∀ x y, (∀ r ∈ rs, r.coversFast x = r.coversFast y) → q x = q y) :
    g.any q = g'.any q := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hp⟩
    obtain ⟨y, hy, he⟩ := h.1 x hx
    exact ⟨y, hy, by rw [← hq x y he]; exact hp⟩
  · rintro ⟨y, hy, hp⟩
    obtain ⟨x, hx, he⟩ := h.2 y hy
    exact ⟨x, hx, by rw [hq x y he]; exact hp⟩

theorem alike_acts (rs : List Rule) (n : Nat) (ks ds us vs : Part) :
    Alike rs (actsOf n ks ds us vs)
      (actsOf n (reps (rs.map Rule.actions) ks []) (reps (rs.map Rule.data) ds [])
        (reps (rs.map Rule.purposes) us []) (reps (rs.map Rule.recipients) vs [])) := by
  constructor
  · intro x hx
    simp only [actsOf, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨k, hk, d, hd, u, hu, v, hv, rfl⟩ := hx
    rcases reps_full (rs.map Rule.actions) ks [] k hk with h | ⟨k', hk', ek⟩
    · cases h
    rcases reps_full (rs.map Rule.data) ds [] d hd with h | ⟨d', hd', ed⟩
    · cases h
    rcases reps_full (rs.map Rule.purposes) us [] u hu with h | ⟨u', hu', eu⟩
    · cases h
    rcases reps_full (rs.map Rule.recipients) vs [] v hv with h | ⟨v', hv', ev⟩
    · cases h
    refine ⟨⟨n, k', d', u', v'⟩, ?_, fun r hr => ?_⟩
    · simp only [actsOf, List.mem_flatMap, List.mem_map]
      exact ⟨k', hk', d', hd', u', hu', v', hv', rfl⟩
    · simp only [Rule.coversFast, mark_inj ek _ (List.mem_map_of_mem hr),
        mark_inj ed _ (List.mem_map_of_mem hr), mark_inj eu _ (List.mem_map_of_mem hr),
        mark_inj ev _ (List.mem_map_of_mem hr)]
  · intro y hy
    refine ⟨y, ?_, fun _ _ => rfl⟩
    simp only [actsOf, List.mem_flatMap, List.mem_map] at hy ⊢
    obtain ⟨k, hk, d, hd, u, hu, v, hv, rfl⟩ := hy
    exact ⟨k, reps_sub _ _ _ _ hk, d, reps_sub _ _ _ _ hd, u, reps_sub _ _ _ _ hu,
      v, reps_sub _ _ _ _ hv, rfl⟩

theorem mem_demands {r : Rule} {g : List Act} : g ∈ r.demands ↔ ∃ ks ∈ r.actions,
    ∃ ds ∈ r.data, ∃ us ∈ r.purposes, ∃ vs ∈ r.recipients, actsOf r.actor ks ds us vs = g := by
  simp only [Rule.demands, List.mem_flatMap, List.mem_map]

theorem shrunk_of_demand (rs : List Rule) {o : Rule} {g : List Act} (h : g ∈ o.demands) :
    ∃ g' ∈ (shrunk rs o).demands, Alike rs g g' := by
  obtain ⟨ks, hk, ds, hd, us, hu, vs, hv, rfl⟩ := mem_demands.mp h
  refine ⟨_, mem_demands.mpr ⟨_, List.mem_map_of_mem hk, _, List.mem_map_of_mem hd, _,
    List.mem_map_of_mem hu, _, List.mem_map_of_mem hv, rfl⟩, alike_acts rs _ ks ds us vs⟩

theorem demand_of_shrunk {rs : List Rule} {o : Rule} {g' : List Act}
    (h : g' ∈ (shrunk rs o).demands) : ∃ g ∈ o.demands, Alike rs g g' := by
  obtain ⟨ks', hk, ds', hd, us', hu, vs', hv, rfl⟩ := mem_demands.mp h
  obtain ⟨ks, hk1, rfl⟩ := List.mem_map.mp hk
  obtain ⟨ds, hd1, rfl⟩ := List.mem_map.mp hd
  obtain ⟨us, hu1, rfl⟩ := List.mem_map.mp hu
  obtain ⟨vs, hv1, rfl⟩ := List.mem_map.mp hv
  exact ⟨_, mem_demands.mpr ⟨ks, hk1, ds, hd1, us, hu1, vs, hv1, rfl⟩, alike_acts rs _ ks ds us vs⟩

theorem outranked_alike {rs qs : List Rule} (hq : ∀ q ∈ qs, q ∈ rs) (o : Rule) {x y : Act}
    (h : ∀ r ∈ rs, r.coversFast x = r.coversFast y) : outranked qs o x = outranked qs o y := by
  simp only [outranked]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun q => and_congr_right fun hm => ?_
  rw [h q (hq q hm)]

theorem barred_alike {rs ns qs : List Rule} (hn : ∀ r ∈ ns, r ∈ rs) (hq : ∀ q ∈ qs, q ∈ rs)
    {x y : Act} (h : ∀ r ∈ rs, r.coversFast x = r.coversFast y) :
    (ns.any fun r => r.coversFast x && !outranked qs r x)
      = ns.any fun r => r.coversFast y && !outranked qs r y := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun r => and_congr_right fun hm => ?_
  rw [h r (hn r hm), outranked_alike hq r h]

theorem mem_nowIn {s : Situation} {qs : List Rule} {q : Rule} (h : q ∈ nowIn s qs) : q ∈ qs := by
  simp only [List.append_nil, List.mem_reverse, List.mem_filter] at h
  exact h.1

theorem groupOk_alike {rs ns qs : List Rule} (hn : ∀ r ∈ ns, r ∈ rs) (hq : ∀ q ∈ qs, q ∈ rs)
    (o : Rule) {g g' : List Act} (h : Alike rs g g') :
    groupOk ns qs (shrunk rs o) g' false = groupOk ns qs o g false := by
  have key : ∀ o g, groupOk ns qs o g false = (!(g.any fun x => !outranked qs o x) ||
      g.any fun x => !outranked qs o x &&
        !(ns.any fun r => r.coversFast x && !outranked qs r x)) := by
    intro o g
    rw [groupOk_eq]
    simp only [Bool.not_false, Bool.and_true, List.any_filter]
    congr 1
    rw [Bool.eq_iff_iff]
    simp [List.filter_eq_nil_iff]
  rw [key, key, any_alike h fun x y he => by rw [outranked_alike hq o he],
    any_alike h fun x y he => by rw [outranked_alike hq o he, barred_alike hn hq he]]
  rfl

theorem performableFast_shrunk {rs ns qs : List Rule} (hn : ∀ r ∈ ns, r ∈ rs)
    (hq : ∀ q ∈ qs, q ∈ rs) (o : Rule) (s : Situation) :
    performableFast ns qs (shrunk rs o) s = performableFast ns qs o s := by
  have ht : (shrunk rs o).triggered s = o.triggered s := rfl
  simp only [performableFast, ht, keep_eq]
  cases o.triggered s with
  | false => rfl
  | true =>
    have hn' : ∀ r ∈ nowIn s ns, r ∈ rs := fun r h => hn r (mem_nowIn h)
    have hq' : ∀ q ∈ nowIn s qs, q ∈ rs := fun q h => hq q (mem_nowIn h)
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro h g hg
      obtain ⟨g', hg', ha⟩ := shrunk_of_demand rs hg
      rw [← groupOk_alike hn' hq' o ha]
      exact h g' hg'
    · intro h g' hg'
      obtain ⟨g, hg, ha⟩ := demand_of_shrunk hg'
      rw [groupOk_alike hn' hq' o ha]
      exact h g hg

/-- `shrunk`, worked out once before `k` uses it many times. -/
def repsThen (sets : List (List Part)) : List Nat → List Nat → (List Nat → Bool) → Bool
  | [], _, k => k []
  | x :: xs, seen, k => match has (mark x sets) seen with
    | true => repsThen sets xs seen k
    | false => repsThen sets xs (mark x sets :: seen) fun ys => k (x :: ys)

theorem repsThen_eq (sets : List (List Part)) : ∀ xs seen k,
    repsThen sets xs seen k = k (reps sets xs seen)
  | [], _, _ => rfl
  | x :: xs, seen, k => by
    simp only [repsThen, reps]
    cases has (mark x sets) seen <;> simp [repsThen_eq sets xs]

def partsThen (sets : List (List Part)) : List Part → (List Part → Bool) → Bool
  | [], k => k []
  | p :: ps, k => repsThen sets p [] fun q => partsThen sets ps fun qs => k (q :: qs)

theorem partsThen_eq (sets : List (List Part)) : ∀ ps k,
    partsThen sets ps k = k (ps.map fun p => reps sets p [])
  | [], _ => rfl
  | p :: ps, k => by simp [partsThen, repsThen_eq, partsThen_eq sets ps]

def shrink (rs : List Rule) (o : Rule) (k : Rule → Bool) : Bool :=
  partsThen (rs.map Rule.actions) o.actions fun a =>
    partsThen (rs.map Rule.data) o.data fun d =>
      partsThen (rs.map Rule.purposes) o.purposes fun u =>
        partsThen (rs.map Rule.recipients) o.recipients fun v =>
          k { o with actions := a, data := d, purposes := u, recipients := v }

theorem shrink_eq (rs : List Rule) (o : Rule) (k : Rule → Bool) :
    shrink rs o k = k (shrunk rs o) := by
  simp only [shrink, partsThen_eq]
  rfl

/-- The rules that matter to `o`, and `o` as far as they can tell. -/
def focus (p : Policy) (ns : List Rule) (o : Rule)
    (k : List Rule → List Rule → Rule → Bool) : Bool :=
  keep (overlaps o) ns [] fun ns => keep (mayOutrank o) p.rules [] fun qs =>
    shrink (ns ++ qs) o fun o => k ns qs o

theorem focus_eq (p : Policy) (ns : List Rule) (o : Rule)
    (k : List Rule → List Rule → Rule → Bool) :
    focus p ns o k = k (ns.filter (overlaps o)).reverse (p.rules.filter (mayOutrank o)).reverse
      (shrunk ((ns.filter (overlaps o)).reverse ++ (p.rules.filter (mayOutrank o)).reverse) o) := by
  simp only [focus, keep_eq, List.append_nil, shrink_eq]

theorem performable_focus (p : Policy) (ns : List Rule) (o : Rule) (s : Situation) :
    (focus p ns o fun ns qs o => performableFast ns qs o s) = performable p ns s o := by
  rw [focus_eq, performableFast_shrunk (fun _ h => List.mem_append_left _ h)
    (fun _ h => List.mem_append_right _ h), performableFast_eq]

/-- `performable`, looking only at the rules that can matter to `o`. The
generated checks use this one; the plain definition takes the kernel gigabytes
on long documents. -/
def quick (p : Policy) (ns : List Rule) (s : Situation) (o : Rule) : Bool :=
  match o.triggered s with
  | false => true
  | true => focus p ns o fun ns qs o => performableFast ns qs o s

theorem quick_eq (p : Policy) (ns : List Rule) (s : Situation) (o : Rule) :
    quick p ns s o = performable p ns s o := by
  simp only [quick, performable_focus]
  cases ht : o.triggered s with
  | false => simp [performable, candidates, inForce, ht]
  | true => rfl

/-- Does `o` ask for something from this group, in `s`? -/
def liveFast (qs : List Rule) (o : Rule) (g : List Act) (s : Situation) : Bool :=
  match o.triggered s with
  | false => false
  | true => keep (fun q => q.triggered s) qs [] fun qs => g.any fun x => !outranked qs o x

/-- ... and can it be delivered there? -/
def freeFast (ns qs : List Rule) (o : Rule) (g : List Act) (s : Situation) : Bool :=
  match o.triggered s with
  | false => false
  | true => keep (fun r => r.triggered s) ns [] fun ns => keep (fun q => q.triggered s) qs []
      fun qs => g.any fun x => match outranked qs o x with
        | true => false
        | false => !(ns.any fun r => r.coversFast x && !outranked qs r x)

theorem liveFast_alike {rs qs : List Rule} (hq : ∀ q ∈ qs, q ∈ rs) (o : Rule)
    {g g' : List Act} (h : Alike rs g g') (s : Situation) :
    liveFast qs (shrunk rs o) g' s = liveFast qs o g s := by
  have ht : (shrunk rs o).triggered s = o.triggered s := rfl
  simp only [liveFast, ht, keep_eq]
  rw [any_alike h fun x y he => by rw [outranked_alike (fun q h => hq q (mem_nowIn h)) o he]]
  rfl

theorem freeFast_alike {rs ns qs : List Rule} (hn : ∀ r ∈ ns, r ∈ rs) (hq : ∀ q ∈ qs, q ∈ rs)
    (o : Rule) {g g' : List Act} (h : Alike rs g g') (s : Situation) :
    freeFast ns qs (shrunk rs o) g' s = freeFast ns qs o g s := by
  have ht : (shrunk rs o).triggered s = o.triggered s := rfl
  have hn' : ∀ r ∈ nowIn s ns, r ∈ rs := fun r h => hn r (mem_nowIn h)
  have hq' : ∀ q ∈ nowIn s qs, q ∈ rs := fun q h => hq q (mem_nowIn h)
  simp only [freeFast, ht, keep_eq]
  rw [any_alike h fun x y he => by rw [outranked_alike hq' o he, barred_alike hn' hq' he]]
  rfl

theorem liveFast_eq {p : Policy} {o : Rule} {g : List Act} (hg : g ∈ o.demands)
    (s : Situation) : liveFast (p.rules.filter (mayOutrank o)).reverse o g s
      = !(candidates p s o g).isEmpty := by
  simp only [liveFast]
  cases ht : o.triggered s with
  | false => simp [candidates, inForce, ht]
  | true =>
    simp only [keep_eq]
    rw [← candidates_fast ht hg, Bool.eq_iff_iff]
    simp

theorem freeFast_eq {p : Policy} {ns : List Rule} {o : Rule} {g : List Act}
    (hg : g ∈ o.demands) (s : Situation) :
    freeFast (ns.filter (overlaps o)).reverse (p.rules.filter (mayOutrank o)).reverse o g s
      = (candidates p s o g).any fun x => !forbidden p ns s x := by
  simp only [freeFast]
  cases ht : o.triggered s with
  | false => simp [candidates, inForce, ht]
  | true =>
    simp only [keep_eq]
    rw [← candidates_fast ht hg, List.any_filter, Bool.eq_iff_iff, List.any_eq_true,
      List.any_eq_true]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    rw [forbidden_fast (covers_of_demand hg hx)]
    cases outranked (nowIn s (p.rules.filter (mayOutrank o)).reverse) o x <;> simp

/-- `scan` for `performable` (`want = true`) or its negation. -/
def scanDemand (p : Policy) (ns : List Rule) (f : Frame) (o : Rule) (want : Bool) : Bool :=
  focus p ns o fun ns qs o => scan p f fun s => match performableFast ns qs o s with
    | true => want
    | false => !want

theorem scanDemand_eq (p : Policy) (ns : List Rule) (f : Frame) (o : Rule) (want : Bool) :
    scanDemand p ns f o want = scan p f fun s => performable p ns s o == want := by
  simp only [scanDemand, focus_eq]
  congr 1
  funext s
  rw [← performable_focus, focus_eq]
  generalize performableFast _ _ _ s = b
  cases b <;> cases want <;> rfl

theorem exclusions_sub (p : Policy) : ∀ r ∈ p.exclusions, r ∈ p.rules ∧ r.excludes = true :=
  fun _ h => List.mem_filter.mp h
theorem bans_sub (p : Policy) : ∀ r ∈ p.bans, r ∈ p.rules ∧ r.excludes = true := by
  intro r h
  have := List.mem_filter.mp h
  refine ⟨this.1, ?_⟩
  cases hm : r.modality <;> simp_all [Rule.isBan, Rule.excludes]

def alwaysOk (p : Policy) (ns : List Rule) (f : Frame) (o : Rule) : Bool :=
  framed p f o && scanDemand p ns f o true

theorem alwaysOk_sound {p : Policy} {ns : List Rule} (hns : ∀ r ∈ ns, r ∈ p.rules ∧ r.excludes = true)
    {f : Frame} {o : Rule} (h : alwaysOk p ns f o = true) {s : Situation}
    (hs : Admissible p s) : performable p ns s o = true := by
  simp only [alwaysOk, Bool.and_eq_true, scanDemand_eq] at h
  rw [← performable_project h.1 hns s]
  simpa using scan_sound h.2 hs

/-! ## Theorems used by generated files

Each has one hypothesis `check = true`, discharged by kernel evaluation. -/

def admissible (p : Policy) (s : Situation) : Bool := p.facts.all (Cond.eval s)

theorem admissible_iff {p : Policy} {s : Situation} :
    admissible p s = true ↔ Admissible p s := by
  simp [admissible, Admissible, List.all_eq_true]

theorem hasSituation_of_check {p : Policy} (s : Situation) (h : admissible p s = true) :
    HasSituation p := ⟨s, admissible_iff.mp h⟩

theorem noSituation_of_check {p : Policy} (f : Frame)
    (h : scan p f (fun _ => false) = true) : NoSituation p :=
  fun _ hs => Bool.noConfusion (scan_sound h hs)

theorem performable_of_check {p : Policy} {o : Rule} (f : Frame)
    (h : alwaysOk p p.exclusions f o = true) : DemandPerformable p o :=
  fun s hs => (compliant_one p _ s o).mpr (alwaysOk_sound (exclusions_sub p) h hs)

theorem usable_of_check {p : Policy} {m : Rule} (f : Frame)
    (h : alwaysOk p p.bans f m = true) : PermissionUsable p m :=
  fun s hs => (compliant_one p _ s m).mpr (alwaysOk_sound (bans_sub p) h hs)

theorem fulfillable_of_demands {p : Policy}
    (h : ∀ o ∈ p.demandRules, DemandPerformable p o) : Fulfillable p := by
  intro s hs
  rw [compliant_iff, List.all_eq_true]
  exact fun o ho => (compliant_one p _ s o).mp (h o ho s hs)

def Each (q : Rule → Prop) : List Rule → Prop
  | [] => True
  | o :: os => q o ∧ Each q os

theorem Each.all {q : Rule → Prop} : ∀ {os : List Rule}, Each q os → ∀ o ∈ os, q o
  | [], _, _, ho => by cases ho
  | _ :: _, h, _, ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact h.1
    · exact Each.all h.2 _ ho

/-- Demands that can each be met can be met together, because nothing that is
done for one can exclude another. So nothing has to be computed again. -/
theorem fulfillable_of_each {p : Policy} (os : List Rule) (hp : p.demandRules = os)
    (h : Each (DemandPerformable p) os) : Fulfillable p :=
  fulfillable_of_demands fun o ho => h.all o (hp ▸ ho)

theorem core_of_check {p : Policy} (ids : List Nat) (s : Situation)
    (h : (!(p.demandRules.filter fun r => ids.contains r.id).all
      (quick p (p.exclusions.filter fun r => ids.contains r.id) s)) = true) :
    CoreConflictIn p ids s := by
  intro hc
  rw [compliant_iff] at hc
  simp only [funext (quick_eq p _ s), hc] at h
  cases h

/-- A clash of some of the rules is a clash of all of them. -/
theorem conflict_of_check {p : Policy} (ids : List Nat) (s : Situation)
    (h : (admissible p s && !(p.demandRules.filter fun r => ids.contains r.id).all
      (quick p (p.exclusions.filter fun r => ids.contains r.id) s)) = true) :
    ConflictIn p s := by
  rw [Bool.and_eq_true] at h
  refine ⟨admissible_iff.mp h.1, fun ⟨a, hn, ho⟩ => core_of_check ids s h.2 ⟨a, ?_, ?_⟩⟩
  · exact fun r hr => hn r (List.mem_filter.mp hr).1
  · exact fun o hm => ho o (List.mem_filter.mp hm).1

theorem blocked_of_check {p : Policy} {o : Rule} (s : Situation)
    (h : (admissible p s && !quick p p.exclusions s o) = true) :
    DemandBlockedIn p o s := by
  simp only [quick_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨admissible_iff.mp h.1, fun hc => ?_⟩
  rw [compliant_one, h.2] at hc
  cases hc

theorem void_of_check {p : Policy} {m : Rule} (s : Situation)
    (h : (admissible p s && !quick p p.bans s m) = true) :
    PermissionVoidIn p m s := by
  simp only [quick_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨admissible_iff.mp h.1, fun hc => ?_⟩
  rw [compliant_one, h.2] at hc
  cases hc

theorem somewhere_of_check {p : Policy} (s : Situation)
    (h : (admissible p s && p.demandRules.all (quick p p.exclusions s)) = true) :
    SatisfiableSomewhere p := by
  rw [Bool.and_eq_true, funext (quick_eq p _ s)] at h
  exact ⟨s, admissible_iff.mp h.1, (compliant_iff _ _ _ _).mpr h.2⟩

/-- One demand that is blocked in every situation sinks the whole policy. -/
theorem never_of_check {p : Policy} (i : Nat) (o : Rule) (ho : p.demandRules[i]? = some o)
    (f : Frame) (h : (framed p f o && scanDemand p p.exclusions f o false) = true) :
    NeverSatisfiable p := by
  intro s hs hc
  rw [Bool.and_eq_true, scanDemand_eq] at h
  have h1 := scan_sound h.2 hs
  simp only [performable_project h.1 (exclusions_sub p)] at h1
  rw [compliant_iff, List.all_eq_true] at hc
  simp [hc o (List.mem_of_getElem? ho)] at h1

theorem reachable_of_check {p : Policy} {r : Rule} (s : Situation) (x : Act)
    (h : (admissible p s && inForce p s r x) = true) : RuleReachable p r := by
  rw [Bool.and_eq_true] at h
  exact ⟨s, admissible_iff.mp h.1, x, h.2⟩

theorem mem_acts {r : Rule} {x : Act} (h : r.covers x = true) :
    ∃ g ∈ r.demands, x ∈ g := by
  simp only [Rule.covers, inParts, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, ks, hks, hk⟩, ds, hds, hd⟩, us, hus, hu⟩, vs, hvs, hv⟩ := h
  refine ⟨actsOf r.actor ks ds us vs, ?_, ?_⟩
  · simp only [Rule.demands, List.mem_flatMap, List.mem_map]
    exact ⟨ks, hks, ds, hds, us, hus, vs, hvs, rfl⟩
  · simp only [actsOf, List.mem_flatMap, List.mem_map]
    exact ⟨_, hk, _, hd, _, hu, _, hv, by cases x; simp_all⟩

/-- The frame can express `r` and every rule that takes precedence over it. -/
def framedAlone (p : Policy) (f : Frame) (r : Rule) : Bool :=
  r.supported f && p.rules.all fun q =>
    !(has r.id q.overrides && overlaps r q) || q.supported f

theorem inForce_alone {p : Policy} {f : Frame} {r : Rule} (hf : framedAlone p f r = true)
    (s : Situation) (x : Act) : inForce p (project f s) r x = inForce p s r x := by
  simp only [framedAlone, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hf
  by_cases hc : r.covers x = true
  · have ho : overridden p (project f s) r x = overridden p s r x := by
      rw [Bool.eq_iff_iff]
      simp only [overridden, List.any_eq_true, Bool.and_eq_true]
      refine exists_congr fun q => and_congr_right fun hq => and_congr_right fun h => ?_
      rcases hf.2 q hq with hn | hn
      · rw [has_eq, h.1, overlaps_of_covers hc h.2] at hn; cases hn
      · rw [triggered_project f s q hn]
    simp only [inForce, ho, triggered_project f s r hf.1]
  · simp [inForce, hc]

/-- `r` is in force for no act at all. -/
def idle (p : Policy) (f : Frame) (r : Rule) : Bool :=
  focus p [] r fun _ qs r => scan p f fun s => r.demands.all fun g => !liveFast qs r g s

theorem idle_sound {p : Policy} {f : Frame} {r : Rule} (h : idle p f r = true)
    {s : Situation} (hs : Admissible p s) (x : Act) : inForce p (project f s) r x = false := by
  simp only [idle, focus_eq] at h
  have h1 := List.all_eq_true.mp (scan_sound h hs)
  by_cases hc : r.covers x = true
  · obtain ⟨g, hg, hx⟩ := mem_acts hc
    obtain ⟨g', hg', ha⟩ := shrunk_of_demand ((([] : List Rule).filter (overlaps r)).reverse ++
      (p.rules.filter (mayOutrank r)).reverse) hg
    have h2 := h1 g' hg'
    rw [liveFast_alike (fun _ h => List.mem_append_right _ h) r ha, liveFast_eq hg] at h2
    simp only [Bool.not_not, List.isEmpty_iff, candidates, List.filter_eq_nil_iff] at h2
    simpa using h2 x hx
  · simp [inForce, hc]

theorem dead_of_check {p : Policy} {r : Rule} (f : Frame)
    (h : (framedAlone p f r && idle p f r) = true) : RuleDead p r := by
  intro s hs x
  rw [Bool.and_eq_true] at h
  rw [← inForce_alone h.1]
  exact idle_sound h.2 hs x

def groupMet (p : Policy) (ns : List Rule) (o : Rule) (g : List Act) (s : Situation) : Bool :=
  (candidates p s o g).any fun x => !forbidden p ns s x

theorem groupMet_iff {p : Policy} {ns : List Rule} {o : Rule} {g : List Act} {s : Situation}
    (hs : Admissible p s) : groupMet p ns o g s = true ↔ GroupMetIn p ns o g s := by
  simp only [groupMet, List.any_eq_true, Bool.not_eq_true', GroupMetIn]
  constructor
  · rintro ⟨x, hx, hf⟩
    refine ⟨hs, fun y => !forbidden p ns s y, fun r hr y hy => ?_, x, hx, by simp [hf]⟩
    have : forbidden p ns s y = true := List.any_eq_true.mpr ⟨r, hr, hy⟩
    simp [this]
  · rintro ⟨_, a, hn, x, hx, ha⟩
    refine ⟨x, hx, ?_⟩
    cases hf : forbidden p ns s x with
    | false => rfl
    | true =>
      obtain ⟨r, hr, h⟩ := List.any_eq_true.mp hf
      rw [hn r hr x h] at ha
      cases ha

theorem groupMet_project {p : Policy} {f : Frame} {o : Rule} (hf : framed p f o = true)
    {ns : List Rule} (hns : ∀ r ∈ ns, r ∈ p.rules ∧ r.excludes = true) {g : List Act}
    (hg : g ∈ o.demands) (s : Situation) :
    groupMet p ns o g (project f s) = groupMet p ns o g s := by
  have hc : candidates p (project f s) o g = candidates p s o g :=
    List.filter_congr fun x hx => inForce_project hf s (Or.inl rfl) (covers_of_demand hg hx)
  have hb : ∀ x ∈ candidates p s o g,
      forbidden p ns (project f s) x = forbidden p ns s x := by
    intro x hx
    have hx := covers_of_demand hg (List.mem_filter.mp hx).1
    rw [Bool.eq_iff_iff]
    simp only [forbidden, List.any_eq_true]
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, by rw [← inForce_project hf s (Or.inr (hns r hr)) hx]; exact h⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, by rw [inForce_project hf s (Or.inr (hns r hr)) hx]; exact h⟩
  rw [Bool.eq_iff_iff]
  simp only [groupMet, hc, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by rw [← hb x hx]; exact h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by rw [hb x hx]; exact h⟩

theorem candidates_project {p : Policy} {f : Frame} {o : Rule} (hf : framed p f o = true)
    {g : List Act} (hg : g ∈ o.demands) (s : Situation) :
    candidates p (project f s) o g = candidates p s o g :=
  List.filter_congr fun _ hx => inForce_project hf s (Or.inl rfl) (covers_of_demand hg hx)

/-- For each group a situation in which it can be delivered, or `none` for a
group that is never asked for, which is then checked over the whole frame. -/
def allMet (p : Policy) (ns qs : List Rule) (o : Rule) (f : Frame) :
    List (List Act) → List (Option Situation) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | g :: gs, some s :: ss => admissible p s && freeFast ns qs o g s && allMet p ns qs o f gs ss
  | g :: gs, none :: ss =>
    scan p f (fun t => !liveFast qs o g t) && allMet p ns qs o f gs ss

def metFast (p : Policy) (ns : List Rule) (o : Rule) (f : Frame)
    (ss : List (Option Situation)) : Bool :=
  framed p f o && focus p ns o fun ns qs o => allMet p ns qs o f o.demands ss

/-- What `allMet` establishes about each of its groups. -/
theorem allMet_sound {p : Policy} {ns qs : List Rule} {o : Rule} {f : Frame} : ∀ gs ss,
    allMet p ns qs o f gs ss = true → ∀ g ∈ gs,
      (∃ s, Admissible p s ∧ freeFast ns qs o g s = true) ∨
      scan p f (fun t => !liveFast qs o g t) = true
  | [], _, _, _, hg => by cases hg
  | _ :: _, [], h, _, _ => by cases h
  | g :: gs, some s :: ss, h, g', hg => by
    simp only [allMet, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inl ⟨s, admissible_iff.mp h.1.1, h.1.2⟩
    · exact allMet_sound gs ss h.2 g' hg
  | g :: gs, none :: ss, h, g', hg => by
    simp only [allMet, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inr h.1
    · exact allMet_sound gs ss h.2 g' hg

theorem metFast_sound {p : Policy} {ns : List Rule} {o : Rule} {f : Frame}
    {ss : List (Option Situation)} (h : metFast p ns o f ss = true) :
    ∀ g ∈ o.demands, GroupWanted p o g → ∃ s, GroupMetIn p ns o g s := by
  intro g hg ⟨t, ht, hne⟩
  simp only [metFast, focus_eq, Bool.and_eq_true] at h
  obtain ⟨g', hg', ha⟩ := shrunk_of_demand ((ns.filter (overlaps o)).reverse ++
    (p.rules.filter (mayOutrank o)).reverse) hg
  rcases allMet_sound _ _ h.2 g' hg' with ⟨s, hs, hf⟩ | hs
  · rw [freeFast_alike (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_right _ h) o ha, freeFast_eq hg] at hf
    exact ⟨s, (groupMet_iff hs).mp hf⟩
  · have he := scan_sound hs ht
    rw [liveFast_alike (fun _ h => List.mem_append_right _ h) o ha, liveFast_eq hg,
      candidates_project h.1 hg] at he
    simp only [Bool.not_not, List.isEmpty_iff] at he
    exact absurd he hne

theorem met_of_check {p : Policy} {o : Rule} (f : Frame) (ss : List (Option Situation))
    (h : metFast p p.exclusions o f ss = true) : GeneralDemandMet p o :=
  metFast_sound h

theorem somewhereUsable_of_check {p : Policy} {m : Rule} (f : Frame)
    (ss : List (Option Situation))
    (h : metFast p p.bans m f ss = true) : GeneralPermissionUsable p m :=
  metFast_sound h

theorem kept_of_check {p : Policy} {o : Rule} (s : Situation) (x : Act)
    (h : (admissible p s && inForce p s o x && quick p p.exclusions s o) = true) :
    DemandKeptIn p o s := by
  simp only [quick_eq, Bool.and_eq_true] at h
  exact ⟨admissible_iff.mp h.1.1, ⟨x, h.1.2⟩, (compliant_one _ _ _ _).mpr h.2⟩

theorem usableIn_of_check {p : Policy} {m : Rule} (s : Situation) (x : Act)
    (h : (admissible p s && inForce p s m x && quick p p.bans s m) = true) :
    PermissionUsableIn p m s := by
  simp only [quick_eq, Bool.and_eq_true] at h
  exact ⟨admissible_iff.mp h.1.1, ⟨x, h.1.2⟩, (compliant_one _ _ _ _).mpr h.2⟩

/-- Group number `i` is asked for in `s` and deliverable nowhere. -/
def neverFast (p : Policy) (ns : List Rule) (o : Rule) (i : Nat) (s : Situation)
    (f : Frame) : Bool :=
  admissible p s && framed p f o && focus p ns o fun ns qs o => match o.demands[i]? with
    | none => false
    | some g => liveFast qs o g s && scan p f fun t => !freeFast ns qs o g t

theorem neverMet_of_check {p : Policy} {o : Rule} (i : Nat) (s : Situation) (f : Frame)
    (h : neverFast p p.exclusions o i s f = true) : DemandNeverMet p o := by
  simp only [neverFast, focus_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h⟩ := h
  split at h
  · cases h
  · rename_i g' hg'
    obtain ⟨g, hg, ha⟩ := demand_of_shrunk (List.mem_of_getElem? hg')
    rw [Bool.and_eq_true] at h
    obtain ⟨h2, h4⟩ := h
    rw [liveFast_alike (fun _ h => List.mem_append_right _ h) o ha, liveFast_eq hg] at h2
    refine ⟨g, hg, ⟨s, admissible_iff.mp h1, by simpa using h2⟩, fun t ht => ?_⟩
    have h5 := scan_sound h4 ht.1
    rw [freeFast_alike (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_right _ h) o ha, freeFast_eq hg] at h5
    have h6 := (groupMet_iff ht.1).mpr ht
    rw [← groupMet_project h3 (exclusions_sub p) hg, groupMet] at h6
    rw [h6] at h5
    cases h5

theorem exceptionReachable_of_check {p : Policy} {r : Rule} {c : Cond} (s : Situation)
    (h : (admissible p s && (r.cond.eval s && c.eval s)) = true) :
    ExceptionReachable p r c := by
  simp only [Bool.and_eq_true] at h
  exact ⟨s, admissible_iff.mp h.1, h.2⟩

theorem exceptionDead_of_check {p : Policy} {r : Rule} {c : Cond} (f : Frame)
    (h : (r.cond.supported f && c.supported f &&
      scan p f fun s => !(r.cond.eval s && c.eval s)) = true) : ExceptionDead p r c := by
  simp only [Bool.and_eq_true] at h
  rintro s hs ⟨h1, h2⟩
  have h3 := scan_sound h.2 hs
  simp [eval_project f s _ h.1.1, eval_project f s _ h.1.2, h1, h2] at h3

theorem overrideReachable_of_check {p : Policy} {q r : Rule} (s : Situation) (x : Act)
    (h : (admissible p s && (q.triggered s && r.triggered s) &&
      (q.covers x && r.covers x)) = true) : OverrideReachable p q r := by
  simp only [Bool.and_eq_true] at h
  exact ⟨s, admissible_iff.mp h.1.1, h.1.2.1, h.1.2.2, x, h.2⟩

theorem overrideDead_of_check {p : Policy} {q r : Rule} (f : Frame)
    (h : (!overlaps q r || (q.supported f && r.supported f &&
      scan p f fun s => !(q.triggered s && r.triggered s))) = true) : OverrideDead p q r := by
  rintro s hs x ⟨h1, h2, h3, h4⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · rw [overlaps_of_covers h3 h4] at h; cases h
  · have h5 := scan_sound h.2 hs
    simp [triggered_project f s _ h.1.1, triggered_project f s _ h.1.2, h1, h2] at h5

end PolicyLean
