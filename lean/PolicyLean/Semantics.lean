/-!
# PolicyLean semantics

This file fixes what every PolicyLean verdict *means*. It contains definitions
only. If you want to audit one file before trusting a report, audit this one:
`Decision.lean` is checked by the Lean kernel against the definitions below.

* A `Situation` is everything the service does not choose: which conditions
  hold, and how long ago each event happened.
* A `Behaviour` is everything the service does choose: which acts it performs.
* A policy conflicts in a situation when *no* behaviour complies with it there.
-/

namespace PolicyLean

/-- `actor` performs `action` on `data`, for `purpose`, towards `recipient`. -/
structure Act where
  actor : Nat
  action : Nat
  data : Nat
  purpose : Nat
  recipient : Nat

/-- The circumstances. `elapsed e = none` means event `e` has not happened;
`some n` means it happened `n` hours ago. -/
structure Situation where
  holds : Nat → Bool
  elapsed : Nat → Option Nat

/-- Which acts the service performs in one given situation. -/
abbrev Behaviour := Act → Bool

/-- Conditions on situations. `since e lo hi` is the half-open window
`lo ≤ elapsed < hi` after event `e` (no upper end when `hi = none`). -/
inductive Cond where
  | always
  | fact (c : Nat)
  | since (event lo : Nat) (hi : Option Nat)
  | not (a : Cond)
  | and (a b : Cond)
  | or (a b : Cond)

def inWindow (lo : Nat) (hi : Option Nat) (n : Nat) : Bool :=
  Nat.ble lo n && match hi with
    | none => true
    | some h => !Nat.ble h n

def Cond.eval (s : Situation) : Cond → Bool
  | .always => true
  | .fact c => s.holds c
  | .since e lo hi => match s.elapsed e with
    | none => false
    | some n => inWindow lo hi n
  | .not a => !a.eval s
  | .and a b => a.eval s && b.eval s
  | .or a b => a.eval s || b.eval s

/-- `must`/`does` demand an act, `mustNot`/`doesNot` exclude it, and `may`
constrains nothing. `does`/`doesNot` are statements of practice: a policy is
only kept if they are true, so they bind behaviour exactly like duties. They
are kept apart because only a real ban (`mustNot`) can void a permission. -/
inductive Modality where
  | must | mustNot | does | doesNot | may

/-- Part of a category: the atoms among which a demand may choose. -/
abbrev Part := List Nat

/-- Every single atom on its own: "all kinds of", "any of". -/
def every (atoms : List Nat) : List Part := atoms.map fun a => [a]

/-- One normative statement. In each dimension it lists one or more `Part`s.
An exclusion covers all atoms of all parts. A demand needs, for every choice of
one part per dimension, at least one act drawn from those parts. So `[[1, 2]]`
means "1 or 2", `[[1], [2]]` means "1 and 2". -/
structure Rule where
  id : Nat
  modality : Modality
  actor : Nat
  actions : List Part
  data : List Part
  purposes : List Part
  recipients : List Part
  /-- A demand stated without any condition that the text limits elsewhere
  ("we store your email address" ... "we delete it after you leave"). It is not
  demanded in every situation; see `GeneralDemandMet`. -/
  general : Bool
  cond : Cond
  /-- "unless" branches: the rule does not apply when any of them holds. -/
  exceptions : List Cond
  /-- Rules this one takes precedence over, wherever both cover an act. -/
  overrides : List Nat

structure Policy where
  rules : List Rule
  /-- Constraints relating conditions to one another. They restrict which
  situations are considered at all, so every report lists them. -/
  facts : List Cond

def inParts (a : Nat) (ps : List Part) : Bool := ps.any fun p => p.contains a

def Rule.covers (r : Rule) (x : Act) : Bool :=
  r.actor == x.actor && inParts x.action r.actions && inParts x.data r.data &&
    inParts x.purpose r.purposes && inParts x.recipient r.recipients

def Rule.triggered (r : Rule) (s : Situation) : Bool :=
  r.cond.eval s && !r.exceptions.any (Cond.eval s)

/-- Some triggered rule that overrides `r` covers this act. -/
def overridden (p : Policy) (s : Situation) (r : Rule) (x : Act) : Bool :=
  p.rules.any fun q => q.overrides.contains r.id && q.covers x && q.triggered s

/-- Rule `r` applies to act `x` in situation `s`. -/
def inForce (p : Policy) (s : Situation) (r : Rule) (x : Act) : Bool :=
  r.covers x && r.triggered s && !overridden p s r x

def actsOf (actor : Nat) (ks ds us vs : Part) : List Act :=
  ks.flatMap fun k => ds.flatMap fun d => us.flatMap fun u => vs.map fun v =>
    ⟨actor, k, d, u, v⟩

/-- Groups of acts, one per choice of parts; a demand needs at least one act
from each group. -/
def Rule.demands (r : Rule) : List (List Act) :=
  r.actions.flatMap fun ks => r.data.flatMap fun ds => r.purposes.flatMap fun us =>
    r.recipients.map fun vs => actsOf r.actor ks ds us vs

def candidates (p : Policy) (s : Situation) (o : Rule) (g : List Act) : List Act :=
  g.filter (inForce p s o)

/-- `a` avoids everything `r` currently excludes. -/
def Respects (p : Policy) (s : Situation) (r : Rule) (a : Behaviour) : Prop :=
  ∀ x, inForce p s r x = true → a x = false

/-- `a` delivers everything `o` currently demands. A group in which `o` is not
in force for any act demands nothing. -/
def Performs (p : Policy) (s : Situation) (o : Rule) (a : Behaviour) : Prop :=
  ∀ g ∈ o.demands, candidates p s o g ≠ [] → ∃ x ∈ candidates p s o g, a x = true

/-- `a` respects the exclusions `ns` and delivers the demands `os`. -/
def Compliant (p : Policy) (ns os : List Rule) (s : Situation) (a : Behaviour) : Prop :=
  (∀ r ∈ ns, Respects p s r a) ∧ (∀ o ∈ os, Performs p s o a)

def Admissible (p : Policy) (s : Situation) : Prop :=
  ∀ f ∈ p.facts, f.eval s = true

def Rule.excludes (r : Rule) : Bool :=
  match r.modality with | .mustNot | .doesNot => true | _ => false
def Rule.isDemand (r : Rule) : Bool :=
  match r.modality with | .must | .does => !r.general | _ => false
def Rule.isBan (r : Rule) : Bool :=
  match r.modality with | .mustNot => true | _ => false

def Policy.exclusions (p : Policy) : List Rule := p.rules.filter Rule.excludes
def Policy.demandRules (p : Policy) : List Rule := p.rules.filter Rule.isDemand
def Policy.bans (p : Policy) : List Rule := p.rules.filter Rule.isBan

/-! ## The properties a report talks about -/

/-- At least one situation satisfies the facts, so "for all" is not vacuous. -/
def HasSituation (p : Policy) : Prop := ∃ s, Admissible p s

def NoSituation (p : Policy) : Prop := ∀ s, ¬ Admissible p s

/-- VERIFIED: in *every* admissible situation some behaviour keeps all rules. -/
def Fulfillable (p : Policy) : Prop :=
  ∀ s, Admissible p s → ∃ a, Compliant p p.exclusions p.demandRules s a

/-- CONTRADICTION: `s` can occur, and there every behaviour breaks some rule. -/
def ConflictIn (p : Policy) (s : Situation) : Prop :=
  Admissible p s ∧ ¬ ∃ a, Compliant p p.exclusions p.demandRules s a

/-- The rules with these ids already clash in `s` on their own. -/
def CoreConflictIn (p : Policy) (ids : List Nat) (s : Situation) : Prop :=
  ¬ ∃ a, Compliant p (p.exclusions.filter fun r => ids.contains r.id)
    (p.demandRules.filter fun r => ids.contains r.id) s a

/-- The policy can be kept in at least one situation ... -/
def SatisfiableSomewhere (p : Policy) : Prop :=
  ∃ s, Admissible p s ∧ ∃ a, Compliant p p.exclusions p.demandRules s a

/-- ... or in none whatsoever. -/
def NeverSatisfiable (p : Policy) : Prop :=
  ∀ s, Admissible p s → ¬ ∃ a, Compliant p p.exclusions p.demandRules s a

/-- Demand `o` can always be met without doing anything excluded. -/
def DemandPerformable (p : Policy) (o : Rule) : Prop :=
  ∀ s, Admissible p s → ∃ a, Compliant p p.exclusions [o] s a

def DemandBlockedIn (p : Policy) (o : Rule) (s : Situation) : Prop :=
  Admissible p s ∧ ¬ ∃ a, Compliant p p.exclusions [o] s a

/-- In `s` some act of group `g` is in force under `o` and can be performed
without doing anything that `ns` excludes. -/
def GroupMetIn (p : Policy) (ns : List Rule) (o : Rule) (g : List Act) (s : Situation) : Prop :=
  Admissible p s ∧ ∃ a, (∀ r ∈ ns, Respects p s r a) ∧ ∃ x ∈ candidates p s o g, a x = true

/-- `o` asks for something from group `g` in some situation. -/
def GroupWanted (p : Policy) (o : Rule) (g : List Act) : Prop :=
  ∃ s, Admissible p s ∧ candidates p s o g ≠ []

/-- A general demand is kept if each thing it ever asks for can be delivered in
some situation, not necessarily the same one. Together with a `DemandBlockedIn`
this says: other rules limit it, no more. -/
def GeneralDemandMet (p : Policy) (o : Rule) : Prop :=
  ∀ g ∈ o.demands, GroupWanted p o g → ∃ s, GroupMetIn p p.exclusions o g s

/-- Something `o` asks for can be delivered in no situation. -/
def DemandNeverMet (p : Policy) (o : Rule) : Prop :=
  ∃ g ∈ o.demands, GroupWanted p o g ∧ ∀ s, ¬ GroupMetIn p p.exclusions o g s

/-- In `s`, `o` asks for something, and everything it asks for there can be
delivered together. -/
def DemandKeptIn (p : Policy) (o : Rule) (s : Situation) : Prop :=
  Admissible p s ∧ (∃ x, inForce p s o x = true) ∧ ∃ a, Compliant p p.exclusions [o] s a

/-- Permission `m` can be exercised, whenever it applies, without breaking a ban. -/
def PermissionUsable (p : Policy) (m : Rule) : Prop :=
  ∀ s, Admissible p s → ∃ a, Compliant p p.bans [m] s a

/-- Likewise for a general permission, which only bans can void. -/
def GeneralPermissionUsable (p : Policy) (m : Rule) : Prop :=
  ∀ g ∈ m.demands, GroupWanted p m g → ∃ s, GroupMetIn p p.bans m g s

def PermissionUsableIn (p : Policy) (m : Rule) (s : Situation) : Prop :=
  Admissible p s ∧ (∃ x, inForce p s m x = true) ∧ ∃ a, Compliant p p.bans [m] s a

def PermissionVoidIn (p : Policy) (m : Rule) (s : Situation) : Prop :=
  Admissible p s ∧ ¬ ∃ a, Compliant p p.bans [m] s a

/-- Rule `r` applies to some act in some admissible situation. -/
def RuleReachable (p : Policy) (r : Rule) : Prop :=
  ∃ s, Admissible p s ∧ ∃ x, inForce p s r x = true

def RuleDead (p : Policy) (r : Rule) : Prop :=
  ∀ s, Admissible p s → ∀ x, inForce p s r x = false

/-- Exception branch `c` of `r` matters in some admissible situation. -/
def ExceptionReachable (p : Policy) (r : Rule) (c : Cond) : Prop :=
  ∃ s, Admissible p s ∧ r.cond.eval s = true ∧ c.eval s = true

def ExceptionDead (p : Policy) (r : Rule) (c : Cond) : Prop :=
  ∀ s, Admissible p s → ¬ (r.cond.eval s = true ∧ c.eval s = true)

/-- `q` and the rule `r` it overrides meet on some act in some situation. -/
def OverrideReachable (p : Policy) (q r : Rule) : Prop :=
  ∃ s, Admissible p s ∧ q.triggered s = true ∧ r.triggered s = true ∧
    ∃ x, q.covers x = true ∧ r.covers x = true

def OverrideDead (p : Policy) (q r : Rule) : Prop :=
  ∀ s, Admissible p s → ∀ x,
    ¬ (q.triggered s = true ∧ r.triggered s = true ∧ q.covers x = true ∧ r.covers x = true)

end PolicyLean
