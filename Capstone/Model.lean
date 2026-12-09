module

public section
@[expose] section
namespace Capstone

/-- The two litigating sides. -/
inductive Side where
  | plaintiff | defendant
deriving DecidableEq

/-- The opposing litigant. -/
def Side.flip : Side → Side
  | .plaintiff => .defendant
  | .defendant => .plaintiff

/-- A public fact situation. IDs are local to their polarity. -/
structure Filing where
  pFacts : List Nat
  dFacts : List Nat
deriving DecidableEq

/-- Factors favoring the specified side. -/
def Filing.facts (f : Filing) : Side → List Nat
  | .plaintiff => f.pFacts
  | .defendant => f.dFacts

/-- Both parties have at least one supporting fact. -/
def AdmissibleFiling (f : Filing) := f.pFacts ≠ [] ∧ f.dFacts ≠ []

/-- A decision records its facts, winning reasons and prevailing side. -/
structure Case where
  filing : Filing
  ratio : List Nat
  outcome : Side
deriving DecidableEq

/-- A ruling cites a nonempty list of actual factors for its winner. -/
def Valid (r : Case) := r.ratio ≠ [] ∧ r.ratio ⊆ r.filing.facts r.outcome

/-- Precedents in reverse chronological order. -/
abbrev Docket := List Case

/-- Opposite decisions conflict when each ratio was available against the other winner. -/
def PairwiseConflict (c r : Case) :=
  c.outcome ≠ r.outcome ∧ c.ratio ⊆ r.filing.facts c.outcome ∧ r.ratio ⊆ c.filing.facts r.outcome

/-- No pair of precedents imposes contradictory priorities. -/
def Consistent (Γ : Docket) := ∀ c ∈ Γ, ∀ r ∈ Γ, ¬ PairwiseConflict c r

/-- The reply matches the filing, cites at most k factors and preserves consistency. -/
def LegalReplyBounded (k : Nat) (Γ : Docket) (f : Filing) (r : Case) :=
  r.filing = f ∧ Valid r ∧ r.ratio.length ≤ k ∧ Consistent (r :: Γ)

/-- Every ruling was a legal width-one response when its two-sided filing arrived. -/
def Chronological : Docket → Prop
  | [] => True
  | r :: Γ => AdmissibleFiling r.filing ∧ LegalReplyBounded 1 Γ r.filing r ∧ Chronological Γ

/-- A reading assigns decisions to aligned historical occurrence IDs. -/
abbrev Reading := Nat → Case

/-- All readings interpret the same distinct keys as valid consistent precedents. -/
structure Family where
  worlds : List Nat
  keys : List Nat
  record : Nat → Reading
  inhabited : worlds ≠ []
  distinct : keys.Nodup
  consistent : ∀ w ∈ worlds, Consistent (keys.map (record w))
  valid : ∀ w ∈ worlds, ∀ a ∈ keys, Valid (record w a)

/-- The same deletion set D is applied in every reading. -/
def retained (F : Family) (w : Nat) (D : List Nat) :=
  (F.keys.filter (fun a => a ∉ D)).map (F.record w)

/-- Each deleted key must bear an adverse decision in every reading. -/
def Eligible (F : Family) (s : Side) (D : List Nat) :=
  ∀ a ∈ D, a ∈ F.keys ∧ ∀ w ∈ F.worlds, (F.record w a).outcome = s.flip

/-- One ruling works everywhere after at most m distinct eligible deletions. -/
abbrev Repairs (F : Family) (f : Filing) (s : Side) (k m : Nat) (r : Case) (D : List Nat) :=
  r.outcome = s ∧ Eligible F s D ∧ D.Nodup ∧ D.length ≤ m ∧
  ∀ w ∈ F.worlds, LegalReplyBounded k (retained F w D) f r

/-- A uniform ruling and a single common edit exist within both budgets. -/
def SharedRepair (F : Family) (f : Filing) (s : Side) (k m : Nat) :=
  ∃ r D, Repairs F f s k m r D

/-- An adverse ratio is satisfied by the public facts. -/
def Active (f : Filing) (s : Side) (c : Case) :=
  c.outcome ≠ s ∧ c.ratio ⊆ f.facts c.outcome

/-- Pro-s factors distinguishing the filing from a historical record. -/
def gap (f : Filing) (s : Side) (c : Case) :=
  (f.facts s).filter (fun i => i ∉ c.filing.facts s)

/-- Every active adverse record admits a distinguishing citation. -/
def OpenGaps (F : Family) (f : Filing) (s : Side) :=
  ∀ w ∈ F.worlds, ∀ a ∈ F.keys, Active f s (F.record w a) → gap f s (F.record w a) ≠ []

/-- For each key, all readings agree on the set of facts favoring s. -/
def SharedProFacts (F : Family) (s : Side) :=
  ∀ a ∈ F.keys, ∀ v ∈ F.worlds, ∀ w ∈ F.worlds, ∀ i : Nat,
    i ∈ (F.record v a).filing.facts s ↔ i ∈ (F.record w a).filing.facts s

/-- q distinct reading IDs, a two-sided filing and jointly consistent width-one histories. -/
def Regular (F : Family) (q : Nat) (f : Filing) :=
  F.worlds.length = q ∧ F.worlds.Nodup ∧ AdmissibleFiling f ∧
  (∀ w ∈ F.worlds, Chronological (F.keys.map (F.record w))) ∧
  Consistent (F.worlds.flatMap fun w => F.keys.map (F.record w))

/-- A strategic filing elicits a public ruling. -/
abbrev Probe := Filing

/-- The precedent's reasons apply and all opposing target facts were faced before. -/
def Supports (c : Case) (q : Filing) (s : Side) :=
  c.outcome = s ∧ c.ratio ⊆ q.facts s ∧ q.facts s.flip ⊆ c.filing.facts s.flip

/-- An unconflicted supporting precedent forces the target outcome. -/
def ParaForced (Γ : Docket) (q : Filing) (s : Side) :=
  ∃ c ∈ Γ, Supports c q s ∧ ∀ r ∈ Γ, ¬ PairwiseConflict c r

/-- Surviving readings are exactly those admitting the observed ruling. -/
def After (k : Nat) (A : Bool → Prop) (D : Bool → Docket) (f : Probe) (r : Case) (i : Bool) :=
  A i ∧ LegalReplyBounded k (D i) f r

/-- Win now, or choose one playable filing and win after every possible public reply. -/
def UniformWinsWithin (k h : Nat) (A : Bool → Prop) (D : Bool → Docket)
    (P : List Probe) (q : Filing) (s : Side) : Prop :=
  match h with
  | 0 => ∀ i, A i → ParaForced (D i) q s
  | n+1 => (∀ i, A i → ParaForced (D i) q s) ∨ ∃ f ∈ P, AdmissibleFiling f ∧
      (∀ i, A i → ∃ r, LegalReplyBounded k (D i) f r) ∧
      ∀ r, (∃ i, After k A D f r i) →
        UniformWinsWithin k n (After k A D f r) (fun i => r :: D i) P q s

/-- Counting interface used only in the proof of the extremal constructions. -/
def Covers (q N L : Nat) (id : Nat → Nat → Nat) (b d : Nat) : Prop :=
  ∃ T D : List Nat, T ≠ [] ∧ T ⊆ List.range N ∧ T.length ≤ b ∧ D ⊆ List.range L ∧
    D.Nodup ∧ D.length ≤ d ∧ ∀ w < q, ∀ a < L, a ∉ D → id w a ∈ T

instance (f : Filing) : Decidable (AdmissibleFiling f) := by unfold AdmissibleFiling; infer_instance
instance (r : Case) : Decidable (Valid r) := by unfold Valid; infer_instance
instance (c r : Case) : Decidable (PairwiseConflict c r) := by unfold PairwiseConflict; infer_instance
instance (Γ : Docket) : Decidable (Consistent Γ) := by unfold Consistent; infer_instance
instance (k : Nat) (Γ : Docket) (f : Filing) (r : Case) :
    Decidable (LegalReplyBounded k Γ f r) := by unfold LegalReplyBounded; infer_instance
instance (c : Case) (q : Filing) (s : Side) : Decidable (Supports c q s) := by
  unfold Supports; infer_instance
instance (Γ : Docket) (q : Filing) (s : Side) : Decidable (ParaForced Γ q s) := by
  unfold ParaForced; infer_instance
end Capstone
end
