module

set_option warn.sorry false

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

/-- One common adverse key imposes n distinct citations before deletion and one afterwards. -/
public theorem uniform_deletion_discontinuity (n : Nat) (hn : 0 < n) :
    ∃ (F : Family) (f : Filing) (a : Nat), Regular F n f ∧ F.keys = [a] ∧
      (∀ w ∈ F.worlds, ∃ r : Case, r.outcome = .plaintiff ∧
        LegalReplyBounded 1 (retained F w []) f r) ∧
      (∀ b, SharedRepair F f .plaintiff b 0 ↔ n ≤ b) ∧
      (∀ b, (∃ r, Repairs F f .plaintiff b 1 r [a]) ↔ 1 ≤ b) := by
  sorry

/-- A full common ruling exists exactly when every active gap is nonempty.
Extending the edited ruling costs at most one citation per reading and deletion. -/
public theorem shared_restoration_upper_bound {F : Family} {f : Filing} {s : Side}
    {k m : Nat} {r : Case} {D : List Nat} (edit : Repairs F f s k m r D) :
    ((∃ b, SharedRepair F f s b 0) ↔ OpenGaps F f s) ∧
    (OpenGaps F f s → ∃ U : List Nat,
      Repairs F f s (k + F.worlds.length * m) 0 ⟨f, r.ratio ++ U, s⟩ []) := by
  sorry

/-- With q positive readings and k persistent anchors the sharp width at each deletion
budget d up to m is k + q(m − d), simultaneously for a single family and filing. -/
public theorem shared_restoration_sharp_frontier (q k m : Nat) (hq : 0 < q) (hk : 0 < k) :
    ∃ (F : Family) (f : Filing), Regular F q f ∧ ∀ d ≤ m, ∀ b,
      SharedRepair F f .plaintiff b d ↔ k + q * (m - d) ≤ b := by
  sorry

/-- If a full ruling is possible and pro-side facts agree at each aligned key,
one additional factor per deletion suffices regardless of the number of readings. -/
public theorem shared_pro_facts_collapse {F : Family} {f : Filing} {s : Side} {k m : Nat}
    (shared : SharedProFacts F s) (edit : SharedRepair F f s k m)
    (finite : ∃ b, SharedRepair F f s b 0) : SharedRepair F f s (k + m) 0 := by
  sorry

/-- The unique most frequent singleton gap occurs twice. Selecting its factor misses
an ineligible key, while selecting the less frequent factor permits a common legal edit. -/
public theorem undeletable_key_obstructs_greedy :
    ∃ (F : Family) (f : Filing), Regular F 2 f ∧ SharedProFacts F .plaintiff ∧
      F.keys = [0,1,2] ∧ f.pFacts = [0,1] ∧
      (∀ a ∈ F.keys, (∃ w ∈ F.worlds, Active f .plaintiff (F.record w a)) ∧
        ∀ w ∈ F.worlds, Active f .plaintiff (F.record w a) →
          gap f .plaintiff (F.record w a) = [if a = 0 then 0 else 1]) ∧
      ¬ Eligible F .plaintiff [0] ∧ Eligible F .plaintiff [1,2] ∧
      (∀ D m, ¬ Repairs F f .plaintiff 1 m ⟨f,[1],.plaintiff⟩ D) ∧
      Repairs F f .plaintiff 1 2 ⟨f,[0],.plaintiff⟩ [1,2] := by
  sorry

/-- Identifying a reading can permanently bar capture. A blind filing wins in two rounds. -/
public theorem probe_information_commitment_inversion :
    ∃ (D : Bool → Docket) (pInfo pBlind q : Filing),
      Consistent (D false ++ D true) ∧
      (∀ i, ∀ c ∈ D i, Valid c ∧ AdmissibleFiling c.filing ∧ c.ratio.length = 1) ∧
      AdmissibleFiling pInfo ∧ AdmissibleFiling pBlind ∧ AdmissibleFiling q ∧
      (∀ i, (∃ r, LegalReplyBounded 1 (D i) pInfo r) ∧
        (∃ r, LegalReplyBounded 1 (D i) pBlind r)) ∧
      (¬ UniformWinsWithin 1 1 (fun _ ↦ True) D [q] q .plaintiff) ∧
      (¬ UniformWinsWithin 1 1 (fun _ ↦ True) D [pBlind, q] q .plaintiff) ∧
      (∀ i r, LegalReplyBounded 1 (D i) pInfo r →
        (∀ j, LegalReplyBounded 1 (D j) pInfo r ↔ j = i) ∧
        ∀ k h pool, ¬ UniformWinsWithin k h (After 1 (fun _ ↦ True) D pInfo r)
          (fun j ↦ r :: D j) pool q .plaintiff) ∧
      (∀ i r, LegalReplyBounded 1 (D i) pBlind r →
        (∀ j, LegalReplyBounded 1 (D j) pBlind r) ∧
        UniformWinsWithin 1 1 (After 1 (fun _ ↦ True) D pBlind r)
          (fun j ↦ r :: D j) [q] q .plaintiff) ∧
      UniformWinsWithin 1 2 (fun _ ↦ True) D [pBlind, q] q .plaintiff := by
  sorry

end Capstone
end
