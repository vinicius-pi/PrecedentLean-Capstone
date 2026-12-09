module

public import Capstone.Model

/-! An identifying reply blocks the target forever. A blind reply constrains the next ruling. -/

namespace Capstone
namespace Inversion

private def target : Filing := ⟨[0], [0, 1, 2]⟩
private def blind : Filing := ⟨[0, 1], [0, 1, 3]⟩
private def info : Filing := ⟨[0, 2, 3], [4, 5, 0, 1]⟩

private def docket (w : Bool) : Docket :=
  let y := if w then 0 else 1
  [⟨⟨[1], [0, 1]⟩, [1], .plaintiff⟩, ⟨⟨[0], [3]⟩, [0], .plaintiff⟩,
   ⟨⟨[1], [3]⟩, [3], .defendant⟩, ⟨⟨[0], [2]⟩, [0], .plaintiff⟩,
   ⟨⟨[0, 3], [4]⟩, [4], .defendant⟩, ⟨⟨[0, 2], [5]⟩, [5], .defendant⟩,
   ⟨⟨[2], [4, y]⟩, [2], .plaintiff⟩, ⟨⟨[3], [5, y]⟩, [3], .plaintiff⟩]

private def observed (w : Bool) : Case := ⟨info, [if w then 1 else 0], .defendant⟩
private def progress : Case := ⟨blind, [0], .plaintiff⟩
private def finalReply : Case := ⟨target, [0], .plaintiff⟩
private def denial : Case := ⟨target, [0], .defendant⟩

/-- At cap one it suffices to test each single pro-side fact on the filing. -/
private def Only (Γ : Docket) (f : Filing) (c : Case) : Prop :=
  (∀ i ∈ f.pFacts, LegalReplyBounded 1 Γ f ⟨f, [i], .plaintiff⟩ →
     (⟨f, [i], .plaintiff⟩ : Case) = c) ∧
  (∀ i ∈ f.dFacts, LegalReplyBounded 1 Γ f ⟨f, [i], .defendant⟩ →
     (⟨f, [i], .defendant⟩ : Case) = c)

private instance (Γ : Docket) (f : Filing) (c : Case) : Decidable (Only Γ f c) := by
  unfold Only
  infer_instance

private theorem unique {Γ : Docket} {f : Filing} {c r : Case}
    (only : Only Γ f c) (legal : LegalReplyBounded 1 Γ f r) : r = c := by
  rcases r with ⟨g, l, s⟩
  have eq : g = f := legal.1
  subst g
  have nonempty : l ≠ [] := legal.2.1.1
  have bound : l.length ≤ 1 := legal.2.2.1
  match l with
  | [] => exact (nonempty rfl).elim
  | [i] =>
    have mem : i ∈ f.facts s := legal.2.1.2 List.mem_cons_self
    cases s
    · exact only.1 i mem legal
    · exact only.2 i mem legal
  | _ :: _ :: _ => simp at bound

private theorem infoLegal (i : Bool) : LegalReplyBounded 1 (docket i) info (observed i) := by
  cases i <;> decide

private theorem blindLegal (i : Bool) : LegalReplyBounded 1 (docket i) blind progress := by
  cases i <;> decide

private theorem infoOnly (i : Bool) : Only (docket i) info (observed i) := by
  cases i <;> decide

private theorem blindOnly (i : Bool) : Only (docket i) blind progress := by
  cases i <;> decide

private theorem targetOnly (i : Bool) : Only (progress :: docket i) target finalReply := by
  cases i <;> decide


/-- Once a live reading has a blocking case, the adversary can keep that reading alive. -/
private theorem blocked {A : Bool → Prop} {D : Bool → Docket} {w : Bool} {r : Case}
    (live : A w) (old : r ∈ D w) (out : r.outcome = .defendant)
    (pro : target.pFacts ⊆ r.filing.pFacts) (opp : r.ratio ⊆ target.dFacts)
    (k h : Nat) (pool : List Filing) : ¬ UniformWinsWithin k h A D pool target .plaintiff := by
  have unforced {Γ : Docket} (mem : r ∈ Γ) : ¬ ParaForced Γ target .plaintiff := by
    rintro ⟨c, _, ⟨cs, sub, against⟩, clear⟩
    apply clear r mem
    refine ⟨by simp [cs, out], ?_, ?_⟩
    · rw [cs]
      exact List.Subset.trans sub pro
    · rw [out]
      exact List.Subset.trans opp against
  induction h generalizing A D with
  | zero => exact fun ok ↦ unforced old (ok w live)
  | succ h ih =>
    rintro (stop | ⟨f, _, _, play, next⟩)
    · exact unforced old (stop w live)
    · obtain ⟨t, ht⟩ := play w live
      have remains : After k A D f t w := ⟨live, ht⟩
      exact ih remains (List.mem_cons_of_mem t old) (next t ⟨w, remains⟩)

/-- Even with the blind probe available, the court can avoid capture for one round. -/
private theorem oneRound (pool : List Filing) (hp : pool ⊆ [blind, target]) :
    ¬ UniformWinsWithin 1 1 (fun _ ↦ True) docket pool target .plaintiff := by
  rintro (stop | ⟨f, hf, _, _, next⟩)
  · exact (by decide : ¬ ParaForced (docket false) target .plaintiff) (stop false trivial)
  have h := hp hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · have ok : After 1 (fun _ ↦ True) docket blind progress false := ⟨trivial, blindLegal false⟩
    exact (by decide : ¬ ParaForced (progress :: docket false) target .plaintiff)
      (next progress ⟨false, ok⟩ false ok)
  · have ok : After 1 (fun _ ↦ True) docket target denial false := ⟨trivial, by decide⟩
    exact (by decide : ¬ ParaForced (denial :: docket false) target .plaintiff)
      (next denial ⟨false, ok⟩ false ok)

private theorem follow (A : Bool → Prop) (pool : List Filing) (hq : target ∈ pool) :
    UniformWinsWithin 1 1 A (fun i ↦ progress :: docket i) pool target .plaintiff := by
  refine Or.inr ⟨target, hq, by decide, ?_, ?_⟩
  · intro i _
    exact ⟨finalReply, by cases i <;> decide⟩
  · rintro r ⟨w, _, hr⟩
    have eq := unique (targetOnly w) hr
    subst r
    intro i _
    cases i <;> decide

end Inversion

open Inversion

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

  refine ⟨docket, info, blind, target, by decide, ?_, by decide, by decide, by decide,
    fun i ↦ ⟨⟨observed i, infoLegal i⟩, ⟨progress, blindLegal i⟩⟩,
    oneRound _ (by decide), oneRound _ (by decide), ?_, ?_, ?_⟩
  · intro i
    cases i <;> decide
  · intro i r hr
    have eq := unique (infoOnly i) hr
    subst r
    constructor
    · intro j
      constructor
      · intro h
        have same := unique (infoOnly j) h
        cases i <;> cases j <;> first | rfl | contradiction
      · rintro rfl
        exact infoLegal _
    · apply blocked (w := i) ⟨trivial, hr⟩ List.mem_cons_self
      all_goals cases i <;> decide
  · intro i r hr
    have eq := unique (blindOnly i) hr
    subst r
    exact ⟨blindLegal, follow _ _ List.mem_cons_self⟩
  · refine Or.inr ⟨blind, by decide, by decide, fun i _ ↦ ⟨progress, blindLegal i⟩, ?_⟩
    rintro r ⟨w, _, hr⟩
    have eq := unique (blindOnly w) hr
    subst r
    exact follow _ _ (by decide)

end Capstone
