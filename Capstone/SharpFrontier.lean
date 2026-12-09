module

public import Capstone.UniformDeletion
import Capstone.Finite

/-!
# A sharp width–deletion frontier

Each variable key contributes a block of q distinct plaintiff factors across the readings.
Each of the first k plaintiff factors is anchored at m + 1 different keys, so even a
budget-m deletion cannot remove its last occurrence.
-/

namespace Capstone

/-- Total number of aligned keys, including the repeated anchor blocks. -/
private def keyCount (k m : Nat) : Nat := m + k * (m + 1)

/-- The unique missing plaintiff fact for a particular reading and occurrence. -/
private def citation (q k m w a : Nat) : Nat :=
  if a < m then k + q * a + w else (a - m) / (m + 1)

/-- Dropping the last d variable keys leaves only factors in the advertised prefix. -/
private theorem kept_small {q k m d w a : Nat} (hw : w < q) (ha : a < keyCount k m)
    (hd : d ≤ m) (kept : a ∉ List.range' (m - d) d) :
    citation q k m w a < k + q * (m - d) := by
  unfold citation
  split <;> rename_i branch
  · have short : a < m - d := by
      by_cases h : a < m - d
      · exact h
      · exact False.elim (kept (List.mem_range'_1.mpr ⟨Nat.le_of_not_lt h, (Nat.sub_add_cancel hd).symm ▸ branch⟩))
    have bound := Nat.mul_le_mul_left q (Nat.succ_le_of_lt short)
    rw [Nat.mul_succ] at bound
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hw _) bound) _
  · have anchor : (a - m) / (m + 1) < k := by
      apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ m)).mpr
      change a - m < k * (m + 1)
      exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt branch) ha
    exact Nat.lt_of_lt_of_le anchor (Nat.le_add_right ..)

/-- Every factor occurs at some reading and key in the full aligned family. -/
private theorem appears {q k m i : Nat} (hq : 0 < q) (hi : i < k + q * m) :
    ∃ w < q, ∃ a < keyCount k m, citation q k m w a = i := by
  by_cases anchor : i < k
  · refine ⟨0, hq, m + i * (m + 1), ?_, ?_⟩
    · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right anchor (Nat.zero_lt_succ _)) _
    · rw [citation, ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right ..)),
        Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (Nat.zero_lt_succ m)]
  · let j := i - k
    have hj : j < q * m := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt anchor) hi
    have col : j / q < m := (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [Nat.mul_comm])
    refine ⟨j % q, Nat.mod_lt j hq, j / q, Nat.lt_of_lt_of_le col (Nat.le_add_right ..), ?_⟩
    rw [citation, ite_eq_left col, Nat.add_assoc, Nat.div_add_mod]
    exact Nat.add_sub_of_le (Nat.le_of_not_lt anchor)

/-- Charge each removed key at most one missing citation per reading, even if the
chosen deletion set also contains redundant keys. -/
private theorem lower {q k m b d : Nat} (hq : 0 < q) (hd : d ≤ m)
    (cover : Covers q (k + q * m) (keyCount k m) (citation q k m) b d) :
    k + q * (m - d) ≤ b := by
  obtain ⟨T, D, _, _, cap, _, _, budget, hits⟩ := cover
  let lost := D.flatMap fun a ↦ (List.range q).map fun w ↦ citation q k m w a
  have all : List.range (k + q * m) ⊆ T ++ lost := by
    intro i hi
    obtain ⟨w, hw, a, ha, rfl⟩ := appears hq (List.mem_range.mp hi)
    by_cases removed : a ∈ D
    · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨a, removed, List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩⟩))
    · exact List.mem_append.mpr (.inl (hits w hw a ha removed))
  have width := Finite.length_bound (Finite.distinct_range _) all
  have cost : lost.length = q * D.length := by
    simp only [lost, List.length_flatMap, List.length_map, List.length_range,
      List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  rw [List.length_range, List.length_append, cost] at width
  have paid := Nat.mul_le_mul_left q budget
  have split := Nat.mul_add q (m - d) d
  rw [Nat.sub_add_cancel hd] at split
  apply Nat.le_of_add_le_add_right (b := q*d)
  rw [Nat.add_assoc, ← split]
  exact Nat.le_trans width (Nat.add_le_add cap paid)

/-- The suffix edit and prefix ruling simultaneously attain the bound. -/
private theorem upper {q k m b d : Nat} (hk : 0 < k) (hd : d ≤ m)
    (width : k + q * (m - d) ≤ b) :
    Covers q (k + q * m) (keyCount k m) (citation q k m) b d := by
  refine ⟨List.range (k + q * (m - d)), List.range' (m - d) d, ?_, ?_, ?_, ?_,
    Finite.distinct_interval _ _, Nat.le_of_eq List.length_range', ?_⟩
  · intro empty
    have len := congrArg List.length empty
    rw [List.length_range, List.length_nil] at len
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_right ..)) len
  · intro i hi
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hi)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _))
  · rwa [List.length_range]
  · intro a ha
    have small := (List.mem_range'_1.mp ha).2
    apply List.mem_range.mpr
    rw [Nat.sub_add_cancel hd] at small
    exact Nat.lt_of_lt_of_le small (Nat.le_add_right ..)
  · intro w hw a ha kept
    exact List.mem_range.mpr (kept_small hw ha hd kept)

/-- With q positive readings and k persistent anchors the sharp width at each deletion
budget d up to m is k + q(m − d), simultaneously for a single family and filing. -/
public theorem shared_restoration_sharp_frontier (q k m : Nat) (hq : 0 < q) (hk : 0 < k) :
    ∃ (F : Family) (f : Filing), Regular F q f ∧ ∀ d ≤ m, ∀ b,
      SharedRepair F f .plaintiff b d ↔ k + q * (m - d) ≤ b := by
  have inRange : ∀ w < q, ∀ a < keyCount k m, citation q k m w a < k + q * m := by
    intro w hw a ha
    exact kept_small (d := 0) hw ha (Nat.zero_le _) (by simp)
  obtain ⟨F, f, regular, spec⟩ :=
    realize q (k + q * m) (keyCount k m) (citation q k m) hq (Nat.lt_of_lt_of_le hk (Nat.le_add_right ..)) inRange
  refine ⟨F, f, regular, ?_⟩
  intro d hd b
  rw [spec]
  exact ⟨lower hq hd, upper hk hd⟩

end Capstone
