module

namespace Capstone.Finite

/-- Initial segments contain no repeated factor IDs. -/
public theorem distinct_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ]
    apply List.pairwise_append.mpr
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb eq
    obtain rfl : b = n := List.mem_singleton.mp hb
    exact (Nat.ne_of_lt (List.mem_range.mp ha)) eq

/-- A distinct subcollection cannot be longer than a list containing its elements. -/
public theorem length_bound {α : Type} [DecidableEq α] {a b : List α} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    let smaller := b.filter (fun j => j != x)
    have short : smaller.length < b.length := List.length_filter_lt_length_iff_exists.mpr
      ⟨x,sub List.mem_cons_self,by simp⟩
    have bound := ih (b := smaller) tail (by
      intro j hj
      refine List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ hj),?_⟩
      have diff : j ≠ x := fun eq => ne (eq ▸ hj)
      simpa using diff)
    exact Nat.lt_of_le_of_lt bound short

/-- A contiguous block of key IDs contains no repetitions. -/
public theorem distinct_interval (start len : Nat) : (List.range' start len).Nodup := by
  induction len generalizing start with
  | zero => exact .nil
  | succ len ih =>
    rw [List.range'_succ, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro mem
    have := (List.mem_range'_1.mp mem).1
    exact Nat.not_succ_le_self _ this

end Capstone.Finite
