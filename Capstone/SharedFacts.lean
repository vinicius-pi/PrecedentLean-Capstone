module

public import Capstone.Restoration

/-!
When pro-side facts agree, the gap at a key is the same in every reading.
One reference reading supplies all extra citations, even if it is inactive.
-/

namespace Capstone
open Restoration

private theorem gap_eq {F : Family} {s : Side} (shared : SharedProFacts F s)
    {a v w : Nat} (ha : a ∈ F.keys) (hv : v ∈ F.worlds) (hw : w ∈ F.worlds) (f : Filing) :
    gap f s (F.record v a) = gap f s (F.record w a) := by
  apply List.filter_congr
  intro i _
  simp only [shared a ha v hv w hw i]

/-- If a full ruling is possible and pro-side facts agree at each aligned key,
one additional factor per deletion suffices regardless of the number of readings. -/
public theorem shared_pro_facts_collapse {F : Family} {f : Filing} {s : Side} {k m : Nat}
    (shared : SharedProFacts F s) (edit : SharedRepair F f s k m)
    (finite : ∃ b, SharedRepair F f s b 0) : SharedRepair F f s (k + m) 0 := by
  obtain ⟨r, D, repaired⟩ := edit
  have gaps := (shared_restoration_upper_bound repaired).1.mp finite
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ F.inhabited
  let U := additions F f s D v
  have budget : U.length ≤ m := Nat.le_trans (List.length_filterMap_le ..) repaired.2.2.2.1
  refine ⟨_, [], extend repaired additions_inside budget ?_⟩
  intro w hw a ha active
  have key := (repaired.2.1 a ha).1
  have ne := gaps w hw a key active
  rw [← gap_eq shared key hv hw f] at ne ⊢
  exact additions_hit ha ne

end Capstone
