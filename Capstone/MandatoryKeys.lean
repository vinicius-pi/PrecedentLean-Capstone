module
public import Capstone.Model

namespace Capstone
private def recAt (w a : Nat) : Case :=
  if a = 0 then
    if w = 0 then ⟨⟨[1,2],[0]⟩,[0],.defendant⟩ else ⟨⟨[1,2],[7]⟩,[2],.plaintiff⟩
  else ⟨⟨[0],[0]⟩,[0],.defendant⟩

private def family : Family where
  worlds := [0,1]
  keys := [0,1,2]
  record := recAt
  inhabited := by decide
  distinct := by decide
  consistent w hw := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> decide
  valid w hw a ha := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw ha
    rcases hw with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> decide

private def file : Filing := ⟨[0,1],[0]⟩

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
  have eligible : Eligible family .plaintiff [1,2] := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨by decide,fun _ _ => rfl⟩
  have fixed (D : List Nat) (e : Eligible family .plaintiff D) : 0 ∉ D := by
    intro h
    exact Side.noConfusion ((e 0 h).2 1 (by decide))
  refine ⟨family,file,⟨rfl, by decide, by decide, ?_, by decide⟩, ?_,rfl,rfl,?_,
    fun e => fixed [0] e (by decide),eligible,?_,?_⟩
  · intro w hw
    change w ∈ [0,1] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> simp only [family,List.map_cons,List.map_nil,Chronological] <;>
      repeat' first | decide | constructor
  · intro a ha v hv w hw i
    change a ∈ [0,1,2] at ha
    change v ∈ [0,1] at hv
    change w ∈ [0,1] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hv hw
    rcases ha with rfl|rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> rfl
  · intro a ha
    change a ∈ [0,1,2] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> constructor
    all_goals first
      | exact ⟨0,by decide,by unfold Active; decide⟩
      | intro w hw _
        change w ∈ [0,1] at hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl <;> rfl
  · intro D m edit
    have kept : family.record 0 0 ∈ retained family 0 D :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨by decide, decide_eq_true (fixed D edit.2.1)⟩)
    exact (edit.2.2.2.2 0 (by decide)).2.2.2 _ List.mem_cons_self _
      (List.mem_cons_of_mem _ kept) (by decide)
  · refine ⟨rfl,eligible,by decide,by decide,?_⟩
    intro w hw
    change w ∈ [0,1] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> decide

end Capstone
