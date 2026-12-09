module

public import Capstone.Model

/-!
Restoration extends the original ruling with at most one factor per deleted
key and reading. The proof uses only membership and the pairwise conflict test.
-/

namespace Capstone.Restoration

/-- Take one available filing factor per deleted key in a fixed reading. -/
@[expose] public def additions (F : Family) (f : Filing) (s : Side) (D : List Nat)
    (w : Nat) : List Nat :=
  D.filterMap fun a ↦ (gap f s (F.record w a)).head?

public theorem additions_inside {F : Family} {f : Filing} {s : Side} {D : List Nat}
    {w : Nat} : additions F f s D w ⊆ f.facts s := by
  intro i hi
  obtain ⟨_, _, head⟩ := List.mem_filterMap.mp hi
  exact (List.mem_filter.mp (List.mem_of_head? head)).1

public theorem additions_hit {F : Family} {f : Filing} {s : Side} {D : List Nat}
    {w a : Nat} (ha : a ∈ D) (ne : gap f s (F.record w a) ≠ []) :
    ∃ i ∈ additions F f s D w, i ∈ gap f s (F.record w a) := by
  cases h : gap f s (F.record w a) with
  | nil => exact False.elim (ne h)
  | cons i t =>
    exact ⟨i, List.mem_filterMap.mpr ⟨a, ha, by simp only [h, List.head?_cons]⟩,
      List.mem_cons_self⟩

private theorem additions_bound (F : Family) (f : Filing) (s : Side) (D W : List Nat) :
    (W.flatMap (additions F f s D)).length ≤ W.length * D.length := by
  induction W with
  | nil => exact Nat.zero_le _
  | cons w W ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (W.length * D.length)]
    exact Nat.add_le_add (List.length_filterMap_le ..) ih

private theorem consistent_cons {Γ : Docket} {r : Case} (base : Consistent Γ)
    (clear : ∀ c ∈ Γ, ¬ PairwiseConflict c r) : Consistent (r :: Γ) := by
  intro x hx y hy bad
  rcases List.mem_cons.mp hx with rfl | hxx <;> rcases List.mem_cons.mp hy with rfl | hyy
  · exact bad.1 rfl
  · exact clear y hyy ⟨Ne.symm bad.1, bad.2.2, bad.2.1⟩
  · exact clear x hxx bad
  · exact base x hxx y hyy bad

private theorem zero_docket (F : Family) (w : Nat) :
    retained F w [] = F.keys.map (F.record w) := by
  unfold retained
  rw [List.filter_eq_self.mpr (by simp)]

private theorem finite_open {F : Family} {f : Filing} {s : Side}
    (finite : ∃ b, SharedRepair F f s b 0) : OpenGaps F f s := by
  obtain ⟨_, r, D, rfl, _, _, len, ok⟩ := finite
  obtain rfl : D = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
  intro w hw a ha active empty
  have safe := ok w hw
  rw [zero_docket] at safe
  obtain ⟨matchF, valid, _, cons⟩ := safe
  apply cons (F.record w a) (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))
    r List.mem_cons_self
  refine ⟨active.1, matchF.symm ▸ active.2, ?_⟩
  intro i hi
  have mem : i ∈ f.facts r.outcome := matchF ▸ valid.2 hi
  by_cases present : i ∈ (F.record w a).filing.facts r.outcome
  · exact present
  · have witness : i ∈ gap f r.outcome (F.record w a) :=
      List.mem_filter.mpr ⟨mem, decide_eq_true present⟩
    exact False.elim (List.not_mem_nil (empty ▸ witness))

/-- Appending filing factors that cover the active deleted keys restores the ruling.
The surviving precedents already permit its shorter prefix. -/
public theorem extend {F : Family} {f : Filing} {s : Side} {k m t : Nat}
    {r : Case} {D U : List Nat} (edit : Repairs F f s k m r D)
    (inside : U ⊆ f.facts s) (budget : U.length ≤ t)
    (hit : ∀ w ∈ F.worlds, ∀ a ∈ D, Active f s (F.record w a) →
      ∃ i ∈ U, i ∈ gap f s (F.record w a)) :
    Repairs F f s (k + t) 0 ⟨f, r.ratio ++ U, s⟩ [] := by
  obtain ⟨rfl, _, _, _, old⟩ := edit
  refine ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h), .nil, Nat.le_refl _, ?_⟩
  intro w hw
  obtain ⟨matchF, valid, len, safe⟩ := old w hw
  rw [zero_docket]
  refine ⟨rfl, ⟨fun e ↦ valid.1 (List.append_eq_nil_iff.mp e).1, ?_⟩, ?_,
    consistent_cons (F.consistent w hw) ?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with orig | extra
    · exact matchF ▸ valid.2 orig
    · exact inside extra
  · change (r.ratio ++ U).length ≤ k + t
    rw [List.length_append]
    exact Nat.add_le_add len budget
  intro c hc bad
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  by_cases deleted : a ∈ D
  · obtain ⟨i, mem, gapMem⟩ := hit w hw a deleted ⟨bad.1, bad.2.1⟩
    exact of_decide_eq_true (List.mem_filter.mp gapMem).2
      (bad.2.2 (List.mem_append_right _ mem))
  · have kept : F.record w a ∈ retained F w D :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨ha, decide_eq_true deleted⟩)
    apply safe _ (List.mem_cons_of_mem _ kept) r List.mem_cons_self
    exact ⟨bad.1, matchF.symm ▸ bad.2.1, fun _ hi ↦ bad.2.2 (List.mem_append_left _ hi)⟩

private theorem restore {F : Family} {f : Filing} {s : Side} {k m : Nat}
    {r : Case} {D : List Nat} (edit : Repairs F f s k m r D) (gaps : OpenGaps F f s) :
    ∃ U : List Nat, Repairs F f s (k + F.worlds.length * m) 0 ⟨f, r.ratio ++ U, s⟩ [] := by
  let U := F.worlds.flatMap (additions F f s D)
  refine ⟨U, extend edit ?_ (Nat.le_trans (additions_bound F f s D F.worlds)
    (Nat.mul_le_mul_left _ edit.2.2.2.1)) ?_⟩
  · intro i hi
    obtain ⟨w, _, mem⟩ := List.mem_flatMap.mp hi
    exact additions_inside mem
  intro w hw a ha active
  obtain ⟨i, mem, gapMem⟩ := additions_hit ha (gaps w hw a (edit.2.1 a ha).1 active)
  exact ⟨i, List.mem_flatMap.mpr ⟨w, hw, mem⟩, gapMem⟩

end Capstone.Restoration

namespace Capstone

/-- A full common ruling exists exactly when every active gap is nonempty.
Extending the edited ruling costs at most one citation per reading and deletion. -/
public theorem shared_restoration_upper_bound {F : Family} {f : Filing} {s : Side}
    {k m : Nat} {r : Case} {D : List Nat} (edit : Repairs F f s k m r D) :
    ((∃ b, SharedRepair F f s b 0) ↔ OpenGaps F f s) ∧
    (OpenGaps F f s → ∃ U : List Nat,
      Repairs F f s (k + F.worlds.length * m) 0 ⟨f, r.ratio ++ U, s⟩ []) := by
  refine ⟨⟨Restoration.finite_open, ?_⟩, Restoration.restore edit⟩
  intro gaps
  obtain ⟨U, ok⟩ := Restoration.restore edit gaps
  exact ⟨_, _, [], ok⟩

end Capstone
