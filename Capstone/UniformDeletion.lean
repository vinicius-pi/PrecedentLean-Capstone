module
public import Capstone.Model
import Capstone.Finite

namespace Capstone
private def filing (N : Nat) : Filing := ⟨List.range N, [0]⟩
private def record (N i : Nat) : Case :=
  ⟨⟨N :: (List.range N).filter (· != i), [0]⟩, [0], .defendant⟩

private theorem sameSide {G : Docket} (all : ∀ c ∈ G, c.outcome = .defendant) : Consistent G :=
  fun x hx y hy bad => bad.1 ((all x hx).trans (all y hy).symm)

private theorem historical {N : Nat} (ids : List Nat) :
    Chronological (ids.map (record N)) := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    refine ⟨⟨(by intro h; cases h), (by intro h; cases h)⟩, ⟨rfl, ⟨(by intro h; cases h),
      fun _ h => h⟩, Nat.le_refl _, sameSide ?_⟩, ih⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      rfl

private def fam (q N L : Nat) (id : Nat → Nat → Nat) (pos : 0 < q) : Family where
  worlds := List.range q
  keys := List.range L
  record w a := record N (id w a)
  inhabited eq := List.not_mem_nil (eq ▸ List.mem_range.mpr pos)
  distinct := Finite.distinct_range _
  consistent _ _ := sameSide (by
    intro c mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl)
  valid _ _ _ _ := ⟨(by intro h; cases h), fun _ h => h⟩

private theorem regular {q N L : Nat} (id : Nat → Nat → Nat) (hq : 0 < q) (hN : 0 < N) :
    Regular (fam q N L id hq) q (filing N) := by
  refine ⟨List.length_range, Finite.distinct_range _, ⟨?_, (by intro h; cases h)⟩, ?_, sameSide ?_⟩
  · change List.range N ≠ []
    exact fun eq => List.not_mem_nil (eq ▸ List.mem_range.mpr hN)
  · intro w _
    simpa only [fam, List.map_map, Function.comp_def] using
      historical (N := N) ((List.range L).map (id w))
  · intro c hc
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl

private theorem reply {N b : Nat} {T ids : List Nat}
    (ne : T ≠ []) (inside : T ⊆ List.range N) (width : T.length ≤ b)
    (bound : ∀ i ∈ ids, i < N) :
    LegalReplyBounded b (ids.map (record N)) (filing N) ⟨filing N,T,.plaintiff⟩ ↔
    ∀ i ∈ ids, i ∈ T := by
  constructor
  · intro legal i hi
    by_cases h : i ∈ T
    · exact h
    · exfalso
      apply legal.2.2.2 _ List.mem_cons_self _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi))
      refine ⟨(by intro h; cases h), ?_, fun _ h => h⟩
      exact fun a ha => List.mem_cons_of_mem _ (List.mem_filter.mpr
        ⟨inside ha, by simpa using (fun eq : a = i => h (eq ▸ ha))⟩)
  · intro hit
    refine ⟨rfl, ⟨ne,inside⟩, width, ?_⟩
    have clear (i : Nat) (hi : i ∈ ids) :
        ¬ T ⊆ (record N i).filing.pFacts := by
      intro sub
      rcases List.mem_cons.mp (sub (hit i hi)) with eq | keep
      · exact (Nat.ne_of_lt (bound i hi)) eq
      · have := (List.mem_filter.mp keep).2
        simp at this
    intro x hx y hy conflict
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · exact conflict.1 rfl
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      exact clear i hi conflict.2.1
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact clear i hi conflict.2.2
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact conflict.1 rfl

private theorem kept {q N L w : Nat} {id : Nat → Nat → Nat} {hq : 0 < q} (D : List Nat) :
    retained (fam q N L id hq) w D =
    (((List.range L).filter (fun a => a ∉ D)).map (id w)).map (record N) := by
  simp only [retained, fam, List.map_map, Function.comp_def]

private theorem characterization {q N L : Nat} {id : Nat → Nat → Nat} (hq : 0 < q)
    (hr : ∀ w < q, ∀ a < L, id w a < N) (b d : Nat) :
    SharedRepair (fam q N L id hq) (filing N) .plaintiff b d ↔ Covers q N L id b d := by
  constructor
  · rintro ⟨⟨f,T,s⟩,D,rfl,eligible,nd,budget,legal⟩
    have first := legal 0 (List.mem_range.mpr hq)
    obtain rfl := first.1
    refine ⟨T,D, first.2.1.1, first.2.1.2, first.2.2.1, fun _ h => (eligible _ h).1,
      nd,budget,?_⟩
    intro w hw a ha had
    have loc := legal w (List.mem_range.mpr hw)
    rw [kept] at loc
    apply (reply first.2.1.1 first.2.1.2 first.2.2.1 ?_).mp loc
    · exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_range.mpr ha,decide_eq_true had⟩,rfl⟩
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact hr w hw a (List.mem_range.mp (List.mem_filter.mp ha).1)
  · rintro ⟨T,D,ne,inside,cap,keys,nd,budget,hit⟩
    refine ⟨⟨filing N,T,.plaintiff⟩,D,rfl, fun a ha => ⟨keys ha,fun _ _ => rfl⟩,nd,budget,?_⟩
    intro w hw
    rw [kept]
    apply (reply ne inside cap ?_).mpr
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact hit w (List.mem_range.mp hw) a (List.mem_range.mp (List.mem_filter.mp ha).1)
        (of_decide_eq_true (List.mem_filter.mp ha).2)
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact hr w (List.mem_range.mp hw) a (List.mem_range.mp (List.mem_filter.mp ha).1)

/-- Realize the prescribed distinguishing citations by genuine adverse precedents. -/
public theorem realize (q N L : Nat) (id : Nat → Nat → Nat) (hq : 0 < q) (hN : 0 < N)
    (hr : ∀ w < q, ∀ a < L, id w a < N) :
    ∃ (F : Family) (f : Filing), Regular F q f ∧
      ∀ b d, SharedRepair F f .plaintiff b d ↔ Covers q N L id b d :=
  ⟨_,_,regular id hq hN,characterization hq hr⟩

/-- One common adverse key imposes n distinct citations before deletion and one afterwards. -/
public theorem uniform_deletion_discontinuity (n : Nat) (hn : 0 < n) :
    ∃ (F : Family) (f : Filing) (a : Nat), Regular F n f ∧ F.keys = [a] ∧
      (∀ w ∈ F.worlds, ∃ r : Case, r.outcome = .plaintiff ∧
        LegalReplyBounded 1 (retained F w []) f r) ∧
      (∀ b, SharedRepair F f .plaintiff b 0 ↔ n ≤ b) ∧
      (∀ b, (∃ r, Repairs F f .plaintiff b 1 r [a]) ↔ 1 ≤ b) := by
  let id := fun (w _ : Nat) => w
  let F := fam n n 1 id hn
  refine ⟨F,filing n,0,regular id hn hn,rfl,?_,?_,?_⟩
  · intro w hw
    refine ⟨⟨filing n,[w],.plaintiff⟩,rfl,?_⟩
    change LegalReplyBounded 1 [record n w] _ _
    change LegalReplyBounded 1 ([w].map (record n)) _ _
    apply (reply (by intro h; cases h) (fun i hi => (List.mem_singleton.mp hi).symm ▸ hw)
      (Nat.le_refl 1) ?_).mpr (fun _ h => h)
    intro i hi
    exact (List.mem_singleton.mp hi).symm ▸ List.mem_range.mp hw
  · intro b
    rw [show SharedRepair F (filing n) .plaintiff b 0 ↔ _ from
      characterization (id := id) hn (fun _ hw _ _ => hw) b 0]
    constructor
    · rintro ⟨T,D,_,_,cap,_,_,hD,hits⟩
      obtain rfl : D = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hD)
      have sub : List.range n ⊆ T := fun i hi =>
        hits i (List.mem_range.mp hi) 0 (Nat.zero_lt_succ 0) (fun h => nomatch h)
      exact Nat.le_trans (by simpa only [List.length_range] using Finite.length_bound (Finite.distinct_range n) sub) cap
    · intro bound
      refine ⟨List.range n,([] : List Nat), fun eq => List.not_mem_nil (eq ▸ List.mem_range.mpr hn),
        fun _ h => h, ?_, List.nil_subset _, List.Pairwise.nil,Nat.le_refl _,?_⟩
      · rwa [List.length_range]
      · exact fun _ hw _ _ _ => List.mem_range.mpr hw
  · intro b
    constructor
    · rintro ⟨r,edit⟩
      have legal := edit.2.2.2.2 0 (List.mem_range.mpr hn)
      exact Nat.le_trans (List.length_pos_iff.mpr legal.2.1.1) legal.2.2.1
    · intro hb
      refine ⟨⟨filing n,[0],.plaintiff⟩,rfl, fun _ h => ⟨h,fun _ _ => rfl⟩,
        by decide, Nat.le_refl _, ?_⟩
      intro w _
      change LegalReplyBounded b [] _ _
      refine ⟨rfl,⟨(by intro h; cases h),fun i h => (List.mem_singleton.mp h).symm ▸ List.mem_range.mpr hn⟩,
        hb,?_⟩
      intro c hc y hy bad
      exact bad.1 (congrArg Case.outcome ((List.mem_singleton.mp hc).trans (List.mem_singleton.mp hy).symm))

end Capstone
