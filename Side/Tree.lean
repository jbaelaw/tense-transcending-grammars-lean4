import Side.Strict
open TTG EtaVoyage.Observation EtaVoyage.UniversalSatObservation Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace Side
variable {m b k : ℕ} {L : Signature} {t : Records L m}

/-- Finite rooted tree in the ancestor presentation. For each vertex,
    the bags containing it are a nonempty connected subtree with top start v.
    Bag size convention is width plus one. Loops in edge cost no extra bag. -/
structure Decomposition (t : Records L m) (k b : ℕ) where
  bag : Fin b → Finset (Fin m)
  depth : Fin b → Fin b
  above : Fin b → Fin b → Prop
  root : Fin b
  root_top : ∀ i, above root i
  refl : ∀ i, above i i
  trans : ∀ {i j l}, above i j → above j l → above i l
  strict : ∀ {i j}, above i j → i ≠ j → depth i < depth j
  chain : ∀ {i j l}, above i l → above j l → above i j ∨ above j i
  start : Fin m → Fin b
  mem : ∀ x, x ∈ bag (start x)
  highest : ∀ {x i}, x ∈ bag i → above (start x) i
  path : ∀ {x i j}, x ∈ bag j → above (start x) i → above i j → x ∈ bag i
  cover : ∀ x y, edge t x y → ∃ i, x ∈ bag i ∧ y ∈ bag i
  size : ∀ i, (bag i).card ≤ k+1

namespace Decomposition
variable (D : Decomposition t k b)
def key (x : Fin m) := (b - (D.depth (D.start x)).val)*m + x.val

theorem before {x y : Fin m} (h : D.depth (D.start x) < D.depth (D.start y)) :
    D.key y < D.key x := by
  have le : b - (D.depth (D.start y)).val + 1 ≤ b - (D.depth (D.start x)).val := by omega
  have w := Nat.mul_le_mul_right m le
  rw [Nat.succ_mul] at w
  unfold key
  omega

theorem inj : Function.Injective D.key := by
  intro x y h
  rcases lt_trichotomy (D.depth (D.start x)) (D.depth (D.start y)) with a|a|a
  · exact ((D.before a).ne h.symm).elim
  · unfold key at h
    rw [a] at h
    exact Fin.ext (Nat.add_left_cancel h)
  · exact ((D.before a).ne h).elim

include D in
theorem elimination : Width t k := by
  refine ⟨D.key,D.inj,?_⟩
  intro v
  let A := univ.filter (fun x => D.key x ≤ D.key v ∧ D.above (D.start v) (D.start x))
  let S := (D.bag (D.start v)).filter (fun x => D.key v < D.key x)
  have sub : S ⊆ (D.bag (D.start v)).erase v := by
    intro x h
    obtain ⟨e,l⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨fun u => l.ne (congrArg D.key u.symm),e⟩
  have small : S.card ≤ k := by
    have a := card_le_card sub
    have h := card_erase_add_one (D.mem v)
    have size := D.size (D.start v)
    omega
  refine ⟨A,S,mem_filter.mpr ⟨mem_univ _,le_rfl,D.refl _⟩,
    fun _ hx => (mem_filter.mp hx).2.1,fun _ hx => (mem_filter.mp hx).2,small,?_⟩
  intro x hx y e
  obtain ⟨j,hxj,hyj⟩ := D.cover _ _ e
  have vx := (mem_filter.mp hx).2.2
  have vj := D.trans vx (D.highest hxj)
  have yj := D.highest hyj
  rcases D.chain vj yj with vy|yv
  · by_cases order : D.key y ≤ D.key v
    · exact .inl (mem_filter.mpr ⟨mem_univ _,order,vy⟩)
    · have eq : D.start v = D.start y := by
        by_contra n
        exact order (D.before (D.strict vy n)).le
      exact .inr (mem_filter.mpr ⟨eq.symm ▸ D.mem y,lt_of_not_ge order⟩)
  · by_cases order : D.key v < D.key y
    · exact .inr (mem_filter.mpr ⟨D.path hyj yv vj,order⟩)
    · have eq : D.start y = D.start v := by
        by_contra n
        exact order (D.before (D.strict yv n))
      exact .inl (mem_filter.mpr ⟨mem_univ _,le_of_not_gt order,by rw [eq];exact D.refl _⟩)

end Decomposition

namespace Experiment
def BoundedTreewidth (g : Grammar) :=
  ∃ k, ∀ w : List Bool, Note.Valid w →
    ∃ b, Nonempty (Decomposition (g.program.leastFixedPoint (wordInput w)) k b)

theorem subset_elim (g : Grammar) (h : BoundedTreewidth g) : TreeClass g := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun w v => ?_⟩
  obtain ⟨_,⟨d⟩⟩ := h w v
  exact d.elimination

theorem strict_tree :
    {g | BoundedTreewidth g} ⊂ {g | WideClass g} := by
  refine ⟨fun g h => included g (subset_elim g h),fun h => ?_⟩
  exact Dense.unbounded (subset_elim _ (h Dense.broad))

end Experiment
end Side
