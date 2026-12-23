module

public import InvariantPrices.Ledger
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Equality on all finite sums is the exact condition for simultaneous
attainment, including for an infinite family of pairs. -/
noncomputable section
namespace Prices
open scoped Classical
variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable {R : Rel A} {f : A → ℝ}

theorem Value.finsum {I : Type*} (h : Value G R f) (s : Finset I) (a : I → A) :
    f (∑ i ∈ s, a i) = ∑ i ∈ s, f (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,h.plus,ih]

def demand (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A) (p : A × A) : Test A :=
  ⟨p.2,p.1,-ceiling G R p.1 p.2⟩

def Aligned (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A) (s : Finset (A × A)) :=
  ceiling G R (∑ p ∈ s, p.1) (∑ p ∈ s, p.2) =
    ∑ p ∈ s, ceiling G R p.1 p.2

theorem finite_peak (lf : LF G) (l : Rules G R) (safe : Safe R) (s : Finset (A × A)) :
    (∃ f : A → ℝ, Value G R f ∧ ∀ p ∈ s, f p.2 - f p.1 = ceiling G R p.1 p.2)
    ↔ Aligned G R s := by
  obtain ⟨h,k⟩ := maximum_difference lf l safe (∑ p ∈ s, p.1) (∑ p ∈ s, p.2)
  obtain ⟨g,hg,eq⟩ := h
  unfold Aligned
  rw [eq, hg.finsum s (fun p => p.1), hg.finsum s (fun p => p.2), ←Finset.sum_sub_distrib]
  have upper : ∀ p ∈ s, g p.2 - g p.1 ≤ ceiling G R p.1 p.2 :=
    fun p _ => hg.bound l _ _
  constructor
  · rintro ⟨f,hf,v⟩
    apply le_antisymm (Finset.sum_le_sum upper)
    have w : f (∑ p ∈ s, p.2) - f (∑ p ∈ s, p.1) ≤
        ceiling G R (∑ p ∈ s, p.1) (∑ p ∈ s, p.2) := k ⟨f,hf,rfl⟩
    rw [eq,hf.finsum s (fun p => p.1),hf.finsum s (fun p => p.2),
        hg.finsum s (fun p => p.1),hg.finsum s (fun p => p.2),←Finset.sum_sub_distrib,
        ←Finset.sum_sub_distrib,Finset.sum_congr rfl v] at w
    exact w
  · intro h
    refine ⟨g,hg,fun p hp => ?_⟩
    apply le_antisymm (upper p hp)
    by_contra! bad
    exact (Finset.sum_lt_sum upper ⟨p,hp,bad⟩).ne h

theorem simultaneous (lf : LF G) (l : Rules G R) (safe : Safe R) (S : Set (A × A)) :
    (∃ f : A → ℝ, Value G R f ∧ ∀ p ∈ S, f p.2 - f p.1 = ceiling G R p.1 p.2)
    ↔ ∀ s : Finset (A × A), (∀ p ∈ s, p ∈ S) → Aligned G R s := by
  constructor
  · rintro ⟨f,hf,m⟩ s hs
    exact (finite_peak lf l safe s).mp ⟨f,hf,fun p hp => m p (hs p hp)⟩
  · intro z
    have sol : ∃ f, Value G R f ∧ Respects f (demand G R '' S) := by
      apply finite_tests lf l
      intro V incl
      let s := V.image (fun t => (t.dst,t.src))
      have sub : ∀ p ∈ s, p ∈ S := by
        intro p hp
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨q,hq,rfl⟩ := incl t ht
        exact hq
      obtain ⟨f,hf,w⟩ := (finite_peak lf l safe s).mpr (z s sub)
      refine ⟨f,hf,?_⟩
      intro t ht
      obtain ⟨p,hp,rfl⟩ := incl t ht
      have ep := w p (Finset.mem_image.mpr ⟨_,ht,rfl⟩)
      change f p.1 - f p.2 ≤ -ceiling G R p.1 p.2
      linarith
    obtain ⟨f,hf,w⟩ := sol
    refine ⟨f,hf,fun p hp => ?_⟩
    have ep : f p.1 - f p.2 ≤ -ceiling G R p.1 p.2 :=
      w (demand G R p) (Set.mem_image_of_mem _ hp)
    exact le_antisymm (hf.bound l _ _) (by linarith)

end Prices
