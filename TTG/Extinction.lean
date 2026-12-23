import TTG.Determinant
import TTG.Selection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped Classical
open Finset
namespace TTG.Top
variable {I : Type*} [DecidableEq I] {J : Finset I → Prop} {B R : Finset I}

def link (J : Finset I → Prop) (B R : Finset I) :=
  (B \ R).powerset.filter fun T => J (R ∪ T)

def reducedEuler (K : Finset (Finset I)) : ℤ := -(∑ T ∈ K, (-1:ℤ)^T.card)

theorem link_euler (J : Finset I → Prop) (h : R ⊆ B) :
    coeff J B R = -reducedEuler (link J B R) := by
  unfold coeff reducedEuler link
  rw [neg_neg,sum_filter]
  have f : ∀ T : Finset I, weight T R * val J T =
      if R ⊆ T then (if J T then (-1:ℤ)^(T \ R).card else 0) else 0 := by
    intro T; unfold weight val; split_ifs <;> simp
  simp_rw [f]
  rw [←sum_filter]
  have dis (T : Finset I) (ht : T ∈ (B \ R).powerset) : Disjoint R T :=
    Finset.disjoint_left.mpr fun _ he he' => (mem_sdiff.mp (mem_powerset.mp ht he')).2 he
  refine Finset.sum_bij' (fun S _ => S \ R) (fun T _ => R ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hs).1)
      (Finset.Subset.refl _))
  · intro T ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h
      ((mem_powerset.mp ht).trans sdiff_subset)),subset_union_left⟩
  · intro S hs; exact union_sdiff_of_subset (mem_filter.mp hs).2
  · exact fun T ht => union_sdiff_cancel_left (dis T ht)
  · intro S hs
    rw [union_sdiff_of_subset (mem_filter.mp hs).2]

theorem off_complex (down : Down J) (outside : ¬ J R) : coeff J B R = 0 := by
  unfold coeff
  apply sum_eq_zero
  intro T _
  by_cases h : R ⊆ T
  · have e : ¬ J T := fun yes => outside (down h yes)
    simp [val,e]
  · simp [weight,h]

theorem missing_coeff (m : Missing J B) (r : R ⊂ B) :
    coeff J B R = -(-1:ℤ)^(B \ R).card := by
  have e : link J B R = (B \ R).powerset.erase (B \ R) := by
    ext T
    simp only [link,mem_filter,mem_powerset,mem_erase]
    constructor
    · rintro ⟨h,g⟩
      refine ⟨?_,h⟩
      rintro rfl
      rw [union_sdiff_of_subset r.1] at g
      exact m.1 g
    · rintro ⟨ne,h⟩
      refine ⟨h,m.2 _ ⟨union_subset r.1 (h.trans sdiff_subset),?_⟩⟩
      intro inc
      apply ne
      refine Subset.antisymm h ?_
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (inc a)).resolve_left b
  have ne : (B \ R).Nonempty := by
    obtain ⟨i,h,g⟩ := (Finset.ssubset_iff_of_subset r.1).mp r
    exact ⟨i,mem_sdiff.mpr ⟨h,g⟩⟩
  rw [link_euler J r.1,e,reducedEuler,neg_neg]
  have t := sum_erase_add (B \ R).powerset (fun S => (-1:ℤ)^S.card)
    (show B \ R ∈ (B \ R).powerset by simp)
  rw [sum_powerset_neg_one_pow_card_of_nonempty ne] at t
  exact eq_neg_of_add_eq_zero_left t

private def alternating (S : Finset I) := -(-1:ℤ)^S.card

private theorem sign_full (B : Finset I) (h : B.Nonempty) :
    (∏ R ∈ B.powerset, alternating (B \ R)) = if B.card = 1 then -1 else 1 := by
  have eq : (∏ R ∈ B.powerset, alternating (B \ R)) = ∏ T ∈ B.powerset, alternating T := by
    have g (R) (h : R ∈ B.powerset) := Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
    exact prod_bij' (fun S _ => B \ S) (fun S _ => B \ S)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      g g (fun _ _ => rfl)
  rw [eq]
  obtain ⟨i,hi⟩ := h
  let S := B.erase i
  have ne : i ∉ S := Finset.notMem_erase _ _
  rw [show B = insert i S from (insert_erase hi).symm,prod_powerset_insert ne,←prod_mul_distrib]
  have one (T : Finset I) (ht : T ∈ S.powerset) :
      alternating T * alternating (insert i T) = -1 := by
    have it : i ∉ T := fun mem => ne (mem_powerset.mp ht mem)
    rw [alternating,alternating,card_insert_of_notMem it,pow_succ]
    have h : (-1:ℤ)^T.card * (-1:ℤ)^T.card = 1 := by rw [←mul_pow]; simp
    linear_combination -h
  rw [prod_congr rfl one,prod_const,card_powerset,card_insert_of_notMem ne]
  cases S.card with
  | zero => simp
  | succ k => rw [pow_succ',pow_mul]; simp

theorem unit_det (down : Down J) (nonempty : B.Nonempty) :
    (H J B).det = if Missing J B then (if B.card=1 then 1 else -1) else 0 := by
  split
  next m =>
    rw [product_formula]
    have p : (∏ R ∈ proper B, coeff J B R) = ∏ R ∈ proper B, alternating (B \ R) :=
      prod_congr rfl fun R h => missing_coeff m (strict ⟨R,h⟩)
    rw [p]
    have t := prod_erase_mul _ (fun R => alternating (B \ R)) (show B ∈ B.powerset by simp)
    rw [sign_full B nonempty,show alternating (B \ B) = -1 by simp [alternating]] at t
    unfold proper
    split_ifs at t ⊢ <;> linarith
  next notMiss =>
    by_cases h : J B
    · let P : Face B := ⟨∅,mem_erase.mpr ⟨nonempty.ne_empty.symm,by simp⟩⟩
      apply Matrix.det_eq_zero_of_row_eq_zero P
      intro Q
      have e := down (union_subset (strict P).1 (strict Q).1) h
      simp only [H,Matrix.of_apply,val,ite_eq_left e,ite_eq_left h,sub_self]
    · have bad : ∃ R, R ⊂ B ∧ ¬ J R := by
        by_contra! all
        exact notMiss ⟨h,all⟩
      obtain ⟨R,r,g⟩ := bad
      rw [product_formula]
      exact prod_eq_zero (mem_erase.mpr ⟨(Finset.ssubset_iff_subset_ne.mp r).2,
        mem_powerset.mpr r.1⟩) (off_complex down g)

theorem unit_iff (down : Down J) (h : B.Nonempty) :
    |(H J B).det| = 1 ↔ Missing J B := by
  rw [unit_det down h]
  split_ifs <;> simp_all

omit [DecidableEq I] in
theorem boundary_eq {C : Set (Set I)} :
    Missing (fun S : Finset I => Fits C S) B ↔ Boundary C B := by
  constructor
  · rintro ⟨bad,ok⟩ P sub
    exact ⟨fun h e => bad (e ▸ h),fun ne => ok P (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)⟩
  · intro b
    exact ⟨b.bad,fun P sub => (b P sub.1).mpr (Finset.ssubset_iff_subset_ne.mp sub).2⟩

end TTG.Top
