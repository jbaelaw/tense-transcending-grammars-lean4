import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! §8. The calculation is valid for any downward closed predicate on finite
subsets. The matrix is indexed by all proper faces, feasible or not. -/
noncomputable section
open scoped Classical
open Finset Matrix
namespace TTG.Top
variable {I : Type*} [DecidableEq I]

def Down (J : Finset I → Prop) := ∀ ⦃S T⦄, S ⊆ T → J T → J S
def Missing (J : Finset I → Prop) (B : Finset I) :=
  ¬ J B ∧ ∀ S, S ⊂ B → J S

def val (J : Finset I → Prop) (P : Finset I) : ℤ := if J P then 1 else 0
def weight (T R : Finset I) : ℤ := if R ⊆ T then (-1)^(T \ R).card else 0
def coeff (J : Finset I → Prop) (B R : Finset I) : ℤ :=
  ∑ T ∈ B.powerset, weight T R * val J T

theorem cancel (B S T : Finset I) (t : T ⊆ B) :
    (∑ R ∈ B.powerset, if S ⊆ R then weight T R else 0) = if S=T then 1 else 0 := by
  by_cases e : S ⊆ T
  · let U := (B.powerset.filter fun R => S ⊆ R).filter fun R => R ⊆ T
    have iden : (∑ R ∈ U, (-1:ℤ)^(T \ R).card) =
        ∑ X ∈ (T \ S).powerset, (-1:ℤ)^X.card := by
      refine Finset.sum_bij' (fun R _ => T \ R) (fun X _ => T \ X) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro R h
        obtain ⟨⟨_,sub⟩,_⟩ := (show (R ∈ B.powerset ∧ S ⊆ R) ∧ R ⊆ T by
          simpa only [U,mem_filter] using h)
        exact mem_powerset.mpr fun i hi => mem_sdiff.mpr
          ⟨(mem_sdiff.mp hi).1,fun hx => (mem_sdiff.mp hi).2 (sub hx)⟩
      · intro X h
        have inc := mem_powerset.mp h
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans t),?_⟩,sdiff_subset⟩
        exact fun i a => mem_sdiff.mpr ⟨e a,fun b => (mem_sdiff.mp (inc b)).2 a⟩
      · intro R h; exact Finset.sdiff_sdiff_eq_self (mem_filter.mp h).2
      · intro X h; exact Finset.sdiff_sdiff_eq_self ((mem_powerset.mp h).trans sdiff_subset)
    unfold U at iden
    rw [sum_filter,sum_filter,sum_powerset_neg_one_pow_card] at iden
    have iff : T \ S = ∅ ↔ S=T :=
      ⟨fun h => Subset.antisymm e (sdiff_eq_empty_iff_subset.mp h),fun h => by simp [h]⟩
    simpa only [weight,iff] using iden
  · rw [ite_eq_right (show S ≠ T from fun h => e h.le)]
    apply sum_eq_zero
    intro R _
    unfold weight
    split_ifs <;> first | rfl | exact (e (by exact Finset.Subset.trans ‹S ⊆ R› ‹R ⊆ T›)).elim

theorem inversion (J : Finset I → Prop) (B S : Finset I) (s : S ⊆ B) :
    (∑ R ∈ B.powerset, if S ⊆ R then coeff J B R else 0) = val J S := by
  simp only [coeff,Finset.ite_sum_zero]
  rw [sum_comm]
  have e (T : Finset I) (t : T ∈ B.powerset) :
      (∑ R ∈ B.powerset, if S ⊆ R then weight T R * val J T else 0) =
      if S=T then val J T else 0 := by
    have aux := congrArg (fun v => v * val J T) (cancel B S T (mem_powerset.mp t))
    simpa only [Finset.sum_mul,ite_mul,one_mul,zero_mul] using aux
  rw [sum_congr rfl e]
  simp [s]

abbrev proper (B : Finset I) := B.powerset.erase B
abbrev Face (B : Finset I) := ↥(proper B)
theorem strict {B : Finset I} (P : Face B) : P.val ⊂ B :=
  Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp P.property).2,
    (mem_erase.mp P.property).1⟩

def zeta (B : Finset I) : Matrix (Face B) (Face B) ℤ :=
  Matrix.of fun P R => if P.val ⊆ R.val then 1 else 0

def H (J : Finset I → Prop) (B : Finset I) : Matrix (Face B) (Face B) ℤ :=
  Matrix.of fun P Q => val J (P.val ∪ Q.val) - val J B

theorem det_zeta (B : Finset I) : (zeta B).det = 1 := by
  rw [Matrix.det_apply', Fintype.sum_eq_single (1 : Equiv.Perm (Face B))]
  · simp [zeta]
  · intro σ ne
    have bad : ∃ i, ¬ (σ i).val ⊆ i.val := by
      by_contra! sub
      have diff : ∃ i, σ i ≠ i := by
        by_contra! h
        exact ne (Equiv.ext h)
      obtain ⟨i,hi⟩ := diff
      have lt : ∑ j : Face B, (σ j).val.card < ∑ j : Face B, j.val.card :=
        sum_lt_sum (fun j _ => card_le_card (sub j))
          ⟨i,mem_univ _,card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨sub i,fun h => hi (Subtype.ext h)⟩)⟩
      exact lt.ne (Equiv.sum_comp σ fun j => j.val.card)
    obtain ⟨i,hi⟩ := bad
    rw [prod_eq_zero (mem_univ i) (by simp only [zeta,of_apply,ite_eq_right hi]),mul_zero]

theorem coeff_top (J : Finset I → Prop) (B : Finset I) : coeff J B B = val J B := by
  unfold coeff
  rw [sum_eq_single B]
  · simp [weight]
  · intro T h ne
    simp [weight,show ¬ B ⊆ T from fun e => ne (Subset.antisymm (mem_powerset.mp h) e)]
  · simp

theorem factor (J : Finset I → Prop) (B : Finset I) :
    H J B = zeta B * diagonal (fun R => coeff J B R.val) * (zeta B)ᵀ := by
  ext P Q
  let S := P.val ∪ Q.val
  have inc : S ⊆ B := union_subset (strict P).1 (strict Q).1
  let f := fun R : Finset I => if S ⊆ R then coeff J B R else 0
  have e : (∑ R ∈ proper B, f R) + val J B = val J S := by
    have h := sum_erase_add _ f (show B ∈ B.powerset by simp)
    rw [show f B = val J B by simp [f,inc,coeff_top]] at h
    exact h.trans (inversion J B S inc)
  change val J S - val J B = _
  rw [←eq_sub_iff_add_eq.mpr e,←Finset.sum_attach,Matrix.mul_apply]
  change (∑ i : Face B, f i.val) = _
  apply sum_congr rfl
  intro R _
  simp only [mul_diagonal,transpose_apply,zeta,of_apply,f,S,union_subset_iff]
  split_ifs <;> simp_all

theorem product_formula (J : Finset I → Prop) (B : Finset I) :
    (H J B).det = ∏ R ∈ proper B, coeff J B R := by
  rw [factor,det_mul,det_mul,det_transpose,det_zeta,det_diagonal,one_mul,mul_one]
  exact Finset.prod_attach _ _

end TTG.Top
