import Note.Simplex
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped Prices.Exchange Classical
open Prices Prices.Exchange TTG Finset
noncomputable section
namespace Note.Simplex
variable {d : ℕ}
abbrev Sd (d : ℕ) := Equiv.Perm (Fin d)
local instance move : DistribMulAction (Sd d) (X d) where
  smul g x := x ∘ g.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem perm (g : Sd d) (i : Fin d) (x : X d) : f i (g • x) = f (g.symm i) x := by
  have eq : size (g • x) = size x := Equiv.sum_comp g.symm (fun j => (x j:ℝ))
  rw [f,eq];rfl

theorem sym_rules (d) : Rules (Sd d) (R d) :=
  ⟨(rules d).trans,(rules d).frame,fun p g i => by rw [perm,perm];exact p _,
    (rules d).build,(rules d).erase⟩

theorem sym_lf (d) : LF (Sd d) := by
  intro t
  exact ⟨univ,by constructor <;> simp,subset_univ _⟩

def symmetric (d : ℕ) [NeZero d] := TTG.System.direct (sym_rules d) (sym_lf d) (safe d)

theorem constant [NeZero d] {h : X d → ℝ} (v : Value (Sd d) (R d) h) (j : Fin d) :
    h (e j) = ((d:ℝ)-1)/d := by
  have w : Value Single (R d) h := ⟨v.zero,v.plus,fun _ _ => rfl,v.pay⟩
  have same (i : Fin d) : h (e i) = h (e j) := by
    let g := Equiv.swap j i
    have h1 : g • e j = e i := by
      funext k
      change e j (g.symm k) = e i k
      simp only [e,g.symm_apply_eq];simp [g]
    exact h1 ▸ v.inv g (e j)
  have a : ∑ _ : Fin d,h (e j) = (d:ℝ)-1 :=
    (sum_congr rfl (fun i _ => (same i).symm)).trans (sum w)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne d))).mpr ((mul_comm _ _).trans a)

theorem unique [NeZero d] {g h : X d → ℝ} (u : Value (Sd d) (R d) g)
    (v : Value (Sd d) (R d) h) : g=h := by
  have a : Value Single (R d) g := ⟨u.zero,u.plus,fun _ _ => rfl,u.pay⟩
  have b : Value Single (R d) h := ⟨v.zero,v.plus,fun _ _ => rfl,v.pay⟩
  funext x
  rw [linear a,linear b];simp only [constant u,constant v]

theorem symmetric_defect [NeZero d] (x y : X d) : (symmetric d).defect x y = 0 := by
  apply (((symmetric d).sim_equiv (fun _ _ => rfl)).1.mpr _) x y
  obtain ⟨h,v⟩ := (price_theorem (sym_lf d) (sym_rules d)).mp (safe d)
  unfold TTG.System.Sim symmetric
  rw [TTG.System.direct_H]
  exact ⟨h,v,fun _ w => (unique v w).le⟩
end Note.Simplex

namespace Note.PriceConsequences
variable {G X A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable (M : TTG.System G X A)

theorem incomparable {π τ} (h : M.η π ≠ M.η τ) : ¬M.η π ≤ M.η τ ∧ ¬M.η τ ≤ M.η π :=
  ⟨fun a => h ((M.minimal τ).2 _ (M.record π).1 a),
   fun a => h ((M.minimal π).2 _ (M.record τ).1 a).symm⟩

theorem unique_least {h} (v : M.Minimal h) (unique : ∀ k, M.Minimal k → k=h) :
    IsLeast M.H h := by
  refine ⟨v.1,?_⟩
  intro k hk
  obtain ⟨π,b⟩ := M.below hk
  rw [←unique _ (M.minimal π)]
  exact b

theorem implication (π) (t) (a : M.J π t) : M.emptyJ t := by
  have b := (M.decision π t).mp a
  rw [M.empty_iff]
  exact (M.lower (M.record π).1 t.1).trans b

end Note.PriceConsequences
