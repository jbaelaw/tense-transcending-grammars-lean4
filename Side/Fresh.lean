module
public import AdelicRecords.Geometry
public import Mathlib.Data.Finset.Prod
@[expose] public section
set_option autoImplicit false
noncomputable section
open Discrete Filter Function ValuedModule GaussianModel.Definable
open scoped Classical
namespace Side.Fresh

/-- Addition at exactly one site, acting on the actual sample space. -/
def shift (i : Site) (b : Symbol i) : LocalPerm :=
  ⟨Equiv.addLeft (Pi.single i b : SampleSpace),
    mem_localPerms (I:={i}) (by
      intro ω j hj
      change Pi.single i b j + ω j = ω j
      rw [Pi.single_eq_of_ne (show j ≠ i from by simpa using hj),zero_add])
      (by
        intro j _
        exact (dependsOnFinite_apply j).comp ((Pi.single i b : SampleSpace) j + ·))⟩

theorem apply_shift (i : Site) (b : Symbol i) (ω : SampleSpace) (j : Site) :
    (shift i b).1 ω j = (Pi.single i b : SampleSpace) j + ω j := rfl

theorem at_self (i : Site) (b : Symbol i) (ω : SampleSpace) :
    (shift i b).1 ω i = b + ω i := by simp [apply_shift]

theorem off {i j : Site} (b : Symbol i) (ω : SampleSpace) (ne : j ≠ i) :
    (shift i b).1 ω j = ω j := by simp [apply_shift,Pi.single_eq_of_ne ne]

theorem shift_zero (i : Site) : shift i 0 = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro ω
  funext j
  by_cases e : j = i
  · subst j; exact (at_self i 0 ω).trans (zero_add _)
  · exact off 0 ω e

theorem shift_add (i : Site) (b c : Symbol i) :
    shift i (b+c) = shift i b * shift i c := by
  apply Subtype.ext; apply Equiv.ext; intro ω
  funext j
  change _ = (shift i b).1 ((shift i c).1 ω) j
  by_cases e : j = i
  · subst j; rw [at_self,at_self,at_self,add_assoc]
  · rw [off _ _ e,off _ _ e,off _ _ e]

theorem shift_neg (i : Site) (b : Symbol i) : (shift i b)⁻¹ = shift i (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← shift_add,add_neg_cancel,shift_zero]

theorem commute {I : Finset Site} {g : LocalPerm} (hg : g.1 ∈ localPermsOn I)
    {i : Site} (hi : i ∉ I) (b : Symbol i) :
    shift i b * g = g * shift i b := by
  apply Subtype.ext; apply Equiv.ext; intro ω
  change (shift i b).1 (g.1 ω) = g.1 ((shift i b).1 ω)
  obtain ⟨e,he⟩ := exists_pattern_apply hg
  have eq : pattern I ((shift i b).1 ω) = pattern I ω :=
    funext fun j => off b ω (fun t => hi (t ▸ j.property))
  funext j
  by_cases hj : j ∈ I
  · rw [off b _ (show j ≠ i from fun t => hi (t ▸ hj))]
    exact congrFun ((he ω).trans ((congrArg e eq.symm).trans (he _).symm)) ⟨j,hj⟩
  · rw [apply_shift, apply_eq_of_mem_localPermsOn hg _ _ hj,
      apply_eq_of_mem_localPermsOn hg _ _ hj,apply_shift]

theorem onCoeffs (i : Site) (b : Symbol i) (ξ : Site →₀ ℝ) :
    shift i b • PartitionProfile.ofCoeffs ξ = PartitionProfile.ofCoeffs ξ := by
  apply PartitionProfile.ext; funext t; apply Setoid.ext; intro ω ν
  rw [PartitionProfile.smul_iff,shift_neg,PartitionProfile.ofCoeffs_iff,
    PartitionProfile.ofCoeffs_iff]
  simp only [apply_shift,add_right_inj]

theorem onProfile (x : PartitionProfile) :
    ∀ᶠ I : Finset Site in atTop, ∀ i ∉ I, ∀ b : Symbol i, shift i b • x = x := by
  obtain ⟨g,ξ,rfl⟩ := x.exists_eq
  filter_upwards [g.eventually_mem_localPermsOn] with I hg i hi b
  rw [← mul_smul,commute hg hi,mul_smul,onCoeffs]

variable {K : Type} [Field K] {G : GaussianModel K} {ι : Type} [Fintype ι]

theorem onSub {S : G.M.Sub ι} (hS : IsDefinableFrom G.steps S) :
    ∀ᶠ I : Finset Site in atTop, ∀ i ∉ I, ∀ b : Symbol i,
      (G.action (.ofLocalPerm (shift i b))).app S = S := by
  induction hS with
  | of_mem h =>
    obtain ⟨⟨x,t⟩,rfl⟩ := h
    filter_upwards [onProfile x] with I h i hi b
    have e : shift i b • G.filtration x = G.filtration x :=
      (GaussianModel.smul_filtration _ _).trans (congrArg G.filtration (h i hi b))
    exact congrArg (fun p : G.M.Filtration => p.step t) e
  | bot => exact .of_forall fun _ _ _ _ => (G.action _).app_bot
  | top => exact .of_forall fun _ _ _ _ => (G.action _).app_top
  | mapSup _ t _ ih ik =>
    filter_upwards [ih,ik] with I h k i hi b
    rw [ValuedModule.Hom.app_mapSup,h i hi b,k i hi b]
  | infComap _ t _ ih ik =>
    filter_upwards [ih,ik] with I h k i hi b
    rw [ValuedModule.Hom.app_infComap,h i hi b,k i hi b]

theorem fixed (A : G.Definable) :
    ∀ᶠ I : Finset Site in atTop, ∀ i ∉ I, ∀ b : Symbol i, shift i b • A = A := by
  filter_upwards [onSub A.mem] with I h i hi b
  exact mk_congr (h i hi b)

end Side.Fresh
end
end
