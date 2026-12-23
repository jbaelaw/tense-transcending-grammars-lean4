module
public import Note.Source
@[expose] public section
noncomputable section
open NumberField ValuedModule Discrete Gaussian Matrix Filter Real Set RankModule
open scoped NNReal
namespace Note.RankTail
open GaussianData

theorem strict_lower {J : Family} (source : FromRanks J)
    (g : LocalPerm) (y : Dir × ℝ) (v : Dir) (ab : B y v < A y v) :
    dim (J.step (frame g y)) < 1 := by
  have cp : 0 < C y v := exp_pos _
  have p := sub_pos.mpr ab
  let u := (A y v - B y v)/C y v
  have up : 0 < u := div_pos p cp
  have pos : 0 < gain y v u := by
    have e : u*C y v = A y v-B y v := div_mul_cancel₀ _ cp.ne'
    unfold gain
    rw [←e]
    nlinarith [mul_pos (sq_pos_of_pos up) cp]
  obtain ⟨n,k⟩ := exists_nat_gt (-log (gain y v u))
  have h := mean source g y v up (neg_nonpos.mpr (Nat.cast_nonneg n))
  have w := J.pairLogVolume_sub_le (frame g y) n
  have h1 : exp (-(n:ℝ)) < gain y v u := (lt_log_iff_exp_lt pos).mp (by linarith)
  have strict : 0 < (n:ℝ)*(1-dim (J.step (frame g y))) := by linarith
  exact sub_pos.mp (pos_of_mul_pos_right strict (Nat.cast_nonneg n))

theorem positive {J : Family} (source : FromRanks J) (ξ : Dir)
    (h : siteVariance ξ = 12) (a : ℝ) (ap : 0 < a) : 0 < prob J ξ a := by
  let z : ℝ≥0 := ⟨a,ap.le⟩
  let y : Dir × ℝ := z • (-ξ,a)
  have y1 : y.1 = a • (-ξ) := rfl
  have y2 : y.2 = a*a := rfl
  have ab : B y y.1 < A y y.1 := by
    unfold A B laplace
    simp only [sub_self,show ((1/2:ℝ) • y.1 - y.1) = (-1/2:ℝ) • y.1 by module]
    simp only [y1,y2,siteVariance_smul,siteVariance_neg,h,show siteVariance 0 = 0 by simp [siteVariance]]
    exact exp_lt_exp.mpr (by nlinarith)
  have s := strict_lower source 1 y y.1 ab
  have eq : J.step (frame 1 y) = J.step (frame 1 (-ξ,a)) := by
    unfold y;rw [frame_smul]
    exact Subtype.ext (J.stepLattice_smul (show z ≠ 0 from ne_of_gt ap) _)
  rw [eq] at s
  have m := J.one_le_dim_step_add_dim_step 1 (ξ,-a)
  rw [show -(ξ,-a) = (-ξ,a) by simp] at m
  have r : 0 < dim (J.step (frame 1 (ξ,-a))) := by linarith
  change 0 < dim (J.stepInClosure (PartitionProfile.ofCoeffs ξ,-a))
  rw [J.dim_stepInClosure]
  simpa only [frame,one_smul] using r

theorem O3 :
    ∃ J : Family, FromRanks J ∧
      (∀ ξ, siteVariance ξ = 12 → ∀ a > 0, 0 < prob J ξ a) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1/100 → LowerTail J t ∧ ∃ H, Mixed J H t) := by
  obtain ⟨J,h⟩ := exists_source
  exact ⟨J,h,positive h,fun _ p q => ⟨transfer h p q,_,mixture J p q (transfer h p q)⟩⟩

end Note.RankTail
end
end
