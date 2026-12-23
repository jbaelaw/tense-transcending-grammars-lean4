module
public import Note.RankTail
public import Note.Numerical

@[expose] public section
noncomputable section
open NumberField ValuedModule Discrete Gaussian Matrix Filter Real Set RankModule
open scoped NNReal NumberField.House
namespace Note.RankTail
open GaussianData

/- The construction of the family is from Gaussian.LocalLogVolumeFamily.nonempty
(abc-lean 6b1a33c). Keep the generalized-limit witness as well. -/
open Gaussian.RankFamily in
theorem exists_source : ∃ J : Family, FromRanks J := by
  obtain ⟨μ,hμ,invariant,hadamard⟩ := exists_isGeneralizedLimit_weightedLoss_le ℚ
  let J := gaussianMeanSlope hμ invariant
  let Δ 𝔭 := meanDilationSlope (·.rankAt 𝔭) hμ invariant fun _ _ => rfl
  refine ⟨{
    J with
    Δ
    hasOrderGE 𝔭 e a mem := congrArg μ (funext (·.hasOrderGE 𝔭 e a mem))
    sum_loss_mem_Icc P _ _ _ _ v hv p := ?_ }, μ,hμ,invariant,rfl⟩
  have mean_eq : μ (weightedLoss P v p) = ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
      (J.vol (v.mapAlgebraMap ℚ) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) := by
    simp [weightedLoss,J,Δ,gaussianMeanSlope,meanDilationSlope]
  have nonneg : 0 ≤ μ (weightedLoss P v p) :=
    hμ.le_apply (boundedAtFilter_weightedLoss p hv) (.of_forall (weightedLoss_nonneg p))
  exact mean_eq ▸ ⟨nonneg,hadamard P hv p⟩

def drop (J : Family) (p : Label) := J.pairLogVolume p 0 - J.pairLogVolume p (-5)
theorem nonneg (J : Family) (p : Label) : 0 ≤ drop J p := by
  have m : J.placeModule.ball 5 Unit ≤ J.placeModule.ball 0 Unit :=
    PlaceModule.ball_antitone (by norm_num)
  have h := MetricLattice.val_mono (sup_le_sup_left m (J.lattice p))
  rw [J.val_lattice_sup_ball,J.val_lattice_sup_ball] at h
  unfold drop
  apply sub_nonneg.mpr
  simpa using h

theorem rescale (J : Family) (z : ℝ≥0) (p : 0 < z) (x : Label) (r : ℝ) :
    J.pairLogVolume (z • x) (z*r) = z * J.pairLogVolume x r := by
  let w : Unit ⊕ Unit → Label := Sum.elim (fun _ => x) (fun _ => (0,r))
  have eq : z • w = Sum.elim (fun _ => z • x) (fun _ => (0,(z:ℝ)*r)) := by
    funext i;cases i
    · rfl
    · exact Prod.ext (smul_zero z) rfl
  have h := J.homogeneous (bordered_mulVec_surjective (1:Matrix Unit Unit ℚ)) z p w
  rw [eq] at h;exact h

theorem scaled_gap {J : Family} (source : FromRanks J) (g : LocalPerm) (ξ : Dir)
    (h : siteVariance ξ = 12) :
    (0.00724:ℝ) ≤ 0.94 * drop J (frame g (coeff GaussianData.c (ξ,1))) := by
  let η := GaussianData.c • ξ
  let z : ℝ≥0 := ⟨5/4,by norm_num⟩
  let y : Dir × ℝ := z • (η,(1:ℝ))
  let v : Dir := (13/8:ℝ) • η
  have q : siteVariance η = 2.7648 := by
    unfold η
    rw [NNReal.smul_def,siteVariance_smul,h];norm_num [GaussianData.c]
  have y1 : y.1 = (5/4:ℝ) • η := rfl
  have y2 : y.2 = 5/4 := by change (5/4:ℝ) * 1 = _;ring
  have a : A y v = exp 2.0074 := by
    unfold A v laplace
    simp only [y1,y2,smul_smul,←sub_smul,siteVariance_smul,q]
    congr 1;ring
  have b : B y v = exp 1.4444 := by
    unfold B v laplace
    simp only [y1,y2,←sub_smul,siteVariance_smul,q]
    congr 1;ring
  have c : C y v = exp 6.7796 := by
    unfold C v laplace
    simp only [y1,y2,smul_smul,←sub_smul,siteVariance_smul,q]
    congr 1;ring
  have m := mean source g y v (by norm_num : (0:ℝ)<1/275) (by norm_num : (-6.25:ℝ) ≤ 0)
  have zk : 0 < z := by exact NNReal.coe_pos.mp (by change (0:ℝ) < 5/4;norm_num)
  have rel (r : ℝ) : J.pairLogVolume (frame g y) ((5/4)*r) =
      5/4*J.pairLogVolume (frame g (coeff GaussianData.c (ξ,1))) r := by
    unfold y;rw [frame_smul];exact rescale J z zk _ _
  have l := rel 0
  rw [mul_zero] at l
  have r := rel (-5)
  rw [show (5:ℝ)/4 * -5 = -6.25 by norm_num] at r
  rw [l,r,gain,a,b,c] at m
  unfold drop
  linarith only [m,RankNumbers.linearized]

theorem transfer {J : Family} (source : FromRanks J) {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1/100) :
    LowerTail J t := by
  intro g ξ v
  have h := scaled_gap source g ξ v
  let z (u : ℝ≥0) := frame g (coeff u (ξ,1))
  let w := frame g (ξ,1)
  have a := mul_nonneg (show 0 ≤ Threshold.α by norm_num [Threshold.α]) (nonneg J (z 0))
  have b := mul_nonneg (show 0 ≤ Threshold.γ t - 0.94 by
    unfold Threshold.γ Threshold.α;linarith) (nonneg J (z GaussianData.c))
  have c := mul_nonneg p (nonneg J w)
  dsimp only [mix]
  unfold z w drop at *
  linarith only [a,b,c,h]
end Note.RankTail
end
end
