module
public import Note.Volume

@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Discrete Gaussian Matrix Finset
open scoped NNReal NumberField.House
namespace Note.GaussianData
open Threshold (α γ)

variable {t : ℝ}
theorem scale_mul {ι : Type} (y z : ℝ≥0) (a : ι → Label) :
    scale z ∘ (y • a) = y • (scale z ∘ a) :=
  funext fun i => Prod.ext (smul_comm z y (a i).1) rfl

theorem scaled_pair (J : Family) (z : ℝ≥0) (g : LocalPerm) (a : Vector × ℝ) (r : ℝ) :
    (dilate J.toConvexLogVolume z).pairLogVolume (frame g a) r =
    J.pairLogVolume (frame g (coeff z a)) r := by
  let f : Unit ⊕ Unit → Label := Sum.elim (fun _ => frame g a) (fun _ => (0,r))
  let w : Unit ⊕ Unit → Label := Sum.elim (fun _ => frame g (coeff z a)) (fun _ => (0,r))
  have h : scale z ∘ f = w := by
    funext x
    cases x
    · exact Prod.ext (PartitionProfile.nnreal_smul_smul_ofCoeffs z _ _) rfl
    · exact Prod.ext (smul_zero z) rfl
  change J.vol (1 : Matrix Unit Unit ℚ).bordered (scale z ∘ f) =
    J.vol (1 : Matrix Unit Unit ℚ).bordered w
  rw [h]

theorem bounded_pair (J : Family) {z : ℝ≥0} (hz : z ≤ 1)
    (g : LocalPerm) (a : Vector × ℝ) :
    (dilate J.toConvexLogVolume z).pairLogVolume (frame g a) 0 ≤ laplace a := by
  rw [scaled_pair]
  apply le_trans (J.pairLogVolume_zero_le g _)
  unfold laplace coeff
  simp only [NNReal.smul_def,siteVariance_smul]
  apply Real.exp_le_exp.mpr
  have h : (z:ℝ) ^ 2 ≤ 1 := pow_le_one₀ z.2 (by exact_mod_cast hz)
  linarith [mul_le_mul_of_nonneg_right h (siteVariance_nonneg (ξ:=a.1))]

/-- (O3) at the log-volume level. This is the transferred lower tail,
before constructing a mixed family or its subspace model. -/
def LowerTail (J : Family) (t : ℝ) :=
  ∀ (g : LocalPerm) (ξ : Vector), siteVariance ξ = 12 →
    let f (z : ℝ≥0) (x : ℝ) := J.pairLogVolume (frame g (coeff z (ξ,1))) x
    let v (x : ℝ) := mix t (f 0 x) (f c x) (J.pairLogVolume (frame g (ξ,1)) x)
    0.00724 ≤ v 0 - v (-5)

theorem exp_bound : Real.exp (-5) < 0.00724 := by
  rw [Real.exp_neg,inv_lt_iff_one_lt_mul₀ (Real.exp_pos _),show (5:ℝ) = (↑(5:ℕ):ℝ)*1 by norm_num,
      Real.exp_nat_mul]
  have h := pow_le_pow_left₀ (show 0 ≤ (2.718:ℝ) by norm_num)
    (show (2.718:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 5
  linarith

def globalVol (J : Family) (p : 0 ≤ t) (q : t ≤ 1/100) (lt : LowerTail J t) :
    GaussianLogVolume ℚ where
  toConvexLogVolume := mixedVol p q J.toConvexLogVolume
  homogeneous := by
    intro ρ κ _ _ v hv y hy a
    change mix t (J.vol v (scale 0 ∘ (y • a))) (J.vol v (scale c ∘ (y • a))) (J.vol v (y • a)) = _
    rw [scale_mul,scale_mul,J.homogeneous hv y hy,J.homogeneous hv y hy,J.homogeneous hv y hy,mix_mul]
    rfl
  pairLogVolume_zero_le := by
    intro g a
    have h := mix_mono p q (bounded_pair J (show (0:ℝ≥0) ≤ 1 by norm_num) g a)
      (bounded_pair J (show c ≤ 1 from NNReal.coe_le_coe.mp (by norm_num [c])) g a) (J.pairLogVolume_zero_le g a)
    rw [mix_const] at h
    exact h
  le_pairLogVolume_sub := by
    intro g ξ he
    let f (z : ℝ≥0) (x : ℝ) :=
      (dilate J.toConvexLogVolume z).pairLogVolume (frame g (ξ,1)) x
    let v (x : ℝ) := mix t (f 0 x) (f c x) (J.pairLogVolume (frame g (ξ,1)) x)
    change Real.exp (-5) ≤ v 0 - v (-5)
    apply exp_bound.le.trans
    unfold v f
    simp only [scaled_pair]
    exact lt g ξ he

theorem sum_mix {ι : Type} (t : ℝ) (s : Finset ι) (a b d : ι → ℝ) :
    (∑ i ∈ s,mix t (a i) (b i) (d i)) =
      mix t (∑ i ∈ s,a i) (∑ i ∈ s,b i) (∑ i ∈ s,d i) := by
  unfold mix;rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]

theorem weighted (t w a b d x y z : ℝ) :
    w * (mix t a b d - mix t x y z) =
    mix t (w*(a-x)) (w*(b-y)) (w*(d-z)) := by unfold mix;ring

def construct (J : Family) (p : 0 ≤ t) (q : t ≤ 1/100) (lt : LowerTail J t) :
    Family where
  toGaussianLogVolume := globalVol J p q lt
  Δ P := mixedVol p q (J.Δ P)
  hasOrderGE P e a ha := local_order p q (J.hasOrderGE P e a ha)
  sum_loss_mem_Icc := by
    intro s ρ κ _ _ v hv a
    let cost (x : κ → Label) (P : HeightOneSpectrum (𝓞 ℚ)) :=
      P.normalizedLogNorm * (J.vol (v.mapAlgebraMap ℚ) x - (J.Δ P).vol (v.mapAlgebraMap _) x)
    have b := J.sum_loss_mem_Icc s hv (scale 0 ∘ a)
    have d := J.sum_loss_mem_Icc s hv (scale c ∘ a)
    have e := J.sum_loss_mem_Icc s hv a
    have lo := mix_mono p q b.1 d.1 e.1
    have hi := mix_mono p q b.2 d.2 e.2
    rw [mix_const] at lo hi
    have eq : (∑ P ∈ s, P.normalizedLogNorm *
        ((globalVol J p q lt).vol (v.mapAlgebraMap ℚ) a -
          (mixedVol p q (J.Δ P)).vol (v.mapAlgebraMap _) a)) =
        mix t (∑ P ∈ s,cost (scale 0 ∘ a) P) (∑ P ∈ s,cost (scale c ∘ a) P)
          (∑ P ∈ s,cost a P) := by
      rw [←sum_mix]
      apply sum_congr rfl
      intro P _
      exact weighted t P.normalizedLogNorm
        (J.vol (v.mapAlgebraMap ℚ) (scale 0 ∘ a)) (J.vol (v.mapAlgebraMap ℚ) (scale c ∘ a))
        (J.vol (v.mapAlgebraMap ℚ) a)
        ((J.Δ P).vol (v.mapAlgebraMap _) (scale 0 ∘ a))
        ((J.Δ P).vol (v.mapAlgebraMap _) (scale c ∘ a)) ((J.Δ P).vol (v.mapAlgebraMap _) a)
    rw [eq]
    exact ⟨lo,hi⟩

theorem mixture (J : Family) (p : 0 ≤ t) (q : t ≤ 1/100) (lt : LowerTail J t) :
    Mixed J (construct J p q lt) t := by constructor <;> intros <;> rfl

end Note.GaussianData
