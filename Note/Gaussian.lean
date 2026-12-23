module
public import Note.Arithmetic
public import Note.Tail
public import Note.Rows

@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  GlobalLattices MetricLattice GaussianModel.Definable Filter RealFiltration
open scoped NNReal
namespace Note.GaussianData
abbrev Vector := Site →₀ ℝ
abbrev Family := LocalLogVolumeFamily ℚ
def atLevel (J : Family) (ξ : Vector) (a : ℝ) : J.model.steps :=
  ⟨J.stepInClosure (PartitionProfile.ofCoeffs ξ,-a), J.steps_model.ge ⟨_,rfl⟩⟩

def prob (J : Family) (ξ : Vector) (a : ℝ) := dim (atLevel J ξ a).val

theorem decreases (J : Family) (ξ : Vector) : Antitone (prob J ξ) := by
  intro a b le
  exact dim_mono ((J.filtration (PartitionProfile.ofCoeffs ξ)).antitone_step le)

theorem gaussian (J : Family) (ξ : Vector) (v : siteVariance ξ = 12)
    (a : ℝ) (p : 0 < a) : prob J ξ a ≤ Real.exp (1-a^2/24) := by
  let c : ℝ≥0 := ⟨a/12,by positivity⟩
  have cp : 0 < (c:ℝ) := by change 0 < a/12;positivity
  have e := J.tail_le 1 (c • ξ) ((c:ℝ)*a)
  rw [MetricLattice.tail_eq,ite_eq_right (not_le.mpr (mul_pos cp p)),abs_of_pos (mul_pos cp p)] at e
  rw [one_smul,PartitionProfile.ofCoeffs_smul] at e
  have u : siteVariance (c • ξ) = (c:ℝ)^2 * 12 := by
    rw [NNReal.smul_def,siteVariance_smul,v]
  rw [u,show (c:ℝ)^2*12/2+1-(c:ℝ)*a = 1-a^2/24 by change (a/12)^2*12/2+1-a/12*a = _;ring] at e
  change dim ((J.filtration (c • PartitionProfile.ofCoeffs ξ)).step ((c:ℝ)*a)) ≤ _ at e
  rw [J.filtration_smul,RealFiltration.step_smul (show c≠0 from ne_of_gt cp),mul_div_cancel_left₀ _ cp.ne'] at e
  exact e

theorem pick (J : Family) (ξ : Vector) (v : siteVariance ξ = 12)
    (p : ∀ a > 0, 0 < prob J ξ a) (B : ℝ) :
    ∃ a > B, 0 < a ∧ ContinuousAt (prob J ξ) a ∧ ContinuousAt (prob J ξ) (a/Tail.c) ∧
      108 ≤ -Real.log (prob J ξ a) ∧ prob J ξ (a/Tail.c) ≤ (prob J ξ a) ^ ((21:ℝ)/5) :=
  Tail.choose_level (decreases J ξ) p (gaussian J ξ v) B

def scale (coef : ℝ≥0) (p : Label) : Label := (coef • p.1,p.2)
def c : ℝ≥0 := 12/25
def mix (t a b d : ℝ) := Threshold.α*a + Threshold.γ t*b + t*d

structure Mixed (J J' : Family) (t : ℝ) : Prop where
  globalEq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (p : κ → Label),
    J'.vol v p = mix t (J.vol v (scale 0 ∘ p)) (J.vol v (scale c ∘ p)) (J.vol v p)
  localEq : ∀ P, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : Matrix ι κ (𝓞 (AlgebraicClosure ℚ))) (p : κ → Label),
    (J'.Δ P).vol v p = mix t ((J.Δ P).vol v (scale 0 ∘ p))
      ((J.Δ P).vol v (scale c ∘ p)) ((J.Δ P).vol v p)

end Note.GaussianData
