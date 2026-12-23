module
public import Note.Graph
public import Note.Tail

@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  GlobalLattices MetricLattice GaussianModel.Definable Prices AdelicRecords Filter
open scoped NNReal NumberField.House
namespace Note.Graph
open Note.Arithmetic
variable (h : LocalLogVolumeFamily ℚ)

/-- The bound for all three constituents must be verified on every congruence
matrix and every product of auxiliary steps, before the height is chosen. -/
abbrev Constraints := ∀ {ι : Type} [Fintype ι], ℝ → ℝ → ℝ → ℝ → ℝ →
  (ι → ℝ) → (ι → ℝ) → ℝ → ℝ → ℝ → Prop

def defect (s : Finset Prime) (B : h.model.Definable) (n : ℕ)
    {ι : Type} [Fintype ι] (v : Matrix ι B.ι (𝓞 ℚ)) (d : ι → ℕ) :=
  h.countDefect s (h.trivialLattices.lattice B.sub n) (fun p =>
    (h.localLattices p).lattice B.sub n) v d

structure Components where
  scale0 : ∀ (_s : Finset Prime) (B : h.model.Definable) (_n : ℕ)
    {ι : Type} [Fintype ι], Matrix ι B.ι (𝓞 ℚ) → (ι → ℕ) → ℝ
  scaleC : ∀ (_s : Finset Prime) (B : h.model.Definable) (_n : ℕ)
    {ι : Type} [Fintype ι], Matrix ι B.ι (𝓞 ℚ) → (ι → ℕ) → ℝ
  scale1 : ∀ (_s : Finset Prime) (B : h.model.Definable) (_n : ℕ)
    {ι : Type} [Fintype ι], Matrix ι B.ι (𝓞 ℚ) → (ι → ℕ) → ℝ

def Decomposes (D : Components h) (t : ℝ) := ∀ (s : Finset Prime)
    (B : h.model.Definable) (n : ℕ) {ι : Type} [Fintype ι]
    (v : Matrix ι B.ι (𝓞 ℚ)) (d : ι → ℕ), (∀ i, d i ≤ n) →
    defect h s B n v d = Threshold.α * D.scale0 s B n v d +
      Threshold.γ t * D.scaleC s B n v d + t * D.scale1 s B n v d

/-- Specializations of the weighted inequality (O1) and determinant estimate
(O2). The two arguments x and y are actual masses on the two blocks. -/
def Bound (D : Components h) (b : Constraints) (r s t : ℝ)
    (A : h.model.Definable) : Prop :=
  ∀ (gs : List LocalPerm) (_ : 0 < gs.length) {μ : Type} [Fintype μ] (a : μ → h.model.steps)
    {ι : Type} [Fintype ι] (v : Matrix ι ((copies h A gs).ι ⊕ μ) (𝓞 ℚ))
    (n : ℕ) (d : ι → ℕ), (∀ i, d i ≤ n) →
    let B := (copies h A gs).directSum (box a)
    ∀ᶠ P in atTop, b r s t gs.length (Fintype.card μ)
      (fun i => Tensor.mass ((v i) ∘ Sum.inl)) (fun i => Tensor.mass ((v i) ∘ Sum.inr))
      (D.scale0 P B n v d) (D.scaleC P B n v d) (D.scale1 P B n v d)

theorem upper {D : Components h} {r s t : ℝ} {b : Constraints} {A : h.model.Definable}
    (mix : Decomposes h D t) (bd : Bound h D b r s t A)
    (y : ℝ) (row : ∀ {ι : Type} [Fintype ι] {n k z u v : ℝ} {x w : ι → ℝ},
      (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ w i) → b r s t n k x w z u v →
        Threshold.α*z+Threshold.γ t*u+t*v ≤ n*y+k*Real.log 2+Threshold.cap x w) :
    minimum h A ≤ y := by
  apply hadamard_upper
  intro gs hg μ _ a ι _ v n d good
  let B := (copies h A gs).directSum (box a)
  let x (i : ι) := Tensor.mass ((v i) ∘ Sum.inl)
  let w (i : ι) := Tensor.mass ((v i) ∘ Sum.inr)
  have e : Threshold.cap x w = v.hadamardSize := by
    unfold Threshold.cap Matrix.hadamardSize
    apply Finset.sum_congr rfl
    intro i _
    have eq : Tensor.mass (v i) = x i + w i := by
      simp only [Tensor.mass,Fintype.sum_sum_type,x,w,Function.comp_apply]
    rw [eq];congr 1;ring
  filter_upwards [bd gs hg a v n d good] with P hP
  change defect h P B n v d ≤ _
  rw [mix P B n v d good,←e]
  exact row (x:=x) (w:=w) (fun _ => Tensor.mass_nonneg) (fun _ => Tensor.mass_nonneg) hP

theorem nonadditivity {r s : ℝ} (rp : 0 < r) (sp : 0 < s) (big : 108 ≤ -Real.log r)
    (ratio : s ≤ r ^ ((21:ℝ)/5)) (U V : h.model.steps)
    (tab : LatticeTable h U V (Threshold.L (Threshold.t0 r)) (Threshold.dim r s (Threshold.t0 r)))
    (D : Components h) (mix : Decomposes h D (Threshold.t0 r))
    (left : Bound h D (@Threshold.componentA) r s (Threshold.t0 r) (graph h 2 U))
    (right : Bound h D (@Threshold.componentB) r s (Threshold.t0 r)
      (graph h (Threshold.L (Threshold.t0 r)) V)) :
    minimum h (graph h 2 U) + minimum h (graph h (Threshold.L (Threshold.t0 r)) V)
      < minimum h (pair h U V (Threshold.L (Threshold.t0 r))) := by
  obtain ⟨p,q⟩ := Threshold.small rp big
  have g : 0 ≤ Threshold.γ (Threshold.t0 r) := by unfold Threshold.γ Threshold.α;linarith
  have r1 : r < 1 := (Real.log_neg_iff rp).mp (by linarith)
  have s1 := ratio.trans (Real.rpow_le_self_of_le_one rp.le r1.le (by norm_num))
  have d : 0 < Threshold.dim r s (Threshold.t0 r) :=
    add_pos_of_nonneg_of_pos (mul_nonneg g sp.le) (mul_pos p rp)
  have less : Threshold.dim r s (Threshold.t0 r) < 1 := by
    unfold Threshold.dim
    have w := mul_le_mul_of_nonneg_left s1 g
    unfold Threshold.γ Threshold.α at *
    linarith
  have l : 0 < Threshold.L (Threshold.t0 r) :=
    Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (Threshold.floor_spec p q).1)
  have m := graph_lower h tab d less l
  have a := upper h mix left (Threshold.Amax r s (Threshold.t0 r)) (fun x y z => Threshold.joinA p q x y z)
  have b := upper h mix right (Threshold.Bmax r s (Threshold.t0 r)) (fun x y z => Threshold.joinB p q x y z)
  have sharp := Threshold.sharpened_108 rp sp big ratio less
  unfold Threshold.Amax at a
  unfold Threshold.Bmax at b
  linarith only [m,a,b,sharp]

end Note.Graph
