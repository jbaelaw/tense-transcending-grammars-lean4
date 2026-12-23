module
public import Note.Gaussian
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Discrete Gaussian Matrix Finset
open scoped NNReal NumberField.House
namespace Note.GaussianData
variable {O : Type} [CommRing O] {t : ℝ}
open Threshold (α γ)
theorem mix_const (t x : ℝ) : mix t x x x = x := by unfold mix γ;ring
theorem mix_add (t a b d x y z : ℝ) :
    mix t (a+x) (b+y) (d+z) = mix t a b d + mix t x y z := by unfold mix;ring
theorem mix_mul (t a b d x : ℝ) :
    mix t (x*a) (x*b) (x*d) = x*mix t a b d := by unfold mix;ring
theorem mix_mono (p : 0 ≤ t) (q : t ≤ 1/100)
    {a b d x y z : ℝ} (h : a ≤ x) (k : b ≤ y) (l : d ≤ z) : mix t a b d ≤ mix t x y z := by
  have u : 0 ≤ γ t := by unfold γ α;linarith
  unfold mix
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h (by unfold α;norm_num))
    (mul_le_mul_of_nonneg_left k u)) (mul_le_mul_of_nonneg_left l p)

theorem scale_mono (z : ℝ≥0) : Monotone (scale z) := by
  intro a b h
  exact ⟨congrArg (z • ·) (show a.1=b.1 from h.1),h.2⟩

theorem scale_elim {ι κ : Type} (z) (a : ι → Label) (b : κ → Label) :
    scale z ∘ Sum.elim a b = Sum.elim (scale z ∘ a) (scale z ∘ b) := by
  funext i;cases i <;> rfl

abbrev coeff (z : ℝ≥0) (a : Vector × ℝ) := (z • a.1,a.2)

theorem transform {ι : Type} (z) (g : ι → LocalPerm) (a : ι → Vector × ℝ) :
    scale z ∘ frames g a = frames g (coeff z ∘ a) := by
  funext i
  exact Prod.ext (PartitionProfile.nnreal_smul_smul_ofCoeffs z _ _) rfl

def dilate (J : ConvexLogVolume O) (z : ℝ≥0) : ConvexLogVolume O where
  vol {_ _} [_] [_] v p := J.vol v (scale z ∘ p)
  mul_mul_le {_ _ _ _} [_] [_] [_] [_] l {_} θ {_ _} h e a b := J.mul_mul_le l θ (fun i j u => scale_mono z (h i j u)) e a b
  add_le {_ _ _ _} [_] [_] [_] [_] {_} u {_} a b h k := by rw [scale_elim];exact J.add_le u _ _ h k
  fromBlocks_eq a b := by rw [scale_elim];exact J.fromBlocks_eq _ _
  one p := J.one _
  invariant g {_ _} [_] [_] {_} hv p := by
    rw [show scale z ∘ (g • p) = g • (scale z ∘ p) from
      funext fun i => Prod.ext (smul_comm g z (p i).1).symm rfl]
    exact J.invariant g hv _
  convexOn := by
    intro ρ κ _ _ v hv g
    refine ⟨convex_univ,?_⟩
    intro a _ b _ x y hx hy he
    have k := (J.convexOn hv g).2 (Set.mem_univ (coeff z ∘ a)) (Set.mem_univ (coeff z ∘ b)) hx hy he
    have e : coeff z ∘ (x • a + y • b) = x • (coeff z ∘ a) + y • (coeff z ∘ b) := by
      funext i
      apply Prod.ext
      · change z • (x • (a i).1 + y • (b i).1) = x • z • (a i).1 + y • z • (b i).1
        rw [smul_add,smul_comm z x,smul_comm z y]
      · rfl
    simpa only [transform,e] using k

def blend (p : 0 ≤ t) (q : t ≤ 1/100) (A B D : ConvexLogVolume O) :
    ConvexLogVolume O where
  vol {_ _} [_] [_] v a := mix t (A.vol v a) (B.vol v a) (D.vol v a)
  mul_mul_le {_ _ _ _} [_] [_] [_] [_] l {_} θ {_ _} h e u w := mix_mono p q
    (A.mul_mul_le l θ h e u w) (B.mul_mul_le l θ h e u w) (D.mul_mul_le l θ h e u w)
  add_le {_ _ _ _} [_] [_] [_] [_] {_} v {_} a b h k := by
    rw [←mix_add]
    exact mix_mono p q (A.add_le v a b h k) (B.add_le v a b h k) (D.add_le v a b h k)
  fromBlocks_eq a b := by rw [A.fromBlocks_eq,B.fromBlocks_eq,D.fromBlocks_eq,mix_add]
  one a := by rw [A.one,B.one,D.one,mix_const]
  invariant g {_ _} [_] [_] {_} hv a := by rw [A.invariant g hv,B.invariant g hv,D.invariant g hv]
  convexOn := by
    intro ρ κ _ _ v hv g
    refine ⟨convex_univ,?_⟩
    intro a ha b hb x y hx hy he
    have k := mix_mono p q ((A.convexOn hv g).2 ha hb hx hy he)
      ((B.convexOn hv g).2 ha hb hx hy he) ((D.convexOn hv g).2 ha hb hx hy he)
    simpa only [smul_eq_mul,mix_add,mix_mul] using k

def mixedVol (p : 0 ≤ t) (q : t ≤ 1/100) (J : ConvexLogVolume O) :=
  blend p q (dilate J 0) (dilate J c) J

theorem scale_fixed {ι : Type} (z) (p : ι → Label) (h : ∀ i, (p i).1=0) :
    scale z ∘ p = p := by
  funext i
  exact Prod.ext (by simp [scale,h i]) rfl

theorem local_order (p : 0 ≤ t) (q : t ≤ 1/100) {J : ConvexLogVolume O}
    {a : O} {e : ℝ} (h : J.HasOrderGE a e) : (mixedVol p q J).HasOrderGE a e := by
  let u : Unit ⊕ Unit → Label := Sum.elim 0 (fun _ => (0,-e))
  let w : Unit → Label := fun _ => (0,-e)
  let v := (a • 1 : Matrix Unit Unit O).bordered
  have r (z) : scale z ∘ u = u := scale_fixed z u (by intro i;cases i <;> rfl)
  have s (z) : scale z ∘ w = w := scale_fixed z w (fun _ => rfl)
  change mix t (J.vol v (scale 0 ∘ u)) (J.vol v (scale c ∘ u)) (J.vol v u) =
    mix t (J.vol (1 : Matrix Unit Unit O) (scale 0 ∘ w)) (J.vol (1 : Matrix Unit Unit O) (scale c ∘ w)) (J.vol (1 : Matrix Unit Unit O) w)
  change J.vol v u = J.vol (1 : Matrix Unit Unit O) w at h
  rw [r,r,s,s,h]

end Note.GaussianData
