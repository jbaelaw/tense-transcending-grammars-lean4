import Mathlib
import Note.Applications
import Note.Statement
import TTG.Adelic

/-! # TTG §4 and §5, v4
The numerical correction, the full classical lattice identity, and the
finite local quotient calculations are proved in the same project. -/

/-! ### Volume -/
/-! §4.1. The covolume identity in Euclidean spaces, with the image
and kernel lattices derived from the given integral map. -/
noncomputable section
open scoped RealInnerProductSpace InnerProductSpace Classical
open Module MeasureTheory Submodule LinearMap
namespace Note.Schmidt
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable (T : E →ₗ[ℝ] F) (L : Submodule ℤ E)

abbrev integralKernel := L.comap (T.ker.subtype.restrictScalars ℤ)
abbrev integralImage := L.map (T.restrictScalars ℤ)

def restriction : L →ₗ[ℤ] integralImage T L :=
  ((T.restrictScalars ℤ).comp L.subtype).codRestrict _ (fun z => ⟨z,z.property,rfl⟩)

def includeKer : integralKernel T L →ₗ[ℤ] L :=
  ((T.ker.subtype.restrictScalars ℤ).comp (integralKernel T L).subtype).codRestrict _
    (fun z => z.property)

omit [FiniteDimensional ℝ E] in
theorem splitLattice [DiscreteTopology (integralImage T L)] :
    ∃ e : (integralKernel T L × integralImage T L) ≃ₗ[ℤ] L,
      (∀ z, e (z,0) = includeKer T L z) ∧
      (∀ w, T (e (0,w)) = w.val) := by
  let p := restriction T L
  have sur : Function.Surjective p := by
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  obtain ⟨s,inv⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have right (y) : T (s y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun inv y)
  let d := (includeKer T L).coprod s
  have eq (z : integralKernel T L × integralImage T L) :
      (d z : E) = (z.1.val : E) + (s z.2 : E) := rfl
  have inj : Function.Injective d := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    have zero : (x.val : E) + (s y : E) = 0 := congrArg Subtype.val h
    have z : y.val = 0 := by
      have v := congrArg T zero
      rwa [map_add,LinearMap.mem_ker.mp x.val.property,zero_add,right,map_zero] at v
    have zy : y=0 := Subtype.ext z
    subst y
    have zx : x=0 := Subtype.ext (Subtype.ext (by simpa using zero))
    exact Prod.ext zx rfl
  have onto : Function.Surjective d := by
    intro x
    let y := p x
    have k : (x:E) - (s y:E) ∈ T.ker := by
      rw [LinearMap.mem_ker,map_sub,right];exact sub_self _
    let z : T.ker := ⟨_,k⟩
    have memz : z ∈ integralKernel T L := L.sub_mem x.property (s y).property
    refine ⟨(⟨z,memz⟩,y),Subtype.ext ?_⟩
    exact sub_add_cancel _ _
  refine ⟨LinearEquiv.ofBijective d ⟨inj,onto⟩,?_,?_⟩
  · intro z
    change includeKer T L z + s 0 = _
    rw [map_zero,add_zero]
  · intro w
    change T ((d (0,w)):E) = _
    rw [eq]
    change T (0+(s w:E)) = _
    rw [zero_add,right]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem fullImage (sur : Function.Surjective T) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology (integralImage T L)] : IsZLattice ℝ (integralImage T L) where
  span_top := by
    change Submodule.span ℝ (T '' (L:Set E)) = ⊤
    rw [←Submodule.map_span,IsZLattice.span_top,Submodule.map_top,LinearMap.range_eq_top.mpr sur]

theorem fullKernel (sur : Function.Surjective T) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology (integralImage T L)] [DiscreteTopology (integralKernel T L)] :
    IsZLattice ℝ (integralKernel T L) where
  span_top := by
    let _ := fullImage T L sur
    obtain ⟨e,_,_⟩ := splitLattice T L
    have hr := e.finrank_eq
    rw [Module.finrank_prod,ZLattice.rank ℝ L,ZLattice.rank ℝ (integralImage T L)] at hr
    have he := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top] at he
    apply Submodule.eq_top_of_finrank_eq
    let K := integralKernel T L
    have hw : DiscreteTopology (Submodule.span ℤ (K:Set T.ker)) := by
      rw [Submodule.span_eq];infer_instance
    have g := Real.finrank_eq_int_finrank_of_discrete hw
    rw [Set.finrank,Set.finrank,Submodule.span_eq] at g
    exact g.trans (show finrank ℤ (integralKernel T L) = finrank ℝ T.ker by omega)

theorem orthonormal_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L] [IsZLattice ℝ L]
    (u : OrthonormalBasis ι ℝ E) (b : Basis ι ℤ L) :
    ZLattice.covolume L volume = |(u.toBasis.toMatrix (Subtype.val ∘ b)).det| := by
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b u.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _),Basis.det_apply]
  simp [Measure.real,OrthonormalBasis.volume_parallelepiped]

def completeFrame {I J : Type*} [Fintype I] [Fintype J]
    (K : Submodule ℝ E) (u : OrthonormalBasis I ℝ K) (v : OrthonormalBasis J ℝ Kᗮ) :
    OrthonormalBasis (I ⊕ J) ℝ E :=
  (u.prod v).map K.orthogonalDecomposition.symm

theorem splitFrame {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (K : Submodule ℝ E) (u : OrthonormalBasis I ℝ K) (v : OrthonormalBasis J ℝ Kᗮ)
    (b : I → K) (w : J → E) :
    let t := completeFrame K u v
    let r := (u.toBasis.toMatrix b)
    let s := (v.toBasis.toMatrix (Kᗮ.orthogonalProjectionOnto ∘ w))
    let z := Sum.elim (Subtype.val ∘ b) w
    (t.toBasis.toMatrix z).det = r.det * s.det := by
  classical
  let t := completeFrame K u v
  have left (x : E) (i : I) :
      t.toBasis.repr x (.inl i) = u.toBasis.repr (K.orthogonalProjectionOnto x) i := by
    simp only [OrthonormalBasis.coe_toBasis_repr_apply,t,completeFrame,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.map_apply]
    simp
  have right (x : E) (j : J) :
      t.toBasis.repr x (.inr j) = v.toBasis.repr (Kᗮ.orthogonalProjectionOnto x) j := by
    simp only [OrthonormalBasis.coe_toBasis_repr_apply,t,completeFrame,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.map_apply]
    simp
  have form : t.toBasis.toMatrix (Sum.elim (Subtype.val ∘ b) w) =
      Matrix.fromBlocks (u.toBasis.toMatrix b) (u.toBasis.toMatrix (K.orthogonalProjectionOnto ∘ w))
        0 (v.toBasis.toMatrix (Kᗮ.orthogonalProjectionOnto ∘ w)) := by
    ext (i|i) (j|j)
    · simp [Basis.toMatrix_apply,left]
    · simp [Basis.toMatrix_apply,left]
    · have zero : Kᗮ.orthogonalProjectionOnto (b j) = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
          (by rw [Submodule.orthogonal_orthogonal];exact (b j).property)
      simp [Basis.toMatrix_apply,right,zero]
    · simp [Basis.toMatrix_apply,right]
  dsimp only
  rw [form,Matrix.det_fromBlocks_zero₂₁]
end Note.Schmidt
end

/-! ### Factor -/
noncomputable section
open scoped RealInnerProductSpace InnerProductSpace Classical
open Module MeasureTheory Submodule LinearMap
namespace Note.Schmidt
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev reduced (T : E →ₗ[ℝ] F) := T.domRestrict T.kerᗮ

theorem reduced_injective (T : E →ₗ[ℝ] F) : Function.Injective (reduced T) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v h
  apply Subtype.ext
  have a : (v:E) ∈ T.ker := h
  exact (Submodule.disjoint_def.mp T.ker.orthogonal_disjoint) _ a v.property

theorem transformed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : OrthonormalBasis ι ℝ E) (w : OrthonormalBasis ι ℝ F)
    (f : E →ₗ[ℝ] F) (y : ι → E) :
    (w.toBasis.toMatrix (f ∘ y)) =
      (f.toMatrix v.toBasis w.toBasis) * (v.toBasis.toMatrix y) := by
  ext i j
  rw [Basis.toMatrix_apply, Function.comp_apply, Matrix.mul_apply]
  simp only [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
  let φ : E →ₗ[ℝ] ℝ := (w.toBasis.coord i).comp f
  change φ (y j) = ∑ k, φ (v.toBasis k) * (v.toBasis.repr (y j)) k
  have h := congrArg φ (v.toBasis.sum_repr (y j))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [←h]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable (T : E →ₗ[ℝ] F)

omit [FiniteDimensional ℝ F] in
theorem reduce_projection (z : E) : reduced T (T.kerᗮ.orthogonalProjectionOnto z) = T z := by
  change T (T.kerᗮ.orthogonalProjectionOnto z : E) = T z
  rw [Submodule.orthogonalProjectionOnto_orthogonal]
  change T (z-T.ker.starProjection z) = T z
  have z0 : T (T.ker.starProjection z) = 0 := by
    rw [T.ker.starProjection_apply]
    exact (T.ker.orthogonalProjectionOnto z).property
  rw [map_sub,z0,sub_zero]

/-- Jacobian of the induced isomorphism from the orthogonal complement of
the kernel to the target. Its entire singular spectrum is positive. -/
def jac (T : E →ₗ[ℝ] F) : ℝ :=
  ∏ i ∈ Finset.range (finrank ℝ T.kerᗮ), (reduced T).singularValues i

theorem jac_eq : jac T = (reduced T).normDet := (LinearMap.normDet_eq_prod_singularValues _).symm

theorem jac_pos : 0 < jac T := by
  rw [jac_eq]
  exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm (by
    rw [ne_eq,LinearMap.normDet_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot]
    exact reduced_injective T))

theorem reduced_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : OrthonormalBasis ι ℝ T.kerᗮ) (v : OrthonormalBasis ι ℝ F) (z : ι → E) :
    |(v.toBasis.toMatrix (T ∘ z)).det| =
      jac T * |(u.toBasis.toMatrix (T.kerᗮ.orthogonalProjectionOnto ∘ z)).det| := by
  rw [show T ∘ z = reduced T ∘ (T.kerᗮ.orthogonalProjectionOnto ∘ z) from
    funext (fun j => (reduce_projection T _).symm), transformed u v,Matrix.det_mul,abs_mul,
    jac_eq,LinearMap.normDet_eq_norm_det_toMatrix _ u v,Real.norm_eq_abs]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

omit [MeasurableSpace E] [BorelSpace E] in
def latticeBasis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Basis (Fin (finrank ℝ E)) ℤ L :=
  (Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq
    (by rw [←finrank_eq_card_chooseBasisIndex,ZLattice.rank ℝ L,Fintype.card_fin]))

theorem volume_factor (sur : Function.Surjective T)
    [DiscreteTopology (integralKernel T L)] [DiscreteTopology (integralImage T L)] :
    ZLattice.covolume L volume * jac T =
      ZLattice.covolume (integralKernel T L) volume *
      ZLattice.covolume (integralImage T L) volume := by
  let _ := fullImage T L sur
  let _ := fullKernel T L sur
  have dims : finrank ℝ T.kerᗮ = finrank ℝ F := by
    have a := T.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr sur,finrank_top] at a
    have b := T.ker.finrank_add_finrank_orthogonal
    omega
  let u := stdOrthonormalBasis ℝ T.ker
  let v := (stdOrthonormalBasis ℝ T.kerᗮ).reindex (finCongr dims)
  let w := stdOrthonormalBasis ℝ F
  let b := latticeBasis (integralKernel T L)
  let c := latticeBasis (integralImage T L)
  obtain ⟨e,hk,hi⟩ := splitLattice T L
  let a := (b.prod c).map e
  let z : Fin (finrank ℝ F) → E := fun j => e (0,c j)
  have eq : (Subtype.val ∘ a) = Sum.elim (Subtype.val ∘ (Subtype.val ∘ b)) z := by
    funext j
    cases j with
    | inl i =>
      change ((e ((b.prod c) (Sum.inl i))) : E) = _
      rw [Basis.prod_apply]
      exact congrArg Subtype.val (hk (b i))
    | inr j =>
      change ((e ((b.prod c) (Sum.inr j))) : E) = _
      rw [Basis.prod_apply];rfl
  have yz : Subtype.val ∘ c = T ∘ z := funext (fun j => (hi (c j)).symm)
  rw [orthonormal_volume L (completeFrame T.ker u v) a,eq,
      orthonormal_volume (integralKernel T L) u b,orthonormal_volume (integralImage T L) w c,yz,
      reduced_volume T v w z,splitFrame,abs_mul]
  ring
end Note.Schmidt
end

/-! ### Jac -/
noncomputable section
open scoped RealInnerProductSpace InnerProductSpace Classical
open Module MeasureTheory Submodule LinearMap
namespace Note.Schmidt
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable (T : E →ₗ[ℝ] F)

def positiveProduct := ∏ i ∈ T.singularValues.support, T.singularValues i

/-- Retain precisely the eigenvectors with nonzero singular value.
No division by a singular value occurs in the rank-zero case. -/
theorem jac_nonzero_product : jac T = positiveProduct T := by
  let n := finrank ℝ T.range
  let j : Fin n → Fin (finrank ℝ E) := Fin.castLE T.finrank_range_le
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have eq (i : Fin n) : adjoint T (T (b (j i))) =
      (T.singularValues i.val ^ 2) • b (j i) := by
    have h := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl (j i)
    rw [←T.sq_singularValues_fin rfl (j i)] at h
    simp only [RCLike.ofReal_real_eq_id,id_eq,LinearMap.comp_apply] at h
    exact h
  have mem (i : Fin n) : b (j i) ∈ T.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have e := T.adjoint_inner_right z (T (b (j i)))
    rw [eq,real_inner_smul_right,mem_ker.mp hz,inner_zero_left] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _
      ((T.singularValues_pos_iff_lt_finrank_range).2 i.isLt).ne')
  let w : Fin n → T.kerᗮ := fun i => ⟨b (j i), mem i⟩
  have oj : Function.Injective j := Fin.castLE_injective _
  have ortho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i k
    change ⟪b (j i), b (j k)⟫ = _
    simp only [b.inner_eq_ite,oj.eq_iff]
  have sp : Submodule.span ℝ (Set.range w) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card ortho.linearIndependent,Fintype.card_fin]
    have a := T.ker.finrank_add_finrank_orthogonal
    have c := T.finrank_range_add_finrank_ker
    unfold n
    omega
  let u := OrthonormalBasis.mkOfOrthogonalEqBot ortho (by rw [sp,Submodule.top_orthogonal_eq_bot])
  have vec (i : Fin n) : (reduced T) (u i) = T (b (j i)) := by
    simp only [u,OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
    rfl
  have gram : Matrix.gram ℝ (fun i => reduced T (u i)) =
      Matrix.diagonal (fun i : Fin n => T.singularValues i ^ 2) := by
    ext i k
    rw [Matrix.gram_apply,Matrix.diagonal_apply,vec,vec,← T.adjoint_inner_left,eq,
      real_inner_smul_left,b.inner_eq_ite]
    simp only [oj.eq_iff]
    split <;> simp
  rw [jac_eq,positiveProduct,T.support_singularValues]
  apply (sq_eq_sq₀ (normDet_nonneg _) (Finset.prod_nonneg fun i _ => T.singularValues_nonneg i)).mp
  have hh := (reduced T).normDet_sq_eq_det_gram u
  rw [gram,Matrix.det_diagonal,Finset.prod_pow,Fin.prod_univ_eq_prod_range] at hh
  simpa only [RCLike.ofReal_real_eq_id,id_eq] using hh

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
def height (L : Submodule ℤ E) := Real.log (ZLattice.covolume L volume)

def index (L : Submodule ℤ E) (B : Submodule ℤ F) : ℝ :=
  Real.log ((integralImage T L).toAddSubgroup.relIndex B.toAddSubgroup : ℝ)

/-- Equation (Schmidt) for a map A → M(A) and the two full lattices.
The lattice in the kernel is literally the inverse image of L under inclusion.
The index is that of the integer image inside the target lattice. -/
theorem identity (L : Submodule ℤ E) (B : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology B] [IsZLattice ℝ B]
    (sur : Function.Surjective T) (maps : ∀ x ∈ L, T x ∈ B) :
    height (integralKernel T L) + index T L B + height B =
      height L + Real.log (positiveProduct T) := by
  have le : integralImage T L ≤ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact maps x hx
  let _ : DiscreteTopology (integralImage T L) :=
    DiscreteTopology.of_subset (s:=(B:Set F)) (t:=(integralImage T L:Set F)) inferInstance le
  let _ : DiscreteTopology (integralKernel T L) :=
    ZLattice.comap_discreteTopology ℝ L (e:=T.ker.subtype) T.ker.subtype.continuous_of_finiteDimensional
      T.ker.subtype_injective
  let _ := fullImage T L sur
  let _ := fullKernel T L sur
  have factor := volume_factor T L sur
  have r := ZLattice.covolume_div_covolume_eq_relIndex' _ _ le
  have e := congrArg Real.log factor
  rw [Real.log_mul (ZLattice.covolume_ne_zero _ _) (jac_pos T).ne',
    Real.log_mul (ZLattice.covolume_ne_zero _ _) (ZLattice.covolume_ne_zero _ _)] at e
  unfold height index
  rw [←r,Real.log_div (ZLattice.covolume_ne_zero _ _) (ZLattice.covolume_ne_zero _ _),
    ←jac_nonzero_product, e]
  ring
end Note.Schmidt
end

/-! ### Global -/

noncomputable section
open scoped Classical
namespace Note.Schmidt
open Module MeasureTheory

/- For an ordinary lattice inclusion H ≤ B the depth-n quotient of
the cokernel is (B/H) / p^n(B/H) = B / (H + p^n B). -/
def multiples (G : Type*) [AddCommGroup G] (p n : ℕ) : AddSubgroup G :=
  ((p^n) • (AddMonoidHom.id G)).range

theorem mem_multiples {G : Type*} [AddCommGroup G] (p n : ℕ) (x : G) :
    x ∈ multiples G p n ↔ ∃ y, p^n • y = x := by
  simp only [multiples,AddMonoidHom.mem_range,AddMonoidHom.nsmul_apply,AddMonoidHom.id_apply]

theorem truncation {B : Type*} [AddCommGroup B] (H : AddSubgroup B) (p n : ℕ) :
    Nonempty ((B ⧸ (H ⊔ multiples B p n)) ≃+
      ((B ⧸ H) ⧸ multiples (B ⧸ H) p n)) := by
  let g := (QuotientAddGroup.mk' (multiples (B ⧸ H) p n)).comp (QuotientAddGroup.mk' H)
  have sur : Function.Surjective g :=
    (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)
  have e : g.ker = H ⊔ multiples B p n := by
    ext x
    change ((x : B ⧸ H) : (B ⧸ H) ⧸ multiples (B ⧸ H) p n) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff,mem_multiples,AddSubgroup.mem_sup]
    constructor
    · rintro ⟨v,k⟩
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective H v
      have d : x - p^n • y ∈ H := by
        rw [←QuotientAddGroup.eq_zero_iff]
        change (QuotientAddGroup.mk' H) (x - p^n • y) = 0
        rw [map_sub,map_nsmul,k];exact sub_self _
      exact ⟨_,d,_,(mem_multiples _ _ _).mpr ⟨y,rfl⟩,sub_add_cancel _ _⟩
    · rintro ⟨u,hu,v,hv,rfl⟩
      obtain ⟨w,rfl⟩ := (mem_multiples p n v).mp hv
      refine ⟨QuotientAddGroup.mk' H w,?_⟩
      change _ = QuotientAddGroup.mk' H (u + p^n • w)
      rw [map_add,map_nsmul,show (QuotientAddGroup.mk' H) u = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr hu,zero_add]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq e.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g sur)⟩

variable (G : Type*) [AddCommGroup G] [Finite G]
def count (p n : ℕ) := Nat.card (G ⧸ multiples G p n)

theorem primary {p n : ℕ} (hp : p.Prime) : ∃ k, count G p n = p ^ k := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply IsAddPGroup.exists_card_eq
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  refine ⟨n,?_⟩
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ((mem_multiples _ _ _).mpr ⟨x,rfl⟩)

theorem depth_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (count G p n).factorization p ≤ (Nat.card G).factorization p := by
  obtain ⟨k,h⟩ := primary G (n:=n) hp
  have e := (multiples G p n).card_eq_card_quotient_mul_card_addSubgroup
  change Nat.card G = count G p n * _ at e
  rw [h] at e ⊢
  rw [hp.factorization_pow,Finsupp.single_eq_same]
  exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp ⟨_,e⟩

theorem full_depth {p : ℕ} (hp : p.Prime) {n : ℕ}
    (large : (Nat.card G).factorization p ≤ n) :
    (count G p n).factorization p = (Nat.card G).factorization p := by
  let S := multiples G p n
  have not_dvd : ¬p ∣ Nat.card S := by
    let _ : Fact p.Prime := ⟨hp⟩
    intro h
    obtain ⟨z,hz⟩ := exists_prime_addOrderOf_dvd_card' (G:=S) p h
    let d := (Nat.card G) / p ^ (Nat.card G).factorization p
    have kills : d • z = 0 := by
      apply Subtype.ext
      change d • (z:G) = (0:G)
      obtain ⟨w,hw⟩ := (mem_multiples p n (z:G)).mp z.property
      rw [←hw,smul_smul]
      apply (addOrderOf_dvd_iff_nsmul_eq_zero).mp
      apply (addOrderOf_dvd_natCard w).trans
      have : d * p ^ (Nat.card G).factorization p = Nat.card G := by
        rw [mul_comm];exact Nat.ordProj_mul_ordCompl_eq_self _ _
      exact this ▸ (mul_dvd_mul_left d (pow_dvd_pow p large))
    have dvd : p ∣ d := hz ▸ (addOrderOf_dvd_iff_nsmul_eq_zero).mpr kills
    exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp Nat.card_pos.ne')) dvd
  have e := S.card_eq_card_quotient_mul_card_addSubgroup
  conv_rhs => rw [e,Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd not_dvd,add_zero]
  rfl

def partialIndex (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ s, (count G p n).factorization p * Real.log p

def totals : Set ℝ :=
  {v | ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ ∃ n, partialIndex G s n = v}

theorem maximum_index : IsGreatest (totals G) (Real.log (Nat.card G)) := by
  have nz : Nat.card G ≠ 0 := Nat.card_pos.ne'
  let S := (Nat.card G).primeFactors
  have logsum : Real.log (Nat.card G) = ∑ p ∈ S,
      ((Nat.card G).factorization p:ℝ)*Real.log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization nz,Nat.cast_prod]
    rw [Real.log_prod]
    · simp [S,Real.log_pow]
    · intro p mem; exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors mem).ne_zero
  constructor
  · refine ⟨S,fun p h => Nat.prime_of_mem_primeFactors h,
      S.sup (fun p => (Nat.card G).factorization p),?_⟩
    rw [partialIndex,logsum]
    exact Finset.sum_congr rfl fun p hp => by
      rw [full_depth G (Nat.prime_of_mem_primeFactors hp)
        (Finset.le_sup (f:=fun p => (Nat.card G).factorization p) hp)]
  · rintro _ ⟨s,pr,n,rfl⟩
    rw [partialIndex,logsum]
    calc
      _ ≤ ∑ p ∈ s, ((Nat.card G).factorization p:ℝ)*Real.log p :=
        Finset.sum_le_sum fun p h => mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (depth_le G (pr p h) n)) (Real.log_natCast_nonneg p)
      _ = ∑ p ∈ s ∩ S, ((Nat.card G).factorization p:ℝ)*Real.log p := by
        symm
        refine Finset.sum_subset (Finset.inter_subset_left) ?_
        intro p h h'
        have no : ¬p ∣ Nat.card G := fun d =>
          h' (Finset.mem_inter.mpr ⟨h,Nat.mem_primeFactors.mpr ⟨pr p h,d,nz⟩⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd no]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
end Note.Schmidt
end

/-! ### Lattice -/

noncomputable section
open scoped RealInnerProductSpace InnerProductSpace Classical
open Module MeasureTheory Submodule LinearMap
namespace Note.Schmidt

/-- For the ordinary integral lattice, reduction at p^n. The logarithm
of the actual quotient cardinality already includes the log p weight. -/
def finiteValues {D : Type*} [AddCommGroup D] (H : AddSubgroup D) : Set ℝ :=
  {v | ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ ∃ n : ℕ,
    ∑ p ∈ s, Real.log (Nat.card (D ⧸ (H ⊔ multiples D p n))) = v}

theorem finiteValues_eq {D : Type*} [AddCommGroup D] (H : AddSubgroup D)
    [Finite (D ⧸ H)] : finiteValues H = totals (D ⧸ H) := by
  ext z
  unfold finiteValues totals
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun s => and_congr_right fun ok => exists_congr fun n => ?_
  apply iff_of_eq
  congr 1
  unfold partialIndex
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨e⟩ := truncation H p n
  rw [Nat.card_congr e.toEquiv]
  change Real.log ↑(count (D ⧸ H) p n) = _
  obtain ⟨k,h⟩ := primary (D ⧸ H) (n:=n) (ok p hp)
  rw [h,(ok p hp).factorization_pow,Finsupp.single_eq_same,Nat.cast_pow,Real.log_pow]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (T : E →ₗ[ℝ] F) (L : Submodule ℤ E) (B : Submodule ℤ F)
abbrev subgroup := (integralImage T L).toAddSubgroup.addSubgroupOf B.toAddSubgroup

def fullIndex : ℝ := sSup (finiteValues (subgroup T L B))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem full_index [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology B] [IsZLattice ℝ B]
    (sur : Function.Surjective T) (maps : ∀ x ∈ L, T x ∈ B) :
    IsGreatest (finiteValues (subgroup T L B)) (index T L B) := by
  have le : integralImage T L ≤ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact maps x hx
  let _ : DiscreteTopology (integralImage T L) :=
    DiscreteTopology.of_subset (s:=(B:Set F)) (t:=(integralImage T L:Set F)) inferInstance le
  let _ := fullImage T L sur
  have positive := div_pos (ZLattice.covolume_pos (integralImage T L) volume)
    (ZLattice.covolume_pos B volume)
  rw [ZLattice.covolume_div_covolume_eq_relIndex' _ _ le] at positive
  have fi : (subgroup T L B).FiniteIndex := AddSubgroup.finiteIndex_iff.mpr <|
    Nat.ne_of_gt (by exact_mod_cast positive)
  rw [finiteValues_eq]
  exact maximum_index _

def points (Z : Submodule ℤ E) (A : Submodule ℝ E) := ZLattice.comap ℝ Z A.subtype

instance points_discrete (Z : Submodule ℤ E) [DiscreteTopology Z] (A : Submodule ℝ E) :
    DiscreteTopology (points Z A) :=
  ZLattice.comap_discreteTopology ℝ Z A.subtype.continuous_of_finiteDimensional A.subtype_injective

omit [MeasurableSpace E] [BorelSpace E] in
theorem points_full {Z : Submodule ℤ E} [DiscreteTopology Z]
    {s : Set E} (h : s ⊆ Z) : IsZLattice ℝ (points Z (Submodule.span ℝ s)) :=
  ⟨eq_top_iff.mpr (Submodule.span_span_coe_preimage.symm.le.trans
    (Submodule.span_mono (Set.preimage_mono h)))⟩

def ontoImage (T : E →ₗ[ℝ] F) (A : Submodule ℝ E) : A →ₗ[ℝ] A.map T :=
  (T.comp A.subtype).codRestrict _ (fun z => ⟨z,z.property,rfl⟩)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
theorem onto (A : Submodule ℝ E) : Function.Surjective (ontoImage T A) := by
  rintro ⟨_,x,m,rfl⟩
  exact ⟨⟨x,m⟩,rfl⟩

def kerEquiv (A : Submodule ℝ E) : (ontoImage T A).ker ≃ₗᵢ[ℝ] ↥(A ⊓ T.ker) where
  toFun x := ⟨x.val,x.val.property,congrArg Subtype.val (show ontoImage T A x.val = 0 from x.property)⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,Subtype.ext x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem intersection_volume (A : Submodule ℝ E) [DiscreteTopology L]
    [IsZLattice ℝ (points L A)] [DiscreteTopology (integralImage (ontoImage T A) (points L A))] :
    height (integralKernel (ontoImage T A) (points L A)) = height (points L (A ⊓ T.ker)) := by
  let e := kerEquiv T A
  let D := integralKernel (ontoImage T A) (points L A)
  let _ : DiscreteTopology D := ZLattice.comap_discreteTopology ℝ (points L A)
    (e:=(ontoImage T A).ker.subtype) (ontoImage T A).ker.subtype.continuous_of_finiteDimensional
    (ontoImage T A).ker.subtype_injective
  let _ : IsZLattice ℝ D := fullKernel _ _ (onto T A)
  have hc := ZLattice.covolume_comap D volume volume
    (e:=e.symm.toContinuousLinearEquiv) e.symm.measurePreserving
  exact congrArg Real.log hc.symm

/-- Full covolume identity for an integral matrix and any rational
subspace, presented by integral generators s of its real span.
A zero-dimensional space and a map of rank zero are allowed. -/
theorem schmidt [DiscreteTopology L] [DiscreteTopology B] (s : Set E) (gen : s ⊆ L)
    (integral : ∀ x ∈ L, T x ∈ B) :
    let A := Submodule.span ℝ s
    let U := A ⊓ T.ker
    let C := A.map T
    let f := ontoImage T A
    height (points L U) + fullIndex f (points L A) (points B C) + height (points B C) =
      height (points L A) + Real.log (∏ i ∈ f.singularValues.support, f.singularValues i) := by
  intro A U C f
  let _ : IsZLattice ℝ (points L A) := points_full gen
  let _ : IsZLattice ℝ (points B C) := by
    have k : T '' s ⊆ (B:Set F) := by
      rintro _ ⟨x,hx,rfl⟩
      exact integral x (gen hx)
    unfold C A
    rw [Submodule.map_span]
    exact points_full k
  have map : ∀ x ∈ points L A, f x ∈ points B C := fun x h => integral x.val h
  have le : integralImage f (points L A) ≤ points B C := by
    rintro _ ⟨x,hx,rfl⟩
    exact map x hx
  let _ : DiscreteTopology (integralImage f (points L A)) :=
    DiscreteTopology.of_subset (s:=(points B C:Set C)) (t:=(integralImage f (points L A):Set C))
      (points_discrete B C) le
  have eq := identity f _ _ (onto T A) map
  rw [intersection_volume T L A,←(full_index f _ _ (onto T A) map).csSup_eq] at eq
  exact eq
end Note.Schmidt
end

/-! ### Rational -/
noncomputable section
open scoped Classical
open Module Submodule MeasureTheory
namespace Note.Schmidt
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
abbrev Euclid (ι : Type) := EuclideanSpace ℝ ι

def grid (ι : Type) [Fintype ι] := Submodule.span ℤ
  (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)
instance grid_discrete : DiscreteTopology (grid ι) := by
  unfold grid
  infer_instance

omit [DecidableEq ι] in
theorem grid_iff (x : Euclid ι) : x ∈ grid ι ↔ ∀ i, ∃ z : ℤ, (z:ℝ) = x i := by
  rw [grid,Module.Basis.mem_span_iff_repr_mem]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  rfl

def realPoint (x : ι → ℚ) : Euclid ι := WithLp.toLp 2 (fun i => (x i : ℝ))

def realSpan (A : Submodule ℚ (ι → ℚ)) :=
  Submodule.span ℝ (realPoint '' (A:Set (ι → ℚ)))

def generating (A : Submodule ℚ (ι → ℚ)) : Set (Euclid ι) :=
  (realPoint '' (A:Set (ι → ℚ))) ∩ (grid ι:Set (Euclid ι))

omit [DecidableEq ι] in
/-- Clear a common denominator for each vector. No rational-basis
or lattice-spanning premise is needed in the final theorem. -/
theorem integral_span (A : Submodule ℚ (ι → ℚ)) :
    realSpan A = Submodule.span ℝ (generating A) := by
  apply le_antisymm _ (Submodule.span_mono Set.inter_subset_left)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  let D := ∏ i, (x i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (x i).den_pos
  have e : (D:ℝ) • realPoint x = realPoint ((D:ℚ) • x) := by
    ext i
    simp [realPoint,Pi.smul_apply]
  apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R:=ℝ) |>.mpr hD.ne')).mp
  apply Submodule.subset_span
  refine ⟨⟨_,A.smul_mem (D:ℚ) hx,e.symm⟩, (grid_iff _).mpr ?_⟩
  intro i
  have dvd : (x i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨c,hc⟩ := dvd
  refine ⟨(c:ℤ)*(x i).num,?_⟩
  change _ = (D:ℝ)*(x i:ℝ)
  rw [hc, Rat.cast_def]
  push_cast
  have hn : ((x i).den:ℝ) ≠ 0 := by exact_mod_cast (x i).den_pos.ne'
  field_simp

def realMatrix (M : Matrix κ ι ℤ) : Euclid ι →ₗ[ℝ] Euclid κ :=
  Matrix.toEuclideanLin (M.map (fun z => (z:ℝ)))

omit [DecidableEq κ] in
theorem maps_grid (M : Matrix κ ι ℤ) (x : Euclid ι) (hx : x ∈ grid ι) :
    realMatrix M x ∈ grid κ := by
  choose z hz using (grid_iff x).mp hx
  apply (grid_iff _).mpr
  intro j
  refine ⟨∑ i, M j i * z i,?_⟩
  change _ = ∑ i, (M j i:ℝ) * x i
  simp [hz]

theorem integer_matrix (M : Matrix κ ι ℤ) (A : Submodule ℚ (ι → ℚ)) :
    let W := realSpan A
    let U := W ⊓ (realMatrix M).ker
    let C := W.map (realMatrix M)
    let f := ontoImage (realMatrix M) W
    height (points (grid ι) U) + fullIndex f (points (grid ι) W) (points (grid κ) C) +
    height (points (grid κ) C) = height (points (grid ι) W) +
    Real.log (∏ i ∈ f.singularValues.support, f.singularValues i) := by
  rw [integral_span]
  exact schmidt (realMatrix M) (grid ι) (grid κ) (generating A)
    Set.inter_subset_right (maps_grid M)
end Note.Schmidt
end

/-! ### Det -/
noncomputable section
open scoped BigOperators Classical RealInnerProductSpace InnerProductSpace Matrix
open Matrix Module MeasureTheory
namespace Note.DeterminantBounds
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem det_unit {B : Matrix I I ℝ} (h : B.PosSemidef) (bd : ∀ i, B i i ≤ 1) :
    B.det ≤ 1 := by
  let evs := h.isHermitian.eigenvalues
  have hi : ∑ i, evs i ≤ ∑ _i : I, (1:ℝ) := by
    have ht : B.trace = ∑ i, evs i := h.isHermitian.trace_eq_sum_eigenvalues
    rw [←ht]
    exact Finset.sum_le_sum fun i _ => bd i
  have hl : B.det = ∏ i, evs i := h.isHermitian.det_eq_prod_eigenvalues
  rw [hl]
  apply le_trans (b:=∏ i, Real.exp (evs i - 1))
  · exact Finset.prod_le_prod₀ (fun i _ => h.eigenvalues_nonneg i)
      (fun i _ => by simpa using Real.add_one_le_exp (evs i-1))
  · rw [←Real.exp_sum,Finset.sum_sub_distrib]
    exact (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hi))

theorem det_bound {B : Matrix I I ℝ} (h : B.PosSemidef) (d : I → ℝ)
    (pos : ∀ i, 0 < d i) (bd : ∀ i, B i i ≤ d i ^ 2) :
    B.det ≤ (∏ i, d i)^2 := by
  let D := Matrix.diagonal (fun i => (d i)⁻¹)
  have e := h.conjTranspose_mul_mul_same D
  have l : (Dᴴ * B * D).det ≤ 1 := by
    apply det_unit e
    intro i
    simp only [D,Matrix.diagonal_conjTranspose,star_trivial,Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    have hi := pos i
    field_simp
    nlinarith [bd i]
  rw [det_mul,det_mul,det_conjTranspose,star_trivial,show D.det = (∏ i, d i)⁻¹ by
    simp [D,det_diagonal,Finset.prod_inv_distrib]] at l
  have p := Finset.prod_pos (s:=Finset.univ) (fun i _ => pos i)
  field_simp at l
  nlinarith

theorem one_add_det {B : Matrix I I ℝ} (h : B.PosSemidef) :
    B.det ≤ (1+B).det := by
  let f := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) h.isHermitian.eigenvectorUnitary
  let v := h.isHermitian.eigenvalues
  have eq : B = f (Matrix.diagonal v) := h.isHermitian.spectral_theorem
  have detf (X) : (f X).det = X.det := by
    unfold f
    rw [Unitary.conjStarAlgAut_apply,Matrix.det_mul_comm,←mul_assoc]
    simp
  have e : (1:Matrix I I ℝ) + B = f (Matrix.diagonal (fun i => 1 + v i)) := by
    rw [eq,←Matrix.diagonal_add (fun _ : I => (1:ℝ)) v, Matrix.diagonal_one,map_add,map_one]
  rw [e,detf,eq,detf,det_diagonal,det_diagonal]
  exact Finset.prod_le_prod₀ (fun i _ => h.eigenvalues_nonneg i) (fun i _ => by linarith)

theorem rect (A : Matrix I J ℝ) (d : I → ℝ) (pos : ∀ i, 0 < d i)
    (bd : ∀ i, 1 + ∑ j, (A i j)^2 ≤ d i ^ 2) :
    (Aᴴ * A).det ≤ (∏ i, d i)^2 := by
  apply (one_add_det (Matrix.posSemidef_conjTranspose_mul_self A)).trans
  rw [Matrix.det_one_add_mul_comm]
  apply det_bound (Matrix.PosSemidef.one.add (Matrix.posSemidef_self_mul_conjTranspose A)) d pos
  intro i
  simpa [Matrix.mul_apply,pow_two] using bd i

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Fintype I] [DecidableEq I] in
theorem row_bound (T : H →ₗ[ℝ] EuclideanSpace ℝ I)
    (b : OrthonormalBasis J ℝ H) (i : I) (m : ℝ) (_mp : 0 ≤ m)
    (bound : ∀ x, |T x i| ≤ m * ‖x‖) :
    ∑ j, (T (b j) i)^2 ≤ m^2 := by
  let a := fun j => T (b j) i
  let z := ∑ j, a j • b j
  have value : T z i = ∑ j, (T (b j) i)^2 := by
    simp [z,map_sum,a,pow_two]
  have norm : ‖z‖^2 = ∑ j, (T (b j) i)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold z
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right, b.inner_eq_ite]
    simp [a,pow_two]
  have h := bound z
  rw [value,←norm,abs_of_nonneg (sq_nonneg _)] at h
  rw [←norm]
  nlinarith [norm_nonneg z]

theorem map_bound [FiniteDimensional ℝ H] (T : H →ₗ[ℝ] EuclideanSpace ℝ I)
    (m : I → ℝ) (mp : ∀ i, 0 ≤ m i) (bound : ∀ i x, |T x i| ≤ m i * ‖x‖) :
    T.normDet ≤ ∏ i, (1+m i) := by
  let b := stdOrthonormalBasis ℝ H
  let A : Matrix I (Fin (finrank ℝ H)) ℝ := Matrix.of fun i j => T (b j) i
  have hn : T.normDet ^ 2 = (Aᴴ*A).det := by
    have h := T.normDet_sq_eq_det_gram b
    rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun I ℝ)] at h
    simp only [EuclideanSpace.basisFun_repr] at h
    exact h
  apply (sq_le_sq₀ T.normDet_nonneg (Finset.prod_nonneg (fun i _ => by linarith [mp i]))).mp
  rw [hn]
  refine rect A _ (fun i => by linarith [mp i]) ?_
  intro i
  have h := row_bound T b i (m i) (mp i) (bound i)
  simp only [A,Matrix.of_apply]
  nlinarith [mp i]
end Note.DeterminantBounds
end

/-! ### Height -/

noncomputable section
open Module MeasureTheory Submodule LinearMap
open scoped Classical RealInnerProductSpace InnerProductSpace Matrix
namespace Note.Schmidt
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def rowMass (M : Matrix κ ι ℤ) (j : κ) : ℝ := ∑ i, |(M j i:ℝ)|
def matrixSize (M : Matrix κ ι ℤ) := ∑ j, Real.log (1 + rowMass M j)

omit [Fintype κ] [DecidableEq κ] in
theorem row_estimate (M : Matrix κ ι ℤ) (x : Euclid ι) (j : κ) :
    |realMatrix M x j| ≤ rowMass M j * ‖x‖ := by
  change |∑ i, (M j i:ℝ) * x i| ≤ _
  rw [rowMass,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (abs_nonneg _)

theorem singular_size (M : Matrix κ ι ℤ) (W : Submodule ℝ (Euclid ι)) :
    Real.log (positiveProduct (ontoImage (realMatrix M) W)) ≤ matrixSize M := by
  let f := ontoImage (realMatrix M) W
  let C := W.map (realMatrix M)
  let t := C.subtype.comp (reduced f)
  have m (j : κ) : 0 ≤ rowMass M j := by unfold rowMass; positivity
  have eq : (reduced f).normDet = t.normDet := by
    exact LinearMap.normDet_codRestrict (p:=C) (f:=t) (fun z => (reduced f z).property)
  have h : t.normDet ≤ ∏ j, (1 + rowMass M j) :=
    DeterminantBounds.map_bound t _ m (fun j x => row_estimate M (x.val:Euclid ι) j)
  rw [←jac_nonzero_product,matrixSize,←Real.log_prod (by
    intro j _;exact ne_of_gt (by linarith [m j]))]
  exact Real.log_le_log (jac_pos _) (by rw [jac_eq,eq]; exact h)

set_option maxHeartbeats 1200000 in
omit [DecidableEq ι] in
theorem grid_volume (C : Submodule ℝ (Euclid ι))
    [IsZLattice ℝ (points (grid ι) C)] :
    1 ≤ ZLattice.covolume (points (grid ι) C) volume := by
  let D := points (grid ι) C
  let b := latticeBasis D
  let u := stdOrthonormalBasis ℝ C
  let z := fun j => (b j).val
  have integer (j) : (z j : Euclid ι) ∈ grid ι := (b j).property
  choose a ha using fun j => (grid_iff (z j : Euclid ι)).mp (integer j)
  let G : Matrix (Fin (finrank ℝ C)) (Fin (finrank ℝ C)) ℤ :=
    Matrix.of fun i j => ∑ k, a i k * a j k
  have gram : G.map (fun x => (x:ℝ)) = Matrix.gram ℝ z := by
    ext i j
    rw [Matrix.gram_apply]
    change (↑(∑ k, a i k * a j k) : ℝ) = ⟪(z i : Euclid ι), (z j : Euclid ι)⟫
    rw [PiLp.inner_apply]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Int.cast_mul,ha,ha,Real.inner_apply,mul_comm]
  have gs : (G.det:ℝ) = (ZLattice.covolume D volume)^2 := by
    rw [Int.cast_det,gram,Matrix.gram_eq_conjTranspose_mul u,Matrix.det_mul,
        Matrix.det_conjTranspose,star_trivial,orthonormal_volume D u b,sq_abs,pow_two]
    rfl
  have positive := ZLattice.covolume_pos D volume
  have nz : (0:ℤ) < G.det := by
    exact_mod_cast (show (0:ℝ) < G.det by rw [gs];exact pow_pos positive _)
  have one : (1:ℝ) ≤ (G.det:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ G.det by omega)
  change 1 ≤ ZLattice.covolume D volume
  nlinarith

theorem classical_inequality (M : Matrix κ ι ℤ) (A : Submodule ℚ (ι → ℚ)) :
    let W := realSpan A
    let U := W ⊓ (realMatrix M).ker
    let C := W.map (realMatrix M)
    let f := ontoImage (realMatrix M) W
    ∀ v ∈ finiteValues (subgroup f (points (grid ι) W) (points (grid κ) C)),
      height (points (grid ι) U) + v ≤ height (points (grid ι) W) + matrixSize M := by
  intro W U C f v hv
  let _ : IsZLattice ℝ (points (grid ι) W) := by
    unfold W
    rw [integral_span]
    exact points_full (Set.inter_subset_right)
  let _ : IsZLattice ℝ (points (grid κ) C) := by
    unfold C W
    rw [integral_span,Submodule.map_span]
    apply points_full
    rintro _ ⟨x,hx,rfl⟩
    exact maps_grid M _ hx.2
  have h := full_index f (points (grid ι) W) (points (grid κ) C) (onto _ _)
    (fun x hx => maps_grid M _ hx)
  have lim : v ≤ fullIndex f (points (grid ι) W) (points (grid κ) C) :=
    le_csSup h.isLUB.bddAbove hv
  have pos : 0 ≤ height (points (grid κ) C) := Real.log_nonneg (grid_volume C)
  have bound := singular_size M W
  have eq : height (points (grid ι) U) + fullIndex f (points (grid ι) W) (points (grid κ) C) +
      height (points (grid κ) C) = height (points (grid ι) W) + Real.log (positiveProduct f) :=
    integer_matrix M A
  change Real.log (positiveProduct f) ≤ _ at bound
  linarith
end Note.Schmidt
end

/-! ### Local -/

/-! §4.2. The local index is a module length. Its information-theoretic
interpretation is deduced on the actual quotients by the two depth balls. -/
open Submodule LinearMap IsLocalRing
open scoped Classical
noncomputable section
namespace Note.LocalIndex
variable {R : Type*} [CommRing R] [IsLocalRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem card_step {U V : Submodule R M} (h : U ⋖ V) :
    Nat.card V = Nat.card (ResidueField R) * Nat.card U := by
  let f : U →ₗ[R] V := inclusion h.le
  have sm : IsSimpleModule R (V ⧸ f.range) := by
    rwa [range_inclusion, ← covBy_iff_quot_is_simple h.le]
  obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp sm
  rw [eq_maximalIdeal hI] at e
  have eq : Nat.card (V ⧸ f.range) = Nat.card (ResidueField R) := Nat.card_congr e.toEquiv
  have sub : Nat.card U = Nat.card f.range :=
    Nat.card_congr (LinearEquiv.ofInjective f (inclusion_injective _)).toEquiv
  rw [←eq,sub]
  exact f.range.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup

theorem length_card (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Finite M] :
    Nat.card M = Nat.card (ResidueField R) ^ (Module.length R M).toNat := by
  have fin : IsFiniteLength R M := isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance,inferInstance⟩
  obtain ⟨s,h0,h1⟩ := isFiniteLength_iff_exists_compositionSeries.mp fin
  rw [← Module.length_compositionSeries s h0 h1, ENat.toNat_natCast]
  have k (i : Fin (s.length+1)) : Nat.card (s i) = Nat.card (ResidueField R) ^ i.val := by
    induction i using Fin.induction with
    | zero => rw [← RelSeries.head,h0];simp
    | succ i ih => rw [card_step (s.step i),ih,Fin.val_succ,Fin.val_castSucc,pow_succ']
  have e := k (Fin.last s.length)
  rw [Fin.val_last,←RelSeries.last,h1] at e
  exact (Nat.card_congr (Submodule.topEquiv (R:=R) (M:=M)).toEquiv).symm.trans e

variable {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X →ₗ[R] Y) (U : Submodule R X) (V : Submodule R Y) (h : U ≤ V.comap f)

def residueMap (h : U ≤ V.comap f) : (X ⧸ U) →ₗ[R] (Y ⧸ V) := U.mapQ V f h

/-- The physical length is measured in Y/(M X + B), not introduced
as a logarithm of a cardinality. -/
def localLength (f : X →ₗ[R] Y) (V : Submodule R Y) :=
  (Module.length R (Y ⧸ (f.range ⊔ V))).toNat

def cokernelEquiv (h : U ≤ V.comap f) :
    (Y ⧸ (f.range ⊔ V)) ≃ₗ[R] ((Y ⧸ V) ⧸ (residueMap f U V h).range) := by
  let g := residueMap f U V h
  let p := g.range.mkQ.comp V.mkQ
  have sur : Function.Surjective p := g.range.mkQ_surjective.comp V.mkQ_surjective
  have e : f.range ⊔ V = p.ker := by
    ext y
    change y ∈ f.range ⊔ V ↔ g.range.mkQ (V.mkQ y) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
    constructor
    · intro k
      obtain ⟨z,⟨x,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp k
      refine ⟨U.mkQ x,?_⟩
      change V.mkQ (f x) = V.mkQ (f x + v)
      rw [map_add,show V.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero V).mpr hv,add_zero]
    · rintro ⟨z,k⟩
      obtain ⟨x,rfl⟩ := U.mkQ_surjective z
      have b : y - f x ∈ V := (Submodule.Quotient.eq V).mp k.symm
      exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,b,by abel⟩
  exact (Submodule.quotEquivOfEq _ _ e).trans (p.quotKerEquivOfSurjective sur)

include h in
theorem cardinal_index [Fintype (Y ⧸ V)] :
    Nat.card ((Y ⧸ V) ⧸ (residueMap f U V h).toAddMonoidHom.range) =
      Nat.card (ResidueField R) ^ localLength f V := by
  let e := cokernelEquiv f U V h
  let : Finite (Y ⧸ (f.range ⊔ V)) := Finite.of_injective e e.injective
  exact (Nat.card_congr e.toEquiv).symm.trans (length_card R _)

/-- X and Y are the local integral lattices, U and V the depth balls.
All four objects carry their actual module structures. -/
theorem information [Fintype (X ⧸ U)] [Fintype (Y ⧸ V)]
    (d D : ℕ) :
    (Real.log (Nat.card (ResidueField R)) / (D:ℝ)) * ((localLength f V:ℝ) / (d:ℝ)) =
      Note.Information.MI Note.Information.E
        (Note.Information.coupled (residueMap f U V h).toAddMonoidHom) / ((d:ℝ) * D) := by
  rw [Note.Information.abelian_mi,cardinal_index,Nat.cast_pow,Real.log_pow]
  ring
end Note.LocalIndex
end

/-! ### Rays -/

open Module Submodule IsLocalRing NumberField
open scoped Classical NumberField.House
noncomputable section
namespace Note.IntegralLine
/-- The integral points on the rational line, and projection to coordinate 1. -/
def ray (p r : ℕ) : Submodule ℚ (ℚ × ℚ) :=
  ℚ ∙ (((p:ℚ)^r), (1 : ℚ))
def lattice (p r : ℕ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {z | ((z.1:ℚ),(z.2:ℚ)) ∈ ray p r}
  zero_mem' := by simp;exact (ray p r).zero_mem
  add_mem' := by
    intro x y a b
    change ((x.1:ℚ),(x.2:ℚ)) ∈ ray p r at a
    change ((y.1:ℚ),(y.2:ℚ)) ∈ ray p r at b
    simpa using (ray p r).add_mem a b
  smul_mem' := by
    intro c x a
    change ((x.1:ℚ),(x.2:ℚ)) ∈ ray p r at a
    simpa [smul_eq_mul] using (ray p r).smul_mem (c:ℚ) a

theorem point (p r : ℕ) (z : ℤ × ℤ) :
    z ∈ lattice p r ↔ z.1 = z.2*(p:ℤ)^r := by
  change ((z.1:ℚ),(z.2:ℚ)) ∈ ray p r ↔ _
  rw [ray,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨q,h⟩
    have y : q=z.2 := by simpa using congrArg Prod.snd h
    have x : q*(p:ℚ)^r=z.1 := congrArg Prod.fst h
    rw [y] at x
    exact_mod_cast x.symm
  · intro h
    refine ⟨z.2,?_⟩
    ext <;> simp [h]

theorem image (p r : ℕ) :
    (lattice p r).map (LinearMap.fst ℤ ℤ ℤ) = Ideal.span {(p:ℤ)^r} := by
  ext x
  rw [Submodule.mem_map,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨z.2,((point p r z).mp h).trans (mul_comm _ _)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨((p:ℤ)^r*k,k),(point _ _ _).mpr (mul_comm _ _), rfl⟩

theorem ker (p r : ℕ) (hp : 0 < p) :
    ray p r ⊓ LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨h,k⟩
  obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp h
  change q*(p:ℚ)^r=0 at k
  have : q=0 := (mul_eq_zero.mp k).resolve_right (by positivity)
  simp [this]

def cut (p r n : ℕ) := (lattice p r).map (LinearMap.fst ℤ ℤ ℤ) ⊔ Ideal.span {(p:ℤ)^n}

theorem truncated_card (p r n : ℕ) : Nat.card (ℤ ⧸ cut p r n) = p ^ min r n := by
  have e : cut p r n = Ideal.span {(p:ℤ)^min r n} := by
    rw [cut,image]
    rcases le_total r n with h|h
    · rw [min_eq_left h,sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h))]
    · rw [min_eq_right h,sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h))]
  rw [e,Nat.card_congr (Int.quotientSpanEquivZMod _).toEquiv,Nat.card_zmod]
  simp

theorem local_depth (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (r n : ℕ) :
    Module.length R (R ⧸ ((maximalIdeal R)^r ⊔ (maximalIdeal R)^n)) = (min r n : ℕ) := by
  have e : (maximalIdeal R)^r ⊔ (maximalIdeal R)^n = (maximalIdeal R)^(min r n) := by
    rcases le_total r n with h|h
    · rw [min_eq_left h,sup_eq_left.mpr (Ideal.pow_le_pow_right h)]
    · rw [min_eq_right h,sup_eq_right.mpr (Ideal.pow_le_pow_right h)]
  rw [e,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

def projection : Matrix Unit Bool (𝓞 ℚ) := Matrix.of fun _ j => if j then 0 else 1

theorem size : projection.hadamardSize = Real.log 2 := by
  have u : NumberField.house (1:ℚ) = 1 := by simp [NumberField.house]
  have z : NumberField.house (0:ℚ) = 0 := by simp [NumberField.house]
  norm_num [Matrix.hadamardSize,Tensor.mass,projection,u,z]

theorem lower (p r n : ℕ) (_hp : p.Prime) (hr : r ≤ n) {a b : ℝ}
    (law : b + Real.log (Nat.card (ℤ ⧸ cut p r n)) ≤ a + projection.hadamardSize) :
    (r:ℝ) * Real.log p - Real.log 2 ≤ a - b := by
  rw [truncated_card,min_eq_left hr,Nat.cast_pow,Real.log_pow,size] at law
  linarith
end Note.IntegralLine
end

/-! ### Smith -/

/-! The ordinary two-dimensional lattice checks of §§4 and 5.
All logarithms below are natural. -/
open Module Matrix
open scoped Classical
noncomputable section
namespace Note.Smith
abbrev Pair := ℤ × ℤ

def rowOnGraphs (L x y : ℕ) : Pair →+ Pair where
  toFun z := ((2*(x:ℤ))*z.1, ((L:ℤ)*y)*z.2)
  map_zero' := by simp
  map_add' := by intro u v; simp [mul_add]

theorem graph_image (L x y : ℕ) (u v : ℤ) :
    rowOnGraphs L x y (u,v) = (x:ℤ) • (2*u, (0:ℤ)) + (y:ℤ) • ((0:ℤ), (L:ℤ)*v) := by
  ext <;> simp [rowOnGraphs] <;> ring

def residues (a b : ℕ) : Pair →+ (ZMod a × ZMod b) where
  toFun z := (z.1,z.2)
  map_zero' := by simp
  map_add' := by intro u v; simp

theorem quotient_card (L x y : ℕ) :
    Nat.card (Pair ⧸ (rowOnGraphs L x y).range) = (2*x)*(L*y) := by
  let a := 2*x
  let b := L*y
  let φ := residues a b
  have sur : Function.Surjective φ := by
    rintro ⟨p,q⟩
    exact ⟨(p.cast,q.cast),Prod.ext (ZMod.intCast_zmod_cast p) (ZMod.intCast_zmod_cast q)⟩
  have eq : (rowOnGraphs L x y).range = φ.ker := by
    ext ⟨u,v⟩
    change (∃ z : Pair, ((2*(x:ℤ))*z.1, ((L:ℤ)*y)*z.2)=(u,v)) ↔
      ((u : ZMod a), (v : ZMod b)) = (0,0)
    rw [Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [a,b,Nat.cast_mul,Nat.cast_ofNat]
    constructor
    · rintro ⟨⟨c,d⟩,e⟩
      exact ⟨⟨c,(congrArg Prod.fst e).symm⟩,⟨d,(congrArg Prod.snd e).symm⟩⟩
    · rintro ⟨⟨c,rfl⟩,⟨d,rfl⟩⟩
      exact ⟨(c,d),rfl⟩
  rw [eq,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ sur).toEquiv,
    Nat.card_prod,Nat.card_zmod,Nat.card_zmod]

/-- The elementary operations are certified by matrices of determinant 1.
Their diagonal entries have the required divisibility, including repeated factors. -/
theorem smith_two {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ V.det = 1 ∧
      U * !![(a:ℤ), 0; 0, (b:ℤ)] * V =
      !![(a.gcd b:ℤ), 0; 0, (a.lcm b:ℤ)] ∧ a.gcd b ∣ a.lcm b := by
  obtain ⟨m,hm⟩ := Nat.gcd_dvd_left a b
  obtain ⟨n,hn⟩ := Nat.gcd_dvd_right a b
  let g := a.gcd b
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have ge : 0 < (g:ℤ) := by exact_mod_cast gp
  have A : (a:ℤ) = g*m := by exact_mod_cast hm
  have B : (b:ℤ) = g*n := by exact_mod_cast hn
  let p := a.gcdA b
  let q := a.gcdB b
  have bez : (m:ℤ)*p + (n:ℤ)*q = 1 := by
    apply mul_left_cancel₀ ge.ne'
    rw [mul_add,←mul_assoc,←mul_assoc,←A,←B,mul_one]
    exact (Nat.gcd_eq_gcd_ab a b).symm
  have l : (a.lcm b:ℤ) = (g:ℤ)*m*n := by
    apply mul_left_cancel₀ ge.ne'
    have e : (g:ℤ)*(a.lcm b) = (a:ℤ)*b := by exact_mod_cast Nat.gcd_mul_lcm a b
    rw [e,A,B];ring
  refine ⟨!![p,q;-(n:ℤ),(m:ℤ)], !![(1:ℤ),-q*n;1,p*m], ?_,?_,?_,
    (Nat.gcd_dvd_right a b).trans (Nat.dvd_lcm_right a b)⟩
  · simp [Matrix.det_fin_two]; linear_combination bez
  · simp [Matrix.det_fin_two]; linear_combination bez
  · change _ = !![(g:ℤ),0;0,(a.lcm b:ℤ)]
    rw [l,A,B]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (g:ℤ)*bez | linear_combination (g:ℤ)*m*n*bez

theorem index_equality (L x y : ℕ) (lp : 0 < L) (xp : 0 < x) (yp : 0 < y) :
    let I := Nat.card (Pair ⧸ (rowOnGraphs L x y).range)
    Real.log I / 2 = (1-(1:ℝ)/2) * Real.log ((2:ℝ)*x) + 1/2 * Real.log ((L:ℝ)*y) ∧
    ∀ p : ℕ, I.factorization p = (2*x).factorization p + (L*y).factorization p := by
  dsimp only
  rw [quotient_card]
  constructor
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity)];ring
  · intro p
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    rfl

theorem examples :
    Nat.gcd (2*5) (3*4)=2 ∧ Nat.lcm (2*5) (3*4)=60 ∧
    Nat.gcd (2*6) (4*9)=12 ∧ Nat.lcm (2*6) (4*9)=36 ∧
    Nat.gcd (2*1) (7*1)=1 ∧ Nat.lcm (2*1) (7*1)=14 ∧
    Nat.gcd (2*10) (12*2)=4 ∧ Nat.lcm (2*10) (12*2)=120 := by decide

end Note.Smith
end

/-! ### Scope -/

/-! The order of the quantifiers in §5.5. No hypothesis on an arbitrary
source is silently replaced by a result about the rank-limit source. -/
noncomputable section
open Discrete Real
namespace Note.Revision
open GaussianData Note.Candidate

theorem positive_all {J : Family} (source : RankTail.FromRanks J)
    (ξ : Vector) (v : siteVariance ξ = 12) (a : ℝ) : 0 < prob J ξ a :=
  (RankTail.positive source ξ v (max 1 a) (lt_max_of_lt_left zero_lt_one)).trans_le
    (decreases J ξ (le_max_right 1 a))

/-- The same source works for all real levels, not only the cutoff sequence. -/
theorem source_and_levels :
    ∃ J : Family, RankTail.FromRanks J ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1/100 → LowerTail J t ∧ ∃ H, Mixed J H t) ∧
      ∀ ξ : Vector, siteVariance ξ = 12 →
        (∀ a : ℝ, 0 < prob J ξ a) ∧
        (∀ a : ℝ, Regular J ξ a → ∀ H : Family, Mixed J H (weight J ξ a) →
          Conclusion.Gap J ξ a H) ∧
        ∀ cutoff : ℝ, ∃ a > cutoff, Regular J ξ a ∧
          ∃ H : Family, Mixed J H (weight J ξ a) ∧ Conclusion.Gap J ξ a H := by
  obtain ⟨J,src,_,tail⟩ := RankTail.O3
  exact ⟨J,src,tail,fun ξ v => ⟨positive_all src ξ v,
    fun _ h _ m => Conclusion.at_level src v h m,Conclusion.from_ranks src v⟩⟩

/-- The conditional statement, for the specified family and specified level. -/
theorem specified_level (J : Family) (ξ : Vector) (data : Inputs J ξ)
    (a : ℝ) (reg : Regular J ξ a) (H : Family) (e : Mixed J H (weight J ξ a)) :
    Conclusion.Gap J ξ a H := by
  have r := data.positive a reg.1
  have s := data.positive (a/Tail.c) (div_pos reg.1 (by norm_num [Tail.c]))
  obtain ⟨D,m,x,y⟩ := data.components a reg H e
  obtain ⟨p,q⟩ := Threshold.small r reg.2.2.2.1
  exact Note.Graph.nonadditivity H r s reg.2.2.2.1 reg.2.2.2.2
    (left ξ H a) (right ξ H a) (data.lattice _ reg H e) D m
      (Note.Graph.chooseA r s p q x) (Note.Graph.chooseB r s p q y)

/-- Fixed-source quantification without the hypotheses is false. -/
theorem no_arbitrary_mixture :
    ¬∀ J : Family, ∀ ξ : Vector, siteVariance ξ = 12 →
       ∀ B : ℝ, ∀ a > B, Regular J ξ a → ∃ H : Family, Mixed J H (weight J ξ a) := by
  obtain ⟨J,ξ,v,_,_,_,h⟩ := Obstruction.regular_counterexample
  obtain ⟨a,ha,r,_,_,_,no⟩ := h 0
  exact fun all => no (all J ξ v 0 a ha r)

open Threshold
/-- The two explicit estimates, and the sign of the original one at 108. -/
theorem corrected_bounds {r s : ℝ} (rp : 0 < r) (sp : 0 < s)
    (h : 108 ≤ -log r) (ratio : s ≤ r ^ ((21:ℝ)/5)) (hd : dim r s (t0 r) < 1) :
    (-log r = 108 → 2*t0 r*r*log (L (t0 r)) - 2*E r s (t0 r) - ent (dim r s (t0 r)) < 0) ∧
    (118 ≤ -log r → 0 < 2*t0 r*r*log (L (t0 r)) - 2*E r s (t0 r) - ent (dim r s (t0 r))) ∧
    0 < 2*t0 r*r*log (L (t0 r)) - 2*(γ (t0 r)*col s + t0 r*col r) -
       ent (dim r s (t0 r)) :=
  ⟨fun h' => negative_108 rp h' sp ratio,fun h' => original_118 rp sp h' ratio hd,
    sharpened_108 rp sp h ratio hd⟩

/-- Why replacing max by 1+ fails. The difference has strictly positive derivative
in the first coordinate at the origin. -/
def surplus (t x : ℝ) :=
  α * log (1+C t*x) + γ t * log (1+x) + t * log (1 + x/(L t)) - log (1+x)

theorem surplus_derivative {t : ℝ} (tp : 0 < t) (sm : t ≤ 1/1000000) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (surplus t) d 0 := by
  obtain ⟨l,_,_⟩ := floor_spec tp sm
  obtain ⟨_,_,cl⟩ := scaleBounds tp sm
  have big : 1 < (L t:ℝ) := by
    have eq : (1:ℝ) / (2*ρ t) ≥ 2 := by
      unfold ρ α
      field_simp
      linarith
    exact_mod_cast (show 1 < L t from (Nat.le_floor eq : 2 ≤ L t))
  have pos : 0 < (L t:ℝ) := by linarith
  have s := log_lt_sub_one_of_pos (inv_pos.mpr pos) (ne_of_lt (inv_lt_one_of_one_lt₀ big))
  rw [log_inv] at s
  have w := log_le_sub_one_of_pos (exp_pos (t/α*log (L t)))
  change log (C t) ≤ C t - 1 at w
  have hh : 0 < α*C t + γ t + t*(1/(L t:ℝ)) - 1 := by
    have ap : 0 < α := by norm_num [α]
    unfold γ
    rw [one_div]
    linarith only [cl,mul_lt_mul_of_pos_left s tp,mul_le_mul_of_nonneg_left w ap.le]
  refine ⟨_,hh,?_⟩
  have d := hasDerivAt_id' (0:ℝ)
  have d1 := ((d.const_mul (C t)).const_add 1).log (by simp)
  have d2 := (d.const_add 1).log (by simp)
  have d3 := ((d.div_const (L t : ℝ)).const_add 1).log (by simp)
  unfold surplus
  simpa [Pi.add_def, Pi.sub_def] using (((d1.const_mul α).add (d2.const_mul (γ t))).add (d3.const_mul t)).sub d2
open Filter Topology in
theorem onePlus_fails {t : ℝ} (tp : 0 < t) (sm : t ≤ 1/1000000) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < surplus t x := by
  obtain ⟨d,p,h⟩ := surplus_derivative tp sm
  have e := (h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).eventually (lt_mem_nhds p)
  have z : surplus t 0 = 0 := by simp [surplus]
  filter_upwards [e,self_mem_nhdsWithin] with x hx pos
  have xp : 0 < x := pos
  change 0 < x⁻¹ • (surplus t (0+x) - surplus t 0) at hx
  rw [z,sub_zero,zero_add,smul_eq_mul] at hx
  exact pos_of_mul_pos_right hx (inv_pos.mpr xp).le
end Note.Revision
end

#check Note.Schmidt.splitLattice
#print axioms Note.Schmidt.splitLattice
#check Note.Schmidt.fullKernel
#print axioms Note.Schmidt.fullKernel
#check Note.Schmidt.volume_factor
#print axioms Note.Schmidt.volume_factor
#check Note.Schmidt.jac_nonzero_product
#print axioms Note.Schmidt.jac_nonzero_product
#check Note.Schmidt.identity
#print axioms Note.Schmidt.identity
#check Note.Schmidt.truncation
#print axioms Note.Schmidt.truncation
#check Note.Schmidt.maximum_index
#print axioms Note.Schmidt.maximum_index
#check Note.Schmidt.full_index
#print axioms Note.Schmidt.full_index
#check Note.Schmidt.intersection_volume
#print axioms Note.Schmidt.intersection_volume
#check Note.Schmidt.schmidt
#print axioms Note.Schmidt.schmidt
#check Note.Schmidt.integral_span
#print axioms Note.Schmidt.integral_span
#check Note.Schmidt.integer_matrix
#print axioms Note.Schmidt.integer_matrix
#check Note.DeterminantBounds.map_bound
#print axioms Note.DeterminantBounds.map_bound
#check Note.Schmidt.singular_size
#print axioms Note.Schmidt.singular_size
#check Note.Schmidt.grid_volume
#print axioms Note.Schmidt.grid_volume
#check Note.Schmidt.classical_inequality
#print axioms Note.Schmidt.classical_inequality
#check Note.LocalIndex.length_card
#print axioms Note.LocalIndex.length_card
#check Note.LocalIndex.cokernelEquiv
#print axioms Note.LocalIndex.cokernelEquiv
#check Note.LocalIndex.cardinal_index
#print axioms Note.LocalIndex.cardinal_index
#check Note.LocalIndex.information
#print axioms Note.LocalIndex.information
#check Note.IntegralLine.point
#print axioms Note.IntegralLine.point
#check Note.IntegralLine.image
#print axioms Note.IntegralLine.image
#check Note.IntegralLine.ker
#print axioms Note.IntegralLine.ker
#check Note.IntegralLine.truncated_card
#print axioms Note.IntegralLine.truncated_card
#check Note.IntegralLine.local_depth
#print axioms Note.IntegralLine.local_depth
#check Note.IntegralLine.size
#print axioms Note.IntegralLine.size
#check Note.IntegralLine.lower
#print axioms Note.IntegralLine.lower
#check Note.Smith.graph_image
#print axioms Note.Smith.graph_image
#check Note.Smith.quotient_card
#print axioms Note.Smith.quotient_card
#check Note.Smith.smith_two
#print axioms Note.Smith.smith_two
#check Note.Smith.index_equality
#print axioms Note.Smith.index_equality
#check Note.Smith.examples
#print axioms Note.Smith.examples
#check Note.Revision.positive_all
#print axioms Note.Revision.positive_all
#check Note.Revision.source_and_levels
#print axioms Note.Revision.source_and_levels
#check Note.Revision.specified_level
#print axioms Note.Revision.specified_level
#check Note.Revision.no_arbitrary_mixture
#print axioms Note.Revision.no_arbitrary_mixture
#check Note.Revision.corrected_bounds
#print axioms Note.Revision.corrected_bounds
#check Note.Revision.surplus_derivative
#print axioms Note.Revision.surplus_derivative
#check Note.Revision.onePlus_fails
#print axioms Note.Revision.onePlus_fails
