module
public import Mathlib

/- Derived from abc-lean 6b1a33c. Imports grouped and file scopes isolated.
   See LICENSE, NOTICE and the provenance manifest. -/

/- Original module Lib.Derivation.Basic -/
@[expose] public section

/-!
# Rules of calculus for a derivation

This file supplements Mathlib's rules for computing with a derivation `D` of a commutative
`R`-algebra `A` with values in an `A`-module `M`. All of them follow from Leibniz's rule, mostly by
induction. It also defines the Jacobian matrix along a family of derivations (`jacobian`).

The main formulas are Jacobi's formula for the derivative of a determinant (`apply_det`), the chain
rule `D (P x) = ∑ (∂ᵢ P) x • D (x i)` for a polynomial `P` (`map_aeval_eq_sum_pderiv`, a case of
`MvPolynomial.eq_sum_pderiv_smul`), and the rules for logarithmic derivatives.
A derivation of `A` maps `I ^ (n + 1)` into `I ^ n`
(`apply_mem_pow`), and it preserves a subalgebra if it maps generators into it
(`apply_mem_of_mem_adjoin`).
It restricts to such a subalgebra, and it acts on polynomials (`onCoeffs`) and power series through
their coefficients. The rules are used throughout the library, for instance for Taylor series,
Wronskians and differential ideals.
-/

open MvPolynomial

namespace Derivation

section Semiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The Jacobian matrix `(D_j fᵢ)` of the elements `fᵢ` along the derivations `D_j`. For polynomials
and `D = pderiv` it is `(∂fᵢ / ∂X_j)`. -/
def jacobian {ι κ : Type*} (D : κ → Derivation R A A) (f : ι → A) : Matrix ι κ A :=
  .of fun i j ↦ D j (f i)

@[simp] theorem jacobian_apply {ι κ : Type*} (D : κ → Derivation R A A) (f : ι → A) (i j) :
    jacobian D f i j = D j (f i) := rfl

/-- Leibniz's rule for a derivation applied to the entries of a product of matrices. -/
theorem matrix_map_mul {l m o : Type*} [Fintype m] (δ : Derivation R A A) (M : Matrix l m A)
    (N : Matrix m o A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j
  simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]

/-- Leibniz's rule for the product of a matrix and a vector. -/
theorem comp_mulVec {l m : Type*} [Fintype m] (δ : Derivation R A A)
    (M : Matrix l m A) (x : m → A) :
    δ ∘ M.mulVec x = (M.map δ).mulVec x + M.mulVec (δ ∘ x) :=
  congr(($(δ.matrix_map_mul M (.replicateCol Unit x))).col ())

/-- If a derivation maps `s` and the scalars `S` into an additive submonoid `N` that is stable under
multiplication by `S[s]`, then it maps all of `S[s]` into `N`. For `S = R` the scalars go to
zero. -/
theorem apply_mem_of_smul_mem [AddCommMonoid M] [Module A M] [Module R M] {σ S : Type*}
    [SetLike σ M] [AddSubmonoidClass σ M] [CommSemiring S] [Algebra S A] (D : Derivation R A M)
    {s : Set A} {a : A} {N : σ} (ha : a ∈ Algebra.adjoin S s)
    (stable : ∀ x ∈ Algebra.adjoin S s, ∀ m ∈ N, x • m ∈ N) (generators : ∀ x ∈ s, D x ∈ N)
    (scalars : ∀ c, D (algebraMap S A c) ∈ N := by simp) : D a ∈ N := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact generators x hx
  | algebraMap c => exact scalars c
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mul x y x_mem y_mem hx hy =>
    rw [D.leibniz]
    exact add_mem (stable x x_mem _ hy) (stable y y_mem _ hx)

end Semiring

variable {R A B M ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M]

/-! ### Products -/

/-- Leibniz's rule for a finite product. -/
theorem leibniz_finsetProd [DecidableEq ι] (D : Derivation R A M) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • D (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have others (i) (hi : i ∈ s) :
        ∏ j ∈ (insert a s).erase i, f j = f a * ∏ j ∈ s.erase i, f j := by
      rw [Finset.erase_insert_of_ne (by grind), Finset.prod_insert (by simp [ha])]
    simp +contextual [ha, ih, others, Finset.smul_sum, mul_smul, add_comm]

/-- **Jacobi's formula** `D (det N) = tr (adj N · D N)` for the derivative of a determinant. -/
theorem apply_det [Fintype ι] [DecidableEq ι] (D : Derivation R A A) (N : Matrix ι ι A) :
    D N.det = (N.adjugate * N.map D).trace := by
  -- Differentiate one column at a time, and use Cramer's rule.
  have term (σ : Equiv.Perm ι) (j b) :
      ∏ l, N.updateCol j b (σ l) l = (∏ l ∈ Finset.univ.erase j, N (σ l) l) * b (σ j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self,
      Finset.prod_congr rfl fun l hl ↦ Matrix.updateCol_ne (Finset.ne_of_mem_erase hl)]
  calc D N.det = ∑ j, (N.updateCol j fun i ↦ D (N i j)).det := by
        simp only [Matrix.det_apply, term, Finset.sum_comm (γ := ι)]
        simp [Units.smul_def, D.leibniz_finsetProd, Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun j _ ↦ congrFun (N.cramer_eq_adjugate_mulVec _) j

/-! ### Logarithmic derivatives in a field -/

section Logarithmic

variable {K : Type*} [Field K] [Algebra R K] (D : Derivation R K K) {a b : K}

/-- The derivative of `a` is `a` times its logarithmic derivative, also for `a = 0`. -/
theorem mul_apply_div (a : K) : a * (D a / a) = D a :=
  mul_div_cancel_of_imp' (by simp +contextual)

theorem logDeriv_div (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  simp [D.leibniz_div, field]

theorem logDeriv_zpow (a : K) (n : ℤ) : D (a ^ n) / a ^ n = n * (D a / a) := by
  obtain rfl | ne := eq_or_ne a 0
  · simp [D.leibniz_zpow]
  · simp [D.leibniz_zpow, zpow_sub_one₀ ne, field]

/-- In characteristic zero a derivation kills a positive power of `a` if and only if it kills
`a`. -/
theorem apply_pow_eq_zero_iff [CharZero K] {n : ℕ} (hn : n ≠ 0) : D (a ^ n) = 0 ↔ D a = 0 := by
  obtain rfl | ne := eq_or_ne a 0 <;> simp [*]

theorem logDeriv_inv (a : K) : D a⁻¹ / a⁻¹ = -(D a / a) := by
  simpa using D.logDeriv_zpow a (-1)

end Logarithmic

/-! ### Dual numbers -/

section Graph

variable (T : Type*) [CommRing T] [Algebra R T] [Algebra A T] [IsScalarTower R A T] [Module T M]
  [Module Tᵐᵒᵖ M] [IsCentralScalar T M] [IsScalarTower R T M] [IsScalarTower A T M]

/-- The algebra homomorphism `a ↦ a + ε D a`, where `ε ^ 2 = 0`, into the trivial square-zero
extension `T ⊕ ε M`. Here `T` is an `A`-algebra that acts on `M`. -/
def toTrivSqZeroExt (D : Derivation R A M) : A →ₐ[R] TrivSqZeroExt T M :=
  .ofLinearMap ((IsScalarTower.toAlgHom R A T).toLinearMap.prod D)
    (TrivSqZeroExt.ext (map_one (algebraMap A T)) D.map_one_eq_zero) fun a b ↦
      TrivSqZeroExt.ext (map_mul (algebraMap A T) ..) <| (D.leibniz a b).trans <| by
        rw [← algebraMap_smul T a, ← algebraMap_smul T b, ← op_smul_eq_smul (algebraMap A T b)]
        rfl

@[simp] theorem toTrivSqZeroExt_apply (D : Derivation R A M) (a : A) :
    D.toTrivSqZeroExt T a = .inl (algebraMap A T a) + .inr (D a) :=
  (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm

end Graph

/-! ### Polynomial expressions -/

/-- **Chain rule** for a derivation `δ` along a ring homomorphism `ψ`, that is, an additive map with
`δ (f g) = ψ f • δ g + ψ g • δ f`. If `δ` vanishes on constants and `δ Xᵢ = aᵢ`, then
`δ f = ∑ ψ (∂ᵢ f) • aᵢ`. -/
theorem _root_.MvPolynomial.eq_sum_pderiv_smul [Fintype ι] [CommRing B]
    (ψ : MvPolynomial ι B →+* A) {δ : MvPolynomial ι B → M} {a : ι → M}
    (const : ∀ c, δ (C c) = 0) (var : ∀ i, δ (X i) = a i) (add : ∀ f g, δ (f + g) = δ f + δ g)
    (mul : ∀ f g, δ (f * g) = ψ f • δ g + ψ g • δ f) (f) : δ f = ∑ i, ψ (pderiv i f) • a i := by
  classical
  induction f using MvPolynomial.induction_on <;>
    simp [*, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul,
      Pi.single_apply, apply_ite]

/-- **Chain rule** for a polynomial `P`: `D (P x) = ∑ (∂ᵢ P) x • D (x i)`. -/
theorem map_aeval_eq_sum_pderiv [Fintype ι] (D : Derivation R A M) (x : ι → A)
    (P : MvPolynomial ι R) : D (aeval x P) = ∑ i, aeval x (pderiv i P) • D (x i) := by
  apply eq_sum_pderiv_smul (aeval x).toRingHom (δ := (D <| aeval x ·)) <;> simp

/-! ### Simple roots -/

open Polynomial in
/-- In a domain of characteristic zero, a root of a nonzero polynomial `p` over a subring is a
simple root of one of the iterated derivatives of `p`. -/
theorem _root_.Polynomial.exists_aeval_derivative_ne_zero [IsDomain A] [CharZero A]
    [FaithfulSMul R A] {x : A} {p : R[X]} (ne : p ≠ 0) (root : p.aeval x = 0) :
    ∃ q ∈ Set.range (derivative^[·] p), q.aeval x = 0 ∧ q.derivative.aeval x ≠ 0 := by
  -- Otherwise all derivatives of `p` vanish at `x`, more than its multiplicity allows.
  by_contra! multiple
  have vanish (m) : (derivative^[m] p).aeval x = 0 := by
    induction m with
    | zero => exact root
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact multiple _ ⟨m, rfl⟩ ih
  rw [← Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective R A)] at ne
  refine (lt_rootMultiplicity_of_isRoot_iterate_derivative (t := x) ne fun m _ ↦ ?_).false
  simpa [iterate_derivative_map] using vanish m

/-! ### Ideals and subalgebras -/

/-- Let `D` be a derivation from `A` to an `A`-algebra `B`. An ideal of `B` that contains the images
of the elements of `s` and their derivatives contains the derivative of every element of the ideal
generated by `s`. -/
theorem apply_mem_of_mem_span [CommRing B] [Algebra A B] [Module R B] (D : Derivation R A B)
    {s : Set A} {J : Ideal B} (subset : s ⊆ J.comap (algebraMap A B)) (apply_mem : ∀ x ∈ s, D x ∈ J)
    {x : A} (hx : x ∈ Ideal.span s) : D x ∈ J := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact apply_mem x hx
  | zero => simp
  | add x y _ _ hx hy => simpa using J.add_mem hx hy
  | smul a x mem hx =>
    rw [smul_eq_mul, D.leibniz, Algebra.smul_def, Algebra.smul_def]
    exact J.add_mem (J.mul_mem_left _ hx) (J.mul_mem_right _ (Ideal.span_le.2 subset mem))

/-- A derivation of `A` that maps the submodule `I` into `J` maps `I ^ (n + 1)` into `I ^ n * J`. -/
theorem apply_mem_pow_mul {S : Type*} [CommSemiring S] [Algebra S A] (D : Derivation R A A)
    {I J : Submodule S A} (hD : ∀ a ∈ I, D a ∈ J) (n : ℕ) {a : A} (ha : a ∈ I ^ (n + 1)) :
    D a ∈ I ^ n * J := by
  induction n generalizing a with
  | zero => simpa using hD a (by simpa using ha)
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy ↦ ?_) fun x y hx hy ↦ ?_
    · rw [D.leibniz]
      refine add_mem (Submodule.mul_mem_mul hx (hD y hy)) ?_
      rw [pow_succ', mul_assoc]
      exact Submodule.mul_mem_mul hy (ih hx)
    · simpa using add_mem hx hy

/-- A derivation of `A` maps `I ^ (n + 1)` into `I ^ n`. -/
theorem apply_mem_pow (D : Derivation R A A) (I : Ideal A) (n : ℕ) {a : A} (ha : a ∈ I ^ (n + 1)) :
    D a ∈ I ^ n := by
  simpa using D.apply_mem_pow_mul (J := ⊤) (by simp) n ha

/-- A derivation that maps a subset `G` of `B` into `B` maps the algebra generated by `G`
into `B`. -/
theorem apply_mem_of_mem_adjoin (D : Derivation R A A) {B : Subalgebra R A} {G : Set A}
    (hGB : G ⊆ B) (hD : ∀ g ∈ G, D g ∈ B) {a : A} (ha : a ∈ Algebra.adjoin R G) : D a ∈ B :=
  D.apply_mem_of_smul_mem ha (fun _ hx _ hm ↦ mul_mem (Algebra.adjoin_le hGB hx) hm) hD

/-- Let `u δ` preserve a subalgebra `S` that contains `u`. Then `δ` raises the order of a pole along
`u` by at most two: if `u ^ r * x ∈ S`, then `u ^ (r + 2) * δ x ∈ S`. -/
theorem pow_mul_apply_mem (δ : Derivation R A A) {S : Subalgebra R A} {u x : A} {r : ℕ}
    (hu : u ∈ S) (keeps : ∀ x ∈ S, u * δ x ∈ S) (pole : u ^ r * x ∈ S) :
    u ^ (r + 2) * δ x ∈ S := by
  have leibniz : u ^ (r + 2) * δ x = u * (u * δ (u ^ r * x)) - r • (u ^ r * x * (u * δ u)) := by
    cases r <;> simp [Derivation.leibniz_pow] <;> ring
  rw [leibniz]
  exact sub_mem (mul_mem hu (keeps _ pole)) (nsmul_mem (mul_mem pole (keeps u hu)) _)

/-- The restriction of a derivation to a subalgebra `B` that it preserves. Here `B` may be any kind
of subsemiring (a subring, a subfield) with a compatible `R`-algebra structure. -/
def restrictSubalgebra {σ : Type*} [SetLike σ A] [SubsemiringClass σ A] (D : Derivation R A A)
    (B : σ) [Algebra R B] [IsScalarTower R B A] (hB : ∀ a ∈ B, D a ∈ B) : Derivation R B B where
  toFun a := ⟨D a, hB a a.2⟩
  map_add' a b := Subtype.ext (D.map_add a b)
  map_smul' c a := by
    have coe_smul (b : B) : ((c • b : B) : A) = c • (b : A) :=
      (IsScalarTower.toAlgHom R B A).toLinearMap.map_smul c b
    ext
    simp [coe_smul]
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' a b := Subtype.ext (D.leibniz a b)

/-! ### Changing the algebra -/

variable (S : Type*) [CommRing S] [Algebra S A] [Module S M] [IsScalarTower S A M]
  (D : Derivation R A M) (kills : ∀ c : S, D (algebraMap S A c) = 0)

/-- A derivation that vanishes on the image of `S`, regarded as a derivation over `S`. -/
def extendScalars : Derivation S A M :=
  { D with map_smul' c a := by simp [Algebra.smul_def, kills] }

@[simp] theorem coe_extendScalars : ⇑(D.extendScalars S kills) = D := rfl

end Derivation

/-! ### Differentiating coefficients -/

namespace Derivation

open AddMonoidAlgebra

variable {M R A : Type*} [AddCommMonoid M] [CommRing R] [CommRing A] [Algebra R A]
  (D : Derivation R A A)

/-- The derivation of a monoid algebra `A[M]` that applies `D` to each coefficient. On a polynomial
ring over `A`, in one variable or in many, it extends `D` and vanishes on the variables. -/
noncomputable def onCoeffs : Derivation R A[M] A[M] :=
  .mk'
    { toFun := map D.toLinearMap.toAddMonoidHom
      map_add' F G := by ext; simp
      map_smul' c F := by ext; simp }
    fun F G ↦ by
      -- Both sides of Leibniz's rule are additive in `F` and in `G`, so monomials suffice.
      induction F using induction_linear <;> induction G using induction_linear <;>
        simp_all [mul_add, add_mul, AddMonoidAlgebra.map_add, add_add_add_comm, add_comm]

@[simp] theorem coeff_onCoeffs (F : A[M]) (m : M) : (D.onCoeffs F).coeff m = D (F.coeff m) := rfl

theorem onCoeffs_single (m : M) (a : A) : D.onCoeffs (single m a) = single m (D a) := map_single ..

@[simp] theorem onCoeffs_polynomial_C (a : A) : D.onCoeffs (Polynomial.C a) = Polynomial.C (D a) :=
  D.onCoeffs_single ..

@[simp] theorem onCoeffs_polynomial_X : D.onCoeffs Polynomial.X = 0 :=
  (D.onCoeffs_single ..).trans (by simp)

end Derivation

/-- Applying a derivation of `A` to each coefficient is a derivation of the ring of power series
over `A`. -/
theorem PowerSeries.exists_derivation_coeff_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) :
    ∃ δ' : Derivation R (PowerSeries A) (PowerSeries A), ∀ f n, (δ' f).coeff n = δ (f.coeff n) := by
  let l : PowerSeries A →ₗ[R] PowerSeries A := δ.toLinearMap.compLeft _
  have coeff_eq (f n) : (l f).coeff n = δ (f.coeff n) := rfl
  refine ⟨.mk' l fun f g ↦ ?_, coeff_eq⟩
  rw [smul_eq_mul, smul_eq_mul, mul_comm g]
  ext n
  simp [coeff_eq, PowerSeries.coeff_mul, Finset.sum_add_distrib, mul_comm (δ _)]

end

/- Original module Lib.CommAlg.Generators -/
@[expose] public section

/-!
# Properties that can be checked on generators

This file collects facts that pass from a set of generators to the algebra or module that it
generates over a commutative semiring `R`. A ring homomorphism maps `R[s]` into a subring as soon as
it maps the scalars and the set `s` into it (`RingHom.apply_mem_of_mem_adjoin`). If `R` is a ring
and finitely many generators of an integral algebra have degree at most `d`, the monomials with
exponents below `d` span the algebra (`Algebra.mem_span_prod_pow`). If a valuation `v` is at most
`1` on `R`, then a bound `v ≤ γ`, or `v < γ` with `γ ≠ 0`, on `s` extends to the `R`-span of `s`
(`Valuation.le_of_mem_span`, `Valuation.lt_of_mem_span`), by the ultrametric inequality, and some
generator is as large as a given vector of nonzero value (`Valuation.exists_le_of_mem_span`). So
over a Noetherian ring `v` attains its maximum on nonempty families in a finitely generated module
(`Valuation.exists_forall_le_of_fg`). And given finitely many valuations that are trivial on an
infinite field and a vector for each, one vector is as large as each given vector at its valuation
(`Valuation.exists_forall_le_map`). The results are used throughout to bound the orders of regular
functions and of sections on curves and varieties.
-/

open Set

/-! ### Generated algebras -/

/-- A subalgebra that contains `a` contains the values at `a` of all polynomials. -/
theorem Subalgebra.aeval_mem {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) {a : A} (mem : a ∈ S) (P : Polynomial R) : P.aeval a ∈ S :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 mem) (P.aeval_mem_adjoin_singleton R a)

/-- The algebra generated by a submonoid, subring or subalgebra `S` is the span of `S`. -/
theorem Algebra.adjoin_coe_eq_span (R : Type*) {A σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [SetLike σ A] [SubmonoidClass σ A] (S : σ) :
    (adjoin R (S : Set A)).toSubmodule = Submodule.span R S :=
  adjoin_eq_span_of_subset R (.trans (Submonoid.ofClass S).closure_eq.le Submodule.subset_span)

/-- Let `A` be integral over the nontrivial ring `R`, and let finitely many `x c` have minimal
polynomials of degree at most `d`. Then the monomials with exponents below `d` span the ring that
the `x c` generate. -/
theorem Algebra.mem_span_prod_pow {R A N : Type*} [CommRing R] [Nontrivial R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] [Fintype N] {x : N → A} {d : ℕ}
    (degree : ∀ c, (minpoly R (x c)).natDegree ≤ d) {a : A} (ha : a ∈ adjoin R (range x)) :
    a ∈ Submodule.span R (range fun ν : N → Fin d ↦ ∏ c, x c ^ (ν c : ℕ)) := by
  -- Each power of `x c` is a combination of those below its degree. Expand the products.
  classical
  have lower (c) (n : ℕ) : ∃ z : Fin d → R, ∑ i, z i • x c ^ (i : ℕ) = x c ^ n :=
    (Submodule.mem_span_range_iff_exists_fun R).1 <| Submodule.span_mono
      (range_comp_subset_range (Fin.castLE (degree c)) _)
      ((IsIntegral.isIntegral _).mem_span_pow ⟨.X ^ n, by simp⟩)
  choose z power_eq using lower
  refine Submodule.span_le.2 (fun _ monomial ↦ ?_) ((adjoin_eq_span R _).le ha)
  obtain ⟨n, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 monomial
  simp only [← power_eq _ (n _), Fintype.prod_sum, Finset.prod_smul]
  exact sum_mem fun ν _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)

section EssFiniteType

variable {R A K L : Type*} [CommRing R] [CommRing A] [CommRing K] [CommRing L] [Algebra R A]
  [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]

open Algebra.TensorProduct in
/-- Let `A` be essentially of finite type over `R`, and let `j` map it to an algebra `L` over `K`.
Then the `K`-subalgebra of `L` generated by the image of `j` is essentially of finite type over
`K`. -/
theorem Algebra.EssFiniteType.adjoin_range [EssFiniteType R A] (j : A →ₐ[R] L) :
    EssFiniteType K (adjoin K (Set.range j)) := by
  let φ := productLeftAlgHom (ofId K L) j
  have range_eq : φ.range = adjoin K (Set.range j) := by
    rw [← Algebra.map_top, ← adjoin_one_tmul_image_eq_top _ (adjoin_univ R A), AlgHom.map_adjoin]
    simp [φ, ← Set.range_comp']
  exact range_eq ▸ .of_surjective _ φ.rangeRestrict_surjective

/-- Let finitely many subalgebras `C i` of `A` be essentially of finite type over `R`, and let `j i`
map `A` to an algebra `L` over `K`. Then the `K`-subalgebra of `L` generated by the images of the
`C i` is essentially of finite type over `K`. -/
theorem Algebra.EssFiniteType.adjoin_iUnion_image {I : Type*} [Finite I] {C : I → Subalgebra R A}
    (finite : ∀ i, EssFiniteType R (C i)) (j : I → A →ₐ[R] L) :
    EssFiniteType K (adjoin K (⋃ i, j i '' C i)) := by
  -- It is the compositum of the algebras generated by the single images.
  cases nonempty_fintype I
  rw [adjoin_iUnion, ← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (p := fun S : Subalgebra K L ↦ EssFiniteType K S) inferInstance
    (fun S _ T _ ↦ ?compositum) fun i _ ↦ ?image
  case compositum =>
    have : EssFiniteType K (TensorProduct K S T) := .comp K S _
    exact S.mulMap_range T ▸ .of_surjective _ (S.mulMap T).rangeRestrict_surjective
  case image => exact Set.image_eq_range .. ▸ adjoin_range ((j i).comp (C i).val)

end EssFiniteType

/-- A ring homomorphism that maps the scalars and `s` into a subring maps `R[s]` into it. -/
theorem RingHom.apply_mem_of_mem_adjoin {R A B σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] {s : Set A} {a : A} [SetLike σ B] [SubsemiringClass σ B]
    (φ : A →+* B) {S : σ}
    (ha : a ∈ Algebra.adjoin R s) (scalars : ∀ c : R, φ (algebraMap R A c) ∈ S)
    (generators : ∀ x ∈ s, φ x ∈ S) : φ a ∈ S :=
  -- `R[s]` is the least subsemiring that contains the scalars and `s`, and `φ⁻¹ S` is one of these.
  (Subsemiring.closure_le (t := (Subsemiring.ofClass S).comap φ)).2
    (union_subset (range_subset_iff.2 scalars) generators) ha

/-! ### Bounds for a valuation -/

namespace Valuation

variable {R K Γ : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {γ : Γ}

/-- If `v ≤ 1` on the scalars `R` and `v < γ` on a set `s`, where `γ ≠ 0`, then `v < γ` on the
`R`-span of `s`. -/
theorem lt_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s) (hγ : γ ≠ 0)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y < γ) : v x < γ := by
  obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 hx
  refine v.map_sum_lt hγ fun i _ ↦ ?_
  grw [Algebra.smul_def, v.map_mul, scalars, one_mul]
  exact generators _ (y i).2

/-- If `v ≤ 1` on the scalars `R`, then some member of `s` is as large as a given member `x` of the
`R`-span of `s` with `v x ≠ 0`. -/
theorem exists_le_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s) (ne : v x ≠ 0)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) : ∃ y ∈ s, v x ≤ v y := by
  by_contra! small
  exact (v.lt_of_mem_span hx ne scalars small).false

/-- If `v ≤ 1` on the ring `A`, and some member of the ideal of `A` generated by `s` has value one,
then so has some member of `s`. -/
theorem exists_eq_one_of_mem_span {A : Type*} [CommRing A] [Algebra A K]
    (integral : ∀ a : A, v (algebraMap A K a) ≤ 1) {s : Set A} {x : A} (mem : x ∈ Ideal.span s)
    (unit : v (algebraMap A K x) = 1) : ∃ a ∈ s, v (algebraMap A K a) = 1 := by
  obtain ⟨a, ha, le⟩ := (v.comap (algebraMap A K)).exists_le_of_mem_span mem
    (unit.trans_ne one_ne_zero) integral
  exact ⟨a, ha, (integral a).antisymm (unit.ge.trans le)⟩

/-- If `v ≤ 1` on the scalars `R` and `v ≤ γ` on a set `s`, then `v ≤ γ` on the `R`-span of `s`. -/
theorem le_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y ≤ γ) : v x ≤ γ :=
  le_of_forall_gt fun _ lt ↦
    v.lt_of_mem_span hx lt.ne_zero scalars fun y hy ↦ (generators y hy).trans_lt lt

/-- If `v ≤ 1` on a Noetherian ring `R`, then a nonempty family in a finitely generated
`R`-submodule has a member at which `v` is largest. -/
theorem exists_forall_le_of_fg {R ι : Type*} [CommRing R] [IsNoetherianRing R] [Algebra R K]
    [Nonempty ι] {M : Submodule R K} (fg : M.FG) (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1)
    {a : ι → K} (mem : ∀ i, a i ∈ M) : ∃ i, ∀ j, v (a j) ≤ v (a i) := by
  -- Finitely many members `a (g x)` span the others. Take `a i` at least as large as these.
  obtain ⟨s, subset, spans⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range a)).1
    (fg.of_le (Submodule.span_le.2 (range_subset_iff.2 mem)))
  choose g eq using fun x : s ↦ subset x.2
  obtain ⟨i, largest⟩ : ∃ i, ∀ x, v (a (g x)) ≤ v (a i) :=
    (Std.Total.directed fun i ↦ v (a i)).finite_le g
  refine ⟨i, fun j ↦ ?_⟩
  have combination : a j ∈ Submodule.span R s := spans.le (Submodule.subset_span ⟨j, rfl⟩)
  exact v.le_of_mem_span combination scalars fun y hy ↦ by simpa [eq] using largest ⟨y, hy⟩

open Submodule in
/-- **One vector as large as several.** Let finitely many valuations `w i` be trivial on the
infinite field `k`. Given linear maps `φ i` and vectors `f i`, one vector `g` has `φ i g` as large
as `φ i (f i)` at `w i`, for all `i`. -/
theorem exists_forall_le_map {k V ι : Type*} [Field k] [Infinite k] [Algebra k K] [AddCommGroup V]
    [Module k V] [Finite ι] (w : ι → Valuation K Γ) [∀ i, (w i).IsTrivialOn k]
    (φ : ι → V →ₗ[k] K) (f : ι → V) : ∃ g, ∀ i, w i (φ i (f i)) ≤ w i (φ i g) := by
  -- Only the `i` with a nonzero value matter. Avoid the subspaces of vectors with a smaller image.
  let small (i : {i // w i (φ i (f i)) ≠ 0}) := (span k {a | w i a < w i (φ i (f i))}).comap (φ i)
  have lt_of_mem (i g) (mem : g ∈ small i) : w i (φ i g) < w i (φ i (f i)) :=
    (w i).lt_of_mem_span mem i.2 (IsTrivialOn.valuation_algebraMap_le_one _) fun _ ↦ id
  -- These are proper, as `f i` does not lie in `small i`.
  have proper (i) : small i ≠ ⊤ := fun top ↦ (lt_of_mem i (f i) (top.ge mem_top)).false
  obtain ⟨g, large⟩ := exists_forall_notMem_of_forall_ne_top small proper
  exact ⟨g, fun i ↦ le_of_not_gt fun lt ↦ large ⟨i, lt.ne_zero⟩ (subset_span lt)⟩

end Valuation

end

/- Original module Lib.Valuation.Congruence -/
@[expose] public section

/-!
# Congruences for a valuation

This file has the elementary estimates that take the place of calculation modulo an ideal.
Throughout, `v` is a multiplicative valuation on a commutative ring or a field, written `|x|`. An
element is *integral* if `|x| ≤ 1` and a *unit* if `|x| = 1`.

Congruences can be multiplied (`map_mul_sub_mul_lt`), and the units congruent to one form a group
(`higherUnits`). For close `x`, `y` the linear term gives `|xⁿ - yⁿ|` (`map_pow_sub_pow`). Hence an
`n`-th root of unity `ξ ≠ 1` satisfies `|n| ≤ |ξ - 1|`, so if `n` is a unit, the
`n`-th roots of unity have distinct residues (`eq_of_pow_eq_one_of_map_sub_lt_one`), and a
multiplicative map that acts as `x ↦ x ^ q` on residues and exactly so on a unit `t ^ n` does the
same on `t` (`apply_eq_pow_of_pow`). The values of integers and of factorials are also estimated.
The results are used for extensions of places, inertia groups and ray class groups; they apply to
valuation rings through `O.valuation`, and to ultrametric norms and absolute values through
`NormedField.valuation` and `toValuation`.
Two facts that do not use the ultrametric inequality come first, for valuations and absolute values
at once.
-/

/-! ### Facts common to valuations and absolute values -/

instance {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] :
    NonnegHomClass (Valuation R Γ) R Γ := ⟨fun _ _ ↦ zero_le⟩

section Size

variable {F K Γ ι : Type*} [Field K] [GroupWithZero Γ] [LinearOrder Γ] [FunLike F K Γ]
  [MonoidWithZeroHomClass F K Γ] [NonnegHomClass F K Γ] (v : F)

/-- A non-zero finite family has a non-zero member of largest size, for a valuation or an absolute
value `v`. -/
theorem exists_ne_zero_forall_map_le [Finite ι] {c : ι → K} (hc : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ∀ i, v (c i) ≤ v (c j) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, largest⟩ := Finite.exists_max fun i ↦ v (c i)
  have pos : 0 < v (c i) := (apply_nonneg v _).lt_of_ne' ((map_ne_zero v).2 hi)
  exact ⟨j, (map_ne_zero v).1 (pos.trans_le (largest i)).ne', largest⟩

/-- A root of unity has size one, for a valuation or an absolute value `v`. -/
theorem map_eq_one_of_pow_eq_one [ZeroLEOneClass Γ] [PosMulStrictMono Γ] {n : ℕ} (hn : n ≠ 0)
    {x : K} (hx : x ^ n = 1) : v x = 1 :=
  (pow_eq_one_iff_of_nonneg (apply_nonneg v x) hn).1 (by rw [← map_pow, hx, map_one])

end Size

namespace Valuation

section Elements

variable {R K Γ ι : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) {r : Γ}

/-! ### Values of rational integers -/

/-- Rational integers have value at most one. -/
theorem map_intCast_le_one (n : ℤ) : v n ≤ 1 := intCast_mem v.integer n

/-- Algebraic integers have value at most one. -/
theorem le_one_of_isIntegral {x : R} (hx : IsIntegral ℤ x) : v x ≤ 1 :=
  (integer.integers v).mem_of_integral hx.tower_top

/-- If `m` divides `n`, then `|n| ≤ |m|`. -/
theorem map_natCast_le_of_dvd {m n : ℕ} (dvd : m ∣ n) : v n ≤ v m := by
  simpa using (integer.integers v).le_of_dvd (Nat.cast_dvd_cast dvd)

/-- A divisor of a natural number of value one has value one. -/
theorem map_natCast_eq_one_of_dvd {m n : ℕ} (dvd : m ∣ n) (unit : v n = 1) : v m = 1 :=
  le_antisymm (natCast_mem v.integer m) (unit.ge.trans (v.map_natCast_le_of_dvd dvd))

/-- If the integers `a` and `b` are coprime and `|a| < 1`, then `|b| = 1`. -/
theorem map_intCast_eq_one_of_isCoprime {a b : ℤ} (coprime : IsCoprime a b) (lt : v a < 1) :
    v b = 1 := by
  -- The two generate the unit ideal, so one of them has value one.
  simpa [lt.ne] using
    v.exists_eq_one_of_mem_span v.map_intCast_le_one (Ideal.mem_span_pair.2 coprime) (by simp)

/-- In residue characteristic `p`, a natural number has value one if and only if `p` does not divide
it. -/
theorem map_natCast_eq_one_iff {p : ℕ} (prime : p.Prime) (lt : v p < 1) {n : ℕ} :
    v n = 1 ↔ ¬ p ∣ n :=
  ⟨fun unit dvd ↦ lt.ne (v.map_natCast_eq_one_of_dvd dvd unit), fun not_dvd ↦ mod_cast
    v.map_intCast_eq_one_of_isCoprime (prime.coprime_iff_not_dvd.2 not_dvd).isCoprime (mod_cast lt)⟩

/-- In residue characteristic `p`, a natural number `m` that is not divisible by `p ^ (k + 1)` has
at most `k` factors `p`, so `|p| ^ k ≤ |m|`. -/
theorem pow_le_map_natCast {p k m : ℕ} (prime : p.Prime) (lt : v p < 1)
    (not_dvd : ¬ p ^ (k + 1) ∣ m) : v p ^ k ≤ v m := by
  obtain ⟨e, s, coprime, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m)
    (fun zero ↦ not_dvd (by simp [zero])) p prime.ne_one
  have e_le : e ≤ k := not_lt.1 fun lt ↦ not_dvd ((pow_dvd_pow p lt).mul_right s)
  simpa [(v.map_natCast_eq_one_iff prime lt).2 coprime] using
    pow_le_pow_right_of_le_one' lt.le e_le

/-- If the natural number `m` is not a unit at `v`, then `|m| ^ n ≤ |n!|`. -/
theorem pow_le_map_factorial {m : ℕ} (hm : v m ≠ 1) (n : ℕ) : v m ^ n ≤ v n.factorial := by
  induction m using induction_on_primes with
  | zero => cases n <;> simp
  | one => simp at hm
  | prime_mul l m hl ih =>
    obtain unit | lt := (show v l ≤ 1 from natCast_mem v.integer l).eq_or_lt
    · -- If `l` is a unit, then `v (l * m) = v m`.
      simp_all
    -- Otherwise use that `l` occurs at most `n` times in `n!`.
    have few : n.factorial.factorization l < n + 1 :=
      Nat.lt_succ_of_le ((Nat.factorization_factorial_le_div_pred hl n).trans (Nat.div_le_self ..))
    grw [v.map_natCast_le_of_dvd (dvd_mul_right l m), v.pow_le_map_natCast hl lt
      (mt (hl.pow_dvd_iff_le_factorization n.factorial_ne_zero).1 few.not_ge)]

/-! ### Products and powers of congruences -/

/-- Congruences can be multiplied: modulo the maximal ideal, if `x' ≡ x` and `y' ≡ y`, where `x` and
`y` are integral, then `x' y' ≡ x y`. -/
theorem map_mul_sub_mul_lt {x x' y y' : R} (hx : v (x' - x) < 1) (hy : v (y' - y) < 1)
    (x_le : v x ≤ 1) (y_le : v y ≤ 1) : v (x' * y' - x * y) < 1 := by
  have y'_le : v y' ≤ 1 := by simpa using v.map_add_le hy.le y_le
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by ring]
  exact v.map_add_lt (by grw [map_mul, y'_le, mul_one, hx]) (by grw [map_mul, x_le, one_mul, hy])

/-- If the `y i` are integral and `|x i - y i| < 1` for all `i`, then the difference of the two
products has value less than one. -/
theorem map_prod_sub_prod_lt {s : Finset ι} {x y : ι → R}
    (close : ∀ i ∈ s, v (x i - y i) < 1 ∧ v (y i) ≤ 1) :
    v (∏ i ∈ s, x i - ∏ i ∈ s, y i) < 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    obtain ⟨⟨lt, le⟩, rest⟩ := (Finset.forall_mem_cons ..).1 close
    simpa using v.map_mul_sub_mul_lt lt (ih rest) le (prod_mem (S := v.integer) (rest · · |>.2))

/-- If `b` is integral and `|a - b| < 1`, then `|aⁿ - bⁿ| < 1`. -/
theorem map_pow_sub_pow_lt {a b : R} (lt : v (a - b) < 1) (le : v b ≤ 1) (n : ℕ) :
    v (a ^ n - b ^ n) < 1 := by
  simpa using v.map_prod_sub_prod_lt (s := .range n) fun _ _ ↦ ⟨lt, le⟩

/-- Let `A` map into the integral elements. If `|z i - a i| < 1` for a point `a` over `A`, then
`|P(z) - P(a)| < 1` for every polynomial `P` over `A`. -/
theorem map_aeval_sub_eval_lt_one {A : Type*} [CommRing A] [Algebra A R]
    (integral : ∀ a, v (algebraMap A R a) ≤ 1) {z : ι → R} {a : ι → A}
    (close : ∀ i, v (z i - algebraMap A R (a i)) < 1) (P : MvPolynomial ι A) :
    v (P.aeval z - algebraMap A R (P.eval a)) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simpa [add_sub_add_comm] using v.map_add_lt hP hQ
  | mul_X P i hP => simpa using v.map_mul_sub_mul_lt hP (close i) (integral _) (integral _)

/-- Congruences can be divided: modulo the maximal ideal, if `x b ≡ y c` and `b ≡ c`, where `y` is
integral and `c` is a unit, then `x ≡ y`. -/
theorem map_sub_lt_one_of_map_mul_sub_mul_lt_one {x y b c : R} (hy : v y ≤ 1) (hc : v c = 1)
    (hbc : v (b - c) < 1) (hxy : v (x * b - y * c) < 1) : v (x - y) < 1 := by
  have hb : v b = 1 := (v.map_eq_of_sub_lt (hbc.trans_eq hc.symm)).trans hc
  calc v (x - y) = v ((x - y) * b) := by simp [hb]
    _ = v (x * b - y * c - y * (b - c)) := by ring_nf
    _ < 1 := v.map_sub_lt hxy (by simpa using Right.mul_lt_one_of_le_of_lt hy hbc)

/-- The higher unit group of level `r`: the elements `u` with `|u| = 1` and `|u - 1| ≤ r`. -/
def higherUnits (v : Valuation K Γ) (r : Γ) : Subgroup Kˣ where
  carrier := {u | v u = 1 ∧ v (u - 1) ≤ r}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    calc v (↑(a * b) - 1) = v (a * (b - 1) + (a - 1)) := by simp [mul_sub]
      _ ≤ r := v.map_add_le (by simpa [ha.1] using hb.2) ha.2
  inv_mem' {a} ha := by
    refine ⟨by simp [ha.1], ?_⟩
    calc v (↑a⁻¹ - 1) = v ((1 - a) / a) := by simp [sub_div]
      _ ≤ r := by simpa [ha.1, v.map_sub_swap 1] using ha.2

/-- For `r < 1` the condition `|u - 1| ≤ r` alone defines the higher unit group. -/
theorem mem_higherUnits (v : Valuation K Γ) (lt : r < 1) {u : Kˣ} :
    u ∈ v.higherUnits r ↔ v (u - 1) ≤ r :=
  and_iff_right_of_imp fun close ↦ by simpa using v.map_one_add_of_lt (close.trans_lt lt)

/-- The higher unit group of level `r = 1` is the group of all units. The level is a radius, not
the exponent `n` of the classical `U⁽ⁿ⁾`. -/
theorem mem_higherUnits_one (v : Valuation K Γ) {u : Kˣ} : u ∈ v.higherUnits 1 ↔ v u = 1 :=
  and_iff_left_of_imp fun unit ↦ v.map_sub_le unit.le v.map_one.le

/-- Let `w ∘ f` and `v` order the elements of `K` in the same way. Then `f u` is a unit congruent
to one modulo the natural number `c` at `w` if and only if `u` is so at `v`. -/
theorem map_mem_higherUnits_iff {L Γ' : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ']
    {f : K →+* L} {w : Valuation L Γ'} {v : Valuation K Γ}
    (equiv : ∀ x y, w (f x) ≤ w (f y) ↔ v x ≤ v y) {u : Kˣ} {c : ℕ} :
    u.map f ∈ w.higherUnits (w c) ↔ u ∈ v.higherUnits (v c) :=
  and_congr (IsEquiv.eq_one_iff_eq_one (v₁ := w.comap f) equiv) (by simpa using equiv (u - 1) c)

/-! ### Roots of unity -/

/-- If `|x - y| < |n| |y|`, then `xⁿ - yⁿ` has the value of its linear term `n yⁿ⁻¹ (x - y)`. -/
theorem map_pow_sub_pow (v : Valuation K Γ) {n : ℕ} {x y : K} (lt : v (x - y) < v n * v y) :
    v (x ^ n - y ^ n) = v n * v y ^ (n - 1) * v (x - y) := by
  -- Write `x = y (1 + t)` with `|t| < |n|`. Then `(1 + t)ⁿ - 1 = t (n + t c)` with `c` integral.
  have hy : y ≠ 0 := fun zero ↦ by simp [zero] at lt
  obtain ⟨t, rfl⟩ : ∃ t, x = y * (1 + t) := ⟨x / y - 1, by field⟩
  replace lt : v t < v n := by simpa [mul_add, mul_comm, v.pos_iff.2 hy] using lt
  lift t to v.integer using lt.le.trans (natCast_mem v.integer n)
  obtain ⟨c, eq⟩ := sq_dvd_add_pow_sub_sub t 1 n
  have factor : (1 + t : K) ^ n - 1 = (n + t * c) * t := by
    norm_cast
    linear_combination eq
  have leading : v (n + t * c) = v n :=
    v.map_add_eq_of_lt_left (by simpa using mul_lt_of_lt_of_le_one lt c.2)
  have pos : n ≠ 0 := fun zero ↦ by simp [zero] at lt
  rw [mul_pow, ← mul_sub_one, ← mul_sub_one, factor, ← pow_sub_one_mul pos y]
  simp [leading, mul_assoc, mul_left_comm]

/-- Distinct `n`-th roots `x`, `y` of one number satisfy `|n| |y| ≤ |x - y|`. -/
theorem map_natCast_mul_le_map_sub (v : Valuation K Γ) {n : ℕ} {x y : K} (pow_eq : x ^ n = y ^ n)
    (ne : x ≠ y) : v n * v y ≤ v (x - y) := by
  -- Otherwise `xⁿ - yⁿ = 0` has the value of its linear term, which is not zero.
  by_contra! lt
  simpa [pow_eq, sub_eq_zero, ne, (mul_ne_zero_iff.1 lt.ne_zero)] using v.map_pow_sub_pow lt

/-- If `|n| = 1 ≤ |y|`, `xⁿ = yⁿ` and `|x - y| < 1`, then `x = y`. -/
theorem eq_of_pow_eq_pow_of_map_sub_lt_one (v : Valuation K Γ) {n : ℕ} (unit : v n = 1) {x y : K}
    (hy : 1 ≤ v y) (pow_eq : x ^ n = y ^ n) (close : v (x - y) < 1) : x = y := by
  by_contra ne
  have far : v y ≤ v (x - y) := by simpa [unit] using v.map_natCast_mul_le_map_sub pow_eq ne
  exact close.not_ge (hy.trans far)

/-- Let a multiplicative map `σ` act as `x ↦ x ^ q` modulo the maximal ideal, and let `|n| = 1`. If
`t ^ n` is a unit and `σ` raises it to the power `q` exactly, then it does the same with `t`. -/
theorem apply_eq_pow_of_pow (v : Valuation K Γ) {F : Type*} [FunLike F K K] [MonoidHomClass F K K]
    {σ : F} {q n : ℕ} {t : K} (acts : ∀ x, v x ≤ 1 → v (σ x - x ^ q) < 1)
    (tame : v n = 1) (unit : v (t ^ n) = 1) (on_pow : σ (t ^ n) = (t ^ n) ^ q) :
    σ t = t ^ q := by
  -- Both sides are `n`-th roots of the same unit, and they are congruent.
  rw [map_pow, pow_eq_one_iff_left fun zero ↦ by simp [zero] at tame] at unit
  have same_pow : σ t ^ n = (t ^ q) ^ n := by rw [← map_pow, on_pow, pow_right_comm]
  exact v.eq_of_pow_eq_pow_of_map_sub_lt_one tame (by simp [unit]) same_pow (acts t unit.le)

/-- If `|n| = 1`, then two `n`-th roots of unity with `|ξ - ζ| < 1` are equal. -/
theorem eq_of_pow_eq_one_of_map_sub_lt_one (v : Valuation K Γ) {n : ℕ} (unit : v n = 1) {ξ ζ : K}
    (hξ : ξ ^ n = 1) (hζ : ζ ^ n = 1) (close : v (ξ - ζ) < 1) : ξ = ζ :=
  have hn : n ≠ 0 := fun zero ↦ by simp [zero] at unit
  v.eq_of_pow_eq_pow_of_map_sub_lt_one unit (map_eq_one_of_pow_eq_one v hn hζ).ge
    (by rw [hξ, hζ]) close

open Finset Polynomial in
/-- An approximate root of unity is close to a true one. If `ζ` is a primitive `n`-th root of unity
and the unit `x` has `|xⁿ - 1| ≤ r |n|`, then `|x - ζⁱ| ≤ r` for some `i < n`. -/
theorem exists_map_sub_pow_le_of_isPrimitiveRoot (v : Valuation K Γ) {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {x : K} (unit : v x = 1) (close : v (x ^ n - 1) ≤ r * v n) :
    ∃ i : Fin n, v (x - ζ ^ i.1) ≤ r := by
  -- Differentiate `Xⁿ - 1 = ∏ (X - ζʲ)` at `x`: the products `G i` of all factors but one add up
  -- to `n xⁿ⁻¹`. So the largest of them has value at least `|n|`.
  have factors := X_pow_sub_C_eq_prod hζ (NeZero.pos n) (one_pow n)
  let G (i : ℕ) := ∏ j ∈ (range n).erase i, (x - ζ ^ j)
  have total : n * x ^ (n - 1) = ∑ i ∈ range n, G i := by
    simpa [derivative_prod_finset, derivative_X_pow, eval_finsetSum, eval_prod, -map_pow] using
      congr(eval x (derivative $factors))
  obtain ⟨i, lt, largest⟩ := (range n).exists_max_image (v <| G ·) (by simp [NeZero.ne])
  refine ⟨⟨i, mem_range.1 lt⟩, le_of_mul_le_mul_right (close.trans' ?_) (v.pos_iff.2 hζ.neZero'.ne)⟩
  calc v (x - ζ ^ i) * v n = v (x - ζ ^ i) * v (∑ i ∈ range n, G i) := by simp [← total, unit]
    _ ≤ v (x - ζ ^ i) * v (G i) := by grw [v.map_sum_le largest]
    _ = v (∏ j ∈ range n, (x - ζ ^ j)) := by rw [← map_mul, mul_prod_erase _ (x - ζ ^ ·) lt]
    _ = v (x ^ n - 1) := by simpa [eval_prod] using congr(v (eval x $factors.symm))

end Elements

end Valuation

/-! ### Valuation rings -/

/-- In a valued field, `|a| ≤ |b|` if and only if `a` is an integral multiple of `b`. -/
theorem Valuation.le_iff_exists_mul_eq {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {a b : K} : v a ≤ v b ↔ ∃ c, v c ≤ 1 ∧ c * b = a := by
  simpa [ValuationSubring.valuation_le_iff] using v.isEquiv_valuation_valuationSubring a b

/-- For `n ≠ 0`, a valuation ring contains `x ^ n` if and only if it contains `x`. -/
theorem ValuationSubring.pow_mem_iff {K : Type*} [Field K] (O : ValuationSubring K) {x : K} {n : ℕ}
    (hn : n ≠ 0) : x ^ n ∈ O ↔ x ∈ O := by
  simp only [← O.valuation_le_one_iff, map_pow, pow_le_one_iff hn]

/-- In a valuation ring, `a` divides `b` if and only if `|b| ≤ |a|`. -/
theorem ValuationSubring.dvd_iff_valuation_le {K : Type*} [Field K] (O : ValuationSubring K)
    {a b : O} : a ∣ b ↔ O.valuation b ≤ O.valuation a := by
  simp [O.valuation_le_iff, dvd_iff_exists_eq_mul_left, Subtype.ext_iff, eq_comm]

/-- The product of an element of `O` and an element of value less than one has value less than
one. -/
theorem ValuationSubring.valuation_mul_lt_one {K : Type*} [Field K] {O : ValuationSubring K}
    {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact Right.mul_lt_one_of_le_of_lt ((O.valuation_le_one_iff x).2 hx) hy

end

/- Original module Lib.Valuation.AbsoluteValue.Basic -/
@[expose] public section

/-!
# Nonarchimedean absolute values

This file translates between Mathlib's two descriptions of a nonarchimedean size on a field `K`: an
absolute value `v` with `v (a + b) ≤ max (v a) (v b)`, and a *real valuation*, that is, a
multiplicative valuation with values in `ℝ≥0`.

Such a `v` is a real valuation (`AbsoluteValue.toValuation`), and conversely
(`Valuation.toAbsoluteValue`). Its closed unit ball is a valuation ring
(`AbsoluteValue.valuationSubring`), whose valuation orders the elements as `v` does. A valuation
with archimedean values is equivalent to a real one (`Valuation.exists_isEquiv_real`), and
equivalent real valuations are positive powers of each other (`Valuation.IsEquiv.exists_rpow_eq`).
Balls about zero are closed under sums and differences. The exponent `AbsoluteValue.arch`, zero or
one, states the triangle inequality for archimedean and nonarchimedean absolute values at once.
These facts are used throughout for the places of number fields, for heights and for normed
lattices.
-/

namespace AbsoluteValue

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

open Real in
/-- In an algebraically closed field each `c` has a power `d` with a given rational exponent `r`:
all absolute values of `d` are those of `c`, raised to the power `r` (with `0 ^ r = 0` for
`r < 0`). -/
theorem _root_.IsAlgClosed.exists_apply_eq_rpow [IsAlgClosed K] (c : K) (r : ℚ) :
    ∃ d, ∀ v : AbsoluteValue K ℝ, v d = v c ^ (r : ℝ) :=
  -- For `r = m / n` take an `n`-th root of `c ^ m`.
  (IsAlgClosed.exists_pow_nat_eq (c ^ r.num) r.den_pos).imp fun d root v ↦ by
    simpa [Rat.cast_def, div_eq_mul_inv, rpow_intCast_mul, pow_rpow_inv_natCast] using
      congr(v $root ^ (r.den : ℝ)⁻¹)

/-! ### The triangle inequality -/

section Triangle

variable (w : AbsoluteValue K ℝ)

open Classical in
/-- The number `1` if `w` is archimedean, and `0` if not: the exponent with which constants enter
the triangle inequality, as in `|x + y| ≤ 2 ^ w.arch * max |x| |y|`. -/
noncomputable def arch : ℕ := if IsNonarchimedean w then 0 else 1

variable {w} in
/-- An absolute value with `|2| = 2` is archimedean. -/
theorem arch_eq_one (two : w 2 = 2) : w.arch = 1 :=
  ite_eq_right fun le ↦ by simpa [one_add_one_eq_two, two] using le 1 1

/-- If `|x| ≤ a ^ arch * B` and `|y| ≤ b ^ arch * B`, then `|x + y| ≤ (a + b) ^ arch * B`: the
constants add up if `w` is archimedean and play no role if not. -/
theorem add_le_add_pow_mul {x y : K} {a b B : ℝ} (hx : w x ≤ a ^ w.arch * B)
    (hy : w y ≤ b ^ w.arch * B) : w (x + y) ≤ (a + b) ^ w.arch * B := by
  unfold arch at *
  split_ifs at * with nonarchimedean
  · exact (nonarchimedean x y).trans (max_le hx hy)
  · linarith [w.add_le x y]

/-- The triangle inequality: `|x + y| ≤ max |x| |y|` if `w` is nonarchimedean, and twice that bound
if not. -/
theorem add_le_two_pow_arch_mul_max (x y : K) : w (x + y) ≤ 2 ^ w.arch * max (w x) (w y) := by
  rw [← one_add_one_eq_two]
  exact w.add_le_add_pow_mul (by simp) (by simp)

/-- If `|x|` and `|y|` are at most `B`, then so is `|x - y|`, up to the factor `2` if `w` is
archimedean. -/
theorem sub_le_two_pow_arch_mul {x y : K} {B : ℝ} (hx : w x ≤ B) (hy : w y ≤ B) :
    w (x - y) ≤ 2 ^ w.arch * B := by
  grw [sub_eq_add_neg, w.add_le_two_pow_arch_mul_max, w.map_neg, max_le hx hy]

/-- The **triangle inequality** for a finite sum: a sum of `n` terms of absolute value at most `B`
has absolute value at most `n ^ arch * B`. -/
theorem sum_le_card_pow_arch_mul {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i ∈ s, w (x i) ≤ B) : w (∑ i ∈ s, x i) ≤ s.card ^ w.arch * B := by
  induction s using Finset.cons_induction with
  | empty => simpa using mul_nonneg (pow_nonneg le_rfl _) hB
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hx
    simpa [add_comm] using w.add_le_add_pow_mul (a := 1) (by simpa using hx.1) (ih hx.2)

/-- A natural number `n = 1 + ⋯ + 1` has absolute value at most `n` if `w` is archimedean, and at
most `1` if not. -/
theorem natCast_le_pow_arch (n : ℕ) : w n ≤ n ^ w.arch := by
  simpa using w.sum_le_card_pow_arch_mul (s := .range n) (x := 1) zero_le_one

/-- An integer `n` has absolute value at most `|n|` if `w` is archimedean, and at most `1` if
not. -/
theorem intCast_le_pow_arch (n : ℤ) : w n ≤ |(n : ℝ)| ^ w.arch := by
  grw [← w.apply_natAbs_eq, w.natCast_le_pow_arch, Nat.cast_natAbs, Int.cast_abs]

end Triangle

/-! ### The valuation and the valuation ring -/

/-- A nonarchimedean absolute value as a valuation with values in `ℝ≥0`. -/
def toValuation {R : Type*} [Ring R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) : Valuation R NNReal where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq v.map_zero
  map_one' := NNReal.eq v.map_one
  map_mul' a b := NNReal.eq (v.map_mul a b)
  map_add_le_max' := hv

@[simp] theorem coe_toValuation {R : Type*} [Ring R] [Nontrivial R] (v : AbsoluteValue R ℝ)
    (hv : IsNonarchimedean v) (a : R) : (v.toValuation hv a : ℝ) = v a := rfl

/-- A real valuation of a field as an absolute value. It is nonarchimedean by `V.map_add`. -/
def _root_.Valuation.toAbsoluteValue (V : Valuation K NNReal) : AbsoluteValue K ℝ where
  toFun a := V a
  map_mul' a b := by simp
  nonneg' a := (V a).coe_nonneg
  eq_zero' a := by simp
  add_le' a b := IsNonarchimedean.add_le (fun a ↦ (V a).coe_nonneg) V.map_add

/-- A valuation with values in an archimedean ordered group is equivalent to a real one. This is a
consequence of **Hölder's theorem**, which embeds such a group in `ℝ`. -/
theorem _root_.Valuation.exists_isEquiv_real {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] (V : Valuation K Γ) : ∃ W : Valuation K NNReal, W.IsEquiv V := by
  let := ValuativeRel.ofValuation V
  have := Valuation.Compatible.ofValuation V
  obtain ⟨⟨f, mono⟩⟩ := ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean V
  exact ⟨(ValuativeRel.valuation K).map ⟨f, mono.monotone⟩,
    (Valuation.isEquiv_map_self_of_strictMono _ mono.injective).trans (ValuativeRel.isEquiv _ V)⟩

/-- The real valuation `a ↦ V a ^ c`, for a real valuation `V` and `c > 0`. -/
noncomputable def _root_.Valuation.rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    Valuation K NNReal :=
  V.map { NNReal.rpowMonoidHom c with
    map_zero' := NNReal.zero_rpow hc.ne'
    monotone' := NNReal.monotone_rpow_of_nonneg hc.le }

/-- A real valuation is equivalent to its positive powers. -/
theorem _root_.Valuation.isEquiv_rpow (V : Valuation K NNReal) {c : ℝ} (hc : 0 < c) :
    V.IsEquiv (V.rpow hc) :=
  fun _ _ ↦ (NNReal.rpow_le_rpow_iff hc).symm

/-- If two real valuations of a field are equivalent, then one is a positive power of the other. -/
theorem _root_.Valuation.IsEquiv.exists_rpow_eq {V W : Valuation K NNReal} (equiv : W.IsEquiv V) :
    ∃ (c : ℝ) (hc : 0 < c), W.rpow hc = V := by
  have equiv' : W.toAbsoluteValue.IsEquiv V.toAbsoluteValue := equiv
  obtain ⟨c, hc, power⟩ := isEquiv_iff_exists_rpow_eq.1 equiv'
  exact ⟨c, hc, Valuation.ext fun a ↦ NNReal.eq (congrFun power a)⟩

/-- The valuation ring of a nonarchimedean absolute value: its closed unit ball. -/
noncomputable def valuationSubring : ValuationSubring K := (v.toValuation hv).valuationSubring

/-- The valuation of the valuation ring of `v` is equivalent to `v`. -/
theorem isEquiv_toValuation : (v.valuationSubring hv).valuation.IsEquiv (v.toValuation hv) :=
  (v.toValuation hv).isEquiv_valuation_valuationSubring.symm

variable {v hv}

@[simp] theorem mem_valuationSubring {a : K} : a ∈ v.valuationSubring hv ↔ v a ≤ 1 := .rfl

/-- The valuation of the valuation ring of `v` orders the elements of `K` as `v` does. -/
theorem valuation_le_valuation_iff {a b : K} :
    (v.valuationSubring hv).valuation a ≤ (v.valuationSubring hv).valuation b ↔ v a ≤ v b :=
  v.isEquiv_toValuation hv a b

theorem valuation_eq_valuation_iff {a b : K} :
    (v.valuationSubring hv).valuation a = (v.valuationSubring hv).valuation b ↔ v a = v b :=
  (v.isEquiv_toValuation hv).eq_iff.trans NNReal.eq_iff

theorem valuation_lt_one_iff {a : K} : (v.valuationSubring hv).valuation a < 1 ↔ v a < 1 :=
  (v.isEquiv_toValuation hv).lt_one_iff_lt_one

theorem valuation_eq_one_iff {a : K} : (v.valuationSubring hv).valuation a = 1 ↔ v a = 1 :=
  (v.isEquiv_toValuation hv).eq_one_iff_eq_one.trans NNReal.eq_iff

/-- The units of the valuation ring are the elements of absolute value one. -/
theorem isUnit_iff_eq_one {a : v.valuationSubring hv} : IsUnit a ↔ v a = 1 :=
  ((v.valuationSubring hv).valuation_eq_one_iff a).trans valuation_eq_one_iff

/-! ### Consequences of the ultrametric inequality -/

/-- If the natural number `m` divides `n`, then `v n ≤ v m` for a nonarchimedean `v`. -/
theorem _root_.IsNonarchimedean.abs_natCast_le_of_dvd (hv : IsNonarchimedean v) {m n : ℕ}
    (dvd : m ∣ n) : v n ≤ v m :=
  (v.toValuation hv).map_natCast_le_of_dvd dvd

/-- A sum of two elements of an open ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_add_lt (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a < B) (hb : v b < B) : v (a + b) < B :=
  (hv a b).trans_lt (max_lt ha hb)

/-- A sum of two elements of a closed ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_add_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a + b) ≤ B :=
  (hv a b).trans (max_le ha hb)

/-- A difference of two elements of a closed ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_sub_le (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a ≤ B) (hb : v b ≤ B) : v (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact hv.abs_add_le ha (by rwa [v.map_neg])

/-- A difference of two elements of an open ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_sub_lt (hv : IsNonarchimedean v) {a b : K} {B : ℝ}
    (ha : v a < B) (hb : v b < B) : v (a - b) < B := by
  rw [sub_eq_add_neg]
  exact hv.abs_add_lt ha (by rwa [v.map_neg])

/-- A finite sum of elements of a closed ball about zero lies in that ball. -/
theorem _root_.IsNonarchimedean.abs_sum_le_of_forall_le (hv : IsNonarchimedean v) {ι : Type*}
    {s : Finset ι} {f : ι → K} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (v · ≤ B) (fun _ _ ↦ hv.abs_add_le) (by simpa) hf

end AbsoluteValue

end

/- Original module Lib.LinearAlgebra.Determinant.Bounds -/
@[expose] public section

/-!
# Bounds for determinants

This file derives bounds and divisibility properties of a determinant from those of its entries. If
the entries of an `n × n` matrix have absolute value at most `a i * c j`, its determinant has
absolute value at most `n! ∏ a i ∏ c j` (`AbsoluteValue.apply_det_le`), since each term of the
Leibniz formula has one entry from every row and column. In the ultrametric case the factor `n!` is
not needed, and a bound `B ≥ 1` for the entries of a matrix of rank one plus an integral matrix
bounds its determinant (`IsNonarchimedean.apply_det_le_of_sub_mul`). If a matrix factors through
`R ^ r` modulo an ideal `I`, its determinant lies in `I ^ (n - r)` (`det_mem_pow_of_sub_mul_mem`).

Users include `Lib.NumberField.Place.Basic` and `New.WittVanishing.JetElimination.Eliminant`.
-/

namespace Matrix

variable {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]

section AbsoluteValue

variable {K : Type*} [Field K] {w : AbsoluteValue K ℝ} {A : Matrix κ κ K} {a c : κ → ℝ}

variable (w) in
/-- **The Leibniz bound.** If the entries of an `n × n` matrix satisfy `|A i j| ≤ a i * c j`, then
`|det A| ≤ ∏ a i * ∏ c j`, up to a factor `n!` if `w` is archimedean. -/
theorem _root_.AbsoluteValue.apply_det_le (le : ∀ i j, w (A i j) ≤ a i * c j) :
    w A.det ≤ (Fintype.card κ).factorial ^ w.arch * ((∏ i, a i) * ∏ j, c j) := by
  -- Each of the `n!` terms takes one entry from each row and each column.
  have term_le (σ : Equiv.Perm κ) : w (σ.sign • ∏ j, A (σ j) j) ≤ (∏ i, a i) * ∏ j, c j :=
    calc w (σ.sign • ∏ j, A (σ j) j) = ∏ j, w (A (σ j) j) := by
          rw [w.map_units_int_smul, w.map_prod]
      _ ≤ ∏ j, a (σ j) * c j := by
          gcongr with j
          exact le _ j
      _ = (∏ i, a i) * ∏ j, c j := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ a]
  rw [det_apply, ← Fintype.card_perm]
  exact w.sum_le_card_pow_arch_mul ((w.nonneg _).trans (term_le 1)) fun σ _ ↦ term_le σ

/-- For an ultrametric absolute value a determinant is at most the product of bounds on its rows. -/
theorem _root_.IsNonarchimedean.apply_det_le_prod (hw : IsNonarchimedean w)
    (le : ∀ i j, w (A i j) ≤ a i) : w A.det ≤ ∏ i, a i := by
  simpa [AbsoluteValue.arch, hw] using w.apply_det_le (c := 1) (by simpa using le)

end AbsoluteValue

/-- Let `w` be ultrametric, and let `A` differ from the matrix `ρ cᵀ`, of rank at most one, by
entries of absolute value at most `1`. Then up to such entries all rows of `A` are multiples of one
row. -/
theorem _root_.IsNonarchimedean.exists_apply_sub_mul_le {K ι κ : Type*} [Field K] [Finite ι]
    [Nonempty ι] {A : ι → κ → K} {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {ρ : ι → K}
    {c : κ → K} (hA : ∀ i j, w (A i j - ρ i * c j) ≤ 1) :
    ∃ (l : ι) (t : ι → K), ∀ i j, w (A i j - t i * A l j) ≤ 1 := by
  -- Take the row `l` with the largest `ρ l`. The multipliers `t i = ρ i / ρ l` are integral.
  obtain ⟨l, largest⟩ := Finite.exists_max fun i ↦ w (ρ i)
  let t (i) := ρ i / ρ l
  refine ⟨l, t, fun i j ↦ ?_⟩
  have integral : w (t i) ≤ 1 := by simpa [t] using div_le_one_of_le₀ (largest i) (w.nonneg _)
  have multiple : t i * ρ l = ρ i :=
    div_mul_cancel_of_imp fun zero ↦ by simpa [zero] using largest i
  calc _ = w (A i j - ρ i * c j + t i * (ρ l * c j - A l j)) :=
        congrArg w (by linear_combination -c j * multiple)
    _ ≤ 1 := (hw ..).trans (max_le (hA i j) (by grw [map_mul, integral, w.map_sub, hA, mul_one]))

/-- Let `w` be ultrametric, and let `A` differ from the matrix `ρ cᵀ`, of rank at most one, by
entries of absolute value at most `1`. Then a bound `B ≥ 1` on the entries of `A` also bounds its
determinant. -/
theorem _root_.IsNonarchimedean.apply_det_le_of_sub_mul {K : Type*} [Field K] {A : Matrix κ κ K}
    {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {ρ c : κ → K} {B : ℝ} (hB : 1 ≤ B)
    (hA : ∀ i j, w (A i j - ρ i * c j) ≤ 1) (le : ∀ i j, w (A i j) ≤ B) : w A.det ≤ B := by
  -- Subtracting multiples of one row `l` makes the other rows integral.
  cases isEmpty_or_nonempty κ
  · simpa
  obtain ⟨l, r, integral⟩ := hw.exists_apply_sub_mul_le hA
  let t := Function.update (-r) l 0
  let A' := of fun i j ↦ A i j + t i * A l j
  have entry_le (i j) : w (A' i j) ≤ if i = l then B else 1 := by
    split_ifs with eq
    · simpa [A', t, eq] using le l j
    · simpa [A', t, eq, sub_eq_add_neg] using integral i j
  rw [← det_eq_of_forall_row_eq_smul_add_const (A := A') t l (by simp [t]) fun _ _ ↦ rfl]
  simpa using hw.apply_det_le_prod entry_le

/-! ### Determinants in subrings and gradings -/

section Subring

variable {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {Y : Matrix κ κ R}
  (hY : ∀ i j, Y i j ∈ s)
include hY

/-- A subring that contains the entries of a matrix contains its determinant. -/
theorem det_mem_of_forall_mem : Y.det ∈ s := by
  rw [det_apply']
  exact sum_mem fun σ _ ↦ mul_mem (intCast_mem s _) (prod_mem fun i _ ↦ hY (σ i) i)

/-- A subring that contains the entries of a matrix contains those of its adjugate. -/
theorem adjugate_apply_mem (i j) : Y.adjugate i j ∈ s := by
  rw [adjugate_apply]
  exact det_mem_of_forall_mem (by simp [updateRow_apply, Pi.single_apply, ite_mem, hY])

end Subring

/-- In a graded ring, if the entry at `(i, j)` has degree `r i + c j`, then the determinant has
degree `∑ r i + ∑ c j`. -/
theorem det_mem_graded_sum_add_sum {M S : Type*} [AddCommMonoid M] [SetLike S R]
    [AddSubgroupClass S R] (𝒜 : M → S) [SetLike.GradedMonoid 𝒜] {T : Matrix κ κ R} {r c : κ → M}
    (h : ∀ i j, T i j ∈ 𝒜 (r i + c j)) : T.det ∈ 𝒜 (∑ i, r i + ∑ j, c j) := by
  rw [det_apply]
  refine sum_mem fun σ _ ↦ zsmul_mem ?_ _
  rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
  exact SetLike.prod_mem_graded 𝒜 _ _ fun i _ ↦ h (σ i) i

/-- If a matrix of size `n` factors through `R ^ r` modulo an ideal `I`, then its determinant lies
in `I ^ (n - r)`. -/
theorem det_mem_pow_of_sub_mul_mem {ρ : Type*} [Fintype ρ] {I : Ideal R} {T : Matrix κ κ R}
    {C : Matrix κ ρ R}
    {D : Matrix ρ κ R}
    (congruent : ∀ i j, (T - C * D) i j ∈ I) : T.det ∈ I ^ (Fintype.card κ - Fintype.card ρ) := by
  -- Border `T - C D` by the factors. Give its rows the degree `1` and the new columns the degree
  -- `-1`.
  classical
  let 𝒜 (k : ℤ) := I ^ k.toNat
  have : SetLike.GradedMonoid 𝒜 :=
    { one_mem := by simp [𝒜]
      mul_mem k l _ _ ha hb :=
        Ideal.pow_le_pow_right (by omega) (pow_add I .. ▸ Ideal.mul_mem_mul ha hb) }
  let T' := fromBlocks 1 (-D) C (T - C * D)
  have det_eq : T'.det = T.det := by simp [T', det_fromBlocks_one₁₁]
  let row : ρ ⊕ κ → ℤ := Sum.elim 0 1
  let col : ρ ⊕ κ → ℤ := Sum.elim (-1) 0
  have degree : ∀ i j, T' i j ∈ 𝒜 (row i + col j) := by simpa [T', 𝒜, row, col] using congruent
  simpa [𝒜, row, col, det_eq, ← sub_eq_add_neg] using det_mem_graded_sum_add_sum 𝒜 degree

end Matrix

end

/- Original module Lib.NumberField.House.Bounds -/
@[expose] public section

/-!
# The house of an algebraic number

This file collects the elementary inequalities for the house of an element `x` of a number field
`K`, the largest absolute value of a conjugate of `x`. The house is also the largest value of `x` at
an infinite place (`house_le_iff_forall_infinitePlace`), and it does not grow under embeddings of
number fields (`house_map_le`). It makes `𝓞 K` a normed ring (`House.normedCommRing`, a scoped
instance). The trace is a sum of conjugates, so `|Tr x| ≤ [K : ℚ] · house x`
(`abs_trace_le_finrank_mul_house`), which bounds discriminants. These facts are used to compare the
house with the height, and to bound the coefficients of polynomials and of lattice vectors over
`𝓞 K`.
-/

open Module

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {B : ℝ}

/-! ### The house as a norm -/

theorem house_le_iff_forall_embedding {x : K} : house x ≤ B ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B :=
  canonicalEmbedding.norm_le_iff x B

/-- The house of `x` is at most `B` if and only if `|x| ≤ B` at every infinite place. -/
theorem house_le_iff_forall_infinitePlace {x : K} :
    house x ≤ B ↔ ∀ w : InfinitePlace K, w x ≤ B := by
  rw [house_le_iff_forall_embedding, InfinitePlace.le_iff_le]

/-- An embedding of number fields does not increase the house, as an embedding of `L` restricts to
`K`. -/
theorem house_map_le {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ) (x : K) :
    house (φ x) ≤ house x :=
  house_le_iff_forall_embedding.2 fun τ ↦ norm_embedding_le_house x (τ.comp φ)

theorem house_sub_le (x y : K) : house (x - y) ≤ house x + house y := by
  simpa only [house, map_sub] using norm_sub_le _ _

namespace House

/-- The ring of integers with the house, the largest absolute value of a conjugate, as norm. -/
noncomputable scoped instance normedCommRing : NormedCommRing (𝓞 K) :=
  .induced _ _ ((canonicalEmbedding K).comp (algebraMap _ K))
    ((canonicalEmbedding_injective K).comp RingOfIntegers.coe_injective)

@[simp] theorem norm_eq_house (a : 𝓞 K) : ‖a‖ = house (a : K) := rfl

scoped instance : NormOneClass (𝓞 K) := ⟨by simp [house]⟩

end House

/-! ### The trace -/

/-- The trace is the sum of the conjugates. -/
theorem ratCast_trace_eq_sum (x : K) : (Algebra.trace ℚ K x : ℂ) = ∑ τ : K →+* ℂ, τ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm

/-- The absolute value of the trace of `θ` to `ℚ` is at most `[K : ℚ]` times the house of `θ`. -/
theorem abs_trace_le_finrank_mul_house (θ : K) :
    |(Algebra.trace ℚ K θ : ℝ)| ≤ finrank ℚ K * house θ :=
  calc |(Algebra.trace ℚ K θ : ℝ)| = ‖∑ τ : K →+* ℂ, τ θ‖ := by simp [← ratCast_trace_eq_sum]
    _ ≤ ∑ _τ : K →+* ℂ, house θ := norm_sum_le_of_le _ fun τ _ ↦ norm_embedding_le_house θ τ
    _ = finrank ℚ K * house θ := by simp [Embeddings.card]

/-- Let `u` be a family of `d = [K : ℚ]` integers of house at most `B`, and let `I` be the
determinant of their coordinates in an integral basis `ω`. Then `I ^ 2 |D_K| ≤ (d B) ^ (2 d)`. -/
theorem det_sq_mul_abs_discr_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : Basis ι ℤ (𝓞 K))
    {u : ι → 𝓞 K} (le : ∀ i, house (u i : K) ≤ B) :
    ω.det u ^ 2 * |(discr K : ℝ)| ≤ (finrank ℚ K * B) ^ (2 * finrank ℚ K) := by
  -- The left side is, up to sign, the discriminant of `u`, the determinant of the traces of the
  -- `u i * u j`.
  set d := finrank ℚ K
  have discr_eq : Algebra.discr ℤ u = ω.det u ^ 2 * discr K := by
    rw [ω.det_apply, ← discr_eq_discr K ω, ← Algebra.discr_of_matrix_vecMul, ω.toMatrix_map_vecMul]
  have trace_le (i j) : |(Algebra.trace ℤ _ (u i * u j) : ℝ)| ≤ d * B ^ 2 := by
    grw [← Rat.cast_intCast, Algebra.coe_trace_int, abs_trace_le_finrank_mul_house,
      RingOfIntegers.coe_eq_algebraMap, map_mul, house_mul_le, sq,
      mul_le_mul_of_nonneg (le i) (le j) (house_nonneg _) ((house_nonneg _).trans (le j))]
  calc _ = |(Algebra.discr ℤ u : ℝ)| := by simp [discr_eq]
    _ ≤ d.factorial * (d * B ^ 2) ^ d := by
        simpa [Algebra.discr_def, Int.cast_det, ← finrank_eq_card_basis ω, RingOfIntegers.rank]
          using! Matrix.det_le (abv := .abs) trace_le
    _ ≤ _ := by
        grw [d.factorial_le_pow]
        exact le_of_eq (by push_cast; ring)

end NumberField

end

/- Original module Lib.AsymptoticSpectrum.Tensor.Scalars -/
@[expose] public section

/-!
# Scalars for tensors

The tensors of steps 1 and 2 (Seed, Geodesic functional) have algebraic integers as entries, and
step 2 also extends them to non-archimedean valued rings. This file defines one class for both kinds
of scalars, so that tensors are compared in one way over both. A `ValuedSeminormedRing` is a
ring with two sizes, a non-archimedean absolute value `abv` and a ring seminorm `‖·‖`. An array `S`
is compared with arrays `R j` by inequalities `abv (φ S) ≤ C * ‖φ‖ ^ δ * max (abv (φ (R j)))` for
all linear forms `φ`, where `‖φ‖ ≥ 1` bounds the sum of the seminorms of the coefficients
(`ImagesInHull` in `New.Seed.Tensor.Hull`).

* On the ring of integers `𝓞 K` of a number field, `abv` is trivial, so it only tells zero from
  nonzero (`forall_abv_lt_exp_iff`). The seminorm is the house, the largest absolute value of a
  conjugate; it gives the archimedean term of Liouville's inequality in step 2.
* On a valued ring, `abv` is the given valuation, which may vanish on a prime ideal. The seminorm
  is zero, so all linear forms are treated alike in a comparison.
-/

namespace Tensor

/-- A seminormed ring with a valuation, written as a non-archimedean absolute value. The two sizes
are unrelated. The two examples are a valued ring with the zero seminorm, and a ring of algebraic
integers with the trivial absolute value and the house as norm. The seminorm measures the linear
forms by which tensors are compared. -/
class ValuedSeminormedRing (K : Type) extends SeminormedCommRing K where
  /-- The non-archimedean absolute value of the scalars. -/
  abv (K) : Valuation K NNReal
  /-- The seminorm of `1` is at most one; it is zero on a valued ring. -/
  norm_one_le : ‖(1 : K)‖ ≤ 1

export ValuedSeminormedRing (abv)

/-- By the ultrametric inequality, integers have absolute value at most one. -/
@[simp] theorem abv_intCast_le_one {K : Type} [ValuedSeminormedRing K] (n : ℤ) :
    abv K n ≤ 1 :=
  intCast_mem (abv K).integer n

open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical House in
/-- The ring of integers of a number field carries the trivial absolute value. The norm is the
house, the largest absolute value of a conjugate. -/
noncomputable scoped instance : ValuedSeminormedRing (𝓞 K) where
  __ := House.normedCommRing
  abv := 1
  norm_one_le := norm_one.le

/-- For the trivial absolute value a comparison of sizes is a test of vanishing. The inequality
`|s| exp (-x) ≤ max |z j| exp (-y j)`, written with a real threshold `t`, holds if and only if `s`
vanishes whenever the `z j` with `y j ≤ x` do. -/
theorem forall_abv_lt_exp_iff {J : Type} {z : J → 𝓞 K} {y : J → ℝ} {s : 𝓞 K} {x : ℝ} :
    (∀ t, (∀ j, abv (𝓞 K) (z j) < Real.exp (y j + t)) → abv (𝓞 K) s < Real.exp (x + t)) ↔
      ((∀ j, y j ≤ x → z j = 0) → s = 0) := by
  -- A bound that is at most one says that a number vanishes, and a larger bound says nothing.
  classical
  have lt_iff (a : 𝓞 K) (t : ℝ) : abv (𝓞 K) a < Real.exp t ↔ (t ≤ 0 → a = 0) := by
    by_cases ha : a = 0 <;> simp [abv, Valuation.one_apply_of_ne_zero, Real.exp_pos, ha]
  simp only [lt_iff]
  exact ⟨fun bound => by simpa using bound (-x),
    fun vanishes t small le => vanishes fun j cheap => small j (by linarith)⟩

end Tensor

end

/- Original module Lib.Combinatorics.Setoid -/
@[expose] public section

/-!
# Meets, preimages and refinements of equivalence relations

This file collects elementary facts on partitions of a set, given as equivalence relations
(`Setoid`). Preimages of equivalence relations commute with arbitrary meets (`Setoid.comap_iInf`),
and `Setoid.refineFibers` subdivides each fibre of a map by a relation of its own.

These facts are used for partitions of a sample space (`New.Model.Gaussian.Profile.Basic`) and of
tensors (`Lib.AsymptoticSpectrum.Tensor.Image`).
-/

namespace Setoid

variable {α β : Type*} {ι : Sort*}

/-- Two points are related by a meet of equivalence relations if and only if they are related by
each of them. -/
theorem iInf_iff {Y : ι → Setoid α} {a b : α} : (⨅ i, Y i) a b ↔ ∀ i, Y i a b := by
  rw [← sInf_range, sInf_iff, Set.forall_mem_range]

/-- The preimage of a meet of equivalence relations is the meet of their preimages. -/
theorem comap_iInf (f : α → β) (Y : ι → Setoid β) : (⨅ i, Y i).comap f = ⨅ i, (Y i).comap f :=
  gc_map_comap.u_iInf

/-- The partition into the fibres of the map `c`, with the fibre over `i` subdivided by the
equivalence relation `Y i`. -/
abbrev refineFibers (c : α → β) (Y : β → Setoid α) : Setoid α where
  r s t := c s = c t ∧ Y (c s) s t
  iseqv := ⟨fun _ => ⟨rfl, (Y _).refl' _⟩, fun ⟨eq, h⟩ => ⟨eq.symm, eq ▸ (Y _).symm' h⟩,
    fun ⟨eq, h⟩ ⟨eq', h'⟩ => ⟨eq.trans eq', (Y _).trans' h (eq ▸ h')⟩⟩

end Setoid

end

/- Original module Lib.AsymptoticSpectrum.Tensor.Image -/
@[expose] public section

/-!
# Tensors as weighted samples, and their images under `0`–`1` matrices

This folder sets up the tensors that steps 1 and 2 (Seed, Geodesic functional) rank by functionals,
in the manner of Strassen's asymptotic spectrum. This file defines tensors and a preorder on them,
and `Classes`, the main file, makes them an ordered monoid. Then `Scalars` defines the scalars,
`Mass` the arithmetic size of a tensor, and `RealPowers` the rings to which scalars are extended.

A tensor over a commutative ring `K` has one leg (index position) at each *point* `v : V`; in step 2
these are points of a plane. It is given by a finite set `Ω` of *samples*, weights `μ : Ω → K`, and
a partition `κ v` of `Ω` for each `v`; we say that `v` *knows* the part of a sample. The parts index
the leg at `v`, and an entry is the total weight of an intersection of parts. A matrix `M` has the
samples `(i, j)` with the weights `M i j`; one point knows `i`, the other `j`. Merging legs would
change the type of an array `(∀ v, I v) → K`; here it changes only the partitions.

An *image* (`images`) results from applying a `0`–`1` matrix to each leg: the images of `M` are the
`P M Q` with `0`–`1` matrices `P` and `Q`. A *restriction* in Strassen's sense allows all matrices,
and so loses control of the arithmetic size of the entries. A tensor is *simulated* by another if,
after any merging of the points, all its images are images of the other
(`IsSimulatedBy`). Functionals are monotone for this preorder, and for an approximate form `≼` of it
(`New.Seed.Tensor.AsymptoticRestriction`). Main results: dropping indices
(`IsSimulatedBy.of_injective`) or identifying them (`IsSimulatedBy.of_sum_fiber`) gives a simulated
tensor, and for vectors only the subset sums count (`IsSimulatedBy.of_forall_exists_sum_eq`).

Reference: Christandl, Vrana, Zuiddam, Universal points in the asymptotic spectrum of tensors, 2017,
§1.1 (tensors, restriction); Kushilevitz, Nisan, Communication Complexity, 1997, §1.2 (rectangles).
-/

open Finset

namespace Tensor

/-! ### Partitions and boxes -/

/-- A partition of the set `Ω` of samples for each point `v : V`. Its parts index the leg of a
tensor at `v`, and the part of a sample is what `v` *knows* of it. An array `μ i j k` with three
legs has the samples `(i, j, k)`, and each of the three points knows one coordinate. The `2 × 2`
identity matrix needs only two samples of weight `1`, which both points tell apart. -/
abbrev Partitions (V Ω : Type) : Type := V → Setoid Ω

namespace Partitions

variable {V W Ω Θ ι : Type} {Ξ : ι → Type} (κ : Partitions V Ω) (κ' : Partitions V Θ)

/-- The partitions obtained by merging the points along `g`, that is, by moving the leg `v` to the
point `g v`. The partition at `w` is the common refinement of the `κ v` with `g v = w`, and has a
single part if there is no such `v`. -/
@[instance_reducible]
def push (g : V → W) : Partitions W Ω := fun w => ⨅ (v) (_ : g v = w), κ v

/-- The product partitions on pairs of samples: at each point two pairs are equivalent if their
first entries and their second entries are. -/
@[instance_reducible]
def prod : Partitions V (Ω × Θ) := fun v => (κ v).prod (κ' v)

/-- The product partitions on tuples of samples: at each point two tuples are equivalent if their
entries are, index by index. -/
@[instance_reducible]
def pi (κ : ∀ i, Partitions V (Ξ i)) : Partitions V (∀ i, Ξ i) := fun v => @piSetoid _ _ (κ · v)

/-- The partitions in which the point `v` knows the whole sample and the other points know nothing:
into singletons at `v`, and with a single part elsewhere. With any weights this is a vector, a
tensor with one leg, at `v`. -/
abbrev single (Ω : Type) (v : V) : Partitions V Ω := push ⊥ fun _ : Unit => v

/-- The partitions that agree with `κ` at the points of the finite set `Q`, and have a single part
at the other points. -/
abbrev restrict (Q : Finset V) : Partitions V Ω := push (fun v : Q => κ v) (↑)

/-- The *box hull* of a set `E` of samples: the samples that are equivalent, for each point `v`, to
some element of `E` under `κ v`. For the coordinates of a product it is the product of the
projections of `E`. It is the least box (`IsBox`) that contains `E`. -/
def boxHull (E : Set Ω) : Set Ω := {s | ∀ v, ∃ t ∈ E, κ v s t}

/-- The set `E` of samples is a *box*: it contains its box hull. Equivalently, `E` is an
intersection of unions of parts of `κ v`, one union for each `v`. For the coordinates of a product
these are the products of subsets (combinatorial rectangles). -/
def IsBox (E : Set Ω) : Prop := ∀ s ∈ κ.boxHull E, s ∈ E

/-- At all but finitely many points the partition is trivial, so the tensor has only finitely many
legs with more than one index. -/
class HasFiniteSupport : Prop where
  /-- For all but finitely many points all samples are equivalent. -/
  eventually_rel : ∀ᶠ v in .cofinite, ∀ s t, κ v s t

variable {κ κ'}

@[simp] theorem mem_boxHull {E s} : s ∈ κ.boxHull E ↔ ∀ v, ∃ t ∈ E, κ v s t := .rfl

@[simp] theorem push_apply {g : V → W} {w s t} : κ.push g w s t ↔ ∀ v, g v = w → κ v s t :=
  Setoid.iInf_iff.trans (forall_congr' fun _ => Setoid.iInf_iff)

/-- Merging points is right adjoint to pulling partitions back: `κ'` refines `κ.push g` if and only
if `κ'` at `g v` refines `κ` at `v` for all `v`. -/
theorem le_push_iff {g : V → W} {κ' : Partitions W Ω} : κ' ≤ κ.push g ↔ ∀ v, κ' (g v) ≤ κ v :=
  ⟨fun le v _ _ known => push_apply.1 (le _ known) v rfl, fun h _ => le_iInf₂ fun | v, rfl => h v⟩

theorem le_restrict {Q : Finset V} : κ ≤ κ.restrict Q := le_push_iff.2 fun _ => le_rfl

theorem push_val_apply {S : V → Prop} {κ : Partitions (Subtype S) Ω} {v s t} :
    κ.push Subtype.val v s t ↔ ∀ h : S v, κ ⟨v, h⟩ s t :=
  push_apply.trans ⟨fun known mem => known ⟨v, mem⟩ rfl, fun | known, ⟨_, mem⟩, rfl => known mem⟩

@[simp high] theorem restrict_apply {Q : Finset V} {v s t} :
    κ.restrict Q v s t ↔ (v ∈ Q → κ v s t) := push_val_apply

@[simp] theorem prod_apply {v s t} : κ.prod κ' v s t ↔ κ v s.1 t.1 ∧ κ' v s.2 t.2 := .rfl

@[simp] theorem pi_apply {κ : ∀ i, Partitions V (Ξ i)} {v s t} :
    pi κ v s t ↔ ∀ i, κ i v (s i) (t i) := .rfl

@[ext] theorem ext {κ' : Partitions V Ω} (h : ∀ v s t, κ v s t ↔ κ' v s t) : κ = κ' :=
  funext fun v => Setoid.ext (h v)

/-- Partitions that are trivial outside a set `S` of points are given by their values on `S`. -/
theorem eq_push_val {S : V → Prop} {κ' : Partitions (Subtype S) Ω}
    (outside : ∀ v, ¬S v → ∀ s t, κ v s t)
    (inside : ∀ v (h : S v) s t, κ v s t ↔ κ' ⟨v, h⟩ s t) : κ = κ'.push Subtype.val := by
  ext v s t
  rw [push_val_apply]
  by_cases h : S v
  · simp [h, inside]
  · simp [h, outside]

@[simp] theorem push_id : κ.push id = κ := ext (by simp)

@[simp] theorem push_push {W' : Type} (f : V → W) (g : W → W') :
    (κ.push f).push g = κ.push (g ∘ f) :=
  -- Right adjoints compose.
  eq_of_forall_le_iff fun κ' => by
    rw [le_push_iff, le_push_iff, ← Pi.le_def, le_push_iff]
    rfl

theorem subset_boxHull {E} : E ⊆ κ.boxHull E := fun s mem _ => ⟨s, mem, Setoid.refl' ..⟩

theorem isBox_boxHull {E} : κ.IsBox (κ.boxHull E) := fun _ near v =>
  have ⟨_, mem, rel⟩ := near v
  (mem v).imp fun _ => .imp_right ((κ v).trans' rel)

/-- The preimage of a box under a map `e` of samples is a box, provided that for each `v` the part
of `s` at the point `g v` determines the part of `e s` at `v`. In particular a box stays a box when
points are merged. -/
theorem IsBox.preimage {E} (hE : κ.IsBox E) {κ' : Partitions W Θ} (g : V → W) (e : Θ → Ω)
    (known : ∀ v s t, κ' (g v) s t → κ v (e s) (e t)) : κ'.IsBox (e ⁻¹' E) :=
  fun _ near => hE _ fun v => (near (g v)).elim fun t ht => ⟨e t, ht.1, known _ _ _ ht.2⟩

variable (κ) in
/-- Partitions of finite support are equal to `κ.restrict Q` for some finite set `Q` of points. -/
theorem exists_restrict_eq [h : κ.HasFiniteSupport] : ∃ Q, κ.restrict Q = κ := by
  -- Take the points at which the partition has more than one part.
  obtain ⟨Q, hQ⟩ := (Filter.eventually_cofinite.1 h.1).exists_finset
  have outside (v) (hv : v ∉ Q) : ∀ s t, κ v s t := not_not.1 ((hQ v).not.1 hv)
  exact ⟨Q, (eq_push_val outside fun _ _ _ _ => .rfl).symm⟩

instance [Finite V] : κ.HasFiniteSupport := ⟨Set.toFinite _⟩

instance [Subsingleton Ω] : κ.HasFiniteSupport :=
  ⟨.of_forall fun v s t => Subsingleton.elim s t ▸ (κ v).refl' s⟩

instance [h : κ.HasFiniteSupport] (g : V → W) : (κ.push g).HasFiniteSupport := by
  -- For all but finitely many `w`, the partition is trivial at each point over `w`.
  have fibres : ∀ᶠ w in .cofinite, ∀ v, g v = w → ∀ s t, κ v s t :=
    Filter.eventually_comap.1 (h.1.filter_mono (Filter.comap_cofinite_le g))
  exact ⟨fibres.mono (by simp +contextual)⟩

instance [h : κ.HasFiniteSupport] [h' : κ'.HasFiniteSupport] : (κ.prod κ').HasFiniteSupport :=
  ⟨(h.1.and h'.1).mono fun _ h _ _ => ⟨h.1 .., h.2 ..⟩⟩

instance [Finite ι] {κ : ∀ i, Partitions V (Ξ i)} [h : ∀ i, (κ i).HasFiniteSupport] :
    (pi κ).HasFiniteSupport :=
  ⟨(Filter.eventually_all.2 (h · |>.1)).mono fun _ h _ _ _ => h ..⟩

end Partitions

open Partitions

variable {K : Type} [CommRing K] {V W A Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} {τ : Partitions V A} {μ : Ω → K} {ν : Θ → K}

/-! ### Images -/

/-- The product `μ ⊠ ν` of two weights, on pairs of samples. With `Partitions.prod` it gives the
Kronecker product of tensors. -/
@[simp] def kron (μ : Ω → K) (ν : Θ → K) (s : Ω × Θ) : K := μ s.1 * ν s.2

@[inherit_doc] scoped infixl:70 " ⊠ " => Tensor.kron

omit [Fintype Ω] [Fintype Θ] in
theorem kron_one (μ : Ω → K) : μ ⊠ (1 : Θ → K) = (μ ·.1) := funext fun _ => mul_one _

open Classical in
/-- The linear map given by the `0`–`1` matrix `E`: the value at `a` is the total weight of the
samples `s` with `(a, s) ∈ E`. -/
@[simps] noncomputable def fibreSum (E : Set (A × Ω)) : (Ω → K) →ₗ[K] A → K where
  toFun μ a := ∑ s with (a, s) ∈ E, μ s
  map_add' := by simp [funext_iff, sum_add_distrib]
  map_smul' := by simp [funext_iff, mul_sum]

/-- The *images* of the tensor `(κ, μ)`: the arrays obtained by applying a matrix with entries `0`
and `1` to each leg. Tensors are compared through these sets. Formally, the array is indexed by a
set `A` with partitions `τ` (typically a product with its coordinates), and its value at `a` is the
total weight of `{s | (a, s) ∈ E}`, for a box `E` in `A × Ω`. A box is one `0`–`1` matrix for each
leg. For a matrix `M` take `Ω = I × J` and `A = I' × J'`. The boxes are the sets of the
`((i', j'), (i, j))` with `P i' i = 1` and `Q j j' = 1`, so the images are exactly the `P M Q` with
`0`–`1` matrices `P` and `Q`. -/
noncomputable def images (κ : Partitions V Ω) (μ : Ω → K) (τ : Partitions V A) : Set (A → K) :=
  (fibreSum · μ) '' {E | (τ.prod κ).IsBox E}

/-! ### Simulation -/

/-- The tensor `(κ, μ)` is *simulated* by `(κ', ν)`: after any merging `g` of the points, each image
of the first is an image of the second, on every set `A` with partitions `τ`. For example, a
submatrix is simulated by the whole matrix. -/
def IsSimulatedBy (κ : Partitions V Ω) (μ : Ω → K) (κ' : Partitions V Θ) (ν : Θ → K) : Prop :=
  ∀ ⦃W A⦄ (g : V → W) (τ : Partitions W A), images (κ.push g) μ τ ⊆ images (κ'.push g) ν τ

namespace IsSimulatedBy

/-- **Dropping indices.** A subtensor `(κ, μ)` of `(κ', ν)` is simulated by it. Precisely, let `h`
be an injection of samples, and let `B` be the box hull of the `h s` with `μ s ≠ 0`. Suppose that:
* `eq`: `μ s = ν (h s)` whenever `h s ∈ B`;
* `onto`: `ν` vanishes on the members of `B` outside the range of `h`;
* `known`: on the support of `μ`, the part of `h s` for `κ' v` determines that of `s` for `κ v`.

The samples outside `B` do not matter, because the points can drop them, each on its own leg. To
keep the row `0` of a matrix `ν` take `h j = (0, j)`; then `B` lies in this row, and the other rows
are arbitrary. But one cannot keep just the diagonal, for which `B` is the whole matrix. -/
theorem of_injective {h : Ω → Θ} (injective : h.Injective)
    (eq : ∀ s, h s ∈ κ'.boxHull (h '' μ.support) → μ s = ν (h s))
    (onto : ∀ t ∈ ν.support, t ∈ κ'.boxHull (h '' μ.support) → t ∈ Set.range h)
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support, κ' v (h s) (h s') → κ v s s') :
    IsSimulatedBy κ μ κ' ν := by
  -- For a box `E` take the box hull `E'` of the `(a, h s)` with `(a, s) ∈ E` and `μ s ≠ 0`.
  classical
  rintro W A g τ _ ⟨E, box, rfl⟩
  let E' := (τ.prod (κ'.push g)).boxHull (Prod.map id h '' {y ∈ E | μ y.2 ≠ 0})
  have hull {a t} (mem : (a, t) ∈ E') (w) :
      ∃ y ∈ E, μ y.2 ≠ 0 ∧ τ w a y.1 ∧ ∀ v, g v = w → κ' v t (h y.2) := by
    simpa [and_assoc, -Prod.exists] using mem w
  -- By `known`, on the support of `μ` the new box selects the same samples as the old one.
  have mem_iff {a s} (ne : μ s ≠ 0) : (a, h s) ∈ E' ↔ (a, s) ∈ E := by
    refine ⟨fun mem => box _ fun w => ?_, fun mem => subset_boxHull ⟨_, ⟨mem, ne⟩, rfl⟩⟩
    obtain ⟨y, hy, ne', row, part⟩ := hull mem w
    exact ⟨y, hy, row, push_apply.2 fun v eq => known v s ne _ ne' (part v eq)⟩
  have near {a t} (mem : (a, t) ∈ E') : t ∈ κ'.boxHull (h '' μ.support) := fun v => by
    obtain ⟨y, -, ne, -, part⟩ := hull mem (g v)
    exact ⟨h y.2, ⟨y.2, ne, rfl⟩, part v rfl⟩
  -- So the two images agree: compare both with the sum over the `s` with `(a, h s) ∈ E'`.
  refine ⟨E', isBox_boxHull, funext fun a => ?_⟩
  calc ∑ t with (a, t) ∈ E', ν t
    _ = ∑ s with (a, h s) ∈ E', ν (h s) := by
      simp only [sum_filter]
      refine (Fintype.sum_of_injective h injective _ _ (fun t outside => ?_) fun _ => rfl).symm
      exact ite_eq_right_iff.2 fun mem => of_not_not fun ne => outside (onto t ne (near mem))
    _ = ∑ s with (a, h s) ∈ E', μ s :=
      sum_congr rfl fun s mem => (eq s (near (mem_filter.1 mem).2)).symm
    _ = ∑ s with (a, s) ∈ E, μ s := sum_congr_of_eq_on_inter (by grind) (by grind) (by simp)

/-- With the same partitions, the weights `ν` simulate `μ` if they agree with `μ` on the box hull of
the support of `μ`. -/
theorem of_eq {ν : Ω → K} (eq : ∀ t ∈ κ.boxHull μ.support, ν t = μ t) : IsSimulatedBy κ μ κ ν :=
  of_injective Function.injective_id (by simpa [eq_comm] using eq) (by simp) fun _ _ _ _ _ => id

/-- With the same weights, partitions that are finer on the support simulate the given ones. -/
theorem of_le_on_support {κ' : Partitions V Ω}
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support, κ' v s s' → κ v s s') :
    IsSimulatedBy κ μ κ' μ :=
  of_injective Function.injective_id (fun _ _ => rfl) (by simp) known

/-- With the same weights, finer partitions simulate coarser ones. -/
theorem of_le {κ' : Partitions V Ω} (finer : κ' ≤ κ) : IsSimulatedBy κ μ κ' μ :=
  of_le_on_support fun v _ _ _ _ known => finer v known

/-- **Identifying indices.** Let `μ` be the sum of `ν` over the fibres of a map `f` of samples.
Suppose that on the support of `ν`, for each point `v`, the part of `t` for `κ' v` determines that
of `f t` for `κ v`. Then `(κ, μ)` is simulated by `(κ', ν)`. For example, `f (i, j) = j` adds up the
rows of a matrix. -/
theorem of_sum_fiber [DecidableEq Ω] (f : Θ → Ω) (eq : ∀ s, μ s = ∑ t with f t = s, ν t)
    (known : ∀ v, ∀ t ∈ ν.support, ∀ t' ∈ ν.support, κ' v t t' → κ v (f t) (f t')) :
    IsSimulatedBy κ μ κ' ν := by
  -- Pull back the partitions and the boxes along `f`; on the support `κ'` refines these partitions.
  classical
  have refined : IsSimulatedBy (fun v => (κ v).comap f) ν κ' ν := of_le_on_support known
  rintro W A g τ _ ⟨E, box, rfl⟩
  refine refined g τ ⟨Prod.map id f ⁻¹' E, box.preimage id _ ?_, funext fun a => ?_⟩
  · simp +contextual [Setoid.comap_rel]
  · simp [eq, sum_fiberwise_eq_sum_filter]

/-- An entrywise sum arises from the direct sum, with the weight `μ i s` on the sample `(s, i)`, by
forgetting the index `i`, whatever the points know of it. -/
protected theorem sum (μ : Θ → Ω → K) (κ' : Partitions V Θ) :
    IsSimulatedBy κ (∑ i, μ i) (κ.prod κ') fun s => μ s.2 s.1 := by
  classical
  exact of_sum_fiber Prod.fst (by simp [sum_filter, Fintype.sum_prod_type_right])
    fun _ _ _ _ _ => And.left

/-- A point `v` may drop the samples outside an event `E` that is a union of its parts. -/
protected theorem ite {E : Ω → Prop} [DecidablePred E] {v : V} (knows : κ v ≤ .ker E) :
    IsSimulatedBy κ (fun s => if E s then μ s else 0) κ μ := by
  refine of_eq fun t near => ?_
  obtain ⟨s, support, same⟩ := near v
  have kept : E t := (knows same).mpr (ite_ne_right_iff.1 support).1
  simp [kept]

/-- The scalar `γ` simulates the tensor in which one sample has the weight `γ` and all others have
the weight zero. -/
theorem single [DecidableEq Ω] (s : Ω) (γ : K) :
    IsSimulatedBy κ (Pi.single s γ) ⊤ fun _ : Unit => γ :=
  of_sum_fiber (fun _ => s)
    (by simp +contextual [Pi.single_apply, filter_const, apply_ite, eq_comm]) (by simp)

/-- Samples of weight zero may be dropped, and the others renamed. Let `f` be injective with image
containing the support of `ν`, and `μ = ν ∘ f`. If on the support of `μ` the partitions `κ` are the
pull-backs of the partitions `κ'`, each of the two tensors simulates the other. -/
theorem and_of_injective {f : Ω → Θ} (hf : f.Injective) (support : ∀ t, ν t ≠ 0 → t ∈ Set.range f)
    (eq : ∀ s, μ s = ν (f s)) (iff : ∀ v s t, μ s ≠ 0 → μ t ≠ 0 → (κ' v (f s) (f t) ↔ κ v s t)) :
    IsSimulatedBy κ μ κ' ν ∧ IsSimulatedBy κ' ν κ μ := by
  classical
  have extended (t) : ν t = ∑ s with f s = t, μ s := by
    obtain ⟨s, rfl⟩ | outside := em (t ∈ Set.range f)
    · simp [hf.eq_iff, sum_filter, eq]
    · rw [not_not.1 (mt (support t) outside), sum_eq_zero (by grind)]
  exact ⟨of_injective hf (fun s _ => eq s) (fun t ne _ => support t ne)
      fun v s hs t ht => (iff v s t hs ht).1,
    of_sum_fiber f extended fun v s hs t ht => (iff v s t hs ht).2⟩

/-- Renaming the samples and refining the partitions gives a tensor that simulates the given one. -/
theorem of_equiv (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (known : ∀ v s s', κ' v (e s) (e s') → κ v s s') : IsSimulatedBy κ μ κ' ν :=
  of_injective e.injective (fun s _ => eq s) (by simp) fun v s _ s' _ => known v s s'

/-- **For vectors only the subset sums count.** Let there be a single point, so that tensors are
vectors; for the partition `⊥` into singletons the entries are the weights. If each sum of some of
the weights `μ s` is a sum of some of the `ν t`, then all images of the first tensor are images of
the vector `ν`. For example, `(1, 2, 4)` simulates the vector of seven ones. -/
theorem of_forall_exists_sum_eq {κ : Partitions Unit Ω}
    (h : ∀ F : Finset Ω, ∃ G : Finset Θ, ∑ t ∈ G, ν t = ∑ s ∈ F, μ s) : IsSimulatedBy κ μ ⊥ ν := by
  -- Only the place `g ()` of the leg knows samples. So a box `E` is given by a box `H` of rows and
  -- a set `F c` of samples for each class `c` of rows at `g ()`.
  classical
  choose G sum_eq using h
  rintro W A g τ _ ⟨E, box, rfl⟩
  let H := τ.boxHull (Prod.fst '' E)
  let F (c : Quotient (τ (g ()))) : Finset Ω := {s | ∃ b : A, ⟦b⟧ = c ∧ (b, s) ∈ E}
  have slice {a s} : (a, s) ∈ E ↔ a ∈ H ∧ s ∈ F ⟦a⟧ := by
    refine ⟨fun mem => ⟨subset_boxHull ⟨_, mem, rfl⟩, mem_filter.2 ⟨mem_univ s, a, rfl, mem⟩⟩,
      fun ⟨ha, hs⟩ => box (a, s) fun w => ?_⟩
    -- Conversely, at each point `w` such a pair `(a, s)` looks like a member of the box `E`.
    change ∃ z ∈ E, τ w a z.1 ∧ κ.push g w s z.2
    obtain rfl | ne := eq_or_ne (g ()) w
    · obtain ⟨-, b, same, mem⟩ := mem_filter.1 hs
      exact ⟨(b, s), mem, Quotient.exact same.symm, Setoid.refl' ..⟩
    · obtain ⟨_, ⟨z, mem, rfl⟩, same⟩ := ha w
      exact ⟨z, mem, same, by simp [ne]⟩
  -- Replace each `F c` by a set with the same sum. This gives again a box.
  let E' := {z : A × Θ | z.1 ∈ H ∧ z.2 ∈ G (F ⟦z.1⟧)}
  refine ⟨E', fun (a, t) near => ⟨?row, ?entry⟩, funext fun a => ?sum⟩
  case row =>
    -- At each point `w` the row `a` looks like a member of the box `H`.
    refine isBox_boxHull a fun w => ?_
    obtain ⟨⟨b, _⟩, ⟨hb, -⟩, same, -⟩ := near w
    exact ⟨b, hb, same⟩
  case entry =>
    -- The point `g ()` knows the class of `a` and the sample `t`.
    obtain ⟨⟨b, t'⟩, ⟨-, mem : t' ∈ G (F ⟦b⟧)⟩, same, known⟩ := near (g ())
    have part : (⟦a⟧ : Quotient (τ (g ()))) = ⟦b⟧ := Quotient.sound same
    have sample : t = t' := push_apply.1 known () rfl
    exact show t ∈ G (F ⟦a⟧) by rwa [part, sample]
  case sum =>
    by_cases ha : a ∈ H
    · -- The slices at `a` are `G (F ⟦a⟧)` and `F ⟦a⟧`.
      simpa [E', slice, ha] using sum_eq (F ⟦a⟧)
    · -- Both slices are empty.
      simp [E', slice, ha]

theorem trans {Ξ : Type} [Fintype Ξ] {κ'' : Partitions V Ξ} {ξ : Ξ → K}
    (h : IsSimulatedBy κ μ κ' ν) (h' : IsSimulatedBy κ' ν κ'' ξ) : IsSimulatedBy κ μ κ'' ξ :=
  fun _ _ g τ => (h g τ).trans (h' g τ)

/-- Simulation is preserved by merging points. -/
protected theorem push (h : IsSimulatedBy κ μ κ' ν) (f : V → W) :
    IsSimulatedBy (κ.push f) μ (κ'.push f) ν :=
  fun _ _ g τ => by simpa only [push_push] using h (g ∘ f) τ

end IsSimulatedBy

end Tensor

end

/- Original module Lib.AsymptoticSpectrum.Tensor.Classes -/
@[expose] public section

/-!
# The ordered monoid of tensors

This file makes the tensors on a set `V` of points into a preordered commutative monoid `TensorClass
K V`; the functionals of steps 1 and 2 (Seed, Geodesic functional) are monotone multiplicative
functions on it. A tensor over a commutative ring `K` is given by weights `μ` on a finite set of
samples and a partition `κ v` of the samples for each point, trivial at all but finitely many
(`WeightedSamples`). Its *images* result from applying `0`–`1` matrices to the legs. A *tensor
class* (or *class*) is a tensor up to a renaming of the samples, and `a ≤ b` says that after any
merging of the points each image of `a` is an image of `b`.

The Kronecker product is written `+`, because the logarithm of a functional is to be additive and a
class is paired with a real bound for it: in pairs `(a, x)` both entries then add. Direct sums have
no symbol. So `0` is the scalar `1`, the zero tensor is `scalar 0`, and `n • a` is a Kronecker
power. On weights `+`, `∑` and `γ • μ` keep their usual, entrywise sense.

`push y a` puts each leg `v` of `a` at the point `y v`, and merges legs that meet; `map f a` applies
a ring homomorphism `f` to the weights. The *unit tensor* (`ghz`) has the entry `1` where all
indices agree, and `0` elsewhere. A *wire* is a unit tensor with two legs, an identity matrix, by
default of size `2 × 2`. Main result (`TensorClass.exists_push_le_push_add_sum_wire`): to move the
legs of a tensor takes only boundedly many wires from the old positions to the new. A functional `F`
has the distance `d p q = log₂ F (wire p q)`, and by this result `log F` is Lipschitz in the
positions of the legs.
-/

open Finset

namespace Tensor

open Partitions

variable {K K' : Type} [CommRing K] [CommRing K'] {V V' W A B Ω Θ ι : Type} [Fintype Ω] [Fintype Θ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} [κ.HasFiniteSupport] [κ'.HasFiniteSupport]
  {μ : Ω → K} {ν : Θ → K}

/-- A tensor with one leg for each point `v : V`, given by weights on a finite set of samples and a
partition of the samples for each point. The leg at `v` is indexed by the parts of the partition at
`v`, and the entry at a family of parts is the total weight of their intersection. With the
partition `⊥`, into singletons, a point knows the whole sample; with `⊤`, which has one part, it
knows nothing, as all but finitely many points do. The `2 × 2` identity matrix has two samples of
weight `1`, and the partition `⊥` at two points. -/
structure WeightedSamples (K V : Type) [CommRing K] : Type 1 where
  /-- The finite set of samples. -/
  {Ω : Type}
  [fintype : Fintype Ω]
  /-- The partition at each point: which samples the point can tell apart. -/
  partitions : Partitions V Ω
  [finite : partitions.HasFiniteSupport]
  /-- The weights of the samples. -/
  weight : Ω → K

attribute [instance] WeightedSamples.fintype WeightedSamples.finite

/-- The Kronecker product of two tensors: two independent samples. -/
abbrev WeightedSamples.kron (S T : WeightedSamples K V) : WeightedSamples K V :=
  ⟨S.partitions.prod T.partitions, S.weight ⊠ T.weight⟩

variable (K V) in
/-- The *tensor classes* on the points `V`: the tensors up to a renaming of the samples, a bijection
`e` of the samples that respects the weights and the partitions. Addition is the Kronecker product,
and the preorder is simulation (`IsSimulatedBy`). One array has many classes: the `2 × 2` identity
matrix is given by two samples of weight `1`, or by four, two of them of weight `0`, and a weight
may be split among several samples. Images depend on the array only, so such classes lie below each
other (proved here only in cases, such as `IsSimulatedBy.and_of_injective`) and monotone functions
agree on them. The mass (`Mass`) can tell them apart. -/
def TensorClass : Type 1 := Quot fun S T : WeightedSamples K V => ∃ e : S.Ω ≃ T.Ω,
  (∀ s, S.weight s = T.weight (e s)) ∧ ∀ v s t, T.partitions v (e s) (e t) ↔ S.partitions v s t

variable (κ μ) in
/-- The class of the tensor with the partitions `κ` and the weights `μ`. -/
def classOf : TensorClass K V := Quot.mk _ ⟨κ, μ⟩

theorem TensorClass.exists_classOf_eq (a : TensorClass K V) :
    ∃ T : WeightedSamples K V, classOf T.partitions T.weight = a := a.exists_rep

/-- Tensors that differ by a renaming of the samples have the same class. -/
theorem classOf_congr (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (iff : ∀ v s t, κ' v (e s) (e t) ↔ κ v s t) : classOf κ μ = classOf κ' ν :=
  Quot.sound ⟨e, eq, iff⟩

/-- The class of a scalar: a tensor with one sample. Note that `scalar 1` is the `0` of the monoid,
while `scalar 0` is the zero tensor. -/
abbrev TensorClass.scalar (γ : K) : TensorClass K V := classOf ⊤ fun _ : Unit => γ

/-! ### The Kronecker product -/

/-- The neutral element for the Kronecker product is the scalar `1`. -/
instance : Zero (TensorClass K V) := ⟨.scalar 1⟩

/-- The sum `a + b` of two classes is the class of the Kronecker product of their tensors
(`WeightedSamples.kron`), not an entrywise or a direct sum. -/
instance : Add (TensorClass K V) where
  add := Quot.map₂ .kron
    (fun _ _ _ ⟨e, eq, iff⟩ => ⟨.prodCongr (.refl _) e, by simp [eq], by simp [iff]⟩)
    fun _ _ _ ⟨e, eq, iff⟩ => ⟨.prodCongr e (.refl _), by simp [eq], by simp [iff]⟩

/-- The Kronecker product of classes is associative and commutative, with the scalar `1` as neutral
element; `n • a` is the `n`-th Kronecker power. -/
instance : AddCommMonoid (TensorClass K V) where
  add_assoc a b c := Quot.induction_on₃ a b c fun _ _ _ =>
    classOf_congr (.prodAssoc ..) (fun _ => mul_assoc ..) fun _ _ _ => and_assoc.symm
  add_comm a b := Quot.induction_on₂ a b fun _ _ =>
    classOf_congr (.prodComm ..) (fun _ => mul_comm ..) fun _ _ _ => and_comm
  zero_add := Quot.ind fun _ => classOf_congr (.punitProd _) (by simp) (by simp)
  add_zero := Quot.ind fun _ => classOf_congr (.prodPUnit _) (by simp) (by simp)
  nsmul := nsmulRec

/-- The class of the product of two tensors is the sum of their classes. -/
theorem classOf_prod : classOf (κ.prod κ') (μ ⊠ ν) = classOf κ μ + classOf κ' ν := rfl

/-- Multiplying the weights by `γ` is the Kronecker product, written `+`, with the scalar `γ`. -/
theorem classOf_smul (γ : K) : classOf κ (γ • μ) = .scalar γ + classOf κ μ :=
  classOf_congr (Equiv.punitProd _).symm (by simp) (by simp)

@[simp] theorem classOf_one [Unique Ω] : classOf κ (1 : Ω → K) = 0 :=
  classOf_congr (.ofUnique ..) (by simp) fun v s t => by simp [Subsingleton.elim s t]

/-- The class of the product of finitely many tensors is the sum of their classes. -/
theorem classOf_pi [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (κ : ∀ i, Partitions V (Ω i)) [∀ i, (κ i).HasFiniteSupport] (μ : ∀ i, Ω i → K) :
    classOf (.pi κ) (fun s => ∏ i, μ i (s i)) = ∑ i, classOf (κ i) (μ i) := by
  induction card_eq : Fintype.card ι generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 card_eq
    simp [← Pi.one_def]
  | succ n ih =>
    -- Split off one factor `i`.
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, ← ih _ _ (by simp [card_eq]), ← classOf_prod]
    exact classOf_congr (.piSplitAt i Ω) (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
      (by simp [← and_forall_ne (p := fun j => κ j _ _ _) i])

/-- The class of the `n`-th Kronecker power of a tensor is `n •` its class. -/
theorem classOf_pow (n : ℕ) :
    classOf (.pi fun _ : Fin n => κ) (fun s => ∏ l, μ (s l)) = n • classOf κ μ := by
  simp [classOf_pi _ fun _ => μ]

namespace TensorClass

/-! ### Merging points -/

/-- The homomorphism on classes that moves the leg `v` to the point `h v`, and merges the legs in
each fibre of `h` into one (`Partitions.push`). For a matrix on two points, an injective `h` places
rows and columns at two new points, and a constant `h` makes it a vector. -/
def push (h : V → V') : TensorClass K V →+ TensorClass K V' where
  toFun := Quot.map (fun T => ⟨T.partitions.push h, T.weight⟩)
    fun _ _ => .imp fun _ => .imp_right (by simp +contextual)
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' a b := Quot.induction_on₂ a b fun _ _ =>
    classOf_congr (.refl _) (by simp) (by simp [forall_and])

variable (κ μ) in
theorem push_classOf_eq (h : V → V') : push h (classOf κ μ) = classOf (κ.push h) μ := rfl

@[simp] theorem push_id (a : TensorClass K V) : push id a = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]

theorem push_push (f : V → V') (g : V' → W) (a : TensorClass K V) :
    push g (push f a) = push (g ∘ f) a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]

/-- Every class comes from a tensor on a finite set `Q` of points. -/
theorem exists_finset_push_classOf_eq (a : TensorClass K V) :
    ∃ (Q : Finset V) (T : WeightedSamples K Q), push (↑) (classOf T.partitions T.weight) = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨Q, eq⟩ := T.partitions.exists_restrict_eq
  exact ⟨Q, ⟨(T.partitions ·), T.weight⟩, by simp [push_classOf_eq, eq]⟩

/-! ### Images -/

/-- The tensors that arise from a tensor of the class `a` by applying a `0`–`1` matrix to each leg.
They are functions on a set `A`, and the rows of the matrix at `v` are the parts of the partition
`τ v` of `A` (`Tensor.images`). -/
noncomputable def images (a : TensorClass K V) (τ : Partitions V A) : Set (A → K) :=
  a.liftOn (fun T => Tensor.images T.partitions T.weight τ) fun _ _ ⟨e, eq, iff⟩ => by
    have ⟨le, ge⟩ := IsSimulatedBy.and_of_injective e.injective (by simp) eq
      fun v s t _ _ => iff v s t
    simpa using (le id τ).antisymm (ge id τ)

/-- `a ≤ b` says that whatever arises from `a` by merging legs and applying `0`–`1` matrices to them
also arises from `b` in this way (`IsSimulatedBy`). It implies that `a` is a restriction of `b`. -/
instance : Preorder (TensorClass K V) where
  le a b := ∀ ⦃W A⦄ (g : V → W) (τ : Partitions W A), (push g a).images τ ⊆ (push g b).images τ
  le_refl _ _ _ _ _ := le_rfl
  le_trans _ _ _ h h' _ _ g τ := (h g τ).trans (h' g τ)

variable {a b : TensorClass K V} {τ : Partitions V A}

theorem images_classOf : (classOf κ μ).images τ = Tensor.images κ μ τ := rfl

/-- An image stays an image if the points are merged along `h`, for the tensor and for the
partitions of `A` alike. -/
theorem images_subset (h : V → W) : a.images τ ⊆ (push h a).images (τ.push h) :=
  Quot.inductionOn a fun _ => Set.image_mono fun _ box =>
    box.preimage h id fun v _ _ => .imp (push_apply.1 · v rfl) (push_apply.1 · v rfl)

/-- **Currying.** The images on `A` of the Kronecker product (written `+`) of `a` and `(κ, μ)` are
the images of `a` on `A × Ω`, contracted with `μ`. -/
theorem images_add : (a + classOf κ μ).images τ =
    (fun R x => ∑ u, μ u * R (x, u)) '' a.images (τ.prod κ) := by
  -- Let `a` be the class of `T`. A box in `A × (Ω × T.Ω)` is a box in `(A × Ω) × T.Ω`.
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  let e := Equiv.prodAssoc A Ω T.Ω
  let B := {E | (τ.prod (κ.prod T.partitions)).IsBox E}
  let B' := {E | ((τ.prod κ).prod T.partitions).IsBox E}
  have boxes : (e ⁻¹' ·) '' B = B' := by
    refine subset_antisymm ?_ fun E box =>
      ⟨_, box.preimage id e.symm (by simp +contextual [e]), by simp⟩
    rintro _ ⟨E, box, rfl⟩
    exact box.preimage id e (by simp +contextual [e])
  -- Sum first over `T.Ω`, then over `Ω`.
  let Φ (R : A × Ω → K) (x) := ∑ u, μ u * R (x, u)
  have sums (E) : fibreSum E (μ ⊠ T.weight) = Φ (fibreSum (e ⁻¹' E) T.weight) := by
    simp only [Φ, funext_iff, fibreSum_apply, sum_filter, Fintype.sum_prod_type, mul_sum,
      mul_ite, mul_zero]
    exact fun _ => rfl
  rw [add_comm, ← classOf_prod]
  calc (fibreSum · (μ ⊠ T.weight)) '' B
    _ = Φ '' ((fibreSum · T.weight) '' ((e ⁻¹' ·) '' B)) := by simp only [Set.image_image, sums]
    _ = Φ '' ((fibreSum · T.weight) '' B') := by rw [boxes]

/-- The Kronecker product is monotone for simulation. -/
instance : IsOrderedAddMonoid (TensorClass K V) where
  add_le_add_left a b h c W A g τ := by
    obtain ⟨T, rfl⟩ := c.exists_classOf_eq
    simp only [map_add, push_classOf_eq]
    grw [images_add, images_add, h g _]

theorem _root_.Tensor.IsSimulatedBy.classOf_le (h : IsSimulatedBy κ μ κ' ν) :
    classOf κ μ ≤ classOf κ' ν := h

/-! ### Extension of scalars -/

/-- Extension of scalars along `f`: the homomorphism on classes that applies `f` to each weight. -/
def map (f : K →+* K') : TensorClass K V →+ TensorClass K' V where
  toFun := Quot.map (fun T => ⟨T.partitions, f ∘ T.weight⟩)
    fun _ _ => .imp fun _ => .imp_left (by simp +contextual)
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' a b := Quot.induction_on₂ a b fun _ _ => classOf_congr (.refl _) (by simp) (by simp)

variable {f : K →+* K'}

theorem map_classOf : map f (classOf κ μ) = classOf κ (f ∘ μ) := rfl

@[simp] theorem map_push (h : V → W) : map f (push h a) = push h (map f a) :=
  Quot.inductionOn a fun _ => rfl

/-- After any merging `g` of the legs, the images of the extension of a class are the extensions of
its images. -/
theorem images_push_map (g : V → W) {τ : Partitions W A} :
    (push g (map f a)).images τ = (f ∘ ·) '' (push g a).images τ := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [map_classOf, push_classOf_eq, images_classOf, Tensor.images, Set.image_image,
    Function.comp_def, fibreSum]

/-- The order of classes persists after extension of scalars. -/
theorem map_mono (le : a ≤ b) : map f a ≤ map f b :=
  fun _ _ g τ => by grw [images_push_map, images_push_map, le g τ]

/-! ### Unit tensors and wires -/

variable [Fintype A] [Fintype B] [Finite V]

variable (A) in
/-- The unit tensor `∑ i : A, eᵢ ⊗ ⋯ ⊗ eᵢ`, called GHZ (Greenberger–Horne–Zeilinger) tensor in
quantum information: samples in `A` that all points know, with all weights `1`. Its entry is `1` if
all legs have the same index and `0` otherwise. -/
def ghz : TensorClass K V := classOf ⊥ (1 : A → K)

@[simp] theorem map_ghz : map f (ghz A : TensorClass K V) = ghz A := by
  simp [ghz, map_classOf, Function.comp_def, Pi.one_def]

/-- The `n`-th power of the unit tensor on `A` is the unit tensor on `n`-tuples. -/
theorem nsmul_ghz (n : ℕ) : (n • ghz A : TensorClass K V) = ghz (Fin n → A) :=
  (classOf_pow n).symm.trans (classOf_congr (.refl _) (by simp) (by simp [funext_iff]))

/-- A unit tensor is simulated by a unit tensor with at least as many indices. -/
theorem ghz_mono [Nonempty V] (h : Fintype.card A ≤ Fintype.card B) :
    (ghz A : TensorClass K V) ≤ ghz B := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact IsSimulatedBy.of_injective e.injective (by simp) (by simp +contextual [eq_comm]) (by simp)

/-- A value with at most `2 ^ l` possibilities can be written with `l` bits: a unit tensor with at
most `2 ^ l` indices is simulated by `l` unit tensors with two indices, wherever the legs are. -/
theorem push_ghz_le_nsmul [Nonempty V] (f : V → W) {l : ℕ} (h : Fintype.card A ≤ 2 ^ l) :
    push f (ghz A : TensorClass K V) ≤ l • push f (ghz Bool) := by
  rw [← map_nsmul, nsmul_ghz]
  exact IsSimulatedBy.push (ghz_mono (by simpa)) f

/-- A unit tensor with legs at some points is simulated by the unit tensor with legs at all
points. -/
theorem push_ghz_le [Finite V'] (f : V' → V) : push f (ghz A) ≤ (ghz A : TensorClass K V) :=
  IsSimulatedBy.of_le bot_le

variable (K) in
/-- The *wire* from `p` to `q`: the identity matrix on `A` with its legs at `p` and `q`, a unit
tensor with two legs. Where `A` is not given, the index is one bit and the
matrix is `2 × 2`. For `p = q` the legs merge, and the result is a vector of ones at this point. -/
def wire (p q : W) (A : Type := Bool) [Fintype A] : TensorClass K W :=
  push ![p, q] (ghz A)

@[simp] theorem push_wire (y : W → V') (p q : W) :
    push y (wire K p q A) = wire K (y p) (y q) A :=
  (push_push ..).trans (congrArg (push · _) (FinVec.map_eq y ![p, q]).symm)

/-- A wire has no direction. -/
theorem wire_comm (p q : W) : wire K p q A = wire K q p A :=
  classOf_congr (.refl _) (fun _ => rfl) (by simp [Fin.forall_fin_two, and_comm])

/-- **Sending an index along a wire.** Take weights `μ` with two families of partitions, and a map
`i` from the samples to `A` that is constant on the parts of `κ p`. Let each part of `κ w` lie in a
part of `κ' w`; for `w = q` this is asked only of its samples with one value of `i`. Then the tensor
`(κ', μ)` is simulated (`≤`) by the Kronecker product (`+`) of `(κ, μ)` and the identity matrix on
`A` with legs at `p` and `q` (`wire`): the point `p` tells `q` the value of `i`. -/
theorem classOf_le_add_wire {κ κ' : Partitions W Ω} [κ.HasFiniteSupport] [κ'.HasFiniteSupport]
    {p q : W} (i : Ω → A) (knows : κ p ≤ .ker i)
    (learns : ∀ w s t, κ w s t → (q = w → i s = i t) → κ' w s t) :
    classOf κ' μ ≤ classOf κ μ + wire K p q A := by
  -- In the product keep the samples in which the wire carries the index.
  refine IsSimulatedBy.of_injective (h := fun s => (s, i s)) (fun _ _ => congrArg Prod.fst)
    (by simp) ?onto ?known
  case onto =>
    -- The point `p`, leg `0` of the wire, can compare the index with that on the wire.
    refine fun (t, a) _ near => ⟨t, Prod.ext rfl ?_⟩
    obtain ⟨_, ⟨s, -, rfl⟩, part, index⟩ := near p
    calc i t = i s := knows part
      _ = a := (push_apply.1 index 0 rfl).symm
  case known =>
    -- The point `q`, leg `1` of the wire, reads the index off the wire.
    exact fun w s _ t _ ⟨part, index⟩ => learns w s t part (push_apply.1 index 1)

variable (K) in
/-- The `2 × 2` identity matrix with legs at `p` and `r` is simulated (`≤`) by the Kronecker product
(`+`) of the one at `p`, `q` and the one at `q`, `r`, for any third point `q`. -/
theorem wire_le_add_wire (p q r : W) : wire K p r ≤ wire K p q + wire K q r :=
  -- The point `q` knows the bit of the first wire and sends it on to `r`.
  classOf_le_add_wire id (fun _ _ same => push_apply.1 same 1 rfl)
    (by simp +contextual [Fin.forall_fin_two])

/-- **Moving all legs.** For each tensor class `a` there are a finite set `Q` of legs and a number
`n` such that `a` with its legs placed by any map `y'` is simulated by `a` with its legs placed by
any map `y`, times `n` identity matrices of size two (`wire`) between `y v` and `y' v` for each
`v ∈ Q`. This bounds how the value of a monotone multiplicative function depends on the positions of
the legs. -/
theorem exists_push_le_push_add_sum_wire (a : TensorClass K V') : ∃ (Q : Finset V') (n : ℕ),
    ∀ {W} (y y' : V' → W), push y' a ≤ push y a + ∑ v : Q, n • wire K (y v) (y' v) := by
  -- Move the legs one after the other: `moved S` has the legs in `S` at their new points.
  classical
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  refine ⟨Q, Fintype.card T.Ω, fun {W} y y' => ?_⟩
  let moved (S : Finset Q) :=
    classOf (T.partitions.push fun v => if v ∈ S then y' v else y v) T.weight
  suffices ∀ S, moved S ≤ moved ∅ + ∑ v ∈ S, Fintype.card T.Ω • wire K (y v) (y' v) by
    simpa [moved, push_push, push_classOf_eq, Function.comp_def] using this univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert v S new ih =>
    -- The old point `y v` sends the part at `v` to the new one, which takes `#Ω` bits at most.
    have sent : moved (insert v S) ≤ moved S + wire K (y v) (y' v) (Quotient (T.partitions v)) := by
      refine classOf_le_add_wire (⟦·⟧) (fun s t same => ?knows) fun w s t same part => ?learns
      case knows => exact Quotient.sound (push_apply.1 same v (ite_eq_right new))
      -- A leg `u` placed at `w` is `v`, whose part came along the wire, or was there before.
      refine push_apply.2 fun u placed => ?_
      obtain rfl | ne := eq_or_ne u v
      · exact Quotient.exact (part (by simpa using placed))
      · exact push_apply.1 same u (by simpa [ne] using placed)
    have bits : wire K (y v) (y' v) (Quotient (T.partitions v)) ≤
        Fintype.card T.Ω • wire K (y v) (y' v) :=
      push_ghz_le_nsmul _ ((Fintype.card_quotient_le _).trans Nat.lt_two_pow_self.le)
    grw [sent, bits, ih, sum_insert new, add_assoc, add_comm (∑ _ ∈ S, _)]

end TensorClass

end Tensor

end

/- Original module Lib.AsymptoticSpectrum.Tensor.Mass -/
@[expose] public section

/-!
# The mass of a tensor

This file bounds the arithmetic size of a tensor. The logarithm of this size plays the part of the
height in Liouville's inequality for functionals (step 2, Geodesic functional). The scalars `K`
carry a ring seminorm `‖·‖`, which is the house on a ring of algebraic integers and zero on a valued
ring. The *mass* of weights `μ` on a finite set is their ℓ¹-norm for this seminorm (`mass`); it
depends only on the class of a tensor (`TensorClass.mass`). The `n × n` identity matrix of algebraic
integers, given by `n` samples of weight `1`, has mass `n`.

The mass is submultiplicative: bounds `exp h` for it multiply under Kronecker products
(`mass_kron_le_exp`, `TensorClass.mass_sum_le_exp`; the sum `a + b` of two classes is the class of
the Kronecker product). Main result (`norm_dotProduct_le_exp`): on an image of a tensor under
`0`–`1` matrices, a linear form has a value of seminorm at most the product of the two bounds. The
bounds are used in `New.Seed.Tensor.Hull` and `New.Model.Geodesic.ValuedPoints.AdelicLogBounds`;
masses of rows of integral matrices are treated in `Lib.NumberField.House.RowNorm`.
-/

open Finset Real

namespace Tensor

variable {K : Type} [ValuedSeminormedRing K] {V W Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {μ : Ω → K} {ν : Θ → K} {a b : TensorClass K V} {h h' : ℝ}

/-- The mass of the weights `μ`: the sum of their seminorms. -/
def mass {K : Type} [SeminormedAddGroup K] (μ : Ω → K) : ℝ := ∑ s, ‖μ s‖

theorem mass_nonneg {K : Type} [SeminormedAddGroup K] {μ : Ω → K} : 0 ≤ mass μ :=
  sum_nonneg fun _ _ => norm_nonneg _

/-- The mass is submultiplicative: bounds for its logarithm add under products. -/
theorem mass_kron_le_exp (hμ : mass μ ≤ exp h) (hν : mass ν ≤ exp h') :
    mass (μ ⊠ ν) ≤ exp (h + h') :=
  calc mass (μ ⊠ ν) ≤ mass μ * mass ν := by
        rw [mass, mass, mass, sum_mul_sum, ← Fintype.sum_prod_type']
        exact sum_le_sum fun _ _ => norm_mul_le ..
    _ ≤ exp h * exp h' := mul_le_mul hμ hν mass_nonneg (exp_nonneg h)
    _ = _ := (exp_add ..).symm

variable (Ω) in
/-- Weights that are all `1` have a mass of at most their number. -/
theorem mass_one_le : mass (1 : Ω → K) ≤ exp (log (Fintype.card Ω)) := by
  grw [mass, ← le_exp_log, Pi.one_def, ValuedSeminormedRing.norm_one_le]
  simp

namespace TensorClass

variable (a) in
/-- The mass of a class: the mass of the weights of any of its tensors. -/
protected def mass : ℝ :=
  a.liftOn (Tensor.mass ·.weight) fun _ T ⟨e, eq, _⟩ => by
    simp only [Tensor.mass, eq, e.sum_comp (‖T.weight ·‖)]

/-- Merging points preserves the mass. -/
@[simp] theorem mass_push (f : V → W) : (push f a).mass = a.mass :=
  a.inductionOn fun _ => rfl

/-- The scalar `1`, whose class is `0`, has mass at most one. -/
theorem mass_zero_le : (0 : TensorClass K V).mass ≤ exp 0 := by
  simpa using! mass_one_le (K := K) Unit

/-- A wire has two weights `1`, so its mass is at most `2`. -/
theorem mass_wire_le (p q : V) : (wire K p q).mass ≤ exp (log 2) := by
  simpa [wire, ghz] using! mass_one_le (K := K) Bool

/-- Bounds for the logarithm of the mass add under the Kronecker product of two classes. -/
theorem mass_add_le_exp : a.mass ≤ exp h → b.mass ≤ exp h' → (a + b).mass ≤ exp (h + h') :=
  Quot.induction_on₂ a b fun _ _ => mass_kron_le_exp

/-- Bounds for the logarithm of the mass add under finite Kronecker products. -/
theorem mass_sum_le_exp {a : Ω → TensorClass K V} {h : Ω → ℝ} (le : ∀ i, (a i).mass ≤ exp (h i)) :
    (∑ i, a i).mass ≤ exp (∑ i, h i) :=
  sum_hom_rel (r := fun a : TensorClass K V => (a.mass ≤ exp ·)) mass_zero_le
    fun i _ _ => mass_add_le_exp (le i)

end TensorClass

/-- **The value of a linear form on an image.** Let `μ` be the coefficients of a linear form, of
mass at most `exp h`, and let the class `a` have mass at most `exp h'`. Then the value of the form
on an image `R` of `a` has seminorm at most `exp (h + h')`. Here `R` has the same index set as `μ`,
and `κ` gives the partitions of this set. -/
theorem norm_dotProduct_le_exp (hμ : mass μ ≤ exp h) (ha : a.mass ≤ exp h') {κ R}
    (hR : R ∈ a.images κ) : ‖μ ⬝ᵥ R‖ ≤ exp (h + h') := by
  -- The value is the weight of a set `E` of pairs.
  classical
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨E, -, rfl⟩ := hR
  calc _ = ‖∑ z with z ∈ E, (μ ⊠ T.weight) z‖ := by
        simp [dotProduct, sum_filter, Fintype.sum_prod_type, mul_sum]
    _ ≤ mass (μ ⊠ T.weight) := by grw [norm_sum_le, filter_subset, mass]
    _ ≤ _ := mass_kron_le_exp hμ ha

end Tensor

end

/- Original module Lib.NumberField.House.RowNorm -/
@[expose] public section

/-!
# Masses of rows of matrices of algebraic integers

This file treats two archimedean measures of a matrix `a` over the ring of integers of a number
field `K`, with the house, the largest absolute value of a conjugate, as norm. The mass `|aⱼ|` of
the row `j` is the sum of the houses of its entries (`Tensor.mass`); it bounds the `ℓ¹` norm of the
row at every complex embedding. The Hadamard size of `a` is `∑ log (|aⱼ| + 1)`
(`Matrix.hadamardSize`), the logarithm of a bound for the houses of the maximal minors of
`[a | 1]`; it is the `ℓ¹` form, weaker than the `ℓ²` form, of Hadamard's determinant inequality.

The mass of a row is additive when matrices are placed side by side (`mass_fromCols`), and the rows
of a product are bounded by the triangle inequality (`mass_mul_le`). These measures are the
archimedean terms of the inequalities in `New.Model.Gaussian.ProductFormula` (row masses) and
`New.Model.Adelic`.
-/

open NumberField Finset Tensor
open scoped House

noncomputable section

namespace Matrix

variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  (a : Matrix ρ κ (𝓞 K))

/-- The Hadamard size `∑ log (|aⱼ| + 1)` of `a`: the logarithm of the product of the masses of the
rows of `[a | 1]`. By Hadamard's determinant inequality this product bounds the houses of the
maximal minors of `[a | 1]`. -/
def hadamardSize : ℝ := ∑ j, Real.log (mass (a j) + 1)

theorem hadamardSize_nonneg : 0 ≤ a.hadamardSize :=
  sum_nonneg fun _ _ => Real.log_nonneg (le_add_of_nonneg_left mass_nonneg)

@[simp] theorem hadamardSize_fromRows (b : Matrix ι κ (𝓞 K)) :
    (a.fromRows b).hadamardSize = a.hadamardSize + b.hadamardSize := by
  simp [hadamardSize, mass]

omit [Fintype ρ]

@[simp] theorem mass_zero (j) : mass ((0 : Matrix ρ κ (𝓞 K)) j) = 0 := by simp [mass]

@[simp] theorem mass_one [DecidableEq κ] (j) : mass ((1 : Matrix κ κ (𝓞 K)) j) = 1 := by
  simp [mass, Matrix.one_apply, apply_ite]

@[simp] theorem hadamardSize_one [DecidableEq κ] :
    (1 : Matrix κ κ (𝓞 K)).hadamardSize = Fintype.card κ * Real.log 2 := by
  simp [hadamardSize, one_add_one_eq_two]

@[simp] theorem mass_fromCols (b : Matrix ρ ι (𝓞 K)) (j) :
    mass (a.fromCols b j) = mass (a j) + mass (b j) := by
  simp [mass]

@[simp] theorem mass_natCast_smul (q : ℕ) (j) : mass (((q : 𝓞 K) • a) j) = q * mass (a j) := by
  simp [mass, house_nat_mul, Finset.mul_sum]

/-- If the row `k` of `w` has mass at most `c k` for each `k`, then the row `j` of `a w` has mass at
most `∑ k, house (a j k) * c k`. -/
theorem mass_mul_le {w : Matrix κ ι (𝓞 K)} {c : κ → ℝ} (le : ∀ k, mass (w k) ≤ c k) (j) :
    mass ((a * w) j) ≤ ∑ k, house (a j k : K) * c k :=
  calc _ ≤ ∑ i, ∑ k, ‖a j k‖ * ‖w k i‖ := sum_le_sum fun i _ => by
        grw [Matrix.mul_apply, norm_sum_le, norm_mul_le]
    _ = ∑ k, ‖a j k‖ * mass (w k) := by simpa only [mass, Finset.mul_sum] using sum_comm
    _ ≤ ∑ k, ‖a j k‖ * c k := by grw [le]

end Matrix

end
end

/- Original module Definitions.NumberField.Radical -/
@[expose] public section

/-!
# The radical in a number field

Let `K` be a number field. The radical in the `abc` conjecture is a product of norms `N v` of primes
`v` of `K`, each taken once. This file defines its logarithm, divided by `[K : ℚ]` like the
absolute logarithmic height `NumberField.absLogHeight₁`: for a set of primes (`truncatedCount`), and
for the equation `x + (1 - x) = 1` (`logRadical`).
-/

open Module Real NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithm `log N v` of the absolute norm of a prime `v` of a number field. The norm is the
number of elements of the residue field. -/
noncomputable def IsDedekindDomain.HeightOneSpectrum.logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

namespace NumberField

/-- The truncated count `(∑_{v ∈ S} log N v) / [K : ℚ]` of a finite set `S` of primes. Over `ℚ`
it is the logarithm of the product of the primes in `S`. If `S` is the set of primes at which a
point meets a divisor, it is Vojta's counting function with every multiplicity truncated at one.
It has the junk value `0` for an infinite set. -/
noncomputable def truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ᶠ v ∈ S, v.logNorm) / finrank ℚ K

/-- The logarithmic radical of the triple `x + (1 - x) = 1`: the truncated count of the primes at
which `x` reduces to `0`, `1` or `∞`, that is, at which `x` or `x - 1` is not a unit (a unit has
multiplicative valuation `1`). For `K = ℚ`, nonzero coprime integers `a + b = c` and
`x = a / c` it is the logarithm of the radical of `a b c`. Unlike `absLogHeight₁`, it depends on
`K`: it can shrink when `K` is enlarged, at primes that ramify; hence the discriminant term in the
`abc` theorems. It has the junk value `0` for `x = 0` and `x = 1`. -/
noncomputable def logRadical (x : K) : ℝ :=
  truncatedCount {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1}

end NumberField

end

/- Original module Lib.NumberField.House.MeanLogNorm -/
@[expose] public section

/-!
# The norm and the mean logarithm of the conjugates

This file studies the norm in a number field `F` of degree `d`. Its absolute value is the product of
the `|σ x|` over the `d` complex embeddings `σ` (`abs_norm_eq_prod_embeddings`), so a nonzero
algebraic integer with small conjugates divides a small positive integer
(`exists_dvd_natCast_le_pow`). For `x ≠ 0`, the normalised log norm
`normalizedLogAbsNorm x = log |N x| / d` is the mean of the `log |σ x|`
(`normalizedLogAbsNorm_eq_expect`). It turns products of nonzero elements into sums
(`normalizedLogAbsNorm_mul`), is nonnegative on algebraic integers (`normalizedLogAbsNorm_nonneg`),
and lies between `log q` and `log q'` if all `|σ x|` lie between `q > 0` and `q' ≥ 1`
(`log_le_normalizedLogAbsNorm`, `normalizedLogAbsNorm_le_log_of_house_le`). It is the degree of the
divisor of `x` at the finite primes, divided by `d` (`Lib.NumberField.Order`), and bounds the primes
that divide a nonzero algebraic integer by the size of its conjugates.
-/

open Module Real
open scoped BigOperators

namespace NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- The *normalised log norm* `log |N x| / [F : ℚ]`, where `N` is the norm to `ℚ`. For `x ≠ 0` it is
the mean of `log |σ x|` over the complex embeddings `σ`; for `x = 0` it is `0`. -/
noncomputable def normalizedLogAbsNorm (x : F) : ℝ := log |(Algebra.norm ℚ x : ℝ)| / finrank ℚ F

theorem normalizedLogAbsNorm_nonneg (a : 𝓞 F) : 0 ≤ normalizedLogAbsNorm (a : F) := by
  rw [normalizedLogAbsNorm, ← Algebra.coe_norm_int, Rat.cast_intCast, log_abs]
  positivity [log_intCast_nonneg (Algebra.norm ℤ a)]

@[simp]
theorem normalizedLogAbsNorm_natCast (n : ℕ) : normalizedLogAbsNorm (n : F) = log n := by
  simp [normalizedLogAbsNorm, Algebra.norm_natCast, finrank_pos.ne']

@[simp]
theorem normalizedLogAbsNorm_one : normalizedLogAbsNorm (1 : F) = 0 := by
  simp [normalizedLogAbsNorm]

theorem normalizedLogAbsNorm_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbsNorm (x * y) = normalizedLogAbsNorm x + normalizedLogAbsNorm y := by
  simp [normalizedLogAbsNorm, log_mul, hx, hy, add_div]

/-! ### The norm as the product of the conjugates -/

/-- The absolute value of the norm is the product of those of the conjugates. -/
theorem abs_norm_eq_prod_embeddings (x : F) :
    |(Algebra.norm ℚ x : ℝ)| = ∏ σ : F →+* ℂ, ‖σ x‖ := by
  rw [← Complex.norm_ratCast, ← norm_prod, ← eq_ratCast (algebraMap ℚ ℂ),
    Algebra.norm_eq_prod_embeddings ℚ ℂ x]
  exact congrArg _ (Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ ↦ rfl).symm

/-- A nonzero algebraic integer of house at most `R` (a bound for the absolute values of its
conjugates) divides a positive integer that is at most `R ^ [F : ℚ]`, namely its absolute norm. -/
theorem exists_dvd_natCast_le_pow {z : 𝓞 F} (ne : z ≠ 0) {R : ℝ} (le : house (z : F) ≤ R) :
    ∃ N : ℕ, 0 < N ∧ z ∣ N ∧ N ≤ R ^ finrank ℚ F := by
  refine ⟨(Ideal.span {z}).absNorm, by simpa [pos_iff_ne_zero],
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _), ?_⟩
  calc _ = |(Algebra.norm ℚ (z : F) : ℝ)| := by simp [← Algebra.coe_norm_int]
    _ ≤ _ := by
      grw [abs_norm_eq_prod_embeddings, norm_embedding_le_house, Finset.prod_const,
        Finset.card_univ, Embeddings.card, le]
      exact house_nonneg _

/-- The sum of `log |σ x|` over the complex embeddings `σ` is `log |N x|`. -/
theorem sum_log_norm_embedding (x : F) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log (Algebra.norm ℚ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [← log_prod (by simp [hx]), ← abs_norm_eq_prod_embeddings, log_abs]

/-- The normalised log norm of `x` is the mean of `log |σ x|` over the complex embeddings `σ`;
for `x = 0` both sides are `0`, as `log 0 = 0`. -/
theorem normalizedLogAbsNorm_eq_expect (x : F) :
    normalizedLogAbsNorm x = 𝔼 σ : F →+* ℂ, log ‖σ x‖ := by
  rw [normalizedLogAbsNorm, log_abs, ← sum_log_norm_embedding, Fintype.expect_eq_sum_div_card,
    Embeddings.card]

/-- If all conjugates of `x` have absolute value at least `q > 0`, then
`normalizedLogAbsNorm x ≥ log q`. -/
theorem log_le_normalizedLogAbsNorm {x : F} {q : ℝ} (hq : 0 < q) (h : ∀ σ : F →+* ℂ, q ≤ ‖σ x‖) :
    log q ≤ normalizedLogAbsNorm x := by
  rw [normalizedLogAbsNorm_eq_expect]
  exact Finset.le_expect Finset.univ_nonempty fun σ _ => log_le_log hq (h σ)

/-- If all conjugates of `x` have absolute value at most `q`, where `q ≥ 1`, then
`normalizedLogAbsNorm x ≤ log q`. -/
theorem normalizedLogAbsNorm_le_log_of_house_le {x : F} {q : ℝ} (hq : 1 ≤ q) (h : house x ≤ q) :
    normalizedLogAbsNorm x ≤ log q := by
  rw [normalizedLogAbsNorm_eq_expect]
  refine Finset.expect_le Finset.univ_nonempty fun σ _ => ?_
  obtain rfl | hx := eq_or_ne x 0
  · simpa using log_nonneg hq
  · exact log_le_log (by simpa) ((norm_embedding_le_house x σ).trans h)

end NumberField

end

/- Original module Lib.Valuation.Discrete.Basic -/
@[expose] public section

/-!
# The order at a discrete valuation

This file turns a multiplicative discrete valuation into the additive order of vanishing. Let `v` be
a valuation on a field `K` with values in `ℤᵐ⁰`. The *order* `v.ord x` of `x ≠ 0` is the integer
with `v x = exp (-v.ord x)`; it is additive on products.

If `π` has order one at `v`, and `w` is a valuation with the same valuation ring, then
`w.ord x = w.ord π * v.ord x` (`IsEquiv.ord_eq_mul`), because `x` is a unit times a power of `π`.
The factor `w.ord π` is the ramification index. The orders at a place of a curve, at a prime of a
Dedekind domain and at a discrete valuation ring are all special cases of `ord`.
-/

open WithZero

namespace Valuation

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K}

/-- The order of vanishing of `x` at `v`: the integer `n` with `v x = exp (-n)`. By convention
`v.ord 0 = 0`. -/
def ord (x : K) : ℤ := -log (v x)

/-- Elements with the same value, at valuations of possibly different fields, have the same
order. -/
theorem ord_congr {L : Type*} [Field L] {w : Valuation L ℤᵐ⁰} {y : L} (eq : v x = w y) :
    v.ord x = w.ord y :=
  congr(-log $eq)

@[simp] theorem ord_zero : v.ord 0 = 0 := by simp [ord]

@[simp] theorem ord_one : v.ord 1 = 0 := by simp [ord]

@[simp] theorem ord_neg (x : K) : v.ord (-x) = v.ord x := by simp [ord]

@[simp] theorem ord_inv (x : K) : v.ord x⁻¹ = -v.ord x := by simp [ord]

@[simp] theorem ord_pow (x : K) (n : ℕ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]

@[simp] theorem ord_zpow (x : K) (n : ℤ) : v.ord (x ^ n) = n * v.ord x := by simp [ord]

theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y := by
  simp [ord, log_mul, hx, hy, add_comm]

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x / y) = v.ord x - v.ord y := by
  rw [div_eq_mul_inv, v.ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]

/-- The order of a product of nonzero elements is the sum of their orders. -/
theorem ord_prod {ι : Type*} {s : Finset ι} {x : ι → K} (hx : ∀ i ∈ s, x i ≠ 0) :
    v.ord (∏ i ∈ s, x i) = ∑ i ∈ s, v.ord (x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp_all [v.ord_mul, Finset.prod_eq_zero_iff]

/-- The value of a nonzero element is the exponential of minus its order. -/
theorem apply_eq_exp_neg_ord (hx : x ≠ 0) : v x = exp (-v.ord x) := by
  rw [ord, neg_neg, exp_log (v.ne_zero_iff.mpr hx)]

/-- A nonzero element has order at least `n` if and only if its value is at most `exp (-n)`. -/
theorem le_ord_iff (hx : x ≠ 0) {n : ℤ} : n ≤ v.ord x ↔ v x ≤ exp (-n) := by
  rw [v.apply_eq_exp_neg_ord hx, exp_le_exp, neg_le_neg_iff]

/-- Of two nonzero elements, the one with the larger order has the smaller value. -/
theorem ord_le_ord_iff (hx : x ≠ 0) (hy : y ≠ 0) : v.ord x ≤ v.ord y ↔ v y ≤ v x := by
  rw [v.le_ord_iff hy, ← v.apply_eq_exp_neg_ord hx]

/-- The elements of nonnegative order form the valuation ring. -/
theorem ord_nonneg_iff : 0 ≤ v.ord x ↔ v x ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.le_ord_iff hx, neg_zero, exp_zero]

/-- A nonzero element has positive order if and only if it lies in the maximal ideal. -/
theorem ord_pos_iff (hx : x ≠ 0) : 0 < v.ord x ↔ v x < 1 := by
  rw [v.apply_eq_exp_neg_ord hx, ← exp_zero, exp_lt_exp, neg_lt_zero]

/-- A nonzero element has order zero if and only if it is a unit of the valuation ring. -/
theorem ord_eq_zero_iff (hx : x ≠ 0) : v.ord x = 0 ↔ v x = 1 := by
  rw [v.apply_eq_exp_neg_ord hx, exp_eq_one, neg_eq_zero]

variable {v} {π ϖ : K}

/-- If `v` takes every value, then every integer is the order of a nonzero element. -/
theorem exists_ord_eq (onto : Function.Surjective v) (n : ℤ) : ∃ x ≠ 0, v.ord x = n := by
  obtain ⟨x, hx⟩ := onto (exp (-n))
  exact ⟨x, v.ne_zero_iff.1 (by simp [hx]), by simp [ord, hx]⟩

theorem ne_zero_of_ord_eq_one (hπ : v.ord π = 1) : π ≠ 0 := fun zero ↦ by simp [zero] at hπ

/-! ### Valuations with the same ring -/

namespace IsEquiv

/-- If `w` has the same valuation ring as `v` and `π` has order one at `v`, then
`w x = w π ^ v.ord x` for all `x ≠ 0`. -/
theorem eq_zpow_ord {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation K Γ}
    (equiv : v.IsEquiv w) (hπ : v.ord π = 1) (hx : x ≠ 0) : w x = w π ^ v.ord x := by
  rw [← map_zpow₀, ← equiv.eq_iff, v.apply_eq_exp_neg_ord hx,
    v.apply_eq_exp_neg_ord (zpow_ne_zero _ (ne_zero_of_ord_eq_one hπ)), ord_zpow, hπ, mul_one]

variable {w : Valuation K ℤᵐ⁰} (equiv : v.IsEquiv w) (hπ : v.ord π = 1)
include equiv hπ

/-- The ramification index `w.ord π` of `w` over `v` is positive. -/
theorem ord_pos : 0 < w.ord π := by
  have π_ne : π ≠ 0 := ne_zero_of_ord_eq_one hπ
  rw [w.ord_pos_iff π_ne, ← equiv.lt_one_iff_lt_one, ← v.ord_pos_iff π_ne, hπ]
  exact one_pos

/-- If `w` has the same valuation ring as `v` and `π` has order one at `v`, then the order at `w` is
the order at `v` times the ramification index `w.ord π`. -/
theorem ord_eq_mul (x : K) : w.ord x = w.ord π * v.ord x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · simp [ord, equiv.eq_zpow_ord hπ hx, mul_comm]

/-- Two valuations with the same valuation ring are equal if each has an element of order one. -/
theorem eq_of_ord_eq_one (hϖ : w.ord ϖ = 1) : v = w := by
  have unramified : w.ord π = 1 :=
    Int.eq_one_of_mul_eq_one_right (equiv.ord_pos hπ).le (equiv.ord_eq_mul hπ ϖ ▸ hϖ)
  ext x
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.apply_eq_exp_neg_ord hx, w.apply_eq_exp_neg_ord hx, equiv.ord_eq_mul hπ, unramified,
      one_mul]

/-- Two valuations with the same valuation ring are equal if `v` has an element of order one, and
some element has a pole at `v` and no higher pole at `w`. -/
theorem eq_of_ord_neg (pole : v.ord x < 0) (le : v.ord x ≤ w.ord x) : v = w :=
  -- The order at `w` is `e ≥ 1` times that at `v`, and `e > 1` would raise the pole of `x`.
  have unramified : w.ord π = 1 := by nlinarith [equiv.ord_pos hπ, equiv.ord_eq_mul hπ x]
  equiv.eq_of_ord_eq_one hπ unramified

end IsEquiv

end Valuation

end

/- Original module Lib.Valuation.Discrete.Dedekind -/
@[expose] public section

/-!
# The order at a prime of a Dedekind domain

This file describes fractional ideals and approximation in terms of orders of vanishing. Let `R` be
a Dedekind domain with fraction field `K`, and `v` a nonzero prime of `R`. The *order* `v.ord x` of
`x ≠ 0` is the exponent of `v` in the factorisation of the fractional ideal `(x)` (`ord_eq_count`).

An element lies in a nonzero fractional ideal `I` if and only if at each prime it vanishes at least
to the exponent of `I` (`FractionalIdeal.mem_iff_forall_valuation_le`), by the factorisation into
primes. Given elements `a v` of `K`, integral at `v` for almost all `v`, some `y` is as near to
`a v` as required at finitely many primes, with `y - a v` integral at all others
(`exists_valuation_sub_le`); clear denominators and apply the Chinese remainder theorem. The results
are used for divisors on curves and for orders in number fields.
-/

open Module Function nonZeroDivisors

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-! ### Orders -/

/-- The order of vanishing of `x` at the prime `v`, with the junk value `v.ord 0 = 0`. The rules for
products, quotients and powers are those of `Valuation.ord`. -/
noncomputable abbrev ord (x : K) : ℤ := (v.valuation K).ord x

/-- The `v`-adic valuation of a nonzero element is the exponential of minus its order. -/
theorem valuation_eq_exp_neg_ord {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-v.ord x) := Valuation.apply_eq_exp_neg_ord _ hx

/-- A nonzero element has order at least `n` if and only if its valuation is at most `exp (-n)`. -/
theorem le_ord_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    n ≤ v.ord x ↔ v.valuation K x ≤ WithZero.exp (-n) := Valuation.le_ord_iff _ hx

theorem ord_nonneg_iff {x : K} : 0 ≤ v.ord x ↔ v.valuation K x ≤ 1 := Valuation.ord_nonneg_iff _

theorem ord_eq_zero_iff {x : K} (hx : x ≠ 0) : v.ord x = 0 ↔ v.valuation K x = 1 :=
  Valuation.ord_eq_zero_iff _ hx

/-- The elements of `R` have nonnegative order. -/
theorem ord_algebraMap_nonneg (a : R) : 0 ≤ v.ord (algebraMap R K a) :=
  v.ord_nonneg_iff.2 (v.valuation_le_one a)

/-- A nonzero element of `R` has order at least `e` if and only if it lies in `v ^ e`. -/
theorem le_ord_iff_mem_pow {a : R} (ha : a ≠ 0) {e : ℕ} :
    e ≤ v.ord (algebraMap R K a) ↔ a ∈ v.asIdeal ^ e := by
  rw [v.le_ord_iff (by simpa), valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

variable (K) in
/-- Every integer is the order of a nonzero element of `K`. -/
theorem exists_ord_eq (n : ℤ) : ∃ x : K, x ≠ 0 ∧ v.ord x = n :=
  Valuation.exists_ord_eq (v.valuation_surjective K) n

/-! ### Exponents of fractional ideals -/

/-- Induction on a nonzero ideal by its factorisation into primes. -/
@[elab_as_elim]
theorem _root_.Ideal.induction_on_heightOneSpectrum {P : Ideal R → Prop} {I : Ideal R} (hI : I ≠ ⊥)
    (top : P ⊤) (mul : ∀ (v : HeightOneSpectrum R) I, I ≠ ⊥ → P I → P (v.asIdeal * I)) : P I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ I unit => rwa [Ideal.isUnit_iff.1 unit]
  | h₃ I _ ne prime ih => exact mul (.ofPrime prime) I ne (ih ne)

/-- The order of `x` at `v` is the exponent of `v` in the fractional ideal generated by `x`. -/
theorem ord_eq_count (x : K) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
  -- For `x = a / b` both are the difference of the exponents of `v` in `a` and `b`.
  obtain rfl | hx := eq_or_ne x 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero hx
  rw [FractionalIdeal.count_well_defined K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx)
    (a := b) (J := .span {a}) (by simp [div_eq_inv_mul])]
  simp [Valuation.ord, valuation_of_algebraMap, v.intValuation_if_neg ha,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero b), neg_add_eq_sub]

open FractionalIdeal in
/-- **To contain is to divide.** One nonzero fractional ideal lies in another if and only if its
exponent at each prime is at least that of the other. -/
theorem _root_.FractionalIdeal.le_iff_forall_count_le {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) : I ≤ J ↔ ∀ v : HeightOneSpectrum R, count K v J ≤ count K v I := by
  -- If so, `I / J` is a product of powers of primes with nonnegative exponents, so it is integral.
  refine ⟨fun le v ↦ count_mono K v hI le, fun le ↦ (div_le_one₀ hJ.bot_lt).1 ?_⟩
  have nonneg (v) : 0 ≤ count K v (I / J) := by simp [div_eq_mul_inv, count_mul, count_inv, *]
  rw [← finprod_heightOneSpectrum_factorization' K (div_ne_zero hI hJ)]
  refine finprod_induction (· ≤ 1) le_rfl (fun _ _ ↦ mul_le_one') fun v ↦ ?_
  exact zpow_le_one₀ (coeIdeal_ne_zero.2 v.ne_bot).bot_lt coeIdeal_le_one (nonneg v)

/-- The order of a nonzero element of a fractional ideal is at least the exponent of the ideal. -/
theorem count_le_ord {I : FractionalIdeal R⁰ K} {x : K} (hxI : x ∈ I)
    (hx : x ≠ 0) : FractionalIdeal.count K v I ≤ v.ord x := by
  rw [v.ord_eq_count]
  exact FractionalIdeal.count_mono K v (by simpa) (by simpa)

/-- An element lies in a nonzero fractional ideal if and only if its valuation at each prime is at
most `exp (-n)`, where `n` is the exponent of that prime in the ideal. -/
theorem _root_.FractionalIdeal.mem_iff_forall_valuation_le {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    {x : K} : x ∈ I ↔ ∀ v : HeightOneSpectrum R, v.valuation K x ≤ .exp (-I.count K v) := by
  -- For `x ≠ 0` compare the exponents of `I` with those of the ideal `(x)`.
  obtain rfl | hx := eq_or_ne x 0
  · simp [I.zero_mem]
  rw [← I.spanSingleton_le_iff_mem, FractionalIdeal.le_iff_forall_count_le (by simpa) hI]
  simp only [← ord_eq_count, le_ord_iff _ hx]

variable (K) in
/-- Any integers `n v`, almost all zero, are the exponents of a nonzero fractional ideal. -/
theorem _root_.FractionalIdeal.exists_count_eq {n : HeightOneSpectrum R → ℤ}
    (hn : HasFiniteSupport n) :
    ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ ∀ v, FractionalIdeal.count K v I = n v :=
  ⟨∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ n v,
    finprod_ne_zero fun v ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot),
    fun v ↦ FractionalIdeal.count_finprod K v n hn⟩

open FractionalIdeal in
/-- The exponent of `v` in a nonzero fractional ideal is the order of one of its nonzero
elements. -/
theorem exists_mem_ord_eq_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∃ x ∈ I, x ≠ 0 ∧ v.ord x = FractionalIdeal.count K v I := by
  -- Otherwise all orders at `v` would be larger, so that `I ≤ v I`.
  classical
  by_contra! larger
  have hv : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.2 v.ne_bot
  have le : I ≤ v.asIdeal * I := fun x mem ↦ by
    obtain rfl | hx := eq_or_ne x 0
    · exact FractionalIdeal.zero_mem _
    refine (mem_iff_forall_valuation_le (mul_ne_zero hv hI)).2 fun w ↦ (w.le_ord_iff hx).1 ?_
    rw [count_mul K w hv hI, count_maximal]
    grind [w.count_le_ord mem hx]
  simpa [count_mul K v hv hI, count_self] using count_mono K v hI le

variable (K) in
/-- Given integers `n w`, almost all zero, some nonzero element has order at least `n w` at every
prime `w`, with equality at `v`. -/
theorem exists_ord_eq_and_forall_le_ord {n : HeightOneSpectrum R → ℤ} (hn : HasFiniteSupport n) :
    ∃ x : K, x ≠ 0 ∧ v.ord x = n v ∧ ∀ w, n w ≤ w.ord x := by
  obtain ⟨I, hI, count_eq⟩ := FractionalIdeal.exists_count_eq K hn
  obtain ⟨x, mem, hx, ord_eq⟩ := v.exists_mem_ord_eq_count hI
  exact ⟨x, hx, ord_eq.trans (count_eq v), fun w ↦
    (count_eq w).ge.trans (w.count_le_ord mem hx)⟩

/-- An element of `K` has order zero at all but finitely many primes. -/
@[fun_prop]
theorem hasFiniteSupport_ord (x : K) :
    HasFiniteSupport fun v : HeightOneSpectrum R ↦ v.ord x := by
  simp only [ord_eq_count]
  exact FractionalIdeal.finite_factors _

/-- An element of `K` has finitely many poles. -/
theorem finite_setOf_ord_neg (x : K) : {v : HeightOneSpectrum R | v.ord x < 0}.Finite :=
  (hasFiniteSupport_ord x).subset fun _ pole ↦ pole.out.ne

/-- A nonzero element of `K` is a unit at all but finitely many primes. -/
theorem finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite :=
  Set.Finite.subset (hasFiniteSupport_ord x) fun v hv ↦ (v.ord_eq_zero_iff hx).not.mpr hv

/-- A nonzero element of `R` lies in only finitely many primes. -/
theorem eventually_notMem {a : R} (ha : a ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum R in .cofinite, a ∉ v.asIdeal := by
  simpa using Ideal.finite_factors (I := .span {a}) (by simpa)

/-! ### Approximation -/

/-- **Chinese remainder theorem.** Given exponents `e v`, almost all zero, and elements `a v` of
`R`, some `y` is congruent to `a v` modulo `v ^ e v` at every prime `v`. -/
theorem exists_forall_sub_mem_pow {e : HeightOneSpectrum R → ℕ} (he : e.HasFiniteSupport)
    (a : HeightOneSpectrum R → R) :
    ∃ y, ∀ v : HeightOneSpectrum R, y - a v ∈ v.asIdeal ^ e v := by
  obtain ⟨y, hy⟩ : ∃ y, ∀ v ∈ he.toFinset, y - a v ∈ v.asIdeal ^ e v :=
    exists_forall_sub_mem_ideal _ _ (prime := fun v _ ↦ v.prime)
      (coprime := fun _ _ _ _ ↦ mt HeightOneSpectrum.ext) fun v ↦ a v
  refine ⟨y, fun v ↦ ?_⟩
  by_cases zero : e v = 0
  · simp [zero]
  · exact hy v (he.mem_toFinset.2 zero)

/-- **Strong approximation.** Given integers `n v`, almost all zero, and elements `a v` of `K`,
with `a v` integral at `v` for almost all `v`, there is a `y ∈ K` such that `y - a v` has valuation
at most `exp (n v)` at every prime `v`. Only the primes of `R` occur, no infinite places. -/
theorem exists_valuation_sub_le {n : HeightOneSpectrum R → ℤ} (hn : n.HasFiniteSupport)
    {a : HeightOneSpectrum R → K} (integral : ∀ᶠ v in .cofinite, valuation K v (a v) ≤ 1) :
    ∃ y : K, ∀ v : HeightOneSpectrum R, v.valuation K (y - a v) ≤ .exp (n v) := by
  -- Outside a finite set `S` of primes `a v` is near to `0`. On `S` write `a v = b v / d` with a
  -- common denominator `d`, and put `b v = 0` at the other primes.
  obtain ⟨S, small⟩ : ∃ S : Finset _, ∀ v ∉ S, valuation K v (a v) ≤ .exp (n v) :=
    ⟨(Set.Finite.union integral hn).toFinset, by simp +contextual⟩
  obtain ⟨⟨d, hd⟩, multiples⟩ := IsLocalization.exist_integer_multiples R⁰ S a
  have ne : algebraMap R K d ≠ 0 := by simpa using hd
  choose! b eq using multiples
  -- Take `y = c / d`, where `c` is near enough to each `b v`.
  obtain ⟨c, congruent⟩ := exists_forall_sub_mem_pow
    (e := fun v ↦ (v.ord (algebraMap R K d) - n v).toNat) (.comp (by fun_prop) Int.toNat_zero)
    (Set.indicator S b)
  have near (v) : valuation K v (algebraMap R K (c - Set.indicator S b v) / algebraMap R K d) ≤
      .exp (n v) := by
    grw [map_div₀, div_eq_mul_inv, valuation_of_algebraMap,
      (v.intValuation_le_pow_iff_mem ..).2 (congruent v), v.valuation_eq_exp_neg_ord ne,
      ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
    omega
  refine ⟨algebraMap R K c / algebraMap R K d, fun v ↦ ?_⟩
  by_cases mem : v ∈ S
  · -- Here `y - a v = (c - b v) / d`.
    simpa [mem, eq, sub_div, Algebra.smul_def, ne] using near v
  · -- Here both `y` and `a v` are near to `0`.
    simpa [mem] using (v.valuation K).map_sub_le (near v) (small v mem)

end IsDedekindDomain.HeightOneSpectrum

end

/- Original module Lib.NumberField.Order -/
@[expose] public section

/-!
# Orders at primes and averages over the primes of a number field

This file has the basic facts on the primes `v` of a number field `K`, and the sums over primes from
which heights and radicals are built. We write `N v` for the norm, `p` for the residue
characteristic, `e` and `f` for the ramification index and inertia degree, and `L` for a finite
extension of `K`.

The average over the primes `primeAverage b = (∑ b v · log N v) / [K : ℚ]` is the normalised degree
of the divisor `∑ b v · v`. For the divisor of `x` it is `log |N x| / [K : ℚ]` (`primeAverage_ord`).
It is unchanged by pull-back to `L` (`primeAverage_under`), since `N (v 𝓞_L) = N v ^ [L : K]`. The
truncated count of a finite set of primes (`truncatedCount`) is the case where each has coefficient
one, and `logRadical` is the logarithm of the radical in the abc conjecture, divided by `[K : ℚ]`.
`Lib.NumberField.Place.Average` adds the infinite places.

Reference: Neukirch, Algebraic Number Theory, 1999; for truncated counts, Vojta, Diophantine
approximation and Nevanlinna theory, 2011, §22, Definition 22.4.
-/

open Module Function Real

namespace Function.HasFiniteSupport

variable {α : Type*}

@[fun_prop]
theorem intCast {f : α → ℤ} (hf : HasFiniteSupport f) : HasFiniteSupport fun a ↦ (f a : ℝ) :=
  hf.fun_comp (by simp)

@[fun_prop]
theorem posPart {M : Type*} [Lattice M] [AddGroup M] {f : α → M} (hf : HasFiniteSupport f) :
    HasFiniteSupport fun a ↦ (f a)⁺ :=
  hf.fun_comp (g := fun n ↦ n⁺) (by simp)

@[fun_prop]
theorem abs {M : Type*} [Lattice M] [AddGroup M] {f : α → M} (hf : HasFiniteSupport f) :
    HasFiniteSupport fun a ↦ |f a| :=
  hf.fun_comp (g := fun n ↦ |n|) (by simp [_root_.abs])

end Function.HasFiniteSupport

/-! ### Integrality of rational numbers is local -/

/-- A rational number is an integer if and only if it is an `l`-adic integer for every prime `l`. -/
theorem Rat.exists_intCast_eq_iff_forall_norm_le_one {x : ℚ} :
    (∃ k : ℤ, k = x) ↔ ∀ (l : ℕ) [Fact l.Prime], ‖(x : ℚ_[l])‖ ≤ 1 := by
  -- Both sides say that no prime divides the denominator.
  simp only [Padic.norm_rat_le_one_iff_padicValuation_le_one, padicValuation_le_one_iff, fact_iff,
    ← Nat.eq_one_iff_not_exists_prime_dvd]
  exact ⟨fun ⟨k, eq⟩ ↦ by simp [← eq], fun one ↦ ⟨x.num, x.den_eq_one_iff.1 one⟩⟩

/-! ### The norm and the residue characteristic of a prime -/

open NumberField IsDedekindDomain

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace IsDedekindDomain.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))

/-- The residue characteristic of `v`: the prime number `p` below `v`. -/
noncomputable def p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)

/-- The valuation ring `O_v` of the prime `v`: the numbers of `K` that are integral at `v`. -/
noncomputable abbrev valuationRing : ValuationSubring K := (v.valuation K).valuationSubring

/-- A number is integral at all but finitely many primes. -/
theorem eventually_mem_valuationRing (a : K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in .cofinite, a ∈ v.valuationRing :=
  (Support.finite (𝓞 K) a).subset fun v (pole : ¬v.valuation K a ≤ 1) ↦ not_le.1 pole

/-- The norm of a prime is greater than `1`, so its logarithm is positive. -/
theorem logNorm_pos : 0 < v.logNorm :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem prime_p : v.p.Prime :=
  CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)

/-- The residue characteristic of a prime is a prime number. -/
instance fact_prime_p : Fact v.p.Prime :=
  ⟨v.prime_p⟩

omit [NumberField K] in
/-- A natural number lies in `v` if and only if the residue characteristic divides it. -/
theorem natCast_mem_iff {n : ℕ} : (n : 𝓞 K) ∈ v.asIdeal ↔ v.p ∣ n := by
  rw [p, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]

/-- A prime number lies in `v` if and only if it is the residue characteristic. -/
theorem p_eq_iff {p : ℕ} (hp : p.Prime) : v.p = p ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  rw [natCast_mem_iff, Nat.prime_dvd_prime_iff_eq v.prime_p hp]

variable (K) in
/-- Every prime number has a prime above it. -/
theorem _root_.NumberField.exists_prime_above (p : ℕ) [Fact p.Prime] :
    ∃ v : HeightOneSpectrum (𝓞 K), v.p = p := by
  obtain ⟨P, prime, above⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  have mem : (p : 𝓞 K) ∈ P := by simpa using above.over.le (Ideal.mem_span_singleton_self _)
  exact ⟨⟨P, prime, fun bot ↦ NeZero.ne p (by simpa [bot] using mem)⟩,
    (p_eq_iff _ Fact.out).2 mem⟩

/-- A prime lies over the ideal of `ℤ` generated by its residue characteristic. -/
instance liesOver_span_p : v.asIdeal.LiesOver (Ideal.span {(v.p : ℤ)}) := by
  rw [p, Ideal.ringChar_quot]
  exact Int.liesOver_span_absNorm v.asIdeal

/-- A prime `v` above `p` with inertia degree `f` has `log N v = f log p`. -/
theorem logNorm_eq_inertiaDeg_mul : v.logNorm = v.asIdeal.inertiaDeg ℤ * log v.p := by
  rw [logNorm, ← Ideal.pow_inertiaDeg v.p v.asIdeal, Nat.cast_pow, log_pow]

/-- **Fermat's little theorem** in a number field: `a ^ (N v ^ k) ≡ a` modulo `v`. -/
theorem pow_absNorm_pow_sub_mem (a : 𝓞 K) (k : ℕ) :
    a ^ Ideal.absNorm v.asIdeal ^ k - a ∈ v.asIdeal := by
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [← Ideal.Quotient.eq, map_pow, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card,
    FiniteField.pow_card_pow]

/-- A natural number is a unit at `v` exactly when it is prime to the residue characteristic. -/
theorem valuation_natCast_eq_one_iff {n : ℕ} : v.valuation K n = 1 ↔ ¬v.p ∣ n := by
  rw [← map_natCast (algebraMap (𝓞 K) K), valuation_eq_one_iff_notMem, natCast_mem_iff]

/-- A positive integer less than the residue characteristic is a unit at `v`. -/
theorem valuation_natCast_eq_one_of_lt {j : ℕ} (pos : 0 < j) (lt : j < v.p) :
    v.valuationRing.valuation (j : K) = 1 :=
  (v.valuation K).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.1
    (v.valuation_natCast_eq_one_iff.2 (Nat.not_dvd_of_pos_of_lt pos lt))

/-- A natural number prime to the residue characteristic has order zero at `v`. -/
theorem ord_natCast_of_not_dvd {n : ℕ} (hn : ¬v.p ∣ n) : v.ord (n : K) = 0 := by
  simp [ord, Valuation.ord, v.valuation_natCast_eq_one_iff.2 hn]

/-! ### Primes in an extension -/

/-- A prime `w` of `L` lies over the prime `w ∩ 𝓞 K` of `K` below it. -/
instance liesOver_under : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩

omit [NumberField K] [NumberField L] in
/-- In a tower `L / K / F`, the prime of `F` below a prime `w` of `L` can be found by way of `K`. -/
theorem under_under {F : Type*} [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] :
    (w.under (𝓞 K)).under (𝓞 F) = w.under (𝓞 F) :=
  HeightOneSpectrum.ext (Ideal.under_under w.asIdeal)

/-- The order of `x ∈ K` at a prime `w` of `L` is the ramification index of `w` over `K` times the
order of `x` at the prime below `w`. -/
theorem ord_algebraMap (x : K) :
    w.ord (algebraMap K L x) = w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).ord x := by
  simp [ord, Valuation.ord, ← valuation_liesOver L (w.under (𝓞 K)) w]

/-- The valuations at a prime of `L` and at the prime of `K` below it order the elements of `K` in
the same way. -/
theorem valuation_algebraMap_le_iff (x y : K) :
    w.valuation L (algebraMap K L x) ≤ w.valuation L (algebraMap K L y) ↔
      (w.under (𝓞 K)).valuation K x ≤ (w.under (𝓞 K)).valuation K y := by
  simp only [← valuation_liesOver L (w.under (𝓞 K)) w]
  exact pow_le_pow_iff_left₀ zero_le zero_le (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne'

omit [NumberField K] [NumberField L] in
variable (L) in
/-- The primes of `L` above `v` are the prime ideals over `v`, as none of these is zero. -/
theorem bijOn_asIdeal_primesOver :
    Set.BijOn asIdeal {w | w.under (𝓞 K) = v} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨?maps, asIdeal_injective.injOn, fun P ⟨prime, above⟩ ↦ ?onto⟩
  case maps =>
    rintro w rfl
    exact ⟨w.isPrime, inferInstance⟩
  case onto =>
    exact ⟨⟨P, prime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
      HeightOneSpectrum.ext above.over.symm, rfl⟩

variable (L) in
/-- Only finitely many primes of `L` lie above a prime of `K`. -/
theorem finite_setOf_under_eq : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) = v}.Finite :=
  (v.bijOn_asIdeal_primesOver L).finite_iff_finite.2 (Algebra.QuasiFinite.finite_primesOver _)

variable (L) in
/-- The **fundamental identity**: the sum of `e f` over the primes of `L` above `v` is `[L : K]`. -/
theorem sum_ramificationIdx_mul_inertiaDeg : ∑ w ∈ (v.finite_setOf_under_eq L).toFinset,
    w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = finrank K L := by
  have := (v.finite_setOf_under_eq L).fintype
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).fintype
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← v.asIdeal.sum_ramification_inertia_eq_finrank (𝓞 L),
    ← (v.bijOn_asIdeal_primesOver L).equiv.sum_comp]
  exact Finset.sum_subtype _ (by simp) _

/-- The ramification index over `K` of a prime of `L` is at most `[L : K]`. -/
theorem ramificationIdx_le_finrank : w.asIdeal.ramificationIdx (𝓞 K) ≤ finrank K L := by
  grw [← (w.under (𝓞 K)).sum_ramificationIdx_mul_inertiaDeg L,
    ← Finset.single_le_sum_of_canonicallyOrdered (i := w) (by simp)]
  exact Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos ..)

variable (L) in
/-- The fundamental identity in terms of norms: the sum of `e(w / v) log N w` over the primes `w` of
`L` above `v` is `[L : K] log N v`, since `N w = N v ^ f`. -/
theorem _root_.NumberField.sum_ramificationIdx_mul_logNorm :
    ∑ w ∈ (v.finite_setOf_under_eq L).toFinset, w.asIdeal.ramificationIdx (𝓞 K) * w.logNorm =
      finrank K L * v.logNorm := by
  rw [← v.sum_ramificationIdx_mul_inertiaDeg L, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain rfl : w.under (𝓞 K) = v := by simpa using hw
  simp [logNorm, ← (w.asIdeal.under (𝓞 K)).absNorm_pow_inertiaDeg w.asIdeal, mul_assoc]

variable (L) in
/-- Only finitely many primes of `L` lie above a finite set of primes of `K`. -/
theorem _root_.NumberField.finite_preimage_under {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) ∈ S}.Finite :=
  hS.preimage' fun v _ ↦ v.finite_setOf_under_eq L

omit [NumberField K] [NumberField L] in
variable (L) in
/-- Every prime of `K` has a prime of `L` above it. -/
theorem _root_.NumberField.under_surjective :
    Surjective fun w : HeightOneSpectrum (𝓞 L) ↦ w.under (𝓞 K) := fun v ↦
  have ⟨_, above⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  ((v.bijOn_asIdeal_primesOver L).surjOn above).imp fun _ ↦ And.left

/-- A number field has infinitely many primes. -/
instance _root_.NumberField.infinite_heightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 K)) :=
  .of_surjective _ (Rat.HeightOneSpectrum.primesEquiv.surjective.comp (under_surjective (K := ℚ) K))

omit [NumberField K] [NumberField L] in
/-- A prime and the prime below it have the same residue characteristic. -/
@[simp] theorem p_under : (w.under (𝓞 K)).p = w.p := by
  simp [p, Ideal.ringChar_quot]

/-! ### Orders of rational numbers -/

/-- Over `ℚ` the order at a prime is the `p`-adic valuation. -/
theorem ord_eq_padicValRat (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    v.ord x = padicValRat v.p x := by
  -- Both valuations are at most one exactly if `p` does not divide the denominator, and each has an
  -- element of order one. So they are equal.
  have equiv : (v.valuation ℚ).IsEquiv (Rat.padicValuation v.p) := by
    simp [Valuation.isEquiv_iff_val_le_one, Rat.valuation_le_one_iff_den,
      Rat.padicValuation_le_one_iff, natCast_mem_iff]
  obtain ⟨t, -, ht⟩ := v.exists_ord_eq ℚ 1
  rw [ord, equiv.eq_of_ord_eq_one ht (ϖ := (v.p : ℚ)) (by simp [Valuation.ord])]
  by_cases zero : x = 0 <;> simp [Valuation.ord, Rat.padicValuation, zero]

/-- The order of a natural number at a prime above `p` is the ramification index times the exponent
of `p` in the number. -/
theorem ord_natCast (n : ℕ) :
    v.ord (n : K) = v.asIdeal.ramificationIdx (𝓞 ℚ) * n.factorization v.p := by
  simpa [ord_eq_padicValRat, Nat.factorization_def _ v.prime_p] using
    v.ord_algebraMap (K := ℚ) n

/-- The order of `p` at a prime above `p` is the ramification index. -/
theorem ord_p : v.ord (v.p : K) = v.asIdeal.ramificationIdx (𝓞 ℚ) := by
  simp [ord_natCast, v.prime_p]

/-- A divisor of a nonzero natural number `b` has order at `v` at most that of `b`. -/
theorem ord_natCast_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    v.ord (a : K) ≤ v.ord (b : K) :=
  (Valuation.ord_le_ord_iff _ (mod_cast ne_zero_of_dvd_ne_zero hb hab) (mod_cast hb)).2
    (Valuation.map_natCast_le_of_dvd _ hab)

end IsDedekindDomain.HeightOneSpectrum

/-! ### Averages over the primes -/

namespace NumberField

/-- The average of `b` over the primes of `K`, namely `(∑ b v · log N v) / [K : ℚ]`: the normalised
degree of the divisor `∑ b v · v`. It has the junk value `0` unless `b` has finite support. -/
noncomputable def primeAverage (b : HeightOneSpectrum (𝓞 K) → ℝ) : ℝ :=
  (∑ᶠ v, b v * v.logNorm) / finrank ℚ K

section PrimeAverage

variable {a b : HeightOneSpectrum (𝓞 K) → ℝ}

@[simp] theorem primeAverage_zero : primeAverage (fun _ : HeightOneSpectrum (𝓞 K) ↦ 0) = 0 := by
  simp [primeAverage]

/-- The average over the primes is additive on functions of finite support. -/
theorem primeAverage_add (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun v ↦ a v + b v) = primeAverage a + primeAverage b := by
  simp only [primeAverage, add_mul]
  rw [finsum_add_distrib (by fun_prop) (by fun_prop), add_div]

@[simp] theorem primeAverage_neg : primeAverage (fun v ↦ -a v) = -primeAverage a := by
  simp only [primeAverage, neg_mul, finsum_neg_distrib, neg_div]

theorem primeAverage_sub (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun v ↦ a v - b v) = primeAverage a - primeAverage b := by
  simpa [sub_eq_add_neg] using primeAverage_add ha hb.fun_neg

@[simp] theorem primeAverage_const_mul (c : ℝ) :
    primeAverage (fun v ↦ c * a v) = c * primeAverage a := by
  simp only [primeAverage, mul_assoc, ← mul_finsum, mul_div_assoc]

/-- The average over the primes is monotone on functions of finite support. -/
theorem primeAverage_mono (hab : ∀ v, a v ≤ b v) (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) : primeAverage a ≤ primeAverage b := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun v ↦
    mul_le_mul_of_nonneg_right (hab v) v.logNorm_pos.le

/-- The average of a function that vanishes outside a finite set `S` is a sum over `S`. -/
theorem primeAverage_eq_sum {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : ∀ v ∉ S, b v = 0) :
    primeAverage b = (∑ v ∈ S, b v * v.logNorm) / finrank ℚ K := by
  rw [primeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.2 fun v hv ↦ by simp [hS v hv]

/-- The logarithm of the norm of a fractional ideal `I` is the sum of the `log N v`, each taken with
the exponent of `v` in `I`. For `I = 0` both sides are `0` by convention. -/
theorem finsum_count_mul_logNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), I.count K v * v.logNorm = log (FractionalIdeal.absNorm I) := by
  obtain rfl | hI := eq_or_ne I 0
  · simp [FractionalIdeal.count_zero]
  -- Take the logarithm of the norm in the factorisation of `I` into powers of primes `v ∈ S`.
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ I.count K v ≠ 0 :=
    Set.Finite.exists_finset I.finite_factors
  have factors : ∏ v ∈ S, (v.asIdeal : FractionalIdeal _ K) ^ I.count K v = I := by
    rw [← finprod_eq_prod_of_mulSupport_subset, I.finprod_heightOneSpectrum_factorization' K hI]
    exact mulSupport_subset_iff'.2 (by simp +contextual [hS])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (support_subset_iff'.2 (by simp +contextual [hS]))]
  simpa [log_prod, FractionalIdeal.coeIdeal_absNorm, zpow_ne_zero, HeightOneSpectrum.ne_bot]
    using! congr(log (FractionalIdeal.absNorm $factors))

/-- The normalised degree of the divisor of a fractional ideal `I`, the average over the primes of
its exponents, is `log N I / [K : ℚ]`. -/
theorem primeAverage_count (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ FractionalIdeal.count K v I) =
      log (FractionalIdeal.absNorm I) / finrank ℚ K := by
  rw [primeAverage, finsum_count_mul_logNorm]

/-- **The degree of a principal divisor.** The average over the primes of the orders of `x` is
`log |N x| / [K : ℚ]`. For `x = 0` both sides are `0` by convention. -/
theorem primeAverage_ord (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord x) = normalizedLogAbsNorm x := by
  simp only [HeightOneSpectrum.ord_eq_count]
  rw [primeAverage_count, FractionalIdeal.absNorm_span_singleton, Rat.cast_abs,
    normalizedLogAbsNorm]

/-- The average over the primes of the orders of a natural number `n` is `log n`. -/
theorem primeAverage_ord_natCast (n : ℕ) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord (n : K)) = log n := by
  rw [primeAverage_ord, normalizedLogAbsNorm_natCast]

variable (L) in
/-- **Invariance of the average.** The average over the primes of a finitely supported `b` is
unchanged when `b` is pulled back as a divisor to a finite extension `L`, where a prime `w` above
`v` gets the coefficient `e(w / v) * b v`. -/
theorem primeAverage_under (hb : HasFiniteSupport b := by fun_prop) :
    primeAverage (fun w : HeightOneSpectrum (𝓞 L) ↦
      w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K))) = primeAverage b := by
  -- Group the primes of `L` by the prime `v` below. They contribute `[L : K]` times the term of
  -- `v`.
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ b v ≠ 0 := Set.Finite.exists_finset hb
  let above (v : HeightOneSpectrum (𝓞 K)) := (v.finite_setOf_under_eq L).toFinset
  have fibre (v) : ∑ w ∈ above v, w.asIdeal.ramificationIdx (𝓞 K) * b (w.under (𝓞 K)) * w.logNorm =
      finrank K L * (b v * v.logNorm) := by
    rw [mul_left_comm, ← sum_ramificationIdx_mul_logNorm L, Finset.mul_sum]
    exact Finset.sum_congr rfl (by simp +contextual [mul_assoc, mul_left_comm])
  have degree_pos : 0 < finrank K L := finrank_pos
  calc _ = (∑ v ∈ S, finrank K L * (b v * v.logNorm)) / finrank ℚ L := by
        rw [primeAverage_eq_sum (S := S.biUnion above) (by simp +contextual [hS, above]),
          Finset.sum_biUnion fun _ _ _ _ ↦ by simp +contextual [above, Finset.disjoint_left]]
        simp only [fibre]
    _ = primeAverage b := by
        rw [primeAverage_eq_sum (S := S) (by simp [hS]), ← Finset.mul_sum,
          ← finrank_mul_finrank ℚ K L]
        simp [field]

variable (K) in
/-- The primes of `K` that divide the natural number `m`; all primes if `m = 0`. -/
abbrev primesDividing (m : ℕ) : Set (HeightOneSpectrum (𝓞 K)) := {v | v.p ∣ m}

/-- Only finitely many primes of `K` divide a nonzero natural number. -/
theorem finite_setOf_p_dvd {n : ℕ} (hn : n ≠ 0) : (primesDividing K n).Finite := by
  simpa [HeightOneSpectrum.valuation_natCast_eq_one_iff] using
    HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) (K := K) (Nat.cast_ne_zero.2 hn)

end PrimeAverage

/-! ### The truncated count -/

section TruncatedCount

variable {S T : Set (HeightOneSpectrum (𝓞 K))}

/-- The truncated count of `S` is the average over the primes of the indicator function of `S`. -/
theorem truncatedCount_eq_primeAverage :
    truncatedCount S = primeAverage (S.indicator fun _ ↦ 1) := by
  simp only [truncatedCount, primeAverage, finsum_mem_def, ← Set.indicator_mul_left, one_mul]

theorem finrank_mul_truncatedCount : finrank ℚ K * truncatedCount S = ∑ᶠ v ∈ S, v.logNorm :=
  mul_div_cancel₀ _ (mod_cast finrank_pos.ne')

/-- The truncated count of a `Finset` of primes, written as a finite sum. -/
theorem truncatedCount_coe (S : Finset (HeightOneSpectrum (𝓞 K))) :
    truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) = (∑ v ∈ S, v.logNorm) / finrank ℚ K := by
  rw [truncatedCount, finsum_mem_coe_finset]

@[simp] theorem truncatedCount_empty : truncatedCount (∅ : Set (HeightOneSpectrum (𝓞 K))) = 0 := by
  simp [truncatedCount]

theorem truncatedCount_nonneg : 0 ≤ truncatedCount S :=
  div_nonneg (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ v.logNorm_pos.le) (Nat.cast_nonneg _)

/-- The truncated count is subadditive on finite sets of primes. -/
theorem truncatedCount_union_le (finite : (S ∪ T).Finite) :
    truncatedCount (S ∪ T) ≤ truncatedCount S + truncatedCount T := by
  obtain ⟨hS, hT⟩ := Set.finite_union.1 finite
  have : truncatedCount (S ∪ T) + truncatedCount (S ∩ T) = truncatedCount S + truncatedCount T := by
    simp only [truncatedCount, ← add_div, finsum_mem_union_inter hS hT]
  linarith [truncatedCount_nonneg (S := S ∩ T)]

/-- A set of primes that all divide the natural number `n ≠ 0` has truncated count at most
`log n`. -/
theorem truncatedCount_le_log_of_p_dvd {n : ℕ} (hn : n ≠ 0)
    (dvd : ∀ v ∈ S, v.p ∣ n) : truncatedCount S ≤ log n := by
  -- The order of `n` is at least one on `S`, and nonnegative elsewhere.
  have finite : S.Finite := (finite_setOf_p_dvd hn).subset dvd
  rw [truncatedCount_eq_primeAverage, ← primeAverage_ord_natCast (K := K)]
  refine primeAverage_mono (Set.indicator_le' (fun v hv ↦ ?_) fun v _ ↦ ?_)
    (finite.subset Set.support_indicator_subset)
  · exact mod_cast (v.le_ord_iff_mem_pow (K := K) (e := 1) (Nat.cast_ne_zero.2 hn)).2
      (by simpa [v.natCast_mem_iff] using dvd v hv)
  · exact mod_cast v.ord_algebraMap_nonneg (K := K) n

/-- The primes that divide `n ≠ 0` have truncated count at most `log n`. -/
theorem truncatedCount_primesDividing_le {n : ℕ} (hn : n ≠ 0) :
    truncatedCount (primesDividing K n) ≤ log n :=
  truncatedCount_le_log_of_p_dvd hn fun _ ↦ id

theorem logRadical_nonneg (x : K) : 0 ≤ logRadical x := truncatedCount_nonneg

end TruncatedCount

end NumberField

end

/- Original module Lib.NumberField.Prime.Weight -/
@[expose] public section

/-!
# Weights of primes and the product formula

This file states the product formula for the integers of a number field `K`, normalised by the
degree. A nonzero prime `𝔭` of `K` has the weight `log N(𝔭) / [K : ℚ]` (`normalizedLogNorm`). The
orders of a nonzero integer `a` at the primes, with these weights, add up to `log |N(a)| / [K : ℚ]`,
the mean of `log |σ a|` over the complex embeddings `σ` (`normalizedLogAbsNorm_eq_sum_of_subset`),
and over any finite set of primes to at most that number (`sum_normalizedLogNorm_mul_divisor_le`).

The weights are used for sums over primes in `Lib.LFunction.Artin.PrimeSums`, and in `New.Model` to
add up local indices and ranks. For the latter, the orders of an integer are collected in its
`divisor`, a finitely supported function with nonnegative real values.
-/

open NumberField IsDedekindDomain
open scoped NNReal

noncomputable section

variable {K : Type} [Field K] [NumberField K]

namespace IsDedekindDomain.HeightOneSpectrum

variable (𝔭 : HeightOneSpectrum (𝓞 K))

/-- The normalised log norm `log N(𝔭) / [K : ℚ]` of a prime: the weight of the order at `𝔭` in the
product formula. -/
def normalizedLogNorm : ℝ := 𝔭.logNorm / Module.finrank ℚ K

/-- Every prime has positive weight. -/
theorem normalizedLogNorm_pos : 0 < 𝔭.normalizedLogNorm :=
  div_pos 𝔭.logNorm_pos (mod_cast Module.finrank_pos)

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

/-- The divisor of an algebraic integer: its orders at the primes, as nonnegative real numbers. The
support is the set of primes that divide the integer. By convention the divisor of `0` is `0`. -/
def divisor (u : 𝓞 K) : HeightOneSpectrum (𝓞 K) →₀ ℝ≥0 :=
  .ofSupportFinite (fun 𝔭 => .mk (𝔭.ord (u : K)) (mod_cast 𝔭.ord_algebraMap_nonneg u))
    ((HeightOneSpectrum.hasFiniteSupport_ord (u : K)).subset fun _ => mt fun zero => by simp [zero])

variable {u v : 𝓞 K} {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem coe_divisor : (divisor u 𝔭 : ℝ) = 𝔭.ord (u : K) := rfl

/-- The order of `u` at `𝔭` is a natural number `e`, and `u` lies in `𝔭 ^ e`. -/
theorem exists_divisor_eq (u : 𝓞 K) (𝔭) : ∃ e : ℕ, divisor u 𝔭 = e ∧ u ∈ 𝔭.asIdeal ^ e := by
  obtain ⟨e, order⟩ := Int.eq_ofNat_of_zero_le (𝔭.ord_algebraMap_nonneg (K := K) u)
  refine ⟨e, NNReal.eq (by simp [coe_divisor, order]), ?_⟩
  obtain rfl | ne := eq_or_ne u 0
  · exact zero_mem _
  · exact (𝔭.le_ord_iff_mem_pow ne).1 order.ge

theorem divisor_mul (ne : u * v ≠ 0) : divisor (u * v) = divisor u + divisor v := by
  ext 𝔭
  simp [coe_divisor, Valuation.ord_mul, left_ne_zero_of_mul ne, right_ne_zero_of_mul ne]

@[simp] theorem divisor_one : divisor (1 : 𝓞 K) = 0 :=
  Finsupp.ext fun _ => NNReal.eq (by simp [coe_divisor])

/-- The order of a nonzero element of the ideal generated by `u` and `v` is at least the smaller of
their orders. -/
theorem min_divisor_le_of_mem_span {m : 𝓞 K} (ne : m ≠ 0) (mem : m ∈ Ideal.span {u, v}) :
    min (divisor u 𝔭) (divisor v 𝔭) ≤ divisor m 𝔭 := by
  -- If `a`, `b` are the orders, the power `𝔭 ^ min a b` contains `u` and `v`, hence `m`.
  obtain ⟨a, ha, hu⟩ := exists_divisor_eq u 𝔭
  obtain ⟨b, hb, hv⟩ := exists_divisor_eq v 𝔭
  have mem_pow : m ∈ 𝔭.asIdeal ^ min a b := Ideal.span_le.2 (Set.pair_subset
    (Ideal.pow_le_pow_right inf_le_left hu) (Ideal.pow_le_pow_right inf_le_right hv)) mem
  rw [ha, hb, ← Nat.cast_min]
  exact (Int.cast_le (R := ℝ)).2 ((𝔭.le_ord_iff_mem_pow ne).2 mem_pow)

/-- Coprime integers have no prime in common. -/
theorem _root_.IsCoprime.divisor_eq_zero_or (h : IsCoprime u v) (𝔭) :
    divisor u 𝔭 = 0 ∨ divisor v 𝔭 = 0 := by
  simpa using min_divisor_le_of_mem_span (𝔭 := 𝔭) one_ne_zero (Ideal.mem_span_pair.2 h)

/-- **The product formula**: for an algebraic integer `u`, the number `log |N(u)| / [K : ℚ]` is the
sum of the orders of `u` at the primes `𝔭`, with weights `log N(𝔭) / [K : ℚ]`. The sum is over any
finite set of primes that contains those of `u`. For `u = 0` both sides are `0` by convention. -/
theorem normalizedLogAbsNorm_eq_sum_of_subset {s} (subset : (divisor u).support ⊆ s) :
    normalizedLogAbsNorm (u : K) = ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * divisor u 𝔭 := by
  have outside (𝔭) (notMem : 𝔭 ∉ s) : (𝔭.ord (u : K) : ℝ) = 0 :=
    congrArg NNReal.toReal (Finsupp.notMem_support_iff.1 fun mem ↦ notMem (subset mem))
  rw [← primeAverage_ord, primeAverage_eq_sum outside, Finset.sum_div]
  simp [HeightOneSpectrum.normalizedLogNorm, coe_divisor, div_mul_eq_mul_div, mul_comm]

/-- Over any finite set of primes the weighted orders of `u` add up to at most
`log |N(u)| / [K : ℚ]`, as no order is negative. -/
theorem sum_normalizedLogNorm_mul_divisor_le (s) (u : 𝓞 K) :
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * divisor u 𝔭 ≤ normalizedLogAbsNorm (u : K) := by
  -- Add the primes of `u` to `s`.
  classical
  grw [normalizedLogAbsNorm_eq_sum_of_subset Finset.subset_union_right, ← s.subset_union_left]
  exact fun 𝔭 _ _ ↦ mul_nonneg 𝔭.normalizedLogNorm_pos.le (divisor u 𝔭).2

end NumberField

end
end

/- Original module Lib.CatZero.Basic -/
@[expose] public section

/-!
# CAT(0) cones

**The folder** belongs to the *Basics* of the overview. Steps 3 to 8 treat real filtrations like
random variables in `L²`. Filtrations can be scaled by `t ≥ 0`, added and paired, but there is no
subtraction, the sum is not associative and the pairing is only superadditive. The folder shows how
much of Hilbert space geometry survives, from axioms alone. Read `Basic` (the main file: axioms and
inequalities), `Associativity` (when sums associate), `Opposite` (substitutes for `-v`),
`Projection` and `Gradient` (nearest points, subcones, Riesz representation), `FiniteSum`,
`Embedding` (contractions, isometric embeddings and their adjoints) and `Ultralimit`. `Flat` can
wait until it is cited.

**This file** defines complete CAT(0) spaces that are Euclidean cones (`CatZeroCone`). Such a space
has an apex `0`, multiples `t • x` for `t ≥ 0`, an inner product given by the law of cosines, and a
sum `x ∔ y`, twice the midpoint of `x` and `y`. The example in use is that of filtrations
(`Lib.ValuedLattice.RealFiltration.Sum`): flags with a real number, the jump, on each graded piece.
Two flags in a finite-dimensional space have a common adapted basis; if the jumps in it are `aᵢ` and
`bᵢ`, then `⟪x, y⟫ = ∑ aᵢ bᵢ` and `x ∔ y` has the jumps `aᵢ + bᵢ`. Three flags need not have one.

The main axiom is `⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫` (`inner_add_inner_le`). Main results:
Reshetnyak's inequality, which is Cauchy–Schwarz for the formal differences `x - x'` and `y - y'`
(`inner_sub_sub_add_le_dist_mul_dist`); the CAT(0) comparison inequality for the geodesics
`a • x ∔ b • y`, `a + b = 1` (`dist_combination_sq_le`). The method is to *expand* a formal
expression by bilinearity. Thus `‖s - x - y‖²` expands to
`‖s‖² + ‖x‖² + ‖y‖² + 2⟪x, y⟫ - 2⟪s, x⟫ - 2⟪s, y⟫`, and this number is at least `d(s, x ∔ y)²`.

Reference: Bridson–Haefliger, Metric Spaces of Non-Positive Curvature, 1999, I.5.6, II.1, II.3.14;
Berg–Nikolaev, Quasilinearization and curvature of Aleksandrov spaces, 2008; Reshetnyak 1968.
-/

open Set Filter Topology NNReal RealInnerProductSpace

/-- If `a, b ≥ 0` and `2 t c ≤ (t a) ^ 2 + b ^ 2` for all `t ≥ 0`, then `c ≤ a b`. This is the
choice `t = b / a` in the proof of the Cauchy–Schwarz inequality. -/
theorem Real.le_mul_of_forall_two_mul_le_sq_add_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (le : ∀ t : ℝ≥0, 2 * (t * c) ≤ (t * a) ^ 2 + b ^ 2) : c ≤ a * b := by
  -- Enlarge `a` and `b` to positive numbers `a'` and `b'`, and take `t = b' / a'`.
  refine le_mul_of_forall_lt₀ fun a' ha' b' hb' => ?_
  obtain ⟨_, _⟩ : 0 < a' ∧ 0 < b' := ⟨ha.trans_lt ha', hb.trans_lt hb'⟩
  have optimal : 2 * (b' / a' * c) ≤ (b' / a' * a') ^ 2 + b' ^ 2 := calc
    _ ≤ (b' / a' * a) ^ 2 + b ^ 2 := le ⟨b' / a', by positivity⟩
    _ ≤ _ := by gcongr
  field_simp at optimal
  linarith

/-- If `2 t c ≤ t ^ 2 μ` for all `t ≥ 0`, then `c ≤ 0`: the first-order condition at `t = 0`. -/
theorem Real.nonpos_of_forall_two_mul_le_sq_mul {c μ : ℝ}
    (le : ∀ t : ℝ≥0, 2 * (t * c) ≤ t ^ 2 * μ) : c ≤ 0 := by
  by_contra! pos
  obtain ⟨t, t_pos, small : μ * t < c⟩ := exists_pos_mul_lt pos μ
  have quadratic : 2 * (t * c) ≤ t ^ 2 * μ := le ⟨t, t_pos.le⟩
  nlinarith [mul_pos t_pos pos]

/-- The notation `x ∔ y` for the sum in a cone. -/
class ConeAdd (X : Type*) where
  /-- The sum `x ∔ y`. In a CAT(0) cone it is twice the midpoint of `x` and `y`. -/
  coneAdd : X → X → X

@[inherit_doc] scoped[CatZeroCone] infixl:65 " ∔ " => ConeAdd.coneAdd

open scoped CatZeroCone

/-- A *CAT(0) cone* is a Hadamard space (a complete CAT(0) space, that is, a complete metric space
in which any two points have a midpoint with the CN inequality of Bruhat and Tits) that is a
Euclidean cone with apex `0`. It is described here by its multiples `t • x` for `t ≥ 0`, its inner
product, and its sum `x ∔ y`, which is twice the midpoint `m` of `x` and `y`. The last two axioms
together say the same as the CN inequality `d(w, m)² ≤ (d(w, x)² + d(w, y)²) / 2 - d(x, y)² / 4`
(`dist_combination_sq_le`; conversely take `w = 0`, and `w = t z` with `t → ∞`). In a real Hilbert
space the sum is vector addition and both are equalities. The axioms below are the definition; the
converse is not proved in Lean.

A small example with curvature is the *tripod*, three rays glued at `0` with the path metric. Its
unit points have `⟪eᵢ, eⱼ⟫ = -1` and `eᵢ ∔ eⱼ = 0` for `i ≠ j`. So `⟪e₃, e₁⟫ + ⟪e₃, e₂⟫ = -2` is
less than `⟪e₃, e₁ ∔ e₂⟫ = 0`, and `(e₁ ∔ e₂) ∔ e₃ = e₃` differs from `e₁ ∔ (e₂ ∔ e₃) = e₁`. Up to
scale it is the cone of the filtrations of `𝔽₂²` with the jumps `a ≥ 0` on a line and `-a` on the
quotient. In general, the filtrations of a finite-dimensional space whose jumps have sum zero form
the Euclidean cone over its spherical Tits building. -/
class CatZeroCone (X : Type*) extends
    MetricSpace X, CompleteSpace X, Zero X, SMul ℝ≥0 X, Inner ℝ X, ConeAdd X where
  /-- The law of cosines at the apex: the inner product in terms of distances. -/
  inner_eq : ∀ x y : X, ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2
  /-- The inner product is homogeneous for nonnegative scalars. The laws of an action follow. -/
  inner_smul_left : ∀ (a : ℝ≥0) (x y : X), ⟪a • x, y⟫ = a * ⟪x, y⟫
  /-- **The inner product with any point is superadditive.** The inequality can be strict, as on
  the tripod. For `‖z‖ = 1` the function `-⟪z, ·⟫` is the Busemann function `lim (d(·, t z) - t)` of
  the ray through `z`, and this is its convexity. -/
  inner_add_inner_le : ∀ z x y : X, ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫
  /-- The sum is not longer than that of vectors; equality follows (`norm_coneAdd_sq`). -/
  inner_coneAdd_self_le : ∀ x y : X, ⟪x ∔ y, x ∔ y⟫ ≤ ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫

attribute [instance 100] CatZeroCone.toMetricSpace CatZeroCone.toCompleteSpace CatZeroCone.toInner

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X]

/-! ### The norm and the inner product -/

/-- The norm is the distance to the apex. -/
instance (priority := 100) toNorm : Norm X := ⟨fun x => dist x 0⟩

theorem norm_def (x : X) : ‖x‖ = dist x 0 := rfl

theorem norm_nonneg (x : X) : 0 ≤ ‖x‖ := dist_nonneg

@[simp] theorem norm_zero : ‖(0 : X)‖ = 0 := dist_self _

@[simp] theorem norm_eq_zero {x : X} : ‖x‖ = 0 ↔ x = 0 := dist_eq_zero

/-- The polarisation identity: the inner product in terms of distances. -/
theorem inner_def (x y : X) : ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 := inner_eq x y

theorem inner_comm (x y : X) : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [inner_def, dist_comm, add_comm]

@[simp] theorem inner_zero_left (x : X) : ⟪(0 : X), x⟫ = 0 := by
  simp [inner_def, norm_def, dist_comm]

@[simp] theorem inner_zero_right (x : X) : ⟪x, (0 : X)⟫ = 0 := by
  rw [inner_comm, inner_zero_left]

theorem inner_self (x : X) : ⟪x, x⟫ = ‖x‖ ^ 2 := by
  simp [inner_def]

/-- The law of cosines, in terms of norms. -/
theorem dist_sq_eq (x y : X) : dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
  rw [inner_def]
  ring

/-- The expansion of the squared distance is nonnegative. -/
theorem two_mul_inner_le (x y : X) : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  linarith [dist_sq_eq x y, sq_nonneg (dist x y)]

/-- Two points are equal if the expansion `‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫` of their squared distance
is at most zero. -/
theorem eq_of_norm_sq_add_norm_sq_le_two_mul_inner {x y : X} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 * ⟪x, y⟫) :
    x = y := by
  have dist_sq_nonpos : dist x y ^ 2 ≤ 0 := by linarith [dist_sq_eq x y]
  simpa using dist_sq_nonpos

/-- Two points are equal if the inner product of each with itself is at most that with the other. -/
theorem eq_of_inner_self_le {x y : X} (hx : ⟪x, x⟫ ≤ ⟪x, y⟫) (hy : ⟪y, y⟫ ≤ ⟪y, x⟫) : x = y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
    linarith [inner_self x, inner_self y, inner_comm x y]

/-- Two points of norm at most `c` whose inner product is at least `c ^ 2` are equal. -/
theorem eq_of_norm_le_of_sq_le_inner {x y : X} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c)
    (full : c ^ 2 ≤ ⟪x, y⟫) : x = y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
    linarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, pow_le_pow_left₀ (norm_nonneg y) hy 2]

/-- A point is determined by its inner products. -/
theorem ext_inner_right {x y : X} (h : ∀ z, ⟪x, z⟫ = ⟪y, z⟫) : x = y :=
  eq_of_inner_self_le (by rw [h, inner_comm]) (by rw [← h, inner_comm])

/-- Scaling is an action that takes `0 • x` and `a • 0` to the apex: in each law both sides have the
same inner products. -/
instance (priority := 100) : MulActionWithZero ℝ≥0 X where
  one_smul _ := ext_inner_right (by simp [inner_smul_left])
  mul_smul _ _ _ := ext_inner_right (by simp [inner_smul_left, mul_assoc])
  zero_smul _ := ext_inner_right (by simp [inner_smul_left])
  smul_zero _ := ext_inner_right (by simp [inner_smul_left])

theorem inner_smul_right (a : ℝ≥0) (x y : X) : ⟪x, a • y⟫ = a * ⟪x, y⟫ := by
  rw [inner_comm, inner_smul_left, inner_comm]

theorem inner_smul_smul (a b : ℝ≥0) (x y : X) : ⟪a • x, b • y⟫ = a * b * ⟪x, y⟫ := by
  rw [inner_smul_left, inner_smul_right, mul_assoc]

/-- Scaling by `a ≥ 0` multiplies distances by `a`. -/
theorem dist_smul_smul (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow]
  simp only [dist_sq_eq, ← inner_self, inner_smul_smul]
  ring

theorem lipschitzWith_smul (a : ℝ≥0) : LipschitzWith a (a • · : X → X) :=
  .of_dist_le_mul fun x y => (dist_smul_smul a x y).le

theorem norm_smul (a : ℝ≥0) (x : X) : ‖a • x‖ = a * ‖x‖ := by
  simpa only [norm_def, smul_zero] using dist_smul_smul a x 0

/-- Scaling is Lipschitz in the point and in the scalar, so it is jointly continuous. -/
instance : IsBoundedSMul ℝ≥0 X where
  dist_smul_pair' a x y := by simp [dist_smul_smul, NNReal.dist_eq]
  dist_pair_smul' a b x := le_of_eq <| by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_eq, inner_smul_smul, inner_self, norm_smul,
      norm_smul, mul_pow (dist a b), NNReal.dist_eq, sq_abs, norm_def]
    ring

@[fun_prop] theorem _root_.Continuous.coneNorm {α : Type*} [TopologicalSpace α] {u : α → X}
    (hu : Continuous u) : Continuous fun a => ‖u a‖ :=
  hu.dist continuous_const

@[fun_prop] theorem _root_.Continuous.coneInner {α : Type*} [TopologicalSpace α] {u v : α → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a => ⟪u a, v a⟫ := by
  simp only [inner_def]
  fun_prop

/-- The inner products of two convergent families converge to the inner product of the limits. -/
theorem _root_.Filter.Tendsto.coneInner {α : Type*} {l : Filter α} {u v : α → X} {x y : X}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => ⟪u i, v i⟫) l (𝓝 ⟪x, y⟫) :=
  ((continuous_fst.coneInner continuous_snd).tendsto (x, y)).comp (hu.prodMk_nhds hv)

section Action

variable {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G ℝ≥0 X]

/-- An action that commutes with scaling fixes the apex. -/
theorem group_smul_zero (g : G) : g • (0 : X) = 0 := by
  simpa only [zero_smul] using smul_comm g (0 : ℝ≥0) (0 : X)

/-- An isometric action that commutes with scaling preserves norms. -/
theorem norm_group_smul [IsIsometricSMul G X] (g : G) (x : X) : ‖g • x‖ = ‖x‖ := by
  simpa only [norm_def, group_smul_zero] using dist_smul g x 0

theorem inner_group_smul [IsIsometricSMul G X] (g : G) (x y : X) : ⟪g • x, g • y⟫ = ⟪x, y⟫ := by
  simp only [inner_def, norm_group_smul, dist_smul]

end Action

/-! ### The sum -/

/-- The inner product of two sums is at least the sum of the four inner products of their terms. -/
theorem le_inner_coneAdd_coneAdd (x y x' y' : X) :
    ⟪x, x'⟫ + ⟪x, y'⟫ + (⟪y, x'⟫ + ⟪y, y'⟫) ≤ ⟪x ∔ y, x' ∔ y'⟫ := by
  grw [inner_add_inner_le, inner_add_inner_le, inner_comm x, inner_comm y, inner_add_inner_le,
    inner_comm]

/-- The squared norm of a sum is given by the same formula as for vectors. -/
theorem norm_coneAdd_sq (x y : X) : ‖x ∔ y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫ := by
  simp only [← inner_self]
  linarith [inner_coneAdd_self_le x y, le_inner_coneAdd_coneAdd x y x y, inner_comm x y]

/-- Superadditivity of `⟪z, ·⟫` on `x` and `y` is an equality for `z = x`. -/
theorem inner_self_coneAdd (x y : X) : ⟪x, x ∔ y⟫ = ‖x‖ ^ 2 + ⟪x, y⟫ := by
  -- The inequalities for `z = x`, `y` and `x ∔ y` add up to the formula for `‖x ∔ y‖ ^ 2`.
  have at_x := inner_add_inner_le x x y
  have at_y := inner_add_inner_le y x y
  have at_sum := inner_add_inner_le (x ∔ y) x y
  simp only [inner_self, norm_coneAdd_sq, inner_comm (x ∔ y), inner_comm y x] at at_x at_y at_sum
  linarith

/-- A point `s` equals `x ∔ y` if the expansion of `‖s - x - y‖ ^ 2` by bilinearity is at most zero,
since this expansion is an upper bound for `dist s (x ∔ y) ^ 2`. -/
theorem eq_coneAdd_of_norm_sq_add_le_inner {s x y : X}
    (le : ‖s‖ ^ 2 + (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫) ≤ 2 * (⟪s, x⟫ + ⟪s, y⟫)) : s = x ∔ y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by grw [norm_coneAdd_sq, le, inner_add_inner_le])

theorem coneAdd_comm (x y : X) : x ∔ y = y ∔ x := eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  grw [← le_inner_coneAdd_coneAdd, norm_coneAdd_sq, norm_coneAdd_sq, inner_self, inner_self]
  linarith

/-- Superadditivity of `⟪z, ·⟫` on `x` and `y` is an equality for `z = x ∔ y`. -/
theorem norm_coneAdd_sq_eq_inner_add_inner (x y : X) :
    ‖x ∔ y‖ ^ 2 = ⟪x ∔ y, x⟫ + ⟪x ∔ y, y⟫ := by
  rw [norm_coneAdd_sq, inner_comm _ x, inner_self_coneAdd, coneAdd_comm, inner_comm (y ∔ x),
    inner_self_coneAdd, inner_comm y]
  ring

/-- **Recognising a sum.** If `⟪z, s⟫ = ⟪z, x⟫ + ⟪z, y⟫` for each of `z = s`, `z = x` and `z = y`,
then `s = x ∔ y`. -/
theorem eq_coneAdd_of_inner_eq_add {s x y : X} (at_s : ⟪s, s⟫ = ⟪s, x⟫ + ⟪s, y⟫)
    (at_x : ⟪x, s⟫ = ⟪x, x⟫ + ⟪x, y⟫) (at_y : ⟪y, s⟫ = ⟪y, x⟫ + ⟪y, y⟫) : s = x ∔ y := by
  refine eq_coneAdd_of_norm_sq_add_le_inner ?_
  simp only [← inner_self]
  linarith [inner_comm s x, inner_comm s y, inner_comm x y]

/-- Scaling distributes over the sum. -/
theorem smul_coneAdd (a : ℝ≥0) (x y : X) :
    a • (x ∔ y) = a • x ∔ a • y := eq_coneAdd_of_norm_sq_add_le_inner <| by
  simp only [norm_smul, inner_smul_smul, ← mul_add, ← norm_coneAdd_sq_eq_inner_add_inner, mul_pow,
    norm_coneAdd_sq]
  exact le_of_eq (by ring)

/-- Multiples of one point add as their coefficients do. -/
theorem smul_coneAdd_smul (a b : ℝ≥0) (x : X) : a • x ∔ b • x = (a + b) • x :=
  .symm <| eq_coneAdd_of_norm_sq_add_le_inner <| by
    simp only [norm_smul, inner_smul_smul, inner_self, NNReal.coe_add]
    exact le_of_eq (by ring)

@[simp] theorem coneAdd_zero (x : X) : x ∔ 0 = x := by
  simpa using smul_coneAdd_smul 1 0 x

@[simp] theorem zero_coneAdd (x : X) : 0 ∔ x = x := by
  rw [coneAdd_comm, coneAdd_zero]

/-- The squared distance between `x ∔ y` and `x' ∔ y'` is at most the expansion of
`‖(x - x') + (y - y')‖ ^ 2` by bilinearity; the last bracket expands `⟪x - x', y - y'⟫`. -/
theorem dist_coneAdd_coneAdd_sq_le_add (x y x' y' : X) : dist (x ∔ y) (x' ∔ y') ^ 2 ≤
    dist x x' ^ 2 + dist y y' ^ 2 + 2 * (⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫) := by
  simp only [dist_sq_eq, norm_coneAdd_sq]
  linarith [le_inner_coneAdd_coneAdd x y x' y', inner_comm y x']

/-- Adding the same point to two points does not increase their distance. -/
theorem dist_coneAdd_right_le (x y z : X) : dist (x ∔ z) (y ∔ z) ≤ dist x y :=
  le_of_sq_le_sq (by simpa using dist_coneAdd_coneAdd_sq_le_add x z y z) dist_nonneg

/-- The distance between two sums is at most the sum of the distances between their terms. -/
theorem dist_coneAdd_coneAdd_le (x y x' y' : X) :
    dist (x ∔ y) (x' ∔ y') ≤ dist x x' + dist y y' := by
  grw [dist_triangle _ (x' ∔ y), dist_coneAdd_right_le, coneAdd_comm x', coneAdd_comm x',
    dist_coneAdd_right_le]

/-- The triangle inequality for the sum. -/
theorem norm_coneAdd_le (x y : X) : ‖x ∔ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [norm_def, coneAdd_zero] using dist_coneAdd_coneAdd_le x y 0 0

@[fun_prop] theorem _root_.Continuous.coneAdd {α : Type*} [TopologicalSpace α] {u v : α → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a => u a ∔ v a :=
  continuous_iff_continuousAt.2 fun a => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_coneAdd_coneAdd_le ..)
      (Continuous.tendsto' (by fun_prop) a 0 (by simp))

/-- **Reshetnyak's inequality**: the inner product of the formal differences `x - x'` and `y - y'`,
multiplied out, is at most `dist x x' * dist y y'`. -/
theorem inner_sub_sub_add_le_dist_mul_dist (x x' y y' : X) :
    ⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫ ≤ dist x x' * dist y y' := by
  -- Scale the first difference and expand the square of the difference of the two.
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq dist_nonneg dist_nonneg fun t => ?_
  have expansion := (sq_nonneg _).trans (dist_coneAdd_coneAdd_sq_le_add (t • x) y' (t • x') y)
  simp only [dist_smul_smul, inner_smul_left, dist_comm y'] at expansion
  linarith

/-- The function `⟪x, ·⟫` is `‖x‖`-Lipschitz, in one-sided form. -/
theorem inner_sub_inner_le (x y y' : X) : ⟪x, y⟫ - ⟪x, y'⟫ ≤ ‖x‖ * dist y y' := by
  simpa [norm_def] using inner_sub_sub_add_le_dist_mul_dist x 0 y y'

/-- Moving a point by at most `ε` increases its inner product with `u` by at most `ε * ‖u‖`. -/
theorem inner_le_inner_add_of_dist_le {x y : X} {ε : ℝ} (h : dist x y ≤ ε) (u : X) :
    ⟪y, u⟫ ≤ ⟪x, u⟫ + ε * ‖u‖ := by
  have lipschitz := inner_sub_inner_le u y x
  rw [inner_comm u, inner_comm u, dist_comm] at lipschitz
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg u)]

/-- The Cauchy–Schwarz inequality. -/
theorem inner_le_norm_mul_norm (x y : X) : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := by
  simpa [norm_def] using inner_sub_inner_le x y 0

/-! ### Near equality in the Cauchy–Schwarz inequality

One point is compared with a large multiple `t` of another, by the law of cosines. The error tends
to zero with `1 / t`. -/

/-- Stability of the case of equality in Cauchy–Schwarz. If `y` and `x / t` have norm at most `ρ`,
with `t > 0`, then `⟪y, x⟫ ≤ t ρ²`, with equality only for `x = t • y`. If `⟪y, x⟫` falls short of
this bound by at most `e`, then `d(y, x / t)² ≤ 2 e / t`. So for a bounded error `e` and large `t`,
`x / t` is near `y`. -/
theorem dist_inv_smul_sq_le {x y : X} {t : ℝ≥0} (pos : 0 < t) {ρ e : ℝ} (hy : ‖y‖ ≤ ρ)
    (hx : ‖t⁻¹ • x‖ ≤ ρ) (le : t * ρ ^ 2 - e ≤ ⟪y, x⟫) : dist y (t⁻¹ • x) ^ 2 ≤ 2 * e / t := by
  grw [dist_sq_eq, inner_smul_right, hy, hx, ← le]
  · exact le_of_eq (by push_cast; field)
  all_goals exact norm_nonneg _

/-! ### Convex combinations -/

/-- **The CAT(0) comparison inequality.** For `a + b = 1`, the distance from `z` to `a • x ∔ b • y`
is at most the corresponding distance in a plane triangle with the same side lengths as
`z, x, y`. -/
theorem dist_combination_sq_le {a b : ℝ≥0} (hab : a + b = 1) (z x y : X) :
    dist z (a • x ∔ b • y) ^ 2 ≤ a * dist z x ^ 2 + b * dist z y ^ 2 - a * b * dist x y ^ 2 := by
  have superadditive := inner_add_inner_le z (a • x) (b • y)
  simp only [dist_sq_eq, norm_coneAdd_sq, norm_smul, inner_smul_smul, inner_smul_right _ z,
    show (a : ℝ) = 1 - b from eq_sub_of_add_eq (mod_cast hab)] at superadditive ⊢
  linarith

/-- A set is (geodesically) convex if, with any two points `x` and `y`, it contains the points
`a • x ∔ b • y`, `a + b = 1`, of the geodesic between them. -/
def IsConvex (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ≥0, a + b = 1 → a • x ∔ b • y ∈ K

end CatZeroCone

end

/- Original module Lib.CatZero.Associativity -/
@[expose] public section

/-!
# Associativity of the sum

This file finds when the sum `x ∔ y` (twice the midpoint) of a CAT(0) cone `X` behaves like vector
addition; the later steps need this whenever they regroup a sum of filtrations. Always
`⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫`. If equality holds, the pair `x, y` *splits* `z` (`Splits`). For
filtrations of a finite-dimensional space it means that one basis is adapted to `x`, `y` and `z`
(compare `IsFlat.exists_isDistributive`); it fails for nonzero points on the three rays of a tripod
(`CatZeroCone`).

Main result (`coneAdd_smul_coneAdd_coneAdd_smul`): if `x, y` split `z`, then
`(x ∔ s • z) ∔ (y ∔ t • z) = (x ∔ y) ∔ (s + t) • z`. It follows that `(x ∔ y) ∔ z = x ∔ (y ∔ z)`,
that the order of the three points does not matter, and that adding `z` preserves the distance
between `x` and `y`. Idea: `x ∔ y` is the only point `w` within `‖y‖` of `x` with
`⟪y, x⟫ + ‖y‖² ≤ ⟪y, w⟫` (`eq_coneAdd_of_dist_le`). The same idea gives the more general *shift law*
`eq_coneAdd_sum_smul`, which step 5 (Digits) applies to Harder–Narasimhan filtrations.
-/

open Set Filter Topology NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]

/-! ### The distance to a sum -/

/-- Adding `y` moves every point by exactly `‖y‖`. -/
theorem dist_self_coneAdd (x y : X) : dist x (x ∔ y) = ‖y‖ := by
  rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg y), dist_sq_eq, norm_coneAdd_sq, inner_self_coneAdd]
  ring

theorem dist_coneAdd_self (x y : X) : dist (x ∔ y) y = ‖x‖ := by
  rw [dist_comm, coneAdd_comm, dist_self_coneAdd]

/-- The squared distance from `w` to `x ∔ y` is at most the expansion of `‖(w - x) - y‖ ^ 2` by
bilinearity. -/
theorem dist_coneAdd_sq_le (w x y : X) :
    dist w (x ∔ y) ^ 2 ≤ dist w x ^ 2 + ‖y‖ ^ 2 - 2 * (⟪y, w⟫ - ⟪y, x⟫) := by
  rw [dist_sq_eq, dist_sq_eq, norm_coneAdd_sq, inner_comm y, inner_comm y]
  linarith [inner_add_inner_le w x y]

/-- A point `w` within `‖y‖` of `x` with `⟪y, x⟫ + ‖y‖ ^ 2 ≤ ⟪y, w⟫` equals `x ∔ y`. -/
theorem eq_coneAdd_of_dist_le {w x y : X} (dist_le : dist w x ≤ ‖y‖)
    (gain : ⟪y, x⟫ + ‖y‖ ^ 2 ≤ ⟪y, w⟫) : w = x ∔ y := by
  have dist_sq_nonpos : dist w (x ∔ y) ^ 2 ≤ 0 := by
    grw [dist_coneAdd_sq_le, dist_le, ← gain]
    exact le_of_eq (by ring)
  simpa using dist_sq_nonpos

/-- A point `w` within `s ‖y‖` of `x` with `⟪y, x⟫ + s ‖y‖ ^ 2 ≤ ⟪y, w⟫` equals `x ∔ s • y`. -/
theorem eq_coneAdd_smul_of_dist_le {w x y : X} {s : ℝ≥0} (dist_le : dist w x ≤ s * ‖y‖)
    (gain : ⟪y, x⟫ + s * ‖y‖ ^ 2 ≤ ⟪y, w⟫) : w = x ∔ s • y := by
  refine eq_coneAdd_of_dist_le (by rwa [norm_smul]) ?_
  grw [inner_smul_left, inner_smul_left, norm_smul, ← gain]
  exact le_of_eq (by ring)

/-- **Shift law.** Let `h` depend on points `z i` as their sum does. If each `z i` is shifted by
`a i • n`, then `h` is shifted by `(∑ a i) • n`. The model is `h = z₁ ∔ z₂` before the shift,
`h' = (z₁ ∔ a₁ • n) ∔ (z₂ ∔ a₂ • n)` after it, and `m = n`. Here `before` says that `z₁, z₂` split
`n` (`Splits`), and the other hypotheses always hold.

In general let `z i`, `n` be points of a cone `Y` and `h`, `h'`, `m` points of a cone `X`, with
`‖m‖ = ‖n‖`, and let `a i ≥ 0`. Suppose that `dist h' h ≤ ∑ dist (z i ∔ a i • n) (z i)`, a sum equal
to `(∑ a i) ‖n‖`, that `⟪h, m⟫ ≤ ∑ ⟪z i, n⟫`, and that `∑ ⟪z i ∔ a i • n, n⟫ ≤ ⟪h', m⟫`. Then
`h' = h ∔ (∑ a i) • m`.

Two cones occur for a trivial vector bundle on `ℙ¹` with filtrations `z i` of its fibres at marked
points (a parabolic bundle). Then `h` is its Harder–Narasimhan filtration, a filtration by
subbundles, and `m` is the constant filtration with the fibre `n`
(`ParabolicBundle.hnFiltration_coneAdd_smul_eq_const`). -/
theorem eq_coneAdd_sum_smul {ι : Type*} [Fintype ι] {z : ι → Y} {n : Y} {h h' m : X} {a : ι → ℝ≥0}
    (norm_eq : ‖m‖ = ‖n‖) (dist_le : dist h' h ≤ ∑ i, dist (z i ∔ a i • n) (z i))
    (before : ⟪h, m⟫ ≤ ∑ i, ⟪z i, n⟫) (after : ∑ i, ⟪z i ∔ a i • n, n⟫ ≤ ⟪h', m⟫) :
    h' = h ∔ (∑ i, a i) • m := by
  -- Each translation adds at least `a i * ‖n‖ ^ 2` to the inner product with `n`.
  simp only [dist_comm _ (z _), dist_self_coneAdd, norm_smul, ← Finset.sum_mul] at dist_le
  have gain (i) : ⟪z i, n⟫ + a i * ‖n‖ ^ 2 ≤ ⟪z i ∔ a i • n, n⟫ := by
    grw [inner_comm _ n, inner_comm _ n, ← inner_add_inner_le, inner_smul_right, inner_self]
  have total : ⟪h, m⟫ + (∑ i, a i : ℝ) * ‖n‖ ^ 2 ≤ ⟪h', m⟫ := by
    grw [before, ← after, ← gain, Finset.sum_add_distrib, Finset.sum_mul]
  exact eq_coneAdd_smul_of_dist_le (by simpa [norm_eq] using dist_le)
    (by simpa [norm_eq, inner_comm m] using total)

/-! ### Pairs that split a point -/

section Splits

variable {x y z : X}

/-- The pair `x, y` *splits* `z` if the inner product with `z` is additive on it, as for vectors.
For filtrations of a finite-dimensional space this says that one basis is adapted to all three. Let
`S`, `T`, `U` be lines of a plane with `S ≠ T`, and let `1_S` have the jumps `1` on `S` and `0` on
the quotient. Then `1_S, 1_T` split `1_U` if `U` is `S` or `T`. For a third line they do not: both
jumps of `1_S ∔ 1_T` are `1`, so `⟪1_U, 1_S ∔ 1_T⟫ = 1`, while `⟪1_U, 1_S⟫ = ⟪1_U, 1_T⟫ = 0`. -/
abbrev Splits (x y z : X) : Prop := ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫

/-- One inequality is enough for splitting, since the reverse inequality always holds. -/
theorem Splits.of_le (h : ⟪z, x ∔ y⟫ ≤ ⟪z, x⟫ + ⟪z, y⟫) : Splits x y z :=
  h.antisymm (inner_add_inner_le z x y)

/-- A pair splits its first member. -/
theorem splits_left (x y : X) : Splits x y x := by
  rw [Splits, inner_self_coneAdd, inner_self]

theorem Splits.symm (h : Splits x y z) : Splits y x z := by
  rwa [Splits, coneAdd_comm, add_comm]

/-- A pair that splits a point splits its multiples. -/
theorem Splits.smul (h : Splits x y z) (a : ℝ≥0) : Splits x y (a • z) := by
  simp only [Splits, inner_smul_left, h, mul_add]

/-- **Regrouping.** If `x, y` split `z`, then `(x ∔ s • z) ∔ (y ∔ t • z) = (x ∔ y) ∔ (s + t) • z`
for all `s, t ≥ 0`. -/
theorem coneAdd_smul_coneAdd_coneAdd_smul (h : Splits x y z) (s t : ℝ≥0) :
    (x ∔ s • z) ∔ (y ∔ t • z) = x ∔ y ∔ (s + t) • z := by
  -- This is the shift law for the sum of two points.
  simpa using eq_coneAdd_sum_smul (z := ![x, y]) (a := ![s, t]) rfl
    (dist_le := by simpa using dist_coneAdd_coneAdd_le ..)
    (before := by simpa [inner_comm _ z] using h.le)
    (after := by simpa [inner_comm _ z] using inner_add_inner_le ..)

/-- If `x, y` split `z`, the inner product of `x ∔ s • z` and `y ∔ t • z` is multiplied out as for
vectors. -/
theorem inner_coneAdd_smul_coneAdd_smul (h : Splits x y z) (s t : ℝ≥0) :
    ⟪x ∔ s • z, y ∔ t • z⟫ = ⟪x, y⟫ + t * ⟪z, x⟫ + s * ⟪z, y⟫ + s * t * ‖z‖ ^ 2 := by
  -- Take norms in the regrouping law.
  have norms : ‖(x ∔ s • z) ∔ (y ∔ t • z)‖ ^ 2 = ‖x ∔ y ∔ (s + t) • z‖ ^ 2 := by
    rw [coneAdd_smul_coneAdd_coneAdd_smul h]
  simp only [norm_coneAdd_sq, norm_smul, inner_smul_right, inner_comm _ z, h,
    NNReal.coe_add] at norms
  linarith

/-- If `x, y` split `z`, the sum of `x`, `y` and `z` is associative. -/
theorem Splits.coneAdd_assoc (h : Splits x y z) : x ∔ y ∔ z = x ∔ (y ∔ z) := by
  simpa using (coneAdd_smul_coneAdd_coneAdd_smul h 0 1).symm

/-- If `x, y` split `z`, the summands `y` and `z` of `x ∔ y ∔ z` can be exchanged. -/
theorem Splits.coneAdd_right_comm (h : Splits x y z) : x ∔ y ∔ z = x ∔ z ∔ y := by
  rw [coneAdd_comm x y, h.symm.coneAdd_assoc, coneAdd_comm]

/-- If `x, y` split `z`, then `y, z` split `x`. So the order of the three points does not matter. -/
theorem Splits.rotate (h : Splits x y z) : Splits y z x := by
  simpa [inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 0 1

/-- If a pair splits a point, so do all multiples of its members: rotate each to the last place. -/
theorem Splits.smul_pair (h : Splits x y z) (a b : ℝ≥0) : Splits (a • x) (b • y) z :=
  ((h.rotate.smul a).rotate.smul b).rotate

/-- If `x, y` split `z`, then adding `z` to both preserves their distance. -/
theorem Splits.dist_coneAdd_coneAdd (h : Splits x y z) : dist (x ∔ z) (y ∔ z) = dist x y := by
  have product : ⟪x ∔ z, y ∔ z⟫ = ⟪x, y⟫ + ⟪x, z⟫ + ⟪y, z⟫ + ‖z‖ ^ 2 := by
    simpa [inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 1 1
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, norm_coneAdd_sq, product]
  ring

end Splits

/-- Adding `s • v` and then `t • v` is the same as adding `(s + t) • v`. -/
theorem coneAdd_smul_coneAdd_smul (x v : X) (s t : ℝ≥0) : x ∔ s • v ∔ t • v = x ∔ (s + t) • v := by
  simpa using coneAdd_smul_coneAdd_coneAdd_smul (x := x) (y := 0) (by simp [Splits]) s t

end CatZeroCone

end

/- Original module Lib.CatZero.FiniteSum -/
@[expose] public section

/-!
# Finite sums in a CAT(0) cone

This file gives the laws of finite sums of points of a CAT(0) cone, such as the sum over the
coordinates of a random vector of their filtrations in step 5 (`piFiltration`). The sum
`coneSum s u` is `u i₁ ∔ (u i₂ ∔ (⋯ ∔ u iₙ))`, where `i₁, …, iₙ` is one arbitrary but fixed listing
of `s`. As `∔` is not associative, reindexing or splitting `s` may change the sum: on a tripod
`e₁ ∔ (e₂ ∔ e₃) = e₁` and `e₃ ∔ (e₁ ∔ e₂) = e₃` (`CatZeroCone`). The order does not matter if the
terms lie in a flat set (`Lib.CatZero.Flat`).

Main result (`sum_inner_le_inner_coneSum`): `∑ ⟪z, u i⟫ ≤ ⟪z, coneSum s u⟫`, whatever the order. It
gives lower bounds for inner products in steps 6 and 7. Proofs add one term at a time, by
`coneSum_induction_on` for one sum or `coneSum_induction_on₂` for two sums over the same indices.

Reference: Cornut, On Harder-Narasimhan filtrations and their compatibility with tensor products,
2018, 2.3.5.
-/

open Set Filter Topology NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {ι : Type*} {s : Finset ι} {u : ι → X}

/-- The sum under `∔` of the `u i`, `i ∈ s`. Since `∔` is not associative, the terms are added in
one arbitrarily fixed order: if `s.toList = [i₁, …, iₙ]`, the sum is `u i₁ ∔ (u i₂ ∔ (⋯ ∔ u iₙ))`.
-/
noncomputable def coneSum (s : Finset ι) (u : ι → X) : X :=
  (s.toList.map u).foldr (· ∔ ·) 0

@[simp] theorem coneSum_singleton (a : ι) (u : ι → X) : coneSum {a} u = u a := by
  simp [coneSum]

/-- Induction on two finite sums with the same indices: a relation between index sets and pairs of
points that holds for `∅` and the apexes, and is preserved by adding a new index `i ∈ s` together
with the terms `u i` and `w i`, holds for `s` and the two sums. -/
theorem coneSum_induction_on₂ {Y : Type*} [CatZeroCone Y] {w : ι → Y} {P : Finset ι → X → Y → Prop}
    (s : Finset ι) (zero : P ∅ 0 0)
    (step : ∀ i ∈ s, ∀ t (hi : i ∉ t) x y, P t x y → P (t.cons i hi) (u i ∔ x) (w i ∔ y)) :
    P s (coneSum s u) (coneSum s w) := by
  have of_list (l : List ι) (nodup : l.Nodup) (mem : ∀ i ∈ l, i ∈ s) :
      P ⟨l, nodup⟩ ((l.map u).foldr (· ∔ ·) 0) ((l.map w).foldr (· ∔ ·) 0) := by
    induction l with
    | nil => exact zero
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.forall_mem_cons.1 mem
      exact step i hi ⟨l, nodup.of_cons⟩ nodup.notMem _ _ (ih nodup.of_cons hl)
  simpa [coneSum] using of_list s.toList s.nodup_toList (by simp)

/-- Induction on a finite sum: a relation between index sets and points that holds for `∅` and the
apex, and is preserved by adding a new index `i ∈ s` together with the term `u i`, holds for `s` and
`coneSum s u`. -/
@[elab_as_elim]
theorem coneSum_induction_on {P : Finset ι → X → Prop} (s : Finset ι) (zero : P ∅ 0)
    (step : ∀ i ∈ s, ∀ t (hi : i ∉ t) x, P t x → P (t.cons i hi) (u i ∔ x)) :
    P s (coneSum s u) :=
  coneSum_induction_on₂ (w := u) (P := fun t x _ => P t x) s zero fun i hi t ht x _ =>
    step i hi t ht x

/-- If `a ∈ s` and `u i = 0` for every index `i ≠ a`, in `s` or not, then the sum over `s` is
`u a`. -/
theorem coneSum_eq_single {a : ι} (ha : a ∈ s) (h : ∀ i ≠ a, u i = 0) : coneSum s u = u a := by
  classical
  refine (coneSum_induction_on (P := fun t x => x = if a ∈ t then u a else 0) s (by simp)
    ?_).trans (ite_eq_left ha)
  rintro i - t hi _ rfl
  obtain rfl | hia := eq_or_ne i a
  · simp [hi]
  · simp [h i hia, hia.symm]

theorem coneSum_single [Fintype ι] [DecidableEq ι] (i : ι) (x : X) :
    coneSum .univ (Pi.single i x) = x :=
  (coneSum_eq_single (Finset.mem_univ i) fun _ ne => by simp [ne]).trans (by simp)

/-- A map that preserves the apex and the sum of two points commutes with finite sums. -/
theorem map_coneSum {Y : Type*} [CatZeroCone Y] {f : X → Y}
    (map_zero : f 0 = 0) (map_coneAdd : ∀ x y, f (x ∔ y) = f x ∔ f y) (s : Finset ι) (u : ι → X) :
    f (coneSum s u) = coneSum s fun i => f (u i) :=
  coneSum_induction_on₂ (P := fun _ x y => f x = y) s map_zero fun _ _ _ _ _ _ ih => by
    rw [map_coneAdd, ih]

/-- **Superadditivity for finite sums.** The inner product of `z` with a finite sum is at least the
sum of its inner products with the terms. -/
theorem sum_inner_le_inner_coneSum (z : X) (s : Finset ι) (u : ι → X) :
    ∑ i ∈ s, ⟪z, u i⟫ ≤ ⟪z, coneSum s u⟫ := by
  refine coneSum_induction_on (P := fun t x => ∑ i ∈ t, ⟪z, u i⟫ ≤ ⟪z, x⟫) s (by simp) ?_
  intro i _ t hi x ih
  grw [Finset.sum_cons, ih, inner_add_inner_le]

end CatZeroCone

end

/- Original module Lib.CatZero.Projection -/
@[expose] public section

/-!
# Strongly convex functions and the projection theorem

This file proves the existence theorem from which the nearest points and the Riesz representation
theorem of this folder are derived. Let `X` be a CAT(0) cone (`CatZeroCone`), in which the points
`a • x ∔ b • y`, `a + b = 1`, form the geodesic from `x` to `y`. A function `φ` is *strongly convex*
if `φ (a • x ∔ b • y) ≤ a φ x + b φ y - a b d(x, y)²` for all such points. The squared distance to a
point has this property, with equality in a Hilbert space.

Main result (`IsConvex.exists_add_dist_sq_le`): if `φ` is continuous, strongly convex and bounded
below on a nonempty closed convex set `K`, then some `p ∈ K` has `φ p + d(p, y)² ≤ φ y` for all
`y ∈ K`. Idea: if `r` is the infimum, then `d(x, y) ≤ √(φ x - r) + √(φ y - r)` on `K`. So a sequence
whose values tend to `r` is Cauchy. For `φ = d(x, ·)²` this is the projection theorem
(`IsConvex.exists_nearest`), used for filtrations in step 5
(`New.Model.Gaussian.Model.ConditionalProjection`, `New.ModP.Family.Lattice`);
`Lib.CatZero.Gradient` takes `φ = ‖·‖² - 2 f`.

Reference: Bačák, *Convex analysis and optimization in Hadamard spaces*, 2014, 2.2.17;
Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999, II.2.4.
-/

open Set Filter Topology NNReal

namespace CatZeroCone.IsConvex

variable {X : Type*} [CatZeroCone X] {K : Set X} {φ : X → ℝ}
  (convex : IsConvex K) (closed : IsClosed K) (nonempty : K.Nonempty)
include convex closed nonempty

/-- **Minimum of a strongly convex function.** Let `K` be nonempty, closed and convex. Let `φ` be
continuous, bounded below on `K`, and such that `φ (a • x ∔ b • y) ≤ a φ x + b φ y - a b d(x, y)²`
whenever `a + b = 1`. Then some `p ∈ K` has `φ p + d(p, y)² ≤ φ y` for all `y ∈ K`; so `p` is the
only minimum of `φ` on `K`. -/
theorem exists_add_dist_sq_le (continuous : Continuous φ) (bounded : BddBelow (φ '' K))
    (strong : ∀ x y, ∀ a b : ℝ≥0, a + b = 1 →
      φ (a • x ∔ b • y) ≤ a * φ x + b * φ y - a * b * dist x y ^ 2) :
    ∃ p ∈ K, ∀ y ∈ K, φ p + dist p y ^ 2 ≤ φ y := by
  -- Let `e x ^ 2` be the excess of `φ x` over the infimum `r`. Then `d(x, y) ≤ e x + e y`.
  let r := sInf (φ '' K)
  let e (x) := √(φ x - r)
  have least {x} (hx : x ∈ K) : r ≤ φ x := csInf_le bounded (mem_image_of_mem φ hx)
  have e_sq {x} (hx : x ∈ K) : e x ^ 2 = φ x - r := Real.sq_sqrt (sub_nonneg.2 (least hx))
  have near {x y} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ e x + e y := by
    -- Bound `φ` at the point that divides the geodesic in the ratio `t : 1`.
    have cross : (dist x y ^ 2 - e x ^ 2 - e y ^ 2) / 2 ≤ e y * e x := by
      refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
      have sum : (1 + t)⁻¹ + t * (1 + t)⁻¹ = 1 := by field
      have between := (least (convex x hx y hy _ _ sum)).trans (strong x y _ _ sum)
      push_cast at between
      field_simp at between
      rw [mul_pow, e_sq hx, e_sq hy]
      linarith
    exact le_of_sq_le_sq (by linarith) (by positivity)
  -- So points `u k` whose values tend to `r` are Cauchy, and `e` vanishes at their limit.
  obtain ⟨s, -, s_lim, values⟩ := exists_seq_tendsto_sInf (nonempty.image φ) bounded
  choose u u_mem u_eq using values
  have small : Tendsto (e ∘ u) atTop (𝓝 0) := by
    simpa [e, r, Function.comp_def, u_eq] using (s_lim.sub_const r).sqrt
  have cauchy : CauchySeq u := cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => near (u_mem _) (u_mem _))
      (by simpa [← prod_atTop_atTop_eq] using (small.comp tendsto_fst).add (small.comp tendsto_snd))
  obtain ⟨p, mem, lim⟩ := cauchySeq_tendsto_of_isComplete closed.isComplete u_mem cauchy
  have value : φ p = r := tendsto_nhds_unique (((continuous.tendsto p).comp lim).congr u_eq) s_lim
  refine ⟨p, mem, fun y hy => ?_⟩
  grw [near mem hy]
  simp [e_sq hy, e, value]

/-- **The projection theorem**: a nonempty closed convex set `K` has a point `p` such that
`d(x, p)² + d(p, y)² ≤ d(x, y)²` for all `y ∈ K`; in particular `p` is nearest to `x`. -/
theorem exists_nearest (x : X) : ∃ p ∈ K, ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  convex.exists_add_dist_sq_le closed nonempty (by fun_prop)
    ⟨0, forall_mem_image.2 fun _ _ => sq_nonneg _⟩ fun y z _ _ sum =>
      dist_combination_sq_le sum x y z

end CatZeroCone.IsConvex

end

/- Original module Lib.CatZero.Gradient -/
@[expose] public section

/-!
# Subcones and gradients on a CAT(0) cone

This file gives the substitute for the Riesz representation theorem in a CAT(0) cone `X`; it is how
nearest points and Harder–Narasimhan filtrations are characterised in steps 5 (Digits) and 6 (Lift).
A *gradient* of a real function `f` on a subset `K` is a point `b ∈ K` with `f z ≤ ⟪b, z⟫` for all
`z ∈ K` and `f b = ‖b‖²`. The word is from Alexandrov geometry, where `X` is a tangent cone and `f`
the differential of a concave function; so here the base point is the apex.

If `f - f'` is `δ`-Lipschitz, gradients of `f` and `f'` are within `δ` of each other
(`IsGradientOn.dist_le_of_lipschitz_sub`): evaluate the bound for each function at the gradient of
the other. So a gradient is unique. Main result (`IsSubcone.isGradientOn_gradientOn`): a continuous,
homogeneous and superadditive function with `f ≤ C ‖·‖` has a gradient on every *subcone* `K`, a
closed set that contains the apex and is stable under scaling and `∔` (`IsSubcone`). It is the point
of `K` where `‖·‖² - 2 f` is least.

Uses: the nearest point of an embedded cone is the gradient of `⟪x, ·⟫` (`Lib.CatZero.Embedding`),
and a gradient of `⟪x, ·⟫ - f` is the proximal point of `f` at `x`.
The Harder–Narasimhan filtration is the gradient (`gradientOn`) of the parabolic degree on the
filtrations of finite degree; it is shown to exist directly, in
`New.Foundations.Sections.HarderNarasimhan`.

Reference: Alexander, Kapovitch, Petrunin, Alexandrov geometry (arXiv 1903.08539), 2019, 11.4.1,
11.4.7; cf. Cornut, On Harder-Narasimhan filtrations and their compatibility with tensor products,
2018; Bačák, Old and new challenges in Hadamard spaces (arXiv 1807.01355), 2018, §3.5.
-/

open Set
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {K : Set X} {f f' : X → ℝ} {b b' : X}

/-! ### Subcones -/

/-- A *subcone* is a closed subset that contains the apex and is stable under nonnegative multiples
and `∔`. In a Hilbert space this is a nonempty closed convex cone. A subcone is again a CAT(0) cone
(`IsSubcone.catZeroCone`); an example is formed by the families of filtrations that depend only on
a given random variable. -/
structure IsSubcone (K : Set X) : Prop where
  isClosed : IsClosed K
  zero_mem : (0 : X) ∈ K
  smul_mem : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  coneAdd_mem : ∀ x ∈ K, ∀ y ∈ K, x ∔ y ∈ K

/-- A subcone is a CAT(0) cone, with the restricted distance, scaling, inner product and sum. -/
@[reducible] def IsSubcone.catZeroCone (h : IsSubcone K) : CatZeroCone K where
  toCompleteSpace := h.isClosed.completeSpace_coe
  zero := ⟨0, h.zero_mem⟩
  smul c x := ⟨c • x.1, h.smul_mem c _ x.2⟩
  inner x y := ⟪x.1, y.1⟫
  coneAdd x y := ⟨x.1 ∔ y.1, h.coneAdd_mem _ x.2 _ y.2⟩
  inner_eq x y := inner_def x.1 y.1
  inner_smul_left a x y := inner_smul_left a x.1 y.1
  inner_add_inner_le z x y := inner_add_inner_le z.1 x.1 y.1
  inner_coneAdd_self_le x y := inner_coneAdd_self_le x.1 y.1

theorem IsSubcone.isConvex (h : IsSubcone K) : IsConvex K := fun x hx y hy a b _ =>
  h.coneAdd_mem _ (h.smul_mem a x hx) _ (h.smul_mem b y hy)

theorem isSubcone_univ : IsSubcone (univ : Set X) := by constructor <;> simp

theorem IsSubcone.inter {L : Set X} (h : IsSubcone K) (h' : IsSubcone L) : IsSubcone (K ∩ L) where
  isClosed := h.isClosed.inter h'.isClosed
  zero_mem := ⟨h.zero_mem, h'.zero_mem⟩
  smul_mem a x hx := ⟨h.smul_mem a x hx.1, h'.smul_mem a x hx.2⟩
  coneAdd_mem x hx y hy := ⟨h.coneAdd_mem x hx.1 y hy.1, h'.coneAdd_mem x hx.2 y hy.2⟩

/-! ### Gradients -/

/-- The point `b ∈ K` is the *gradient* of `f` on `K`: the function `⟪b, ·⟫` bounds `f` above on
`K`, with equality at `b`. For a continuous linear form on a Hilbert space, this is the vector given
by the Riesz representation theorem. For `f = ⟪x, ·⟫` on a closed convex cone `K` in a Hilbert space
it is the projection of `x` to `K`, and the bound can be strict: for `x = -1` and the half-line
`K = [0, ∞)` in `ℝ` the gradient is `0`. -/
structure IsGradientOn (K : Set X) (f : X → ℝ) (b : X) : Prop where
  /-- The gradient lies in `K`. -/
  mem : b ∈ K
  /-- The inner product with the gradient bounds `f` above on `K`. -/
  le_inner : ∀ z ∈ K, f z ≤ ⟪b, z⟫
  /-- The bound is attained at the gradient itself; the reverse inequality is `le_inner` at `b`. -/
  norm_sq_le : ‖b‖ ^ 2 ≤ f b

namespace IsGradientOn

variable (hb : IsGradientOn K f b)
include hb

/-- The value of a function at its gradient is the squared norm of the gradient. -/
theorem apply_self_eq_norm_sq : f b = ‖b‖ ^ 2 :=
  ((hb.le_inner b hb.mem).trans_eq (inner_self b)).antisymm hb.norm_sq_le

/-- Let `b` and `b'` be gradients of `f` and `f'` on `K`, and `δ ≥ 0`. If `f - f'` increases from
`b'` to `b` by at most `δ * dist b b'`, for instance if it is `δ`-Lipschitz, then
`dist b b' ≤ δ`. -/
theorem dist_le_of_lipschitz_sub (hb' : IsGradientOn K f' b') {δ : ℝ}
    (lipschitz : f b - f' b - (f b' - f' b') ≤ δ * dist b b') (hδ : 0 ≤ δ) : dist b b' ≤ δ := by
  -- Evaluate the bound for each function at the gradient of the other.
  have sq_le : dist b b' ^ 2 ≤ δ * dist b b' := by
    linarith [dist_sq_eq b b', hb.norm_sq_le, hb'.norm_sq_le, hb.le_inner b' hb'.mem,
      hb'.le_inner b hb.mem, inner_comm b b']
  nlinarith only [sq_le, hδ]

/-- If `f b ≤ C ‖b‖` with `C ≥ 0`, the gradient has norm at most `C`. -/
theorem norm_le {C : ℝ} (le : f b ≤ C * ‖b‖) (nonneg : 0 ≤ C) : ‖b‖ ≤ C := by
  -- Cancel `‖b‖` in `‖b‖ ^ 2 ≤ C ‖b‖`.
  nlinarith only [hb.norm_sq_le.trans le, nonneg]

/-- **Recognising the gradient.** A point `z ∈ K` with `‖z‖² ≤ f z` that is no shorter than the
gradient is the gradient. -/
theorem eq_of_norm_le {z : X} (mem : z ∈ K) (short : ‖b‖ ≤ ‖z‖) (full : ‖z‖ ^ 2 ≤ f z) :
    b = z :=
  eq_of_norm_le_of_sq_le_inner short le_rfl (full.trans (hb.le_inner z mem))

/-- A function has at most one gradient on `K`. -/
theorem unique (hb' : IsGradientOn K f b') : b' = b :=
  dist_le_zero.1 (hb'.dist_le_of_lipschitz_sub hb (by simp) le_rfl)

end IsGradientOn

variable (K f) in
/-- The gradient of `f` on `K` if there is one (`IsGradientOn.gradientOn_eq`), and an arbitrary
point otherwise. -/
noncomputable def gradientOn : X := Classical.epsilon (IsGradientOn K f)

/-- A gradient of `f` on `K` is the chosen one. -/
theorem IsGradientOn.gradientOn_eq (hb : IsGradientOn K f b) : gradientOn K f = b :=
  hb.unique (Classical.epsilon_spec ⟨b, hb⟩)

/-- **Existence of gradients** (Riesz). Let `f` be continuous, homogeneous for scalars `t ≥ 0`,
superadditive for `∔`, and at most `C * ‖·‖` for some `C`. Then `f` has a gradient on every subcone
`K`, so `gradientOn K f` is that gradient. -/
theorem IsSubcone.isGradientOn_gradientOn (hK : IsSubcone K) (continuous : Continuous f) {C : ℝ}
    (bound : ∀ x, f x ≤ C * ‖x‖) (smul : ∀ (t : ℝ≥0) x, f (t • x) = t * f x)
    (add : ∀ x y, f x + f y ≤ f (x ∔ y)) : IsGradientOn K f (gradientOn K f) := by
  -- The function `φ = ‖·‖ ^ 2 - 2 f` is strongly convex and at least `-C ^ 2`.
  let φ (x : X) := ‖x‖ ^ 2 - 2 * f x
  have bounded : -C ^ 2 ∈ lowerBounds (φ '' K) := forall_mem_image.2 fun x _ => by
    linarith [bound x, two_mul_le_add_sq C ‖x‖]
  have strong (x y) (s t : ℝ≥0) (sum : s + t = 1) :
      φ (s • x ∔ t • y) ≤ s * φ x + t * φ y - s * t * dist x y ^ 2 := by
    simp only [φ, norm_def, dist_comm _ (0 : X)]
    grw [dist_combination_sq_le sum, ← add, smul, smul]
    exact le_of_eq (by ring)
  obtain ⟨b, mem, least⟩ : ∃ b ∈ K, ∀ y ∈ K, φ b + dist b y ^ 2 ≤ φ y :=
    hK.isConvex.exists_add_dist_sq_le hK.isClosed ⟨0, hK.zero_mem⟩ (by fun_prop) ⟨_, bounded⟩ strong
  -- Compare its minimum at `b` with the values at `b ∔ z` and at the apex.
  refine Classical.epsilon_spec ⟨b, mem, fun z hz => ?_, ?_⟩
  · have grows : φ b + ‖z‖ ^ 2 ≤ φ (b ∔ z) :=
      dist_self_coneAdd b z ▸ least _ (hK.coneAdd_mem b mem z hz)
    linarith [norm_coneAdd_sq b z, add b z]
  · have grows : φ b + ‖b‖ ^ 2 ≤ φ 0 := least 0 hK.zero_mem
    have zero : φ 0 = 0 := by simpa [φ] using smul 0 0
    linarith

end CatZeroCone

end

/- Original module Lib.CatZero.Opposite -/
@[expose] public section

/-!
# Opposite points of a CAT(0) cone

This file supplies a substitute for subtraction in a CAT(0) cone, used for gradings of filtrations
(`New.Foundations.Filtration.Split`) and for cancelling the filtration of a uniform random variable
from step 5 on (`New.ModP.Family.OppositeInfo`). Points `n, n'` are *opposite* (`IsOpposite`) if
`n ∔ n' = 0`, like `v` and `-v`. Then `⟪z, n⟫ + ⟪z, n'⟫ ≤ 0` for all `z`, and the pair *splits* `z`
(`Splits`: `⟪z, ·⟫` is additive on it) if and only if equality holds. For a grading `V = ⨁ V_a`, let
`n` have the jump `a` on `V_a` and `n'` the jump `-a`; they are opposite, and split the filtrations
whose steps are graded subspaces.

Main results: the points split by an opposite pair are closed under multiples and sums
(`Splits.smul` in `Lib.CatZero.Associativity`, and `Splits.coneAdd`), and on them adding `n` is a
translation: any two of them split `n` (`Splits.of_isOpposite`), so that it associates, and it is
undone by adding `n'` (`Splits.coneAdd_coneAdd_eq_self`). Idea: there `⟪n, ·⟫` is additive, since
both it and its negative `⟪n', ·⟫` are superadditive. This echoes the product decomposition of the
union of the geodesic lines parallel to a given one (Bridson–Haefliger II.2.14). An additive map
from a group gives such pairs (`splits_map_neg`).

Reference: Bridson–Haefliger, Metric Spaces of Non-Positive Curvature, 1999; Cornut, On
Harder-Narasimhan filtrations and their compatibility with tensor products, 2018.
-/

open Set NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {n n' x y z : X}

/-! ### Opposite pairs -/

/-- Two points are *opposite* if their sum is the apex, that is, the apex is their midpoint. In a
Hilbert space these are `v` and `-v`. On a tripod (`CatZeroCone`) `e₁` has the two opposites `e₂`
and `e₃`; on a half-line only the apex has an opposite. -/
def IsOpposite (n n' : X) : Prop := n ∔ n' = 0

theorem IsOpposite.symm (h : IsOpposite n n') : IsOpposite n' n := (coneAdd_comm n' n).trans h

/-- Opposite points have the same norm. -/
theorem IsOpposite.norm_eq (h : IsOpposite n n') : ‖n'‖ = ‖n‖ :=
  calc ‖n'‖ = dist n (n ∔ n') := (dist_self_coneAdd n n').symm
    _ = ‖n‖ := by rw [h, norm_def]

theorem IsOpposite.smul (h : IsOpposite n n') (a : ℝ≥0) : IsOpposite (a • n) (a • n') := by
  rw [IsOpposite, ← smul_coneAdd, h, smul_zero]

/-- The inner products of any point with two opposite points have sum at most zero. -/
theorem IsOpposite.inner_add_inner_nonpos (h : IsOpposite n n') (z : X) : ⟪z, n⟫ + ⟪z, n'⟫ ≤ 0 := by
  simpa only [show n ∔ n' = 0 from h, inner_zero_right] using inner_add_inner_le z n n'

/-- So an opposite pair splits a point, that is, `⟪z, n ∔ n'⟫ = ⟪z, n⟫ + ⟪z, n'⟫`, as soon as this
sum is at least zero. -/
theorem IsOpposite.splits_of_nonneg (h : IsOpposite n n') (nonneg : 0 ≤ ⟪z, n⟫ + ⟪z, n'⟫) :
    Splits n n' z :=
  .of_le (by rwa [h, inner_zero_right])

/-- If an opposite pair `n, n'` splits `z`, the inner products of `z` with `n` and `n'` cancel. For
nonzero points this says that the rays `z ∔ t • n` and `z ∔ t • n'` form a geodesic line, parallel
to the line through `n`, `0` and `n'` in that it stays at bounded distance. -/
theorem Splits.inner_eq_neg (hz : Splits n n' z) (h : IsOpposite n n') : ⟪z, n'⟫ = -⟪z, n⟫ := by
  rw [← add_eq_zero_iff_eq_neg', ← hz, h, inner_zero_right]

section Additive

variable {A : Type*} [AddGroup A] (f : A → X) (add : ∀ a b, f (a + b) = f a ∔ f b)
include add

/-- An additive map from a group takes `a`, `-a` to opposite points. -/
theorem isOpposite_map_neg (a : A) : IsOpposite (f a) (f (-a)) := by
  -- The sum is `f 0`, which is its own double, and the distance from `u` to `u ∔ u` is `‖u‖`.
  simpa [IsOpposite, ← add, norm_def, eq_comm] using dist_self_coneAdd (f 0) (f 0)

/-- **Opposite values cancel.** For an additive map `f` from a group, the pair `f b`, `f (-b)`
splits every value `f a`, as for vectors. -/
theorem splits_map_neg (a b : A) : Splits (f b) (f (-b)) (f a) := by
  -- Adding `f (-b)` does not increase distances; it takes `f (a + b)` to `f a` and `0` to `f (-b)`.
  have opposite := isOpposite_map_neg f add b
  have near : dist (f a) (f (-b)) ^ 2 ≤ ‖f a ∔ f b‖ ^ 2 := by
    gcongr
    simpa [← add, norm_def] using dist_coneAdd_right_le (f (a + b)) 0 (f (-b))
  rw [dist_sq_eq, norm_coneAdd_sq, opposite.norm_eq] at near
  exact opposite.splits_of_nonneg (by linarith)

end Additive

/-! ### Sums of split points -/

namespace Splits

variable (h : IsOpposite n n')
include h

/-- If `n, n'` are opposite (the standing hypothesis `h` from here on) and split `x` and `y`, then
`x, y` split `n`. So the sum of `x`, `y` and `n` is associative (`Splits.coneAdd_assoc`). -/
theorem of_isOpposite (hx : Splits n n' x) (hy : Splits n n' y) : Splits x y n := by
  -- `⟪n, x ∔ y⟫ ≤ -⟪n', x ∔ y⟫ ≤ -⟪n', x⟫ - ⟪n', y⟫ = ⟪n, x⟫ + ⟪n, y⟫`.
  have nonpos := h.inner_add_inner_nonpos (x ∔ y)
  have at_x := hx.inner_eq_neg h
  have at_y := hy.inner_eq_neg h
  simp only [inner_comm _ n, inner_comm _ n'] at at_x at_y nonpos
  exact .of_le (by linarith [inner_add_inner_le n' x y])

/-- An opposite pair that splits two points splits their sum. -/
theorem coneAdd (hx : Splits n n' x) (hy : Splits n n' y) : Splits n n' (x ∔ y) := by
  -- The products with `x ∔ y` are at least the sums of those with `x` and `y`, which cancel.
  refine h.splits_of_nonneg ?_
  grw [inner_comm _ n, inner_comm _ n', ← inner_add_inner_le, ← inner_add_inner_le]
  simp only [inner_comm n, inner_comm n']
  linarith [hx.inner_eq_neg h, hy.inner_eq_neg h]

/-- On the points split by an opposite pair `n, n'`, adding `n'` undoes adding `n`. -/
theorem coneAdd_coneAdd_eq_self (hx : Splits n n' x) : x ∔ n ∔ n' = x := by
  rw [hx.rotate.rotate.coneAdd_assoc, h, coneAdd_zero]

/-- The only point opposite to `n` that the opposite pair `n, n'` splits is `n'`. -/
theorem eq_of_isOpposite (hx : Splits n n' x) (opposite : IsOpposite n x) : n' = x := by
  rw [← hx.coneAdd_coneAdd_eq_self h, opposite.symm, zero_coneAdd]

/-- A summand of `n` has an opposite: if `n = x ∔ y`, where the opposite pair `n, n'` splits `x` and
`y`, then `x` is opposite to `y ∔ n'`. For vectors this is `y - n = -x`. -/
theorem isOpposite_coneAdd (hx : Splits n n' x) (hy : Splits n n' y) (sum : x ∔ y = n) :
    IsOpposite x (y ∔ n') := by
  rw [IsOpposite, ← (hx.symm.of_isOpposite h.symm hy.symm).coneAdd_assoc, sum, h]

end Splits

end CatZeroCone

end

/- Original module Lib.CatZero.Embedding -/
@[expose] public section

/-!
# Embeddings of CAT(0) cones

This file supplies the nearest-point maps of steps 5 (Digits) and 6 (Lift): the analogue of
conditional expectation for filtrations (`New.Model.Gaussian.Model.ConditionalProjection`), fibres
of limits of filtrations on `ℙ¹` (`New.ModP.ParabolicBundle.LimitBundleFiltration`), and the lift to
a number field nearest to a limit of filtrations modulo large primes
(`New.Lift.FiltrationCone.CenteredPoints`). The model is a linear isometry of Hilbert spaces and its
adjoint. A *cone embedding* `j : Y → X` (`IsConeEmbedding`) is a map that preserves inner products.
It then preserves distances, nonnegative multiples and the sum `∔`, so its image is a closed
subcone (`IsSubcone`). These laws come from a wider class of maps, those that preserve norms and do
not increase distances (`IsNormPreservingContraction`).

Main result (`isGradientOn_nearest`): for `x ∈ X` there is a point `p = nearest x` of `Y` with
`⟪x, j y⟫ ≤ ⟪p, y⟫` for all `y` and equality at `y = p`. It is the gradient (`Lib.CatZero.Gradient`)
of `⟪x, j ·⟫`, a continuous, homogeneous and superadditive function that is at most `‖x‖ ‖·‖`. The
image `j p` is the point of `j Y` nearest to `x` (`dist_sq_add_le`), and `p` is homogeneous and
`1`-Lipschitz in `x`. For the inclusion of a closed subcone, `nearest` is the projection.
`Ultralimit` and `Lib.ValuedLattice.RealFiltration.Map` also read the file.

Reference: Cornut, On Harder-Narasimhan filtrations and their compatibility with tensor products,
2018, 2.4.4.
-/

open Set
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X Y Z : Type*} [CatZeroCone X] [CatZeroCone Y] [CatZeroCone Z]

/-! ### Contractions -/

/-- A 1-Lipschitz map of CAT(0) cones that preserves the distance to the apex. Such a map commutes
with scaling and does not decrease inner products. Examples are the norm, as a map to the half-line,
and the push-forward of filtrations along a monotone map of lattices that preserves dimension and
`⊤` (`RealFiltration.isNormPreservingContraction_map`). -/
structure IsNormPreservingContraction (f : X → Y) : Prop where
  /-- The map preserves the distance to the apex. -/
  map_norm x : ‖f x‖ = ‖x‖
  /-- The map does not increase distances. -/
  dist_le x y : dist (f x) (f y) ≤ dist x y

namespace IsNormPreservingContraction

variable {f : X → Y} (hf : IsNormPreservingContraction f) (x y : X)
include hf

/-- A norm-preserving contraction does not decrease inner products. -/
theorem inner_le_inner_map : ⟪x, y⟫ ≤ ⟪f x, f y⟫ := by
  grw [inner_def (f x), hf.dist_le, hf.map_norm, hf.map_norm, inner_def]

/-- A norm-preserving contraction commutes with scaling. -/
theorem map_smul (c : ℝ≥0) (x : X) : f (c • x) = c • f x :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  grw [inner_smul_right, ← hf.inner_le_inner_map, inner_smul_left, inner_self, norm_smul,
    hf.map_norm, hf.map_norm, norm_smul]
  linarith

/-- For a norm-preserving contraction `f`, the squared distance between `f (x ∔ y)` and `f x ∔ f y`
is at most twice the amount by which `f` increases the inner product of `x` and `y`. -/
theorem dist_map_coneAdd_sq_le :
    dist (f (x ∔ y)) (f x ∔ f y) ^ 2 ≤ 2 * (⟪f x, f y⟫ - ⟪x, y⟫) := by
  -- The inner product of `f (x ∔ y)` and `f x ∔ f y` is at least `‖x ∔ y‖ ^ 2`.
  have full : ‖x ∔ y‖ ^ 2 ≤ ⟪f (x ∔ y), f x ∔ f y⟫ := by
    grw [norm_coneAdd_sq_eq_inner_add_inner, hf.inner_le_inner_map, hf.inner_le_inner_map _ y,
      inner_add_inner_le]
  simp only [dist_sq_eq, norm_coneAdd_sq, hf.map_norm] at full ⊢
  linarith

variable {x y} in
/-- A norm-preserving contraction that does not increase the inner product of `x` and `y` sends
their sum to the sum of their images. -/
theorem map_coneAdd_of_inner_le (h : ⟪f x, f y⟫ ≤ ⟪x, y⟫) : f (x ∔ y) = f x ∔ f y := by
  have le := hf.dist_map_coneAdd_sq_le x y
  grw [h] at le
  simpa using le

end IsNormPreservingContraction

/-! ### Embeddings -/

/-- A *cone embedding* is a map of CAT(0) cones that preserves inner products, and hence distances,
multiples and sums. An example is a linear isometry between Hilbert spaces. -/
structure IsConeEmbedding (j : Y → X) : Prop where
  /-- The map preserves inner products. -/
  map_inner y y' : ⟪j y, j y'⟫ = ⟪y, y'⟫

namespace IsConeEmbedding

variable {j : Y → X} (hj : IsConeEmbedding j) (c : ℝ≥0) (x : X) (y y' : Y)
include hj

/-- A cone embedding preserves distances. -/
theorem isometry : Isometry j := .of_dist_eq fun y y' => by
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, ← inner_self, hj.map_inner]

theorem norm_map : ‖j y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self, ← inner_self, hj.map_inner]

/-- A cone embedding is `1`-Lipschitz and preserves norms (`IsNormPreservingContraction`); this
gives its laws for multiples and sums. -/
theorem isNormPreservingContraction :
    IsNormPreservingContraction j := ⟨hj.norm_map, (hj.isometry.dist_eq · · |>.le)⟩

theorem map_smul : j (c • y) = c • j y := hj.isNormPreservingContraction.map_smul c y

theorem map_zero : j 0 = 0 := by simpa using hj.norm_map 0

/-- A cone embedding preserves sums. -/
theorem map_coneAdd : j (y ∔ y') = j y ∔ j y' :=
  hj.isNormPreservingContraction.map_coneAdd_of_inner_le (hj.map_inner ..).le

/-- A cone embedding sends opposite points (points whose sum is the apex) to opposite points. -/
theorem isOpposite {n n' : Y} (h : IsOpposite n n') : IsOpposite (j n) (j n') := by
  rw [IsOpposite, ← hj.map_coneAdd, h, hj.map_zero]

theorem comp {i : Z → Y} (hi : IsConeEmbedding i) : IsConeEmbedding (j ∘ i) :=
  ⟨fun _ _ => (hj.map_inner ..).trans (hi.map_inner ..)⟩

/-- The image of a cone embedding is closed, as `Y` is complete, contains the apex and is stable
under scaling and sums. -/
theorem isSubcone_range : IsSubcone (range j) where
  isClosed := hj.isometry.isClosedEmbedding.isClosed_range
  zero_mem := ⟨0, hj.map_zero⟩
  smul_mem c := forall_mem_range.2 fun y => ⟨_, hj.map_smul c y⟩
  coneAdd_mem := forall_mem_range.2 fun y => forall_mem_range.2 fun y' => ⟨_, hj.map_coneAdd y y'⟩

/-! ### The nearest point -/

/-- The point of `Y` whose image under the cone embedding `j` is nearest to `x` (`dist_sq_add_le`),
that is, the gradient of `⟪x, j ·⟫`. For Hilbert spaces this is the adjoint of `j` applied to `x`.
-/
noncomputable def nearest (_ : IsConeEmbedding j) (x : X) : Y := gradientOn univ (⟪x, j ·⟫)

/-- **Existence of the adjoint.** The point `p = nearest x` has `⟪x, j y⟫ ≤ ⟪p, y⟫` for all `y` and
`‖p‖ ^ 2 ≤ ⟪x, j p⟫`, hence `‖p‖ ^ 2 = ⟪x, j p⟫`. -/
theorem isGradientOn_nearest : IsGradientOn univ (⟪x, j ·⟫) (hj.nearest x) :=
  isSubcone_univ.isGradientOn_gradientOn (continuous_const.coneInner hj.isometry.continuous)
    (fun y => by grw [inner_le_norm_mul_norm, hj.norm_map])
    (fun _ _ => by rw [hj.map_smul, inner_smul_right])
    fun _ _ => by grw [hj.map_coneAdd, inner_add_inner_le]

/-- The nearest-point map is adjoint to `j` up to an inequality: `⟪x, j y⟫ ≤ ⟪nearest x, y⟫`. -/
theorem inner_le_inner_nearest : ⟪x, j y⟫ ≤ ⟪hj.nearest x, y⟫ :=
  (hj.isGradientOn_nearest x).le_inner y trivial

/-- The inner product of `x` with the nearest point of the image is the squared norm of that
point. -/
theorem inner_apply_nearest : ⟪x, j (hj.nearest x)⟫ = ‖hj.nearest x‖ ^ 2 :=
  (hj.isGradientOn_nearest x).apply_self_eq_norm_sq

variable {x y} in
/-- If `⟪x, j ·⟫` is the inner product with a point `y`, as it always is in Hilbert spaces, then `y`
is the nearest point. -/
theorem nearest_eq_of_inner_eq (eq : ∀ y', ⟪x, j y'⟫ = ⟪y, y'⟫) : hj.nearest x = y :=
  IsGradientOn.gradientOn_eq
    { mem := trivial
      le_inner y' _ := (eq y').le
      norm_sq_le := by rw [eq, inner_self] }

theorem nearest_apply : hj.nearest (j y) = y := hj.nearest_eq_of_inner_eq (hj.map_inner y)

/-- The Pythagorean inequality `d(x, j p)² + d(p, y)² ≤ d(x, j y)²` for `p = nearest x`. -/
theorem dist_sq_add_le :
    dist x (j (hj.nearest x)) ^ 2 + dist (hj.nearest x) y ^ 2 ≤ dist x (j y) ^ 2 := by
  simp only [dist_sq_eq, hj.norm_map, hj.inner_apply_nearest]
  linarith [hj.inner_le_inner_nearest x y]

theorem dist_apply_nearest_le : dist x (j (hj.nearest x)) ≤ dist x (j y) :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (hj.dist_sq_add_le x y)) dist_nonneg

variable {x y} in
/-- A point whose image is as near to `x` as that of the nearest point is the nearest point. -/
theorem eq_nearest_of_dist_le (near : dist x (j y) ≤ dist x (j (hj.nearest x))) :
    y = hj.nearest x := by
  have pythagoras := hj.dist_sq_add_le x y
  grw [near] at pythagoras
  simpa [eq_comm] using pythagoras

/-- The nearest-point map does not increase distances. -/
theorem dist_nearest_le (x' : X) : dist (hj.nearest x) (hj.nearest x') ≤ dist x x' := by
  refine (hj.isGradientOn_nearest x).dist_le_of_lipschitz_sub (hj.isGradientOn_nearest x') ?_
    dist_nonneg
  grw [← hj.isometry.dist_eq, ← inner_sub_sub_add_le_dist_mul_dist]
  exact le_of_eq (by ring)

/-- The nearest-point map commutes with scaling. -/
theorem nearest_smul : hj.nearest (c • x) = c • hj.nearest x :=
  IsGradientOn.gradientOn_eq
    { mem := trivial
      le_inner y _ := by grw [inner_smul_left, inner_smul_left, hj.inner_le_inner_nearest]
      norm_sq_le := by
        rw [hj.map_smul, inner_smul_smul, hj.inner_apply_nearest, norm_smul, mul_pow, sq] }

/-- The nearest-point map does not increase norms. -/
theorem norm_nearest_le : ‖hj.nearest x‖ ≤ ‖x‖ := by
  have le := hj.dist_nearest_le x (j 0)
  rwa [hj.nearest_apply, hj.map_zero] at le

variable {x} in
/-- A projection that loses no norm does not move the point. -/
theorem apply_nearest_of_norm_le (le : ‖x‖ ≤ ‖hj.nearest x‖) : j (hj.nearest x) = x :=
  (eq_of_norm_le_of_sq_le_inner le (hj.norm_map _).le (hj.inner_apply_nearest x).ge).symm

variable {x y} in
/-- **Projection formula**, like `𝔼[u + y | Z] = 𝔼[u | Z] + y` for `y` a function of `Z`. If
equality holds in `inner_le_inner_nearest` for `x` and `y`, then the nearest point to `x ∔ j y` is
`nearest x ∔ y`; the hypothesis is the inequality that is not automatic. It always holds for Hilbert
spaces `X`, `Y`. It fails, and so does the conclusion, for the inclusion of the half-line in `ℝ`
with `x = -1`, `y = 1`. -/
theorem nearest_coneAdd (le : ⟪y, hj.nearest x⟫ ≤ ⟪j y, x⟫) :
    hj.nearest (x ∔ j y) = hj.nearest x ∔ y := by
  apply eq_coneAdd_of_dist_le
  · grw [hj.dist_nearest_le, dist_comm, dist_self_coneAdd, hj.norm_map]
  · calc ⟪y, hj.nearest x⟫ + ‖y‖ ^ 2 ≤ ⟪j y, j y ∔ x⟫ := by
          grw [le, inner_self_coneAdd, hj.norm_map, add_comm]
      _ ≤ ⟪y, hj.nearest (x ∔ j y)⟫ := by
          grw [inner_comm, coneAdd_comm, hj.inner_le_inner_nearest, inner_comm]

/-- Let `j' ∘ g = f ∘ j`, where `j` and `j'` are cone embeddings, `f` is isometric and `g` is
surjective. Then `g` maps the nearest point of `x` for `j` to the nearest point of `f x` for the
embedding `j'`. -/
theorem nearest_map {X' Y' : Type*} [CatZeroCone X'] [CatZeroCone Y'] {j' : Y' → X'}
    (hj' : IsConeEmbedding j') {f : X → X'} (hf : Isometry f) {g : Y → Y'} (hg : g.Surjective)
    (comm : ∀ y, j' (g y) = f (j y)) : hj'.nearest (f x) = g (hj.nearest x) := by
  obtain ⟨y, eq⟩ := hg (hj'.nearest (f x))
  refine (hj'.eq_nearest_of_dist_le ?_).symm
  simp only [← eq, comm, hf.dist_eq, hj.dist_apply_nearest_le]

end IsConeEmbedding

/-- An isometric action that commutes with scaling preserves sums. -/
theorem group_smul_coneAdd {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G ℝ≥0 X]
    [IsIsometricSMul G X] (g : G) (x y : X) : g • (x ∔ y) = g • x ∔ g • y :=
  IsConeEmbedding.map_coneAdd ⟨inner_group_smul g⟩ x y

end CatZeroCone

end

/- Original module Lib.Topology.Ultralimit -/
@[expose] public section

/-!
# Limits along an ultrafilter

This file provides the limits that replace the extraction of convergent subsequences in compactness
arguments. In a normed group whose closed balls are compact, such as a finite-dimensional real or
complex vector space, a family that is bounded along an ultrafilter converges along it, to
`limUnder` (`Ultrafilter.tendsto_limUnder_of_norm_le`). This is used for Montel's theorem, for
limits of bounded holomorphic functions and for ultralimits of metric cones.
-/

open Filter Topology

/-- In a seminormed group with compact closed balls, a family that is eventually bounded along an
ultrafilter converges along that ultrafilter. -/
theorem Ultrafilter.tendsto_limUnder_of_norm_le {I F : Type*} [SeminormedAddGroup F] [ProperSpace F]
    (𝒰 : Ultrafilter I) {u : I → F} {M : ℝ} (bounded : ∀ᶠ i in 𝒰, ‖u i‖ ≤ M) :
    Tendsto u 𝒰 (𝓝 (limUnder 𝒰 u)) :=
  have ⟨a, _, ha⟩ := (isCompact_closedBall 0 M).ultrafilter_le_nhds' (𝒰.map u)
    (bounded.mono fun _ ↦ mem_closedBall_zero_iff.2)
  tendsto_nhds_limUnder ⟨a, ha⟩

end

/- Original module Lib.CatZero.Ultralimit -/
@[expose] public section

/-!
# Ultralimits of CAT(0) cones

This file constructs the limits in which steps 5 (Digits) and 6 (Lift) work: filtrations with real
jumps are rescaled limits of filtrations with integer jumps, and the filtration cone over a number
field is compared with its reductions modulo larger and larger primes. In such limits bounded errors
vanish after division by large scales (`Represents.inv_smul_of_dist_smul_le`).

Let `X i` be CAT(0) cones (`CatZeroCone`) and `𝒰` an ultrafilter on the indices. The points of
`Ultralimit 𝒰 X` are the families of bounded norm, identified when their distance tends to zero
along `𝒰`: the metric ultralimit of the `X i`, pointed at their apexes. Bounded families, the
metric, maps, completeness and the closed sets below use no more than distances and the base
points. `Represents x ξ` says that `x` is such a family with class `ξ`. Main result (the last
instance of the section "The cone"): the ultralimit is again a CAT(0) cone. Completeness holds as
near points have uniformly near representatives (`Represents.exists_forall_dist_lt`), and the other
axioms are equalities and weak inequalities, which pass to the limit. So do uniformly Lipschitz maps
that preserve the apex ("Maps") and isometric actions that commute with scaling ("Isometric
actions"). Ultralimits of families of sets are closed, if some function of the index tends to
infinity along `𝒰` ("Limits of sets"), and a cone embeds in its ultrapower ("Constant
families"). For cones of filtrations see `Lib.ValuedLattice.RealFiltration.LimitMap`.

Reference: Alexander, Kapovitch, Petrunin, *Alexandrov geometry* (arXiv 1903.08539, preliminary
version 1), 2019, 3.3, 3.6, 8.1.6; Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*,
1999, I.5.
-/

open Filter Topology
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {I : Type*} (𝒰 : Ultrafilter I) (X Y : I → Type*) [∀ i, CatZeroCone (X i)]
    [∀ i, CatZeroCone (Y i)]

/-! ### Bounded families -/

/-- The families of points `x i : X i` that are bounded along `𝒰`: one constant bounds `‖x i‖` for
`𝒰`-almost all `i`. They form a pseudometric space, in which the distance is the limit along `𝒰` of
the distances in the `X i`. -/
def BoundedFamily : Type _ := {x : ∀ i, X i // IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖)}

variable {𝒰 X Y}

theorem isBoundedUnder_norm_zero : IsBoundedUnder (· ≤ ·) 𝒰 fun i => ‖(0 : X i)‖ :=
  isBoundedUnder_of ⟨0, fun _ => norm_zero.le⟩

/-- The distances between two bounded families converge along the ultrafilter. -/
theorem BoundedFamily.tendsto_limUnder_dist (x y : BoundedFamily 𝒰 X) :
    Tendsto (fun i => dist (x.1 i) (y.1 i)) 𝒰
      (𝓝 (limUnder (𝒰 : Filter I) fun i => dist (x.1 i) (y.1 i))) := by
  obtain ⟨C, bound : ∀ᶠ i in 𝒰, ‖x.1 i‖ + ‖y.1 i‖ ≤ C⟩ := isBoundedUnder_le_add x.2 y.2
  refine 𝒰.tendsto_limUnder_of_norm_le (M := C) (bound.mono fun i le => ?_)
  exact abs_dist.trans_le ((dist_triangle_right _ _ 0).trans le)

/-- The distance of two bounded families is the limit along `𝒰` of the distances of their terms. -/
noncomputable instance : PseudoMetricSpace (BoundedFamily 𝒰 X) where
  dist x y := limUnder (𝒰 : Filter I) fun i => dist (x.1 i) (y.1 i)
  dist_self x := by
    simp only [dist_self]
    exact tendsto_const_nhds.limUnder_eq
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z :=
    le_of_tendsto_of_tendsto' (x.tendsto_limUnder_dist z)
      ((x.tendsto_limUnder_dist y).add (y.tendsto_limUnder_dist z)) fun _ => dist_triangle _ _ _

/-! ### The metric space -/

variable (𝒰 X) in
/-- The ultralimit of the CAT(0) cones `X i` along `𝒰`, based at their apexes: the bounded families,
two of them being identified if their distance tends to zero along `𝒰`. For a constant family of
cones it is called the ultrapower. -/
def Ultralimit : Type _ := SeparationQuotient (BoundedFamily 𝒰 X)

/-- The ultrapower of a CAT(0) cone `Z` along a fixed nonprincipal ultrafilter on `ℕ`: the bounded
sequences in `Z`, two of them being identified if their distance tends to zero. -/
abbrev Ultrapower (Z : Type*) [CatZeroCone Z] : Type _ := Ultralimit (hyperfilter ℕ) fun _ => Z

namespace Ultralimit

noncomputable instance : MetricSpace (Ultralimit 𝒰 X) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (BoundedFamily 𝒰 X)))

noncomputable instance : Zero (Ultralimit 𝒰 X) :=
  ⟨SeparationQuotient.mk (X := BoundedFamily 𝒰 X) ⟨_, isBoundedUnder_norm_zero⟩⟩

open Classical in
variable (𝒰) in
/-- The class of a family: the point of the ultralimit that it defines if it is bounded along `𝒰`.
The value at other families is never used. -/
noncomputable def ofFamily (x : ∀ i, X i) : Ultralimit 𝒰 X :=
  if h : IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖) then SeparationQuotient.mk (X := BoundedFamily 𝒰 X) ⟨x, h⟩
  else 0

/-- The family `x` represents the point `ξ` of the ultralimit: it is bounded along `𝒰` and its class
is `ξ`. This takes the place of the convergence of `x` to `ξ`. -/
structure Represents (x : ∀ i, X i) (ξ : Ultralimit 𝒰 X) : Prop where
  bounded : IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖)
  ofFamily_eq : ofFamily 𝒰 x = ξ

/-- A chosen bounded family that represents the point `ξ` of the ultralimit. -/
noncomputable def out (ξ : Ultralimit 𝒰 X) : ∀ i, X i := (Quotient.out ξ).1

theorem represents_out (ξ : Ultralimit 𝒰 X) : Represents ξ.out ξ :=
  ⟨(Quotient.out ξ).2, (dite_eq_left _).trans (Quotient.out_eq ξ)⟩

variable {x y : ∀ i, X i} {ξ η : Ultralimit 𝒰 X}

namespace Represents

theorem zero : Represents (fun i => (0 : X i)) (0 : Ultralimit 𝒰 X) :=
  ⟨isBoundedUnder_norm_zero, dite_eq_left _⟩

variable (hx : Represents x ξ)
include hx

/-- Equal families represent equal points. -/
theorem unique (hy : Represents y η) (eq : ∀ i, x i = y i) : ξ = η := by
  rw [← hx.ofFamily_eq, ← hy.ofFamily_eq, funext eq]

/-- The distance of two points of the ultralimit is the limit along `𝒰` of the distances of any
representatives. -/
theorem tendsto_dist (hy : Represents y η) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist ξ η)) := by
  rw [hx.ofFamily_eq.symm.trans (dite_eq_left hx.bounded),
    hy.ofFamily_eq.symm.trans (dite_eq_left hy.bounded)]
  exact BoundedFamily.tendsto_limUnder_dist ⟨x, _⟩ ⟨y, _⟩

/-- If `x` represents `ξ` and the distance from `x i` to `y i` has bounds that tend to `c` along
`𝒰`, then `y` represents its class, which is within `c` of `ξ`. -/
theorem dist_ofFamily_le {d : I → ℝ} {c : ℝ} (le : ∀ᶠ i in 𝒰, dist (x i) (y i) ≤ d i)
    (limit : Tendsto d 𝒰 (𝓝 c)) : Represents y (ofFamily 𝒰 y) ∧ dist ξ (ofFamily 𝒰 y) ≤ c :=
  have norm_le : ∀ᶠ i in 𝒰, ‖y i‖ ≤ d i + ‖x i‖ :=
    le.mono fun i le => (dist_triangle_left _ _ (x i)).trans (add_le_add_left le _)
  have hy : Represents y _ :=
    ⟨(isBoundedUnder_le_add limit.isBoundedUnder_le hx.bounded).mono_le norm_le, rfl⟩
  ⟨hy, le_of_tendsto_of_tendsto (hx.tendsto_dist hy) limit le⟩

/-- If `x` represents `ξ` and the distance from `x i` to `y i` has bounds that tend to zero along
`𝒰`, then `y` represents `ξ`. -/
theorem congr_dist {d : I → ℝ} (le : ∀ᶠ i in 𝒰, dist (x i) (y i) ≤ d i)
    (limit : Tendsto d 𝒰 (𝓝 0)) : Represents y ξ := by
  obtain ⟨hy, near⟩ := hx.dist_ofFamily_le le limit
  rwa [dist_le_zero.1 near]

/-- A representative may be changed on a negligible set of indices. -/
theorem congr (eq : ∀ᶠ i in 𝒰, x i = y i) : Represents y ξ :=
  hx.congr_dist (eq.mono fun _ => dist_le_zero.2) tendsto_const_nhds

/-- If `x` represents `ξ`, each point `η` within `ε` of `ξ` has a representative that is within `ε`
of `x` at every index. -/
theorem exists_forall_dist_lt {ε : ℝ} (lt : dist ξ η < ε) :
    ∃ y, Represents y η ∧ ∀ i, dist (x i) (y i) < ε := by
  -- Replace a representative of `η` by `x` on the negligible set where it is too far.
  let y (i) := if dist (x i) (η.out i) < ε then η.out i else x i
  have agree : ∀ᶠ i in 𝒰, η.out i = y i :=
    ((hx.tendsto_dist η.represents_out).eventually_lt_const lt).mono (by simp +contextual [y])
  exact ⟨y, η.represents_out.congr agree, by grind [dist_self, dist_nonneg.trans_lt lt]⟩

/-- **Bounded errors vanish after rescaling.** If `x` represents `ξ`, the scalars `t i` tend to
infinity and `y i` is at bounded distance from `t i • x i`, all along `𝒰`, then the family
`(t i)⁻¹ • y i` represents `ξ`. -/
theorem inv_smul_of_dist_smul_le {t : I → ℝ≥0} {C : ℝ}
    (large : Tendsto (fun i => (t i : ℝ)) 𝒰 atTop)
    (near : ∀ᶠ i in 𝒰, dist (t i • x i) (y i) ≤ C) : Represents (fun i => (t i)⁻¹ • y i) ξ := by
  refine hx.congr_dist ?_ (large.const_div_atTop C)
  filter_upwards [large.eventually_gt_atTop 0, near] with i pos near
  rwa [le_div_iff₀' pos, ← dist_smul_smul, smul_inv_smul₀ (mod_cast pos.ne')]

end Represents

/-! ### Maps -/

/-- Let the binary operations `f` send `(0, 0)` to `0` and be `K`-Lipschitz in each variable. Then
they pass to the ultralimit: the class of the termwise values does not depend on the
representatives. -/
theorem Represents.map₂ {f : ∀ {i}, X i → X i → Y i} {K : ℝ} (hx : Represents x ξ)
    (hy : Represents y η)
    (lipschitz : ∀ {i} (a a' b b' : X i), dist (f a b) (f a' b') ≤ K * (dist a a' + dist b b'))
    (map_zero : ∀ i, f 0 0 = (0 : Y i)) :
    Represents (fun i => f (x i) (y i)) (ofFamily 𝒰 fun i => f (ξ.out i) (η.out i)) := by
  -- The values at the chosen representatives are bounded, since `f 0 0 = 0`.
  have ⟨chosen, _⟩ := zero.dist_ofFamily_le (y := fun i => f (ξ.out i) (η.out i))
    (.of_forall fun i => by simpa only [map_zero] using lipschitz 0 (ξ.out i) 0 (η.out i))
    (((zero.tendsto_dist ξ.represents_out).add (zero.tendsto_dist η.represents_out)).const_mul K)
  -- The values at `x` and `y` are close to them.
  have near : Tendsto (fun i => K * (dist (ξ.out i) (x i) + dist (η.out i) (y i))) 𝒰 (𝓝 0) := by
    simpa using
      ((ξ.represents_out.tendsto_dist hx).add (η.represents_out.tendsto_dist hy)).const_mul K
  exact chosen.congr_dist (.of_forall fun _ => lipschitz ..) near

/-- The map of ultralimits induced by maps `f i : X i → Y i`, applied termwise to a chosen
representative. The choice does not matter if the `f i` have a common Lipschitz constant and
preserve the apex (`Represents.map`). -/
noncomputable def map (f : ∀ i, X i → Y i) (ξ : Ultralimit 𝒰 X) : Ultralimit 𝒰 Y :=
  ofFamily 𝒰 fun i => f i (ξ.out i)

section Map

variable {f : ∀ i, X i → Y i} {K : ℝ≥0} (lipschitz : ∀ i, LipschitzWith K (f i))
  (map_zero : ∀ i, f i 0 = 0)
include lipschitz map_zero

/-- Let the maps `f i` be `K`-Lipschitz and preserve the apex. If `x` represents `ξ`, then the
family `f i (x i)` represents `ξ.map f`. -/
theorem Represents.map (hx : Represents x ξ) : Represents (fun i => f i (x i)) (ξ.map f) :=
  -- A map is a binary operation that ignores its second argument.
  hx.map₂ (f := fun a _ => f _ a) (K := K) hx
    (fun _ _ _ _ => by grw [(lipschitz _).dist_le_mul, ← le_add_of_nonneg_right dist_nonneg])
    map_zero

/-- The ultralimit of `K`-Lipschitz maps that preserve the apex is `K`-Lipschitz. -/
theorem dist_map_le (ξ η : Ultralimit 𝒰 X) : dist (ξ.map f) (η.map f) ≤ K * dist ξ η :=
  have image (ξ : Ultralimit 𝒰 X) := ξ.represents_out.map lipschitz map_zero
  le_of_tendsto_of_tendsto' ((image ξ).tendsto_dist (image η))
    ((ξ.represents_out.tendsto_dist η.represents_out).const_mul _)
    fun i => (lipschitz i).dist_le_mul ..

end Map

/-! ### The cone -/

/-- Scalars, and the isometries of the section "Isometric actions", act termwise. -/
noncomputable instance {G : Type*} [∀ i, SMul G (X i)] : SMul G (Ultralimit 𝒰 X) :=
  ⟨fun g => map fun _ a => g • a⟩

theorem Represents.smul (hx : Represents x ξ) (c : ℝ≥0) : Represents (fun i => c • x i) (c • ξ) :=
  hx.map (fun _ => lipschitzWith_smul c) fun _ => smul_zero c

/-- The inner product of the ultralimit is defined from distances by the law of cosines; it is the
limit of the inner products (`Represents.tendsto_inner`). -/
noncomputable instance : Inner ℝ (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => (dist ξ 0 ^ 2 + dist η 0 ^ 2 - dist ξ η ^ 2) / 2⟩

/-- The inner product of two points of the ultralimit is the limit along `𝒰` of the inner products
of any representatives. -/
theorem Represents.tendsto_inner (hx : Represents x ξ) (hy : Represents y η) :
    Tendsto (fun i => ⟪x i, y i⟫) 𝒰 (𝓝 ⟪ξ, η⟫) := by
  have norms := ((hx.tendsto_dist .zero).pow 2).add ((hy.tendsto_dist .zero).pow 2)
  simpa only [inner_def] using! (norms.sub ((hx.tendsto_dist hy).pow 2)).div_const 2

/-- An ultralimit of CAT(0) cones is complete. -/
instance : CompleteSpace (Ultralimit 𝒰 X) := by
  -- Choose representatives `x n` of a fast Cauchy sequence that form a fast Cauchy sequence in
  -- every `X i`. The bound `1 / 2 ^ n` has the form that `cauchySeq_of_le_geometric_two` asks for.
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 2 / 2 / 2 ^ n) (by simp)
    fun ξ fast => ?_
  choose next represents near using fun n (x : {x // Represents x (ξ n)}) =>
    x.2.exists_forall_dist_lt (fast n n (n + 1) le_rfl n.le_succ)
  let x (n : ℕ) : {x // Represents x (ξ n)} :=
    n.rec ⟨_, (ξ 0).represents_out⟩ fun n x => ⟨next n x, represents n x⟩
  have small (i n) : dist ((x n).1 i) ((x (n + 1)).1 i) ≤ 2 / 2 / 2 ^ n := (near n (x n) i).le
  -- The limits of these sequences in the `X i` represent the limit.
  choose y hy using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (small i))
  have close (n) : dist (ξ n) (ofFamily 𝒰 y) ≤ 2 / 2 ^ n :=
    ((x n).2.dist_ofFamily_le (.of_forall fun i =>
      dist_le_of_le_geometric_two_of_tendsto (small i) (hy i) n) tendsto_const_nhds).2
  exact ⟨_, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) close <|
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)⟩

noncomputable instance : ConeAdd (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ∔ η.out i⟩

/-- The termwise sum of representatives of `ξ` and `η` represents `ξ ∔ η`. -/
theorem Represents.coneAdd (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ∔ y i) (ξ ∔ η) :=
  hx.map₂ (K := 1) hy (by simp [dist_coneAdd_coneAdd_le]) fun _ => coneAdd_zero 0

/-- **An ultralimit of CAT(0) cones is a CAT(0) cone**; multiples and sums are taken termwise. -/
noncomputable instance : CatZeroCone (Ultralimit 𝒰 X) :=
  have out (ξ : Ultralimit 𝒰 X) := ξ.represents_out
  have inner (ξ η) := (out ξ).tendsto_inner (out η)
  have sum (ξ η) := (out ξ).coneAdd (out η)
  { inner_eq _ _ := rfl
    inner_smul_left a ξ η := tendsto_nhds_unique
      ((((out ξ).smul a).tendsto_inner (out η)).congr fun _ => inner_smul_left ..)
        ((inner ξ η).const_mul _)
    inner_add_inner_le ζ ξ η := le_of_tendsto_of_tendsto' ((inner ζ ξ).add (inner ζ η))
      ((out ζ).tendsto_inner (sum ξ η)) fun _ => inner_add_inner_le ..
    inner_coneAdd_self_le ξ η := le_of_tendsto_of_tendsto' ((sum ξ η).tendsto_inner (sum ξ η))
      (((inner ξ ξ).add (inner η η)).add ((inner ξ η).const_mul 2))
      fun _ => inner_coneAdd_self_le .. }

theorem Represents.tendsto_norm (hx : Represents x ξ) : Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 ‖ξ‖) :=
  hx.tendsto_dist .zero

/-! ### Limits of sets -/

/-- **The ultralimit of a family of sets is closed**, provided that some function `n` of the index
tends to infinity along `𝒰`. Let `S i` be subsets of `X i × E`, given as relations. The
pairs `(ξ, e)` for which there are `(x i, a i) ∈ S i`, with `x` representing `ξ` and `a` tending to
`e` along `𝒰`, form a closed subset of the product of the ultralimit with `E`. The factor `E`
carries extra data of the representatives: with `E = ℝ` and `a i` an upper bound for a rescaled
degree of `x i`, this is the semicontinuity of the degree in `New.ModP.ParabolicBundle.Degree`. For
`E = Unit` it says that the limits of families `x i ∈ S i` form a closed set. -/
theorem isClosed_setOf_exists_represents {n : I → ℕ} (large : Tendsto n 𝒰 atTop) {E : Type*}
    [PseudoMetricSpace E] {S : ∀ i, X i → E → Prop} :
    IsClosed {q : Ultralimit 𝒰 X × E | ∃ x a,
      Represents x q.1 ∧ Tendsto a 𝒰 (𝓝 q.2) ∧ ∀ i, S i (x i) (a i)} := by
  -- The distance `δ i` from a pair in the closure to `S i` tends to zero.
  refine isClosed_of_closure_subset fun (ξ, e) mem_closure => ?_
  let δ (i) := Metric.infDist (ξ.out i, e) {q | S i q.1 q.2}
  have δ_null : Tendsto δ 𝒰 (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ neg => .of_forall fun _ => neg.trans_le Metric.infDist_nonneg,
      fun ε pos => ?_⟩
    -- Representatives of a pair of the set within `ε` are within `ε` for almost all `i`.
    obtain ⟨⟨η, e'⟩, ⟨x, a, hx, ha, mem⟩, near⟩ := Metric.mem_closure_iff.1 mem_closure ε pos
    have distances :
        Tendsto (fun i => dist (ξ.out i, e) (x i, a i)) 𝒰 (𝓝 (dist (ξ, e) (η, e'))) :=
      (ξ.represents_out.tendsto_dist hx).max (tendsto_const_nhds.dist ha)
    filter_upwards [distances.eventually_lt_const near] with i lt
    exact (Metric.infDist_le_dist_of_mem (mem i)).trans_lt lt
  -- The `S i` are nonempty, as the set is. Choose points within `d i = δ i + 1 / (n i + 1)`.
  obtain ⟨_, x₀, a₀, -, -, mem₀⟩ := closure_nonempty_iff.1 ⟨_, mem_closure⟩
  let d (i) := δ i + 1 / (n i + 1)
  have d_null : Tendsto d 𝒰 (𝓝 0) := by
    simpa [d] using δ_null.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp large)
  have near (i) : ∃ q ∈ {q : X i × E | S i q.1 q.2}, dist (ξ.out i, e) q < d i :=
    (Metric.infDist_lt_iff ⟨(x₀ i, a₀ i), mem₀ i⟩).1
      (lt_add_of_pos_right _ (n i).one_div_pos_of_nat)
  choose q mem near using near
  -- Both coordinates are within `d i`, so they represent `ξ` and tend to `e`.
  simp only [Prod.dist_eq, max_lt_iff] at near
  exact ⟨_, _, ξ.represents_out.congr_dist (.of_forall fun i => (near i).1.le) d_null,
    tendsto_const_nhds.congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (near i).2.le) d_null), mem⟩

/-! ### Isometric actions -/

section Action

variable {G : Type*} [Monoid G] [∀ i, MulAction G (X i)] [∀ i, IsIsometricSMul G (X i)]
  [∀ i, SMulCommClass G ℝ≥0 (X i)]

theorem Represents.group_smul (hx : Represents x ξ) (g : G) :
    Represents (fun i => g • x i) (g • ξ) :=
  hx.map (fun i => (isometry_smul (X i) g).lipschitzWith) fun _ => group_smul_zero g

noncomputable instance : MulAction G (Ultralimit 𝒰 X) where
  one_smul ξ := (ξ.represents_out.group_smul 1).unique ξ.represents_out fun _ => one_smul ..
  mul_smul g h ξ := (ξ.represents_out.group_smul _).unique
    ((ξ.represents_out.group_smul h).group_smul g) fun _ => mul_smul ..

instance : IsIsometricSMul G (Ultralimit 𝒰 X) where
  isometry_smul g := .of_dist_eq fun ξ η => tendsto_nhds_unique
    ((ξ.represents_out.group_smul g).tendsto_dist (η.represents_out.group_smul g))
    (by simpa only [dist_smul] using ξ.represents_out.tendsto_dist η.represents_out)

instance : SMulCommClass G ℝ≥0 (Ultralimit 𝒰 X) where
  smul_comm g c ξ := ((ξ.represents_out.smul c).group_smul g).unique
    ((ξ.represents_out.group_smul g).smul c) fun _ => smul_comm ..

end Action

/-! ### Constant families -/

section Const

variable {Z : Type*} [CatZeroCone Z] (a : Z)

variable (𝒰) in
/-- The class of the constant family with value `a`. This embeds a cone in its ultrapower. -/
noncomputable def ofConst : Ultralimit 𝒰 fun _ => Z := ofFamily 𝒰 fun _ => a

theorem Represents.const : Represents (fun _ => a) (ofConst 𝒰 a) :=
  ⟨isBoundedUnder_const, rfl⟩

/-- The map from a cone to its ultrapower given by constant families is a cone embedding: it
preserves inner products, hence distances, multiples and sums. -/
theorem isConeEmbedding_ofConst : IsConeEmbedding (ofConst 𝒰 : Z → _) :=
  ⟨fun a b => tendsto_nhds_unique
    ((Represents.const a).tendsto_inner (.const b)) tendsto_const_nhds⟩

theorem ofConst_group_smul {G : Type*} [Monoid G] [MulAction G Z] [IsIsometricSMul G Z]
    [SMulCommClass G ℝ≥0 Z] (g : G) : ofConst 𝒰 (g • a) = g • ofConst 𝒰 a :=
  ((Represents.const a).group_smul g).ofFamily_eq

end Const

end Ultralimit

end CatZeroCone

end

/- Original module New.Foundations.Filtration.BusemannPairing -/
@[expose] public section
-- Legacy private proof referenced from a transparent definition.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Busemann pairings

**The folder.** A real filtration is a flag with a real number, its *jump*, on each graded piece
(`Lib.ValuedLattice.RealFiltration.Basic`). This file and `Filtration.FiltrationPairing` (the main
file) treat local height pairings of two filtrations. `Split` treats gradings and has the glossary
of filtrations. `Events` (union bounds) and `QuotientVolume` (a local slope inequality) serve
step 8.

**This file.** Local terms of height pairings of filtrations (steps 4 to 8) are not bilinear, but
they satisfy Cauchy–Schwarz inequalities. This file states these as axioms;
`Filtration.FiltrationPairing` adds those special to filtrations. Example: let `S`, `T` be the lines
through `(1, 0)` and `(1, p ^ m)` in `ℚ_p ^ 2`, and `1_S` the flag with the jump `1` on `S` and `0`
on the quotient (see `Filtration.Split`). For `r ∈ ℕ` the flag `r • 1_S` enlarges `ℤ_p ^ 2` to
`p ^ (-r) ℤ_p ⊕ ℤ_p`, and the points of `T` in it grow by the length `b (1_T, r • 1_S) = min r m`,
while `⟪1_T, r • 1_S⟫ = r dim (T ∩ S) = 0`. The pairing at a place, of which this is a case, is
defined in `Place.Pairing`; a reader may start there and return for the axioms.

Let `X` be a CAT(0) cone (`CatZeroCone`): a complete metric space with an apex `0`, multiples
`t • x` for `t ≥ 0`, an inner product given by the law of cosines, and a sum `x ∔ y`, twice the
midpoint, with `⟪y, x ∔ x'⟫ ≥ ⟪y, x⟫ + ⟪y, x'⟫`. A base point `Ξ` plays the lattice `ℤ_p ^ 2`, and
`Ξ ∔ x` the enlarged one. A `BusemannPairing` with the factor `ν ≥ 0` is a function `b (y, x)` with
some inequalities of `ν (⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫)`; the name is from `⟪y, ·⟫`, a multiple of a Busemann
function. Local pairings are limits in which `Ξ` goes to infinity (`ultralimit`). Main result
(`sub_sub_le`): `b (y, x) - b (y', x) - b (y, x') + b (y', x') ≤ ν d(y, y') d(x, x')`.

## Glossary

* `ofPoint`: the model pairing `⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫`; for `Ξ = 0` it is the inner product.
* *mixed difference*: the number `b (y, x) - b (y', x) - b (y, x') + b (y', x')`.
* `defect`: `ν (‖x‖² + ‖x'‖²) / 2 - b (x, x')`, which lies between `0` and `ν d(x, x')² / 2`.
* `excess`: `b (y, x) - ν ⟪y, x⟫ ≥ 0`; it is `min r m` in the example.
-/

open Filter Topology
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y] {ν : ℝ}

variable (X ν) in
/-- A Busemann pairing with the factor `ν` on a CAT(0) cone: a real function of two points that
satisfies some inequalities of `ν (⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫)`, where `Ξ` is a base point and `∔` the sum
of the cone. Think of `x` as the point `x̃ = Ξ ∔ x` and of `y ≠ 0` as the function `⟪y, ·⟫`, which
is `-‖y‖` times the Busemann function `lim (d(·, t y / ‖y‖) - t)` of the ray through `y`. No base
point is part of the structure, so limits in which `Ξ` tends to infinity are still pairings. The
axioms are linear in `b` and `ν`, so they also pass to sums and nonnegative multiples.

Examples. In a Hilbert space the model is `ν ⟪y, x⟫`. On a tripod, three rays from `0` with unit
points `e₁, e₂, e₃`, one has `e₁ ∔ e₂ = 0` and `⟪e₃, e₂⟫ = -1`, while `b (e₃, e₂) = 1` for `Ξ = e₁`,
`ν = 1`. -/
structure BusemannPairing where
  /-- The pairing `b (y, x)`; in the model, `ν` times the increase of `⟪y, ·⟫` from `Ξ` to
  `x̃ = Ξ ∔ x`. -/
  pair : X → X → ℝ
  /-- The factor `ν` is not negative. -/
  weight_nonneg : 0 ≤ ν
  /-- The pairing is at least `ν ⟪y, x⟫`; in the model, the inner product is superadditive. -/
  inner_le : ∀ y x, ν * ⟪y, x⟫ ≤ pair y x
  /-- The pairing is positively homogeneous in `y`. -/
  smul_left : ∀ (t : ℝ≥0) y x, pair (t • y) x = t * pair y x
  /-- A form of the Cauchy–Schwarz inequality: in a Hilbert space, with `b = ν ⟪·, ·⟫`, it is
  `ν ‖(y - y') - (x - x')‖² ≥ 0`. Put `Δ = ν (‖x‖² + ‖x'‖²) / 2 - b (x, x')` (`defect`), there
  `ν ‖x - x'‖² / 2`. The axiom says that the mixed difference
  `b (y, x) - b (y', x) - b (y, x') + b (y', x')` is at most `ν d(y, y')² / 2 + Δ`.
  After scaling `y` and `y'` this means that `b (·, x) - b (·, x')` is `√(2 ν Δ)`-Lipschitz
  (`sub_sub_le_sqrt`). -/
  four_points : ∀ y y' x x', pair y x - pair y' x - (pair y x' - pair y' x') ≤
    ν * (dist y y' ^ 2 / 2) + (ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - pair x x')

namespace BusemannPairing

variable (P : BusemannPairing X ν) (y y' x w x' : X)

@[simp] theorem zero_left : P.pair 0 x = 0 := by simpa using P.smul_left 0 0 x

/-- **Young's inequality** `b (y, x) ≤ ν (‖y‖² + ‖x‖²) / 2`, the case of `four_points` in which the
mixed difference vanishes. -/
theorem pair_le_mul_sq_add_sq : P.pair y x ≤ ν * ((‖y‖ ^ 2 + ‖x‖ ^ 2) / 2) := by
  simpa using P.four_points 0 0 y x

/-- On the diagonal the pairing is `ν` times the inner product. -/
theorem pair_self : P.pair x x = ν * ‖x‖ ^ 2 :=
  le_antisymm (by simpa using P.pair_le_mul_sq_add_sq x x) (inner_self x ▸ P.inner_le x x)

/-- The pairing vanishes at `x = 0`, which stands for the base point: Young's inequality for `t • y`
and `0` reads `2 t b (y, 0) ≤ t² ν ‖y‖²` for all `t ≥ 0`. -/
theorem zero_right : P.pair y 0 = 0 := by
  refine le_antisymm (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := ν * ‖y‖ ^ 2) fun t => ?_)
    (by simpa using P.inner_le y 0)
  have young := P.pair_le_mul_sq_add_sq (t • y) 0
  rw [smul_left, norm_smul, norm_zero] at young
  linarith

/-! ### The defect -/

/-- The defect `ν (‖x‖² + ‖x'‖²) / 2 - b (x, x')`: by the law of cosines, half the squared distance
of `x` and `x'` with the pairing in place of `ν` times the inner product. It is not symmetric in
general, like a Bregman divergence. For the pairing of a base point `Ξ` it is at least
`d(Ξ ∔ x, Ξ ∔ x')² / 2`. A small defect means that `b (·, x)` and `b (·, x')` are close
(`sub_sub_le_sqrt`), although `x` and `x'` may be far apart. -/
noncomputable def defect : ℝ := ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - P.pair x x'

theorem defect_nonneg : 0 ≤ P.defect x x' := sub_nonneg.2 (P.pair_le_mul_sq_add_sq x x')

/-- The defect is at most `ν d(x, x')² / 2`. -/
theorem defect_le_dist_sq : 2 * P.defect x x' ≤ ν * dist x x' ^ 2 := by
  grw [defect, ← P.inner_le, dist_sq_eq]
  linarith

/-- **Cauchy–Schwarz inequality with the defect**, the sharp form of `sub_sub_le`. The mixed
difference `b (y, x) - b (y', x) - b (y, x') + b (y', x')` is at most `d(y, y') √(2 ν Δ)`, where `Δ`
is the defect of `x, x'`. In the model it is the inequality for `y - y'` and `x̃ - x̃'`. -/
theorem sub_sub_le_sqrt :
    P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
      dist y y' * √(ν * (2 * P.defect x x')) := by
  -- Let `D` be the mixed difference, `A = d(y, y') √ν` and `B = √(2 Δ)`. For `D ≤ A B` it is enough
  -- that `2 t D ≤ t² A² + B²` for all `t ≥ 0`: take the best `t`.
  rw [Real.sqrt_mul P.weight_nonneg, ← mul_assoc]
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
  -- This is twice `four_points` for `t • y` and `t • y'`.
  have scaled : t * (P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x')) ≤
      ν * ((t * dist y y') ^ 2 / 2) + P.defect x x' := by
    simpa only [mul_sub, ← smul_left, ← dist_smul_smul] using! P.four_points ..
  simp only [mul_pow, Real.sq_sqrt, P.weight_nonneg, mul_nonneg zero_le_two (defect_nonneg ..)]
  linarith

/-- **Cauchy–Schwarz inequality for pairings.** The mixed difference
`b (y, x) - b (y', x) - b (y, x') + b (y', x')` is at most `ν d(y, y') d(x, x')`. -/
theorem sub_sub_le : P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
    dist y y' * (ν * dist x x') := by
  have weight_nonneg := P.weight_nonneg
  grw [sub_sub_le_sqrt, defect_le_dist_sq, ← mul_assoc ν, ← sq, ← mul_pow,
    Real.sqrt_sq (by positivity)]

/-- The pairing is `ν ‖x‖`-Lipschitz in `y`. -/
theorem pair_sub_pair_le_mul_dist_left : P.pair y x - P.pair y' x ≤ ν * ‖x‖ * dist y y' := by
  simpa [zero_right, norm_def, mul_comm] using P.sub_sub_le y y' x 0

/-- The pairing is `ν ‖y‖`-Lipschitz in `x`. -/
theorem pair_sub_pair_le_mul_dist_right : P.pair y x - P.pair y x' ≤ ‖y‖ * (ν * dist x x') := by
  simpa [norm_def] using P.sub_sub_le y 0 x x'

/-- The pairing has the modulus of continuity of `ν` times an inner product. -/
theorem abs_pair_sub_le : |P.pair y x - P.pair y' x'| ≤
    ν * ‖x‖ * dist y y' + ‖y'‖ * (ν * dist x x') := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [P.pair_sub_pair_le_mul_dist_left y y' x, P.pair_sub_pair_le_mul_dist_right y' x x']
  · rw [dist_comm, dist_comm x]
    linarith [P.pair_sub_pair_le_mul_dist_left y' y x, P.pair_sub_pair_le_mul_dist_right y' x' x]

/-- The pairing is continuous in its first argument. -/
@[fun_prop] theorem continuous_pair : Continuous (P.pair · x) :=
  (LipschitzWith.of_le_add_mul' (ν * ‖x‖) fun y y' => by
    linarith [P.pair_sub_pair_le_mul_dist_left y y' x]).continuous

/-- The Cauchy–Schwarz bound `|b (y, x)| ≤ ν ‖x‖ ‖y‖`. -/
theorem abs_pair_le : |P.pair y x| ≤ ν * ‖x‖ * ‖y‖ := by
  simpa [norm_def y] using P.abs_pair_sub_le y 0 x x

/-- Adding `y` to `x` raises `b (·, x)` by at most `ν (⟪y, x⟫ + ‖y‖² / 2)`; for short `y` the first
term dominates. -/
theorem pair_coneAdd_le : P.pair (y ∔ x) x ≤ P.pair x x + ν * (⟪y, x⟫ + ‖y‖ ^ 2 / 2) := by
  grw [pair_self, pair_le_mul_sq_add_sq, norm_coneAdd_sq]
  exact le_of_eq (by ring)

variable {w x x'}

/-- If the defect of `x, x'` vanishes, every `y` has the same pairing with `x` and with `x'`. -/
theorem pair_eq_of_defect_nonpos (h : P.defect x x' ≤ 0) : P.pair y x = P.pair y x' := by
  simpa [h.antisymm (P.defect_nonneg ..), ← le_antisymm_iff] using
    And.intro (P.sub_sub_le_sqrt y 0 x x') (P.sub_sub_le_sqrt 0 y x x')

/-! ### Moving the point

The pairing need not be superadditive in `x`: in the example of the head, with `m = 1`, the flags
`1_S` and `1_S ∔ 1_S = 2 • 1_S` both pair with `1_T` to `1`. The lemma on `b` below gives a
condition under which adding `w` to `x` raises `b (y, ·)` by at least `ν ⟪w, y⟫`. It holds if `w` is
a constant `c`, which multiplies the lattice by `p ^ (-c)` (`FiltrationPairing.shift_right`). Step 5
uses it for the local parabolic degree (`ModP.ParabolicBundle.LocalParabolicDegree`), and step 6 at
a prime (`Lift.FiltrationCone.LocalPairing`). -/

/-- **Steepest ascent.** Think of a homogeneous `ν ‖w‖`-Lipschitz function with the values `A` at
`w` and `B` at `y`. If `A ≥ ν ‖w‖²`, the most possible, then `B ≥ ν ⟪w, y⟫`. -/
theorem _root_.CatZeroCone.mul_inner_le_of_lipschitz (nonneg : 0 ≤ ν) {A B : ℝ}
    (lipschitz : ∀ t : ℝ≥0, A - t * B ≤ dist w (t • y) * (ν * ‖w‖)) (gain : ν * ‖w‖ ^ 2 ≤ A) :
    ν * ⟪w, y⟫ ≤ B := by
  -- If `s` is the left side less the right side, then `2 t s ≤ t² ν ‖y‖²` for all `t ≥ 0`. So
  -- `s ≤ 0`.
  refine sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := ν * ‖y‖ ^ 2) fun t => ?_)
  have mixed := calc 2 * (A - t * B)
    _ ≤ ν * (2 * dist w (t • y) * ‖w‖) := by linarith [lipschitz t]
    _ ≤ ν * (dist w (t • y) ^ 2 + ‖w‖ ^ 2) := by grw [two_mul_le_add_sq]
  rw [dist_sq_eq, norm_smul, inner_smul_right] at mixed
  linarith

/-- If `b (w, x) ≤ ν ⟪w, x⟫`, so that equality holds, then `b (y, ·)` increases from `x` to `x ∔ w`
by at least `ν ⟪w, y⟫`. -/
theorem pair_add_inner_le_pair_coneAdd_of_pair_le (exact : P.pair w x ≤ ν * ⟪w, x⟫) :
    P.pair y x + ν * ⟪w, y⟫ ≤ P.pair y (x ∔ w) := by
  -- The increase is a homogeneous `ν ‖w‖`-Lipschitz function of `y`, and it is `ν ‖w‖²` at `w`.
  let increase (y) := P.pair y (x ∔ w) - P.pair y x
  have lipschitz (t : ℝ≥0) := calc increase w - t * increase y
    _ = increase w - increase (t • y) := by simp only [increase, smul_left, mul_sub]
    _ ≤ dist w (t • y) * (ν * ‖w‖) := by
        grw [sub_sub_sub_comm, P.sub_sub_le, dist_comm _ x, dist_self_coneAdd]
  have gain := calc ν * ‖w‖ ^ 2
    _ = ν * ⟪w, x ∔ w⟫ - ν * ⟪w, x⟫ := by simp [coneAdd_comm x, inner_self_coneAdd, mul_add]
    _ ≤ increase w := sub_le_sub (P.inner_le ..) exact
  exact le_sub_iff_add_le'.1 (mul_inner_le_of_lipschitz y P.weight_nonneg lipschitz gain)

/-- The excess `b (y, x) - ν ⟪y, x⟫ ≥ 0` of the pairing over `ν` times the inner product. It plays
the local height of `y` relative to `x`: for indicators of subspaces `T`, `S` over `ℚ_p` it is
`dim (T̄ ∩ S̄) - dim (T ∩ S)`, with bars for the reductions modulo `p`. -/
def excess (y x : X) : ℝ := P.pair y x - ν * ⟪y, x⟫

/-! ### Constructions -/

/-- The model pairing `⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫` of a base point `Ξ`, with the factor one. For `Ξ = 0` it
is the inner product. -/
noncomputable def ofPoint (Ξ : X) : BusemannPairing X 1 where
  pair y x := ⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫
  weight_nonneg := zero_le_one
  inner_le y x := by linarith [inner_add_inner_le y Ξ x]
  smul_left t y x := by simp only [inner_smul_left, mul_sub]
  four_points y y' x x' := by
    have cosines : dist (Ξ ∔ x) (Ξ ∔ x') ^ 2 ≤ ‖x'‖ ^ 2 + ‖x‖ ^ 2 - 2 * (⟪x, Ξ ∔ x'⟫ - ⟪x, Ξ⟫) := by
      grw [dist_comm, dist_coneAdd_sq_le, dist_comm, dist_self_coneAdd]
    linarith [inner_sub_sub_add_le_dist_mul_dist y y' (Ξ ∔ x) (Ξ ∔ x'),
      two_mul_le_add_sq (dist y y') (dist (Ξ ∔ x) (Ξ ∔ x'))]

/-- The pull-back `b (f y, f x)` along a 1-Lipschitz map `f` that preserves norms
(`IsNormPreservingContraction`), such as the reduction of filtrations modulo a prime. Such a map
commutes with multiples and does not lower inner products, which gives the axioms. -/
def comap {f : Y → X} (hf : IsNormPreservingContraction f) : BusemannPairing Y ν :=
  have weight_nonneg := P.weight_nonneg
  { pair y x := P.pair (f y) (f x)
    weight_nonneg
    inner_le y x := by grw [hf.inner_le_inner_map, P.inner_le]
    smul_left t y x := by rw [hf.map_smul, P.smul_left]
    four_points y y' x x' := by grw [P.four_points, hf.dist_le, hf.map_norm, hf.map_norm] }

/-! ### Ultralimits

A point of the ultralimit of cones `Z i` along `𝒰` is a class of bounded families of points
`u i ∈ Z i`; `Represents u ξ` says that `u` is bounded along `𝒰` and has the class `ξ`. -/

open Ultralimit

variable {I : Type*} {𝒰 : Ultrafilter I} {Z : I → Type*} [∀ i, CatZeroCone (Z i)]
  (Q : ∀ i, BusemannPairing (Z i) ν) {u v : ∀ i, Z i} {ξ η : Ultralimit 𝒰 Z}

/-- The pairings converge along the ultrafilter, to the same limit for all bounded families that
represent `η` and `ξ`. -/
private theorem tendsto_limUnder_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰
      (𝓝 (limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i))) := by
  -- The pairings of the chosen representatives are bounded, so they converge.
  have hξ := ξ.represents_out
  have hη := η.represents_out
  have bound : Tendsto (fun i => ν * ‖ξ.out i‖ * ‖η.out i‖) 𝒰 (𝓝 (ν * ‖ξ‖ * ‖η‖)) :=
    (hξ.tendsto_norm.const_mul ν).mul hη.tendsto_norm
  have limit : Tendsto (fun i => (Q i).pair (η.out i) (ξ.out i)) 𝒰 _ :=
    𝒰.tendsto_limUnder_of_norm_le
    ((bound.eventually_le_const (lt_add_one _)).mono fun i => (abs_pair_le ..).trans)
  -- Other representatives change them by an error that tends to zero.
  have error : Tendsto (fun i => ν * ‖ξ.out i‖ * dist (η.out i) (v i) +
      ‖v i‖ * (ν * dist (ξ.out i) (u i))) 𝒰 (𝓝 0) := by
    simpa using ((hξ.tendsto_norm.const_mul ν).mul (hη.tendsto_dist hv)).add
      (hv.tendsto_norm.mul ((hξ.tendsto_dist hu).const_mul ν))
  exact limit.congr_dist (squeeze_zero (fun _ => abs_nonneg _) (fun _ => abs_pair_sub_le ..) error)

variable (𝒰) in
/-- **The ultralimit of pairings.** Pairings with one factor on cones `Z i` define a pairing on the
ultralimit of the cones: the limit along `𝒰` of the pairings of representing families. The axioms
pass to the limit, as all their terms converge. -/
noncomputable def ultralimit : BusemannPairing (Ultralimit 𝒰 Z) ν :=
  have pair (η ξ : Ultralimit 𝒰 Z) := tendsto_limUnder_pair Q η.represents_out ξ.represents_out
  have inner (η ξ : Ultralimit 𝒰 Z) := η.represents_out.tendsto_inner ξ.represents_out
  have norm_sq (ξ : Ultralimit 𝒰 Z) := ξ.represents_out.tendsto_norm.pow 2
  have dist_sq (ξ η : Ultralimit 𝒰 Z) := (ξ.represents_out.tendsto_dist η.represents_out).pow 2
  { pair η ξ := limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i)
    weight_nonneg := (nonempty_of_neBot (𝒰 : Filter I)).elim (Q · |>.weight_nonneg)
    inner_le η ξ := by
      exact le_of_tendsto_of_tendsto' ((inner η ξ).const_mul ν) (pair η ξ)
        fun i => (Q i).inner_le ..
    smul_left t η ξ := by
      refine tendsto_nhds_unique
        (tendsto_limUnder_pair Q (η.represents_out.smul t) ξ.represents_out) ?_
      simpa only [smul_left] using (pair η ξ).const_mul (t : ℝ)
    four_points η η' ξ ξ' := by
      refine le_of_tendsto_of_tendsto' (b := 𝒰) ?_ ?_ fun i =>
        (Q i).four_points (η.out i) (η'.out i) (ξ.out i) (ξ'.out i)
      all_goals apply_rules (transparency := .reducible)
        [Tendsto.add, Tendsto.sub, Tendsto.const_mul, Tendsto.div_const] }

/-- If the bounded families `v`, `u` represent the points `η`, `ξ` of the ultralimit, their pairings
tend to the pairing of `η` and `ξ`. -/
theorem tendsto_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰 (𝓝 ((ultralimit 𝒰 Q).pair η ξ)) :=
  tendsto_limUnder_pair Q hv hu

end BusemannPairing

end CatZeroCone

end

/- Original module Lib.ValuedLattice.Basic -/
@[expose] public section

/-!
# Lattices with a real dimension

The proof works with a module whose subspaces have a real dimension; from step 3 of the overview
(Gaussian model) on, random variables define filtrations of it. This folder has the lattice theory
for that. This file defines lattices with a real dimension, and the subfolder `RealFiltration`, read
next, shows that their filtrations form a CAT(0) cone (main file `RealFiltration.Sum`). The files
`Closure` and `OuterMeasure` (which uses `Closure`) are supplements that do not need the subfolder.

A *valued lattice* `L` (`ValuedLattice`) has an increasing *dimension* `val : L → ℝ` with
`val (a ⊔ b) + val (a ⊓ b) = val a + val b`. Think of the subspaces of `Kⁿ` with `dim / n`, or of
events up to null sets with their probability. Then `relVal a b = val a - val (a ⊓ b)` is the
dimension of `a` modulo `b`, and `val ⊤` is the total dimension. A *metric lattice*
(`MetricLattice`) also carries the metric `val (a ⊔ b) - val (a ⊓ b)`; there the dimension is
strictly increasing. Main results: joins and meets do not increase distances
(`IsSortingLattice`), and if the metric is complete and there are `⊥` and `⊤`
(`CompleteMetricLattice`), then every set has a supremum (`exists_isLUB`).

Reference: Birkhoff, Lattice Theory, 3rd ed., 1967, ch. X; von Neumann, Continuous Geometry, 1960;
cf. von Neumann, Examples of continuous geometries, 1936.
-/

open Filter Topology Set

/-! ### Preliminaries

These general lemmas involve no dimension, and can be skipped at first. They serve here and in
`Closure`, `New.Foundations` and `New.Model`. -/

/-- A function of two variables with `dist (f a b) (f a' b') ≤ dist a a' + dist b b'` is uniformly
continuous. -/
theorem uniformContinuous_uncurry_of_dist_le {α β γ : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {f : α → β → γ}
    (h : ∀ a a' b b', dist (f a b) (f a' b') ≤
      dist a a' + dist b b') : UniformContinuous f.uncurry :=
  (LipschitzWith.uncurry (fun b => .mk_one fun a a' => by simpa using h a a' b b)
    fun a => .mk_one fun b b' => by simpa using h a a b b').uniformContinuous

/-- Let `a i` be a dense family and `b i` a family in a complete metric space, with
`dist (b i) (b j) ≤ dist (a i) (a j)`. Then some continuous map sends each `a i` to `b i`. -/
theorem DenseRange.exists_continuous_extension {ι α β : Type*} [PseudoMetricSpace α]
    [MetricSpace β] [CompleteSpace β] {a : ι → α} {b : ι → β} (dense : DenseRange a)
    (dist_le : ∀ i j, dist (b i) (b j) ≤ dist (a i) (a j)) :
    ∃ f : α → β, Continuous f ∧ ∀ i, f (a i) = b i := by
  -- Measure distances in `ι` through `a`. Then `b` is uniformly continuous, so it extends.
  let := PseudoMetricSpace.induced a inferInstance
  have inducing : IsUniformInducing a := ⟨rfl⟩
  have uniform : UniformContinuous b := (LipschitzWith.mk_one dist_le).uniformContinuous
  exact ⟨_, (uniformContinuous_uniformly_extend inducing dense uniform).continuous,
    uniformly_extend_of_ind inducing dense uniform⟩

/-- Let `e` be an order embedding of lattices. If `e x ⊓ e y ≤ e z ≤ e x ⊔ e y`, then
`x ⊓ y ≤ z ≤ x ⊔ y`, which is written `z ∈ uIcc x y`. -/
theorem Set.mem_uIcc_of_apply {α β : Type*} [Lattice α] [Lattice β] {e : α → β}
    (le_iff : ∀ {a b}, e a ≤ e b ↔ a ≤ b) {x y z : α} (mem : e z ∈ uIcc (e x) (e y)) :
    z ∈ uIcc x y :=
  have mono : Monotone e := fun _ _ => le_iff.2
  ⟨le_iff.1 ((mono.map_inf_le x y).trans mem.1), le_iff.1 (mem.2.trans (mono.le_map_sup x y))⟩

/-! ### Sorting lattices -/

/-- A lattice with a distance in which meets and joins behave like the minimum and the maximum of
random variables in `Lᵖ`:
`d(x ⊓ y, x' ⊓ y')ᵖ + d(x ⊔ y, x' ⊔ y')ᵖ ≤ d(x, x')ᵖ + d(y, y')ᵖ`. For real numbers this says that
sorting two pairs does not increase their `ℓᵖ` distance. Metric lattices satisfy it with `p = 1`,
filtrations and their ultralimits with `p = 2`. For `p = 0` it holds trivially. -/
class IsSortingLattice (X : Type*) [PseudoMetricSpace X] [Lattice X] (p : outParam ℕ) : Prop where
  /-- Sorting a pair into its meet and its join is `1`-Lipschitz for the `ℓᵖ` product metric. -/
  sort (x x' y y' : X) :
    dist (x ⊓ y) (x' ⊓ y') ^ p + dist (x ⊔ y) (x' ⊔ y') ^ p ≤ dist x x' ^ p + dist y y' ^ p

namespace IsSortingLattice

variable {X : Type*} [PseudoMetricSpace X] [Lattice X] {p : ℕ} [IsSortingLattice X p] [NeZero p]
include p

/-- A meet moves by at most the sum of the distances by which its terms move. -/
theorem dist_inf_le (x x' y y' : X) : dist (x ⊓ y) (x' ⊓ y') ≤ dist x x' + dist y y' :=
  le_of_pow_le_pow_left₀ (NeZero.ne p) (by positivity) <|
    (le_of_add_le_of_nonneg_left (sort ..) (by positivity)).trans
      (pow_add_pow_le dist_nonneg dist_nonneg (NeZero.ne p))

/-- A join moves by at most the sum of the distances by which its terms move. -/
theorem dist_sup_le (x x' y y' : X) : dist (x ⊔ y) (x' ⊔ y') ≤ dist x x' + dist y y' :=
  le_of_pow_le_pow_left₀ (NeZero.ne p) (by positivity) <|
    (le_of_add_le_of_nonneg_right (sort ..) (by positivity)).trans
      (pow_add_pow_le dist_nonneg dist_nonneg (NeZero.ne p))

instance (priority := 100) : TopologicalLattice X where
  continuous_inf := (uniformContinuous_uncurry_of_dist_le dist_inf_le).continuous
  continuous_sup := (uniformContinuous_uncurry_of_dist_le dist_sup_le).continuous

/-- If the distance separates points, the order is closed, as `a ≤ b` means `a ⊓ b = a`. -/
instance (priority := 100) [T2Space X] : OrderClosedTopology X :=
  ⟨by simpa only [← inf_eq_left] using isClosed_eq continuous_inf continuous_fst⟩

end IsSortingLattice

open IsSortingLattice

/-- **Birkhoff's criterion for completeness.** If all increasing and all decreasing Cauchy sequences
of a sorting lattice converge, the space is complete. -/
theorem completeSpace_of_monotone_or_antitone {L : Type*} [MetricSpace L] [Lattice L] {p : ℕ}
    [IsSortingLattice L p] [NeZero p]
    (converges : ∀ {u : ℕ → L}, Monotone u ∨ Antitone u → CauchySeq u →
      ∃ z, Tendsto u atTop (𝓝 z)) : CompleteSpace L := by
  refine Metric.complete_of_convergent_controlled_sequences (1 / 2 / 2 ^ ·) (fun _ => by positivity)
    fun u fast => ?_
  replace fast (n) : dist (u n) (u (n + 1)) < 1 / 2 / 2 ^ n := fast n _ _ le_rfl n.le_succ
  -- The joins `j n k` of `u n, …, u (n + k)` increase with `k`, and consecutive ones are at most
  -- as far apart as consecutive terms of `u`.
  let j (n : ℕ) := partialSups fun k => u (n + k)
  have slow (n k : ℕ) : dist (j n k) (j n (k + 1)) ≤ 1 / 2 ^ n / 2 / 2 ^ k :=
    calc _ = dist (j n k ⊔ u (n + k)) (j n k ⊔ u (n + k + 1)) := by
          rw [sup_of_le_left (le_partialSups (fun k => u (n + k)) k), partialSups_add_one,
            add_assoc]
      _ ≤ 1 / 2 / 2 ^ (n + k) := by grw [dist_sup_le, dist_self, zero_add, fast]
      _ = _ := by ring
  choose J limit using fun n =>
    converges (.inl (j n).monotone) (cauchySeq_of_le_geometric_two (slow n))
  -- Their limits `J n` are near `u n`.
  have near (n : ℕ) : dist (J n) (u n) ≤ 1 / 2 ^ n := by
    simpa [j, dist_comm] using dist_le_of_le_geometric_two_of_tendsto₀ (slow n) (limit n)
  have cauchy : CauchySeq J := cauchySeq_of_le_geometric_two (C := 4) fun n => by
    grw [dist_triangle4_right _ _ (u n), near, near, fast]
    exact le_of_eq (by ring)
  -- As `J n` is the supremum of the `u m` with `n ≤ m`, it decreases with `n`.
  have lub (n : ℕ) : IsLUB (Set.range fun k => u (n + k)) (J n) := by
    simpa only [IsLUB, j, upperBounds_range_partialSups] using
      isLUB_of_tendsto_atTop (j n).monotone (limit n)
  have anti : Antitone J := antitone_nat_of_succ_le fun n =>
    (lub _).mono (lub n) (Set.range_subset_iff.2 fun k => ⟨1 + k, by simp [add_assoc]⟩)
  obtain ⟨z, hz⟩ := converges (.inr anti) cauchy
  exact ⟨z, hz.congr_dist <| squeeze_zero (fun _ => dist_nonneg) near <|
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)⟩

/-- The failure `f x + f y - f (x ⊔ y) - f (x ⊓ y)` of the modular law for a real function `f` on a
lattice at `x`, `y`. It is `≥ 0` for submodular, `≤ 0` for supermodular and `0` for modular
functions, such as the dimension of subspaces. It is used for heights, from step 6 (Lift) on. -/
def submodularGap {α : Type*} [Lattice α] (f : α → ℝ) (x y : α) : ℝ :=
  f x + f y - f (x ⊔ y) - f (x ⊓ y)

/-! ### Valued lattices and metric lattices -/

/-- A *valued lattice*: a lattice with a monotone modular real function `val`, the *dimension*.
(Birkhoff calls it an isotone valuation; it is unrelated to valuations of fields.) Examples are
the subspaces of a finite-dimensional vector space, and the events of a probability space up to null
sets, with their probability. -/
class ValuedLattice (L : Type*) [Lattice L] where
  /-- The dimension of an element, a real number. -/
  val : L → ℝ
  /-- The dimension is modular, like the dimension of subspaces. -/
  val_sup_add_val_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  /-- The dimension is monotone. -/
  val_mono : Monotone val

export ValuedLattice (val)

/-- A *metric lattice* in the sense of Birkhoff: a valued lattice with the metric
`val (a ⊔ b) - val (a ⊓ b)`. For events this is the probability of the symmetric difference. The
field `val_mono` is filled in by default, since distances are nonnegative. -/
class MetricLattice (L : Type*) [Lattice L] extends ValuedLattice L, MetricSpace L where
  /-- The distance of two elements is the dimension of their join minus that of their meet. -/
  dist_eq : ∀ a b, dist a b = val (a ⊔ b) - val (a ⊓ b)
  val_mono := fun a b le => by
    simpa [le] using (dist_nonneg (x := a) (y := b)).trans_eq (dist_eq a b)

/-- A *complete metric lattice*: a metric lattice with `⊥` and `⊤` and with `val ⊥ = 0` whose
metric is complete. It is then also complete as a lattice (`exists_isLUB`). -/
class CompleteMetricLattice (L : Type*) extends
    Lattice L, BoundedOrder L, MetricLattice L, CompleteSpace L where
  /-- The least element has dimension zero. -/
  val_bot : val (⊥ : L) = 0

namespace MetricLattice

export ValuedLattice (val val_sup_add_val_inf val_mono)

variable {L L' : Type*} [Lattice L] [Lattice L'] {a b c : L}

section Valued

variable [ValuedLattice L]

/-! ### The dimension -/

/-- The function `a ↦ val (u ⊓ a)` is supermodular: the sum of its values at `a` and `b` is at most
the sum of its values at `a ⊔ b` and `a ⊓ b`. -/
theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  rw [← val_sup_add_val_inf (u ⊓ a), ← inf_inf_distrib_left]
  exact add_le_add_left (val_mono le_inf_sup) _

/-! ### The dimension of one element modulo another -/

/-- The *relative dimension* `val a - val (a ⊓ b)`, the dimension of `a` modulo `b`. For events it
is the probability that `a` holds and `b` fails. In a metric lattice it is zero exactly when
`a ≤ b`. -/
def relVal (a b : L) : ℝ := val a - val (a ⊓ b)

/-- The relative dimension is nonnegative. -/
theorem relVal_nonneg (a b : L) : 0 ≤ relVal a b :=
  sub_nonneg.mpr (val_mono inf_le_left)

/-- The dimension of `a` modulo `b` is also `val (a ⊔ b) - val b`, as in the second isomorphism
theorem. -/
theorem relVal_eq_val_sup_sub (a b : L) : relVal a b = val (a ⊔ b) - val b := by
  rw [relVal]
  linarith [val_sup_add_val_inf a b]

/-- For `a ≤ b`, the dimension of `a` modulo `b` is zero. -/
theorem relVal_of_le (h : a ≤ b) : relVal a b = 0 := by
  rw [relVal, inf_of_le_left h, sub_self]

/-- For `b ≤ a`, the dimension of `a` modulo `b` is the difference of the dimensions. -/
theorem relVal_of_ge (h : b ≤ a) : relVal a b = val a - val b := by
  rw [relVal, inf_eq_right.mpr h]

/-- The difference of two dimensions is the difference of the two relative dimensions. -/
theorem val_sub_val (a b : L) : val a - val b = relVal a b - relVal b a := by
  rw [relVal, relVal, inf_comm b a]
  ring

/-- The triangle inequality for the relative dimension. -/
theorem relVal_triangle (a b c : L) : relVal a c ≤ relVal a b + relVal b c := by
  simp only [relVal, inf_comm a b]
  linarith [val_inf_supermodular b a c, val_mono (inf_le_left : b ⊓ (a ⊔ c) ≤ b),
    val_mono (inf_le_right : b ⊓ (a ⊓ c) ≤ a ⊓ c)]

/-- The relative dimension increases with its first argument and decreases with its second. -/
theorem relVal_mono {a a' b b' : L} (ha : a ≤ a') (hb : b' ≤ b) : relVal a b ≤ relVal a' b' := by
  linarith [relVal_triangle a a' b, relVal_triangle a' b' b, relVal_of_le ha, relVal_of_le hb]

/-- The dimension of `a` modulo a meet is at most the sum of its dimensions modulo the two terms. -/
theorem relVal_inf_le (a b b' : L) : relVal a (b ⊓ b') ≤ relVal a b + relVal a b' := by
  simp only [relVal]
  linarith [val_inf_supermodular a b b', val_mono (inf_le_left : a ⊓ (b ⊔ b') ≤ a)]

/-- If `a` lies in the join of `b` and `c`, then `a` is not larger than `b` modulo `c`. -/
theorem relVal_le_of_le_sup (h : a ≤ b ⊔ c) : relVal a c ≤ relVal b c :=
  (relVal_mono h le_rfl).trans_eq (by simp [relVal_eq_val_sup_sub])

/-- If the part of `a` in `b` lies in `c`, then `a` is not larger modulo `c` than modulo `b`. -/
theorem relVal_le_of_inf_le (h : a ⊓ b ≤ c) : relVal a c ≤ relVal a b :=
  (relVal_mono le_rfl h).trans_eq (by simp [relVal])

/-- The relative dimension is submodular on pairs: its values at the meets and at the joins add up
to at most the sum of its values at two pairs. -/
theorem relVal_inf_add_relVal_sup_le (a b a' b' : L) :
    relVal (a ⊓ a') (b ⊓ b') + relVal (a ⊔ a') (b ⊔ b') ≤ relVal a b + relVal a' b' := by
  have le : a ⊓ b ⊔ a' ⊓ b' ≤ (a ⊔ a') ⊓ (b ⊔ b') := by order
  simp only [relVal, inf_inf_inf_comm a a']
  linarith [val_mono le, val_sup_add_val_inf a a', val_sup_add_val_inf (a ⊓ b) (a' ⊓ b')]

/-- The dimension of `a` modulo a finite meet is at most the sum of its dimensions modulo the
terms. -/
theorem relVal_finset_inf_le_sum [OrderTop L] {ι : Type*} (s : Finset ι) (a : L) (b : ι → L) :
    relVal a (s.inf b) ≤ ∑ i ∈ s, relVal a (b i) :=
  s.apply_sup_le_sum (α := Lᵒᵈ) (f := relVal (L := L) a) (relVal_of_le le_top) (relVal_inf_le ..)

end Valued

variable [MetricLattice L] [MetricLattice L']

/-! ### The dimension is strictly increasing -/

/-- The distance of two comparable elements is the difference of their dimensions. -/
theorem dist_of_le (h : a ≤ b) : dist a b = val b - val a := by
  rw [dist_eq, sup_of_le_right h, inf_of_le_left h]

/-- In a metric lattice, if `a ≤ b` and `b` has at most the dimension of `a`, then `a = b`. -/
theorem eq_of_le_of_val_le (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  dist_le_zero.1 (by rwa [dist_of_le h, sub_nonpos])

/-- A metric lattice is modular. -/
instance (priority := 100) : IsModularLattice L where
  sup_inf_le_assoc_of_le {x} y z hxz := by
    -- One inclusion holds in every lattice. The two sides have the same join and the same meet with
    -- `y`, hence the same dimension.
    refine (eq_of_le_of_val_le (a := x ⊔ y ⊓ z) (by order) ?_).ge
    have join : (x ⊔ y) ⊓ z ⊔ y = x ⊔ y ⊓ z ⊔ y := by order
    have meet : (x ⊔ y) ⊓ z ⊓ y = (x ⊔ y ⊓ z) ⊓ y := by order
    rw [← add_le_add_iff_right (val y), ← val_sup_add_val_inf, join, meet, val_sup_add_val_inf]

/-- In a metric lattice, the dimension of `a` modulo `b` is at most zero (hence zero) if and only if
`a ≤ b`. -/
theorem relVal_nonpos_iff : relVal a b ≤ 0 ↔ a ≤ b :=
  ⟨fun h => inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (sub_nonpos.1 h)),
    fun h => (relVal_of_le h).le⟩

/-! ### The lattice operations contract -/

/-- Elements comparable with `a` tend to `a` if and only if their dimensions tend to that of `a`. -/
theorem tendsto_iff_tendsto_val {ι : Type*} {l : Filter ι} {u : ι → L}
    (h : ∀ i, u i ≤ a ∨ a ≤ u i) :
    Tendsto u l (𝓝 a) ↔ Tendsto (val ∘ u) l (𝓝 (val a)) := by
  -- The distance of comparable elements is that of their dimensions.
  have dist_val (i) : dist (u i) a = dist (val (u i)) (val a) := by
    rw [dist_eq, Real.dist_eq, ← max_sub_min_eq_abs']
    obtain le | le := h i <;> simp [le, val_mono le]
  simp only [Metric.tendsto_nhds, dist_val, Function.comp_apply]

/-- The distance of `a` and `b` in terms of the dimensions of `a`, `b` and their meet. -/
theorem dist_eq_val_add_sub (a b : L) : dist a b = val a + val b - 2 * val (a ⊓ b) := by
  linarith [dist_eq a b, val_sup_add_val_inf a b]

/-- The triangle inequality for `a`, `c`, `b` is an equality if `(a ⊔ c) ⊓ b ≤ c ≤ a ⊔ b`. -/
theorem dist_add_dist_eq (low : (a ⊔ c) ⊓ b ≤ c) (high : c ≤ a ⊔ b) :
    dist a c + dist c b = dist a b := by
  -- This is the modular law for `a ⊔ c` and `b`.
  have modular := val_sup_add_val_inf (a ⊔ c) b
  rw [show (a ⊔ c) ⊓ b = c ⊓ b by order, show a ⊔ c ⊔ b = a ⊔ b by order] at modular
  simp only [dist_eq_val_add_sub]
  linarith [val_sup_add_val_inf a c, val_sup_add_val_inf a b]

/-- If `a ⊓ b ≤ c`, the defect in the triangle inequality does not fall when `a` falls to `a'`. The
reason is that it changes by twice the dimension of `a ⊓ c` less that of `a ⊓ b`, both modulo
`a'`. -/
theorem dist_add_dist_sub_le {a' : L} (le : a' ≤ a) (h : a ⊓ b ≤ c) :
    dist a c + dist c b - dist a b ≤ dist a' c + dist c b - dist a' b := by
  have change : relVal (a ⊓ b) a' ≤ relVal (a ⊓ c) a' := relVal_mono (le_inf inf_le_left h) le_rfl
  simp only [dist_eq_val_add_sub, relVal, inf_right_comm a _ a', inf_of_le_right le] at change ⊢
  linarith

/-- The dimension of `a` modulo `b` is the distance from `a ⊓ b` to `a`. -/
theorem relVal_eq_dist (a b : L) : relVal a b = dist (a ⊓ b) a := (dist_of_le inf_le_left).symm

/-- The distance of `a` and `b` is the dimension of `a` modulo `b` plus that of `b` modulo `a`. -/
theorem dist_eq_relVal_add_relVal (a b : L) : dist a b = relVal a b + relVal b a := by
  rw [dist_eq_val_add_sub, relVal, relVal, inf_comm b a]
  ring

/-- **Birkhoff's contraction inequality.** When `a` is replaced by `b` and `a'` by `b'`, the
distances by which the join and the meet move add up to at most `dist a b + dist a' b'`. -/
instance (priority := 100) : IsSortingLattice L 1 where
  sort a b a' b' := by
    simp only [pow_one, dist_eq_relVal_add_relVal]
    linarith [relVal_inf_add_relVal_sup_le a b a' b', relVal_inf_add_relVal_sup_le b a b' a']

/-- The dimensions of two elements differ by at most their distance. -/
theorem lipschitzWith_val : LipschitzWith 1 (val : L → ℝ) := .of_le_add fun a b => by
  linarith [val_sub_val a b, dist_eq_relVal_add_relVal a b, relVal_nonneg b a]

/-- The meet with a fixed element does not increase distances. -/
theorem lipschitzWith_inf (u : L) : LipschitzWith 1 (u ⊓ ·) :=
  .mk_one fun a b => by simpa using dist_inf_le u u a b

@[fun_prop] theorem continuous_val : Continuous (val : L → ℝ) := lipschitzWith_val.continuous

/-- A monotone map that does not increase the difference of the dimensions of `a ⊔ b` and `a ⊓ b`
does not increase the distance of `a` and `b`. -/
theorem dist_apply_le_of_val_sub_le {f : L → L'} (hf : Monotone f)
    (gap : val (f (a ⊔ b)) - val (f (a ⊓ b)) ≤ val (a ⊔ b) - val (a ⊓ b)) :
    dist (f a) (f b) ≤ dist a b := by
  grw [dist_eq, dist_eq, ← gap, val_mono (hf.le_map_sup a b), val_mono (hf.map_inf_le a b)]

/-! ### Completeness -/

/-- The order dual of a metric lattice, with the dimension `-val` and the same metric. It transfers
statements on decreasing nets to increasing ones. -/
instance : MetricLattice Lᵒᵈ where
  toMetricSpace := inferInstance
  val (a : L) := -val a
  val_sup_add_val_inf (a b : L) := by
    change -val (a ⊓ b) + -val (a ⊔ b) = -val a + -val b
    linarith [val_sup_add_val_inf a b]
  dist_eq (a b : L) := (dist_eq a b).trans (neg_sub_neg _ _).symm

variable [CompleteSpace L]

instance : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›

section Net

variable {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] {u : ι → L} {C : ℝ}

/-- If the metric is complete, a decreasing net whose dimensions are bounded below converges. -/
theorem exists_tendsto_of_antitone (anti : Antitone u) (le : ∀ i, C ≤ val (u i)) :
    ∃ b, Tendsto u atTop (𝓝 b) := by
  -- Take a term whose dimension is nearly least. All later terms are near it.
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun η pos => ?_⟩)
  obtain ⟨n, almost_inf⟩ : ∃ n, val (u n) < (⨅ i, val (u i)) + η / 2 :=
    exists_lt_of_ciInf_lt (by linarith)
  have near : ∀ᶠ j in atTop, dist (u j) (u n) < η / 2 := (eventually_ge_atTop n).mono fun j ge => by
    linarith [dist_of_le (anti ge), ciInf_le ⟨C, forall_mem_range.2 le⟩ j]
  exact ⟨Metric.ball (u n) (η / 2), near, fun _ h _ h' =>
    Metric.ball_half_subset _ (Metric.mem_ball_comm.1 h') h⟩

/-- If the metric is complete, an increasing net whose dimensions are bounded above converges. -/
theorem exists_tendsto_of_monotone (mono : Monotone u) (le : ∀ i, val (u i) ≤ C) :
    ∃ b, Tendsto u atTop (𝓝 b) :=
  exists_tendsto_of_antitone (L := Lᵒᵈ) mono fun i => neg_le_neg (le i)

end Net

/-- If the metric is complete, an increasing net converges to its supremum. -/
instance (priority := 100) : SupConvergenceClass L where
  tendsto_coe_atTop_isLUB a s ha := by
    obtain trivial | directed := eq_or_neBot (atTop : Filter s)
    · simp [trivial]
    obtain ⟨_, _⟩ := atTop_neBot_iff.1 directed
    obtain ⟨b, hb⟩ := exists_tendsto_of_monotone (Subtype.mono_coe (· ∈ s))
      fun x => val_mono (ha.1 x.2)
    rwa [ha.unique (by simpa using isLUB_of_tendsto_atTop (Subtype.mono_coe (· ∈ s)) hb)]

/-- If the metric is complete, a decreasing net converges to its infimum. -/
instance (priority := 100) : InfConvergenceClass L :=
  ⟨SupConvergenceClass.tendsto_coe_atTop_isLUB (α := Lᵒᵈ)⟩

/-- In a bounded metric lattice whose metric is complete, every set has a supremum. -/
theorem exists_isLUB [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  -- The supremum is the limit of the increasing net of finite joins.
  have mono : Monotone fun F : Finset s => F.sup Subtype.val := fun _ _ => Finset.sup_mono
  obtain ⟨b, limit⟩ := exists_tendsto_of_monotone mono fun _ => val_mono le_top
  exact ⟨b, fun a ha => by simpa using mono.ge_of_tendsto limit {⟨a, ha⟩},
    fun c upper => le_of_tendsto' limit fun F => Finset.sup_le fun a _ => upper a.2⟩

end MetricLattice

/-! ### Complete metric lattices -/

namespace CompleteMetricLattice

open MetricLattice

/-- A complete metric lattice is a complete lattice. -/
noncomputable instance (priority := 100) {L : Type*} [i : CompleteMetricLattice L] :
    CompleteLattice L where
  __ := i
  sSup s := (exists_isLUB s).choose
  sInf s := (exists_isLUB (lowerBounds s)).choose
  isLUB_sSup s := (exists_isLUB s).choose_spec
  isGLB_sInf s := isLUB_lowerBounds.1 (exists_isLUB (lowerBounds s)).choose_spec

variable {L : Type*} [CompleteMetricLattice L]

/-- In a complete metric lattice the dimension is nonnegative. -/
theorem val_nonneg (a : L) : 0 ≤ val a :=
  val_bot.symm.trans_le (val_mono bot_le)

/-- The dimension of an element is at most that of the whole space. -/
theorem val_le_val_top (a : L) : val a ≤ val (⊤ : L) :=
  val_mono le_top

/-- An element of dimension at most zero is `⊥`. -/
theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (eq_of_le_of_val_le bot_le (by rwa [val_bot])).symm

/-- An element whose dimension is at least that of the whole space is `⊤`. -/
theorem eq_top_of_val_top_le {a : L} (h : val (⊤ : L) ≤ val a) : a = ⊤ :=
  eq_of_le_of_val_le le_top h

/-- In a complete metric lattice the dimension is subadditive on joins. -/
theorem val_sup_le (a b : L) : val (a ⊔ b) ≤ val a + val b := by
  linarith [val_sup_add_val_inf a b, val_nonneg (a ⊓ b)]

/-- The dimension of a finite join is at most the sum of the dimensions. -/
theorem val_finset_sup_le_sum {ι : Type*} (s : Finset ι) (a : ι → L) :
    val (s.sup a) ≤ ∑ i ∈ s, val (a i) :=
  s.apply_sup_le_sum val_bot (val_sup_le ..)

/-- Joining `c` to `b` lowers the dimension modulo `b` by at most the dimension of `c`. -/
theorem relVal_le_relVal_sup_add_val (a b c : L) : relVal a b ≤ relVal a (c ⊔ b) + val c := by
  have le : relVal c b ≤ val c := sub_le_self _ (val_nonneg _)
  grw [relVal_triangle a (c ⊔ b), relVal_le_of_le_sup le_rfl, le]

/-- The elements below `S` form a complete metric lattice, like the subspaces of a subspace. -/
noncomputable instance (S : L) : CompleteMetricLattice (Iic S) where
  val a := val a.1
  val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
  dist_eq a b := dist_eq a.1 b.1
  val_bot := val_bot
  toCompleteSpace := isClosed_Iic.completeSpace_coe

end CompleteMetricLattice

/-! ### Maps of complete metric lattices -/

section Hom

open MetricLattice CompleteMetricLattice

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']

variable (L L') in
/-- A monotone map of complete metric lattices that preserves the dimension and `⊤`. Despite the
name it need not preserve joins or meets. The extension of scalars of subspaces preserves them. The
reduction `S ↦ (S ∩ ℤⁿ) mod p` of subspaces of `ℚⁿ` does not: the lines through `(1, 0)` and
`(1, p)` meet in `0`, but have the same reduction. -/
structure MetricLatticeHom extends BoundedOrderHom L L' where
  /-- The map preserves the dimension. -/
  val_map : ∀ a, val (toFun a) = val a
  -- The least element is the only one of dimension zero, so it is preserved.
  map_bot' := eq_bot_of_val_nonpos ((val_map ⊥).trans val_bot).le

instance : CoeFun (MetricLatticeHom L L') fun _ => L → L' := ⟨fun f => f.toFun⟩

/-- A monotone map that preserves the dimension does not increase distances. -/
theorem MetricLatticeHom.lipschitzWith (f : MetricLatticeHom L L') : LipschitzWith 1 (f : L → L') :=
  .mk_one fun _ _ => dist_apply_le_of_val_sub_le f.monotone' (by rw [f.val_map, f.val_map])

@[fun_prop]
theorem MetricLatticeHom.continuous (f : MetricLatticeHom L L') : Continuous (f : L → L') :=
  f.lipschitzWith.continuous

end Hom

end

/- Original module Lib.ValuedLattice.RealFiltration.Basic -/
@[expose] public section

/-!
# Real filtrations of a complete metric lattice

From step 3 of the overview (Gaussian model) on, random variables define filtrations of a module,
and the proof computes with them. This folder shows that filtrations behave like square-integrable
random variables: they have a mean, a distance, an inner product and a sum. Read this file, then
`Lovasz` (the inner product), `Metric`, `Sum` (the main theorem: filtrations form a CAT(0) cone),
`Inner`, `IntegerJumps` (integer jumps) and `Map`; then, as needed, `Rescale`, and for
ultralimits `LimitMap` and `LimitLattice`.

The elements of `L` behave like subspaces, with the dimension `val` and the total dimension
`val ⊤`; `relVal S T = val S - val (S ⊓ T)` is the dimension of `S` modulo `T`. A *filtration* `x`
(`RealFiltration`) is a decreasing left-continuous family of *steps* `x_a ∈ L`, `a ∈ ℝ`, with finite
second moment, like the events `{X ≥ a}`. Its *jumps* are the indices `a` at which it drops, like
the values of `X`. The zero filtration has `0_a = ⊤` for `a ≤ 0` and `0_a = ⊥` for `a > 0`; the
`tail` of `x` at `a` is the distance from `x_a` to `0_a`. The file defines `indicator`, the Lovász
extension `lovasz χ x = ∫ (χ x_a - χ 0_a) da`, the `mean` (the case `χ = val`), `shift`, `const`
and `truncate`. Main result: with stepwise joins and meets, and the mean as dimension, filtrations
form a valued lattice, and the mean is strictly increasing (`eq_of_le_of_mean_le`).

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.1, 2.2.3, 2.2.9, 2.2.10.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal

variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}

/-! ### Left continuity -/

section

variable {ι : Type*} [LinearOrder ι] {s : ι → L} {a : ι}

/-- The values of a decreasing family tend to `s a` if and only if their dimensions tend to that of
`s a`, since any two values are comparable. -/
theorem Antitone.tendsto_iff_val (hs : Antitone s) {l : Filter ι} :
    Tendsto s l (𝓝 (s a)) ↔ Tendsto (val ∘ s) l (𝓝 (val (s a))) :=
  tendsto_iff_tendsto_val fun b => (le_total a b).imp (hs ·) (hs ·)

variable [TopologicalSpace ι] [OrderTopology ι] [DenselyOrdered ι]

/-- A decreasing family tends from the left to the infimum of its earlier values. -/
theorem Antitone.tendsto_nhdsLT_iInf {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] {s : ι → L} (hs : Antitone s) (a : ι) :
    Tendsto s (𝓝[<] a) (𝓝 (⨅ b ∈ Iio a, s b)) := by
  rw [← tendsto_comp_coe_Iio_atTop, iInf_subtype']
  exact tendsto_atTop_iInf (hs.comp_monotone (Subtype.mono_coe _))

/-- A decreasing family is continuous from the left at `a` if its value at `a` contains the infimum
of its earlier values. -/
theorem Antitone.continuousWithinAt_Iio_of_iInf_le (hs : Antitone s)
    (le : ⨅ b ∈ Iio a, s b ≤ s a) : ContinuousWithinAt s (Iio a) a :=
  (hs.tendsto_nhdsLT_iInf a).trans_eq <| by rw [le.antisymm (le_iInf₂ fun _ lt => hs lt.le)]

end

/-- A decreasing family in a complete metric lattice is continuous outside a countable set. -/
theorem Antitone.countable_not_continuousAt_of_val (hs : Antitone s) :
    {a | ¬ContinuousAt s a}.Countable := by
  -- It is continuous where the decreasing real function `val ∘ s` is.
  simpa only [ContinuousAt, hs.tendsto_iff_val] using!
    (val_mono.comp_antitone hs).countable_not_continuousAt

/-- A decreasing family in a complete metric lattice is strongly measurable. -/
theorem Antitone.stronglyMeasurable_of_val (hs : Antitone s) : StronglyMeasurable s :=
  .of_countable_not_continuousAt hs.countable_not_continuousAt_of_val

namespace MetricLattice

/-! ### Tails -/

/-- The *tail* of a family `s` at `a`: the distance from `s a` to `⊤` for `a ≤ 0` and to `⊥` for
`a > 0`. If `s a` is the event `{X ≥ a}`, it is `P(X < a)` for `a ≤ 0` and `P(X ≥ a)` for
`a > 0`. -/
noncomputable def tail (s : ℝ → L) (a : ℝ) : ℝ := dist (s a) (if a ≤ 0 then ⊤ else ⊥)

theorem tail_nonneg (a : ℝ) : 0 ≤ tail s a := dist_nonneg

/-- The tail of `s` at `a` is the codimension of `s a` for `a ≤ 0` and its dimension for `a > 0`. -/
theorem tail_eq (a : ℝ) : tail s a = if a ≤ 0 then val (⊤ : L) - val (s a) else val (s a) := by
  split_ifs <;> simp [tail, dist_eq, val_bot, *]

/-- The tail of a decreasing family, times a continuous weight `|w|`, is integrable if for
`|a| > R` it is at most an integrable function. The weight `|a|` gives the second moment. -/
theorem _root_.Antitone.integrable_mul_tail (hs : Antitone s) {w g : ℝ → ℝ} (hg : Integrable g)
    (R : ℝ) (le : ∀ a, R < |a| → |w a| * tail s a ≤ g a) (hw : Continuous w := by fun_prop) :
    Integrable fun a => |w a| * tail s a := by
  -- The tail is measurable and bounded, so it is locally integrable.
  have measurable : StronglyMeasurable (tail s) := hs.stronglyMeasurable_of_val.dist
    (.ite measurableSet_Iic stronglyMeasurable_const stronglyMeasurable_const)
  have bounded (a) : |tail s a| ≤ |val (⊤ : L)| := by
    grind [tail_eq, val_nonneg, val_le_val_top (s a)]
  have locally : LocallyIntegrable (tail s) :=
    (locallyIntegrable_const (val (⊤ : L))).mono measurable.aestronglyMeasurable
      (.of_forall bounded)
  refine (locally.continuous_mul hw.abs).integrable_of_isBigO_cocompact
    (.of_norm_eventuallyLE ?_) (hg.integrableAtFilter _)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with a far
  simpa [abs_of_nonneg (tail_nonneg a)] using le a far

end MetricLattice

/-! ### Filtrations -/

variable (L) in
/-- A filtration of `L` indexed by `ℝ`: a decreasing left-continuous family of steps `x_a` from `⊤`
to `⊥` with finite second moment, like the events `{X ≥ a}` of a square-integrable random variable.
For subspaces of a finite-dimensional space it is a flag with a real number, the *jump*, on each
graded piece. Example: the steps are a plane for `a ≤ 2`, a line for `2 < a ≤ 5` and `0` for
`a > 5`; the jumps are `2` and `5`, and the mean is `7`. In general the steps may decrease
continuously, as for a random variable with a density. -/
structure RealFiltration where
  /-- The step `x_a` at the real number `a`, like the event `{X ≥ a}`. -/
  step : ℝ → L
  /-- The steps `x_a` decrease as `a` increases. -/
  antitone_step : Antitone step
  /-- The steps are left-continuous. -/
  continuousWithinAt_step : ∀ a, ContinuousWithinAt step (Iio a) a
  /-- The second moment is finite: if the steps are the events `{X ≥ a}`, twice the integral is
  `E X²`. This forces the limits `⊤` and `⊥`. -/
  integrable_mul : Integrable fun a => |a| * tail step a

/-- A decreasing family has a finite second moment if it lies between the meet and the join of two
filtrations. -/
theorem Antitone.integrable_mul_of_mem_uIcc (anti : Antitone s) (x y : RealFiltration L)
    (between : ∀ a, s a ∈ uIcc (x.step a) (y.step a)) : Integrable fun a => |a| * tail s a := by
  -- The dimension is subadditive on joins, and the codimension on meets.
  have le (a) : tail s a ≤ tail x.step a + tail y.step a := by
    have modular := val_sup_add_val_inf (x.step a) (y.step a)
    simp only [tail_eq]
    split_ifs
    · have meet : val (x.step a ⊓ y.step a) ≤ val (s a) := val_mono (between a).1
      grind [val_le_val_top]
    · have join : val (s a) ≤ val (x.step a ⊔ y.step a) := val_mono (between a).2
      grind [val_nonneg]
  exact anti.integrable_mul_tail (x.integrable_mul.fun_add y.integrable_mul) (R := 0) fun a _ => by
    grw [le, mul_add]

namespace RealFiltration

/-- The filtration with step `s ⌈a⌉` at `a`, for a decreasing family `s` indexed by `ℤ` that takes
the values `⊤` and `⊥`. -/
noncomputable def ofInt {s : ℤ → L} (anti : Antitone s) {m n : ℤ} (top : s m = ⊤) (bot : s n = ⊥) :
    RealFiltration L where
  step a := s ⌈a⌉
  antitone_step := anti.comp_monotone Int.ceil_mono
  continuousWithinAt_step a := (tendsto_pure_nhds s _).comp <|
    (tendsto_ceil_left_pure_ceil a).mono_left (nhdsWithin_mono a Iio_subset_Iic_self)
  integrable_mul := by
    -- Far from `0`, beyond `m` and `n`, the tails vanish.
    refine (anti.comp_monotone Int.ceil_mono).integrable_mul_tail (integrable_zero ..)
      (|(m : ℝ)| + |(n : ℝ)|) fun a far => ?_
    obtain nonpos | pos := le_or_gt a 0
    · have low : ⌈a⌉ ≤ m := Int.ceil_le.2 (by grind)
      simp [tail, nonpos, eq_top_mono (anti low) top]
    · have high : n ≤ ⌈a⌉ := Int.le_ceil_iff.2 (by grind)
      simp [tail, pos.not_ge, eq_bot_mono (anti high) bot]

/-- The filtration with the steps `f x_a`, for a monotone `1`-Lipschitz map `f` that preserves `⊤`
and `⊥`. Push-forward (`map`), restriction to a subspace (`restrict`) and `rescale` are of this
form. -/
def mapLipschitz {L' : Type*} [CompleteMetricLattice L'] (x : RealFiltration L)
    (f : BoundedOrderHom L L') (lipschitz : LipschitzWith 1 f) : RealFiltration L' where
  step := f ∘ x.step
  antitone_step := (OrderHomClass.mono f).comp_antitone x.antitone_step
  continuousWithinAt_step a :=
    lipschitz.continuous.continuousAt.comp_continuousWithinAt (x.continuousWithinAt_step a)
  integrable_mul := by
    -- The tails are distances from `⊤` or `⊥`, so they do not grow.
    have le (a) : tail (f ∘ x.step) a ≤ tail x.step a := by
      simpa [tail, apply_ite f] using
        lipschitz.dist_le_mul (x.step a) (if a ≤ 0 then ⊤ else ⊥)
    exact ((OrderHomClass.mono f).comp_antitone x.antitone_step).integrable_mul_tail
      x.integrable_mul 0 fun a _ => by grw [le]

theorem step_injective : Function.Injective (step : RealFiltration L → ℝ → L) :=
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp

/-- Two filtrations with the same steps are equal. -/
@[ext] theorem ext {x y : RealFiltration L} (h : ∀ a, x.step a = y.step a) : x = y :=
  step_injective (funext h)

@[fun_prop] theorem stronglyMeasurable_step (x : RealFiltration L) : StronglyMeasurable x.step :=
  x.antitone_step.stronglyMeasurable_of_val

/-- A finite second moment implies a finite first moment. -/
theorem integrable_tail (x : RealFiltration L) : Integrable (tail x.step) := by
  simpa using x.antitone_step.integrable_mul_tail (w := 1) x.integrable_mul 1 fun a far =>
    mul_le_mul_of_nonneg_right (by simpa using far.le) (tail_nonneg a)

/-- For a Lipschitz function `χ` the difference `χ x_a - χ y_a` is integrable: it is at most a
multiple of the sum of the two tails. -/
theorem integrable_sub_of_lipschitzWith (x y : RealFiltration L) {χ : L → ℝ} {C : ℝ≥0}
    (lipschitz : LipschitzWith C χ) : Integrable fun a => χ (x.step a) - χ (y.step a) := by
  have continuous := lipschitz.continuous
  have le (a) : dist (χ (x.step a)) (χ (y.step a)) ≤ C * (tail x.step a + tail y.step a) :=
    lipschitz.dist_le_mul_of_le (dist_triangle_right ..)
  exact ((x.integrable_tail.add y.integrable_tail).const_mul C).mono' (by fun_prop) (.of_forall le)

/-- The right limit of the steps at `a` is the join of the later steps. -/
theorem tendsto_step_nhdsGT (x : RealFiltration L) (a : ℝ) :
    Tendsto x.step (𝓝[>] a) (𝓝 (⨆ b ∈ Ioi a, x.step b)) :=
  x.antitone_step.dual.tendsto_nhdsLT_iInf a

/-! ### The lattice of filtrations -/

/-- The join is formed step by step, and imitates `max X Y`. -/
instance : Max (RealFiltration L) where
  max x y :=
    have anti := x.antitone_step.sup y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).sup (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

/-- The meet is formed step by step, and imitates `min X Y`. -/
instance : Min (RealFiltration L) where
  min x y :=
    have anti := x.antitone_step.inf y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).inf (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

/-- The order is that of the steps: `x ≤ y` if `x_a ≤ y_a` for all `a`. It imitates `X ≤ Y`. -/
noncomputable instance : PartialOrder (RealFiltration L) := .lift step step_injective

/-- With the stepwise order, join and meet, filtrations form a lattice. -/
noncomputable instance : Lattice (RealFiltration L) :=
  step_injective.lattice step .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl

/-- Filtrations are compared step by step. -/
theorem le_def {x y : RealFiltration L} : x ≤ y ↔ ∀ a, x.step a ≤ y.step a := Iff.rfl

/-- The join of two filtrations is formed step by step. -/
theorem step_sup (x y : RealFiltration L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl

/-- The meet of two filtrations is formed step by step. -/
theorem step_inf (x y : RealFiltration L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl

/-- By left continuity, a closed set that contains almost all steps of `x` contains all of them. -/
theorem step_mem_of_ae (x : RealFiltration L) {K : Set L} (closed : IsClosed K)
    (h : ∀ᵐ a, x.step a ∈ K) (a : ℝ) : x.step a ∈ K :=
  closed.mem_of_frequently_of_tendsto ((nhdsLT_basis a).frequently_iff.2 fun _ lt =>
    ((Measure.dense_of_ae h).exists_between lt).imp fun _ => And.symm) (x.continuousWithinAt_step a)

/-! ### Indicators and zero -/

/-- The indicator `1_S`: the filtration with step `⊤` for `a ≤ 0`, `S` for `0 < a ≤ 1` and `⊥` for
`a > 1`, like the indicator function of an event. -/
noncomputable def indicator (S : L) : RealFiltration L :=
  ofInt (s := fun k => if k ≤ 0 then ⊤ else if k ≤ 1 then S else ⊥) (m := 0) (n := 2)
    (fun k l le => by grind [le_top, bot_le]) rfl rfl

theorem step_indicator (S : L) (a : ℝ) :
    (indicator S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  simp [indicator, ofInt, Int.ceil_le]

/-- The filtration with a single jump at `0`. -/
noncomputable instance : Zero (RealFiltration L) := ⟨indicator ⊥⟩

theorem step_zero (a : ℝ) : (0 : RealFiltration L).step a = if a ≤ 0 then ⊤ else ⊥ :=
  (step_indicator ⊥ a).trans (by rw [ite_self])

/-! ### The mean -/

/-- The Lovász extension, or Choquet integral, `∫ (χ x_a - χ 0_a) da`. It extends a function `χ` on
`L` with `χ ⊥ = 0` to filtrations: its value at the indicator of `S` is `χ S` (`lovasz_indicator`).
It imitates the layer-cake formula `E X = ∫ (P(X ≥ a) - P(0 ≥ a)) da`. The value is `0` if the
integrand is not integrable; for Lipschitz `χ` it is (`integrable_sub_of_lipschitzWith`). -/
noncomputable def lovasz (χ : L → ℝ) (x : RealFiltration L) : ℝ :=
  ∫ a, χ (x.step a) - χ (step 0 a)

/-- The Lovász extension of `χ` has the value `χ S - χ ⊥` at `1_S`. -/
theorem lovasz_indicator (χ : L → ℝ) (S : L) : lovasz χ (indicator S) = χ S - χ ⊥ := by
  have box (a) : χ ((indicator S).step a) - χ (step 0 a) =
      (Ioc 0 1).indicator (fun _ => χ S - χ ⊥) a := by
    grind [step_indicator, step_zero, Set.indicator]
  simp [lovasz, box]

theorem lovasz_zero (χ : L → ℝ) : lovasz χ (0 : RealFiltration L) = 0 := by simp [lovasz]

/-- The Lovász extension of `χ` at the filtration with the steps `f x_a` is that of `χ ∘ f` at
`x`. -/
theorem lovasz_mapLipschitz {L' : Type*} [CompleteMetricLattice L'] (χ : L' → ℝ)
    (x : RealFiltration L) {f : BoundedOrderHom L L'} {lipschitz} :
    lovasz χ (x.mapLipschitz f lipschitz) = lovasz (χ ∘ f) x := by
  simp [lovasz, mapLipschitz, step_zero, apply_ite f]

/-- The mean, or degree, `∫ (val x_a - val 0_a) da` of a filtration, like `E X`: the Lovász
extension of `val`. For a flag it is the sum of the jumps weighted by the dimensions of the graded
pieces. It is not divided by `val ⊤`. -/
noncomputable def mean (x : RealFiltration L) : ℝ := lovasz val x

@[simp] theorem mean_zero : (0 : RealFiltration L).mean = 0 := lovasz_zero val

/-- The difference of two means is the integral of the difference of the dimensions of the steps. -/
theorem mean_sub_mean_eq_integral (x y : RealFiltration L) :
    x.mean - y.mean = ∫ a, (val (x.step a) - val (y.step a)) := by
  simp only [mean, lovasz, ← integral_sub, integrable_sub_of_lipschitzWith _ _ lipschitzWith_val,
    sub_sub_sub_cancel_right]

/-- If `x ≤ y`, the mean of `x` is at most that of `y`. -/
theorem mean_mono : Monotone (mean : RealFiltration L → ℝ) := fun x y le => by
  rw [← sub_nonneg, mean_sub_mean_eq_integral]
  exact integral_nonneg fun a => sub_nonneg.2 (val_mono (le a))

/-- **The mean is modular**: the means of `x ⊔ y` and `x ⊓ y` have the same sum as those of `x` and
`y`. -/
theorem mean_sup_add_mean_inf (x y : RealFiltration L) :
    (x ⊔ y).mean + (x ⊓ y).mean = x.mean + y.mean := by
  rw [← sub_eq_sub_iff_add_eq_add, mean_sub_mean_eq_integral, mean_sub_mean_eq_integral]
  congr with a
  exact sub_eq_sub_iff_add_eq_add.2 (val_sup_add_val_inf ..)

/-- **Filtrations form a valued lattice**, with the mean as dimension. So for filtrations
`relVal x y` is `mean x - mean (x ⊓ y) = ∫ relVal x_a y_a da`, like `E (X - Y)⁺`. The distance of
filtrations (`RealFiltration.Metric`) is not the one that this dimension induces. -/
noncomputable instance : ValuedLattice (RealFiltration L) where
  val := mean
  val_sup_add_val_inf := mean_sup_add_mean_inf
  val_mono := mean_mono

theorem val_eq_mean (x : RealFiltration L) : val x = x.mean := rfl

/-- **Markov's inequality**: for `b ≤ a`, the dimension of `x_a` modulo `y_b`, times `a - b`, is at
most `relVal x y`, the mean that `x` loses in the meet with `y`. -/
theorem relVal_step_mul_le (x y : RealFiltration L) {a b : ℝ} (le : b ≤ a) :
    relVal (x.step a) (y.step b) * (a - b) ≤ relVal x y := by
  have integrable : Integrable fun c => relVal (x.step c) (y.step c) :=
    x.integrable_sub_of_lipschitzWith (x ⊓ y) lipschitzWith_val
  -- Integrate over the indices in `[b, a]` only.
  have below (c) (mem : c ∈ Icc b a) :
      relVal (x.step a) (y.step b) ≤ relVal (x.step c) (y.step c) :=
    relVal_mono (x.antitone_step mem.2) (y.antitone_step mem.1)
  calc _ = relVal (x.step a) (y.step b) * volume.real (Icc b a) := by simp [le]
    _ ≤ ∫ c in Icc b a, relVal (x.step c) (y.step c) := setIntegral_ge_of_const_le_real
        measurableSet_Icc measure_Icc_lt_top.ne below integrable.integrableOn
    _ ≤ ∫ c, relVal (x.step c) (y.step c) :=
        setIntegral_le_integral integrable (.of_forall fun _ => relVal_nonneg ..)
    _ = _ := (mean_sub_mean_eq_integral x (x ⊓ y)).symm

/-- If `x` loses no mean in the meet with `y`, then `x ≤ y`. -/
theorem le_of_relVal_nonpos {x y : RealFiltration L} (h : relVal x y ≤ 0) : x ≤ y := fun a => by
  -- By Markov's inequality each step of `x` lies below the earlier steps of `y`, which are
  -- continuous from the left.
  have earlier (b) (lt : b < a) : x.step a ≤ y.step b := relVal_nonpos_iff.1 <|
    nonpos_of_mul_nonpos_left ((x.relVal_step_mul_le y lt.le).trans h) (sub_pos.2 lt)
  exact ge_of_tendsto (y.continuousWithinAt_step a) (eventually_nhdsWithin_of_forall earlier)

/-- **The mean is strictly increasing**: if `x ≤ y` and the mean of `y` is at most that of `x`, then
`x = y`. -/
theorem eq_of_le_of_mean_le {x y : RealFiltration L} (h : x ≤ y) (hmean : y.mean ≤ x.mean) :
    x = y :=
  h.antisymm (le_of_relVal_nonpos ((relVal_of_ge h).trans_le (sub_nonpos.2 hmean)))

/-! ### Shifts -/

/-- The *shift* of `x` by `c`, like `X + c`: all jumps move up by `c`, so the step at `a` is
`x_{a - c}`. -/
def shift (x : RealFiltration L) (c : ℝ) : RealFiltration L :=
  have anti : Antitone (x.step <| · - c) := fun _ _ h => x.antitone_step (sub_le_sub_right h c)
  { step a := x.step (a - c)
    antitone_step := anti
    continuousWithinAt_step a := (x.continuousWithinAt_step _).comp (f := (· - c)) (by fun_prop)
      fun _ lt => sub_lt_sub_right lt c
    integrable_mul := by
      -- For `|a| > 2 |c|` the tail is only moved by `c`, and `|a| ≤ 2 |a - c|`.
      refine anti.integrable_mul_tail ((x.integrable_mul.const_mul 2).comp_sub_right c) (2 * |c|)
        fun a far => ?_
      have moved : tail (x.step <| · - c) a = tail x.step (a - c) := by grind [tail]
      rw [moved, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by grind) (tail_nonneg _) }

theorem step_shift (x : RealFiltration L) (c a : ℝ) : (x.shift c).step a = x.step (a - c) :=
  rfl

theorem shift_zero (x : RealFiltration L) : x.shift 0 = x := by
  ext a
  rw [step_shift, sub_zero]

/-- Shifting by `c` and then by `d` is shifting by `c + d`. -/
theorem shift_shift (x : RealFiltration L) (c d : ℝ) :
    (x.shift c).shift d = x.shift (c + d) := by
  ext a
  simp only [step_shift, sub_sub, add_comm]

/-- If its integral converges at `x`, the Lovász extension of `χ` increases by `c * (χ ⊤ - χ ⊥)`
when `x` is shifted by `c`. -/
theorem lovasz_shift (χ : L → ℝ) {x : RealFiltration L}
    (h : Integrable fun a => χ (x.step a) - χ (step 0 a)) (c : ℝ) :
    lovasz χ (x.shift c) = lovasz χ x + c * (χ ⊤ - χ ⊥) := by
  -- The integrand is translated by `c`, and gains `± (χ ⊤ - χ ⊥)` between `0` and `c`.
  let f (a : ℝ) := χ (x.step a) - χ (step 0 a)
  let box (p q : ℝ) := (Ioc p q).indicator fun _ => χ ⊤ - χ ⊥
  have moved (a : ℝ) :
      χ ((x.shift c).step a) - χ (step 0 a) = f (a - c) + (box 0 c - box c 0) a := by
    grind [step_zero, step_shift, Set.indicator, Pi.sub_apply]
  have integrable (p q : ℝ) : Integrable (box p q) := by simp [box, integrable_indicator_iff]
  have gain : ∫ a, (box 0 c - box c 0) a = c * (χ ⊤ - χ ⊥) := by
    rw [integral_sub' (integrable 0 c) (integrable c 0)]
    simp [box, ← sub_mul]
  simp only [lovasz, moved]
  rw [integral_add (h.comp_sub_right c) ((integrable 0 c).sub (integrable c 0)),
    integral_sub_right_eq_self f, gain]

/-- Shifting by `c` adds `c * val (⊤ : L)` to the mean. -/
theorem mean_shift (x : RealFiltration L) (c : ℝ) :
    (x.shift c).mean = x.mean + c * val (⊤ : L) := by
  simpa [val_bot] using!
    lovasz_shift val (x.integrable_sub_of_lipschitzWith 0 lipschitzWith_val) c

/-! ### Constants -/

/-- The constant filtration `c`, with step `⊤` for `a ≤ c` and `⊥` for `a > c`, like a constant
random variable. -/
noncomputable def const (c : ℝ) : RealFiltration L := shift 0 c

theorem step_const (c a : ℝ) : (const c : RealFiltration L).step a = if a ≤ c then ⊤ else ⊥ := by
  simp only [const, step_shift, step_zero, sub_nonpos]

theorem const_zero : (const 0 : RealFiltration L) = 0 := shift_zero 0

theorem const_mono : Monotone (const : ℝ → RealFiltration L) :=
  fun _ _ le a => antitone_step 0 (sub_le_sub_left le a)

/-- The mean of the constant `c` is `c` times the total dimension. -/
theorem mean_const (c : ℝ) : (const c : RealFiltration L).mean = c * val (⊤ : L) := by
  simp [const, mean_shift]

/-- A filtration lies above the constant `c` if and only if its step at `c` is `⊤`. -/
theorem const_le_iff {x : RealFiltration L} {c : ℝ} : const c ≤ x ↔ x.step c = ⊤ := by
  refine ⟨fun le => by simpa [step_const] using le c, fun top a => ?_⟩
  rw [step_const]
  split_ifs with low
  · exact top.ge.trans (x.antitone_step low)
  · exact bot_le

/-- A filtration lies below the constant `c` if and only if its steps at all `a > c` are `⊥`. -/
theorem le_const_iff {x : RealFiltration L} {c : ℝ} : x ≤ const c ↔ ∀ a > c, x.step a = ⊥ :=
  le_def.trans (forall_congr' fun a => by by_cases ha : a ≤ c <;> simp [step_const, ha, ← not_le])

/-! ### Scaling -/

/-- Scaling by `t` multiplies the positions of the jumps by `t`. -/
noncomputable instance : SMul ℝ≥0 (RealFiltration L) where
  smul t x := if ht : t = 0 then 0 else
    have pos : (0 : ℝ) < t := by positivity
    { step a := x.step (a / t)
      antitone_step _ _ h := x.antitone_step (by gcongr)
      continuousWithinAt_step a := (x.continuousWithinAt_step _).comp (f := (· / (t : ℝ)))
        (by fun_prop) fun _ lt => div_lt_div_of_pos_right lt pos
      integrable_mul := by
        simpa [tail, div_le_iff₀ pos, abs_div, ← mul_assoc, mul_div_cancel₀ _ pos.ne'] using
          (x.integrable_mul.comp_div pos.ne').const_mul t }

/-- For `t ≠ 0` the step of `t • x` at `a` is `x_{a / t}`. -/
theorem step_smul {t : ℝ≥0} (ht : t ≠ 0) (x : RealFiltration L) (a : ℝ) :
    (t • x).step a = x.step (a / t) :=
  congrArg (step · a) (dite_eq_right ht)

/-- Scaling by zero gives the zero filtration, and every scaling fixes it. -/
noncomputable instance : SMulWithZero ℝ≥0 (RealFiltration L) where
  zero_smul _ := dite_eq_left rfl
  smul_zero t := by
    rcases eq_zero_or_pos t with rfl | ht
    · exact dite_eq_left rfl
    ext a
    simp only [step_smul ht.ne', step_zero, div_le_iff₀ (NNReal.coe_pos.2 ht), zero_mul]

/-- Where `x ≥ a` one has `t x ≥ t a`, also for `t = 0`. -/
theorem step_le_step_smul (t : ℝ≥0) (x : RealFiltration L) (a : ℝ) :
    x.step a ≤ (t • x).step (t * a) := by
  obtain rfl | ne := eq_or_ne t 0 <;> simp [step_zero, step_smul, *]

/-- Where `t x > t a` one has `x ≥ a`, also for `t = 0`. -/
theorem step_smul_le_step {t : ℝ≥0} {x : RealFiltration L} {a b : ℝ} (lt : t * a < b) :
    (t • x).step b ≤ x.step a := by
  obtain rfl | pos := eq_zero_or_pos t
  · simp_all [step_zero, ← not_lt]
  · rw [step_smul pos.ne']
    exact x.antitone_step ((le_div_iff₀' (mod_cast pos)).2 lt.le)

/-- The Lovász extension is positively homogeneous. -/
theorem lovasz_smul (χ : L → ℝ) (t : ℝ≥0) (x : RealFiltration L) :
    lovasz χ (t • x) = t * lovasz χ x := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [lovasz_zero]
  -- Write `0 = t • 0`, and substitute `a / t` for `a`.
  rw [lovasz, ← smul_zero t]
  simpa [lovasz, step_smul ht, -smul_zero] using
    Measure.integral_comp_div (fun a => χ (x.step a) - χ (step 0 a)) t

/-- The mean is positively homogeneous. -/
theorem mean_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).mean = t * x.mean :=
  lovasz_smul val t x

/-- Scaling commutes with meets. -/
protected theorem smul_inf (c : ℝ≥0) (x y : RealFiltration L) : c • (x ⊓ y) = c • x ⊓ c • y := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact ext fun _ => by simp [step_inf, step_smul ne]

/-- Scaling commutes with joins. -/
protected theorem smul_sup (c : ℝ≥0) (x y : RealFiltration L) : c • (x ⊔ y) = c • x ⊔ c • y := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact ext fun _ => by simp [step_sup, step_smul ne]

/-- Scaling preserves the order of filtrations. -/
theorem smul_le_smul_of_le (t : ℝ≥0) {x y : RealFiltration L} (h : x ≤ y) : t • x ≤ t • y :=
  Monotone.of_map_inf (RealFiltration.smul_inf t) h

theorem smul_shift (t : ℝ≥0) (x : RealFiltration L) (c : ℝ) :
    t • x.shift c = (t • x).shift (t * c) := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [shift_zero]
  · exact ext fun _ => by simp [step_shift, step_smul ht, sub_div, ht]

/-- Scaling the constant `c` by `t` gives the constant `t * c`. -/
theorem smul_const (t : ℝ≥0) (c : ℝ) : t • (const c : RealFiltration L) = const (t * c) := by
  rw [const, smul_shift, smul_zero, const]

/-! ### Bounded and finite filtrations -/

variable {x y : RealFiltration L} {R : ℝ} {𝒟 : Set L}

/-- The filtration `x` is bounded by `R` if it lies between the constants `-R` and `R`. Then all its
jumps lie in `[-R, R]`, like `|X| ≤ R`. For `R < 0` it holds only if `⊤ = ⊥` in `L`. -/
def IsBounded (x : RealFiltration L) (R : ℝ) : Prop := x ∈ Icc (const (-R)) (const R)

theorem IsBounded.mono (h : x.IsBounded R) {R' : ℝ} (le : R ≤ R') : x.IsBounded R' :=
  Icc_subset_Icc (const_mono (neg_le_neg le)) (const_mono le) h

/-- A filtration bounded by `R` has no jump below `-R`. -/
theorem IsBounded.top (h : x.IsBounded R) : ∀ a ≤ -R, x.step a = ⊤ :=
  fun _ le => const_le_iff.1 ((const_mono le).trans h.1)

/-- A filtration bounded by `R` has no jump above `R`. -/
theorem IsBounded.bot (h : x.IsBounded R) : ∀ a > R, x.step a = ⊥ := le_const_iff.1 h.2

/-- The mean of a filtration bounded by `R` is at most `R` times the total dimension in size. -/
theorem IsBounded.abs_mean_le (h : x.IsBounded R) : |x.mean| ≤ R * val (⊤ : L) := by
  simpa [abs_le, mean_const] using mean_mono.mapsTo_Icc h

/-- If `x` is bounded by `R`, then `t • x` is bounded by `t * R`. -/
theorem IsBounded.smul (h : x.IsBounded R) (t : ℝ≥0) : (t • x).IsBounded (t * R) := by
  rw [IsBounded, ← mul_neg, ← smul_const, ← smul_const]
  exact ⟨smul_le_smul_of_le t h.1, smul_le_smul_of_le t h.2⟩

/-- Every step of the filtration belongs to the set `𝒟`, for instance to a sublattice of `L`. -/
def StepsIn (x : RealFiltration L) (𝒟 : Set L) : Prop := ∀ a, x.step a ∈ 𝒟

theorem stepsIn_zero (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) : (0 : RealFiltration L).StepsIn 𝒟 :=
  fun a => by grind [step_zero]

theorem StepsIn.shift (h : x.StepsIn 𝒟) (c : ℝ) : (x.shift c).StepsIn 𝒟 :=
  fun _ => h _

/-- If a set contains `⊤`, `⊥` and the steps of `x`, it contains the steps of every multiple of
`x`. -/
theorem StepsIn.smul (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (t : ℝ≥0) :
    (t • x).StepsIn 𝒟 := by
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [zero_smul] using stepsIn_zero top bot
  · exact fun a => step_smul ht x a ▸ h (a / t)

/-- A filtration is finite if it has finitely many distinct steps, like a simple function. -/
def IsFinite (x : RealFiltration L) : Prop := (range x.step).Finite

/-- A filtration with steps in a finite set is finite. -/
theorem StepsIn.isFinite (h : x.StepsIn 𝒟) (finite : 𝒟.Finite) : x.IsFinite :=
  finite.subset (range_subset_iff.2 h)

/-- The steps of a finite filtration lie in a finite set that contains `⊤` and `⊥`. -/
theorem IsFinite.exists_stepsIn (h : x.IsFinite) :
    ∃ 𝒟 : Set L, 𝒟.Finite ∧ ⊤ ∈ 𝒟 ∧ ⊥ ∈ 𝒟 ∧ x.StepsIn 𝒟 :=
  ⟨insert ⊤ (insert ⊥ (range x.step)), (h.insert ⊥).insert ⊤, by simp, by simp, by simp [StepsIn]⟩

theorem IsFinite.smul (h : x.IsFinite) (t : ℝ≥0) : (t • x).IsFinite :=
  let ⟨_, finite, top, bot, steps⟩ := h.exists_stepsIn
  (steps.smul top bot t).isFinite finite

theorem IsFinite.shift (h : x.IsFinite) (c : ℝ) : (x.shift c).IsFinite :=
  (StepsIn.shift mem_range_self c).isFinite h

/-! ### Truncation -/

/-- The truncation of `x` to `[-R, R]`: jumps outside this interval are moved to its nearer end, as
in `max (min (X, R), -R)` for a random variable `X`. -/
noncomputable def truncate (x : RealFiltration L) (R : ℝ≥0) : RealFiltration L :=
  x ⊓ const R ⊔ const (-R)

theorem step_truncate (x : RealFiltration L) (R : ℝ≥0) (a : ℝ) :
    (x.truncate R).step a = if a ≤ -R then ⊤ else if a ≤ R then x.step a else ⊥ := by
  simp only [truncate, step_sup, step_inf, step_const]
  split_ifs <;> simp

theorem truncate_zero : x.truncate 0 = 0 := by simp [truncate, const_zero]

theorem isBounded_truncate (x : RealFiltration L) (R : ℝ≥0) : (x.truncate R).IsBounded R :=
  ⟨le_sup_right, sup_le inf_le_right (const_mono (neg_le_self R.2))⟩

/-- If the steps of `x` lie in a set that contains `⊤` and `⊥`, so do those of its truncations. -/
theorem StepsIn.truncate (h : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (R : ℝ≥0) :
    (x.truncate R).StepsIn 𝒟 := by
  intro a
  rw [step_truncate]
  split_ifs
  exacts [top, h a, bot]

end RealFiltration

end

/- Original module Lib.ValuedLattice.RealFiltration.Lovasz -/
@[expose] public section

/-!
# The Lovász extension and the inner product of filtrations

This file extends functions from subspaces to filtrations, and so defines the inner product of
filtrations. (The height of a filtration in step 4 of the overview is minus the extension of the
degree.) Here `L` is a complete metric lattice, with the dimension `val`, and a filtration `x` is a
decreasing family of steps `x_a ∈ L`, like the events `{X ≥ a}` of a random variable; `0_a` is `⊤`
for `a ≤ 0` and `⊥` for `a > 0`. The *Lovász extension* `lovasz χ x` of `χ : L → ℝ` is the integral
`∫ (χ x_a - χ 0_a) da`.

The inner product `⟪x, y⟫` is the extension of `val (S ⊓ T)` in both variables. For two flags with
the jumps `aᵢ`, `bᵢ` in a common adapted basis it is `∑ aᵢ bᵢ`, and for the indicators `1_S`, `1_T`
it is `val (S ⊓ T)`. Main result: `⟪x, y⟫` is the extension at `x` of `S ↦ ⟪1_S, y⟫`
(`inner_eq_lovasz`). The law of cosines is proved in `RealFiltration.Metric`.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.10, 2.3.1, 2.3.6; Lovász 1983;
Hoeffding 1940.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {χ ψ : L → ℝ}

/-! ### Integrability -/

/-- At a finite filtration the integral that defines the Lovász extension converges for every
function. -/
theorem IsFinite.integrable_sub (h : x.IsFinite) (χ : L → ℝ) :
    Integrable fun a => χ (x.step a) - χ (step 0 a) := by
  -- On a finite set `χ` is Lipschitz, so there it agrees with a Lipschitz function `ψ` on `L`.
  obtain ⟨𝒟, finite, top, bot, steps⟩ := h.exists_stepsIn
  have locally : LocallyLipschitzOn 𝒟 χ := fun S mem =>
    ⟨0, {S}, by simp [finite.isDiscrete.nhdsWithin S mem], by simp⟩
  obtain ⟨C, lipschitzOn⟩ := locally.exists_lipschitzOnWith_of_compact finite.isCompact
  obtain ⟨ψ, lipschitz, eqOn⟩ := lipschitzOn.extend_real
  simpa only [eqOn (steps _), eqOn (stepsIn_zero top bot _)] using
    x.integrable_sub_of_lipschitzWith 0 lipschitz

/-! ### Dependence on the function -/

/-- Multiplying the function by a real constant multiplies its Lovász extension by that constant. -/
theorem lovasz_const_mul (c : ℝ) (χ : L → ℝ) (x : RealFiltration L) :
    lovasz (fun a => c * χ a) x = c * lovasz χ x := by
  simp only [lovasz, ← integral_const_mul, mul_sub]

namespace IsFinite

variable (fin : x.IsFinite)
include fin

/-- At a finite filtration the Lovász extension commutes with finite sums of functions. -/
theorem lovasz_sum {ι : Type*} (s : Finset ι) (χ : ι → L → ℝ) :
    lovasz (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, lovasz (χ i) x := by
  simp only [lovasz, ← integral_finsetSum s fun i _ => fin.integrable_sub (χ i),
    Finset.sum_sub_distrib]

theorem lovasz_add (χ ψ : L → ℝ) : lovasz (χ + ψ) x = lovasz χ x + lovasz ψ x := by
  simpa using! fin.lovasz_sum .univ ![χ, ψ]

/-- Let `χ` and `ψ` agree at `⊥` and at `⊤`. If `χ ≤ ψ` on the steps of a finite filtration `x`,
then `lovasz χ x ≤ lovasz ψ x`. -/
theorem lovasz_mono (bot : χ ⊥ = ψ ⊥) (top : χ ⊤ = ψ ⊤) (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) :
    lovasz χ x ≤ lovasz ψ x :=
  integral_mono (fin.integrable_sub χ) (fin.integrable_sub ψ) fun a =>
    sub_le_sub (le a) (by grind [step_zero])

/-- At a finite filtration the Lovász extension is continuous in the function, for pointwise
convergence. -/
theorem continuous_lovasz : Continuous (lovasz · x) := by
  -- It is a linear form `φ` that reads only the values on a finite set `𝒟`. So it factors through
  -- the finite-dimensional space of functions on `𝒟`, by restriction and extension by zero.
  obtain ⟨𝒟, finite, top, bot, steps⟩ := fin.exists_stepsIn
  have finite : Finite 𝒟 := finite
  let φ : (L → ℝ) →ₗ[ℝ] ℝ := ⟨⟨(lovasz · x), fin.lovasz_add⟩, (lovasz_const_mul · · x)⟩
  let ψ := φ ∘ₗ Function.ExtendByZero.linearMap ℝ ℝ ((↑) : 𝒟 → L)
  have factors (χ) : ψ (𝒟.domRestrict χ) = lovasz χ x := by
    -- The integrands agree, as the steps of `x` and `0` lie in `𝒟`.
    simp [ψ, φ, lovasz, Function.extend_val_apply, steps _, stepsIn_zero top bot _]
  exact (ψ.continuous_on_pi.comp (Pi.continuous_domRestrict 𝒟)).congr factors

end IsFinite

/-! ### The inner product -/

variable (x y) (S : L)

/-- The inner product of two filtrations is the Lovász extension of `val (S ⊓ T)` in both variables,
the integral over `(a, b)` of
`val (x_a ⊓ y_b) - val (x_a ⊓ 0_b) - val (0_a ⊓ y_b) + val (0_a ⊓ 0_b)`. It imitates Hoeffding's
formula for `E XY`. -/
@[irreducible] noncomputable instance : Inner ℝ (RealFiltration L) :=
  ⟨fun x y => lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x⟩

unseal instInnerReal

theorem inner_eq_lovasz_lovasz : ⟪x, y⟫ = lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x := rfl

/-- The inner product `⟪1_S, x⟫` is the Lovász extension of `U ↦ val (S ⊓ U)` at `x`, that is, the
mean of the filtration that `x` induces on `S`. -/
theorem inner_indicator_eq_lovasz_val_inf : ⟪indicator S, x⟫ = lovasz (fun U => val (S ⊓ U)) x :=
  (lovasz_indicator ..).trans (by simp [lovasz])

/-- **The inner product is a Lovász extension**: `⟪x, y⟫` is the value at `x` of the extension of
`S ↦ ⟪1_S, y⟫`. So inner products are determined by those with indicators. -/
theorem inner_eq_lovasz : ⟪x, y⟫ = lovasz (fun S => ⟪indicator S, y⟫) x := by
  simp only [inner_eq_lovasz_lovasz x, inner_indicator_eq_lovasz_val_inf]

/-- The inner product with `1_⊤` is the mean. -/
theorem inner_indicator_top : ⟪indicator (⊤ : L), x⟫ = x.mean := by
  simp [inner_indicator_eq_lovasz_val_inf, mean]

theorem inner_indicator_bot : ⟪indicator (⊥ : L), x⟫ = 0 := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz]

/-- The inner product is positively homogeneous in its first variable. -/
protected theorem inner_smul_left (t : ℝ≥0) : ⟪t • x, y⟫ = t * ⟪x, y⟫ := lovasz_smul ..

/-- The integral that gives `⟪1_S, x⟫` converges. -/
theorem integrable_val_inf_sub : Integrable fun a => val (S ⊓ x.step a) - val (S ⊓ step 0 a) :=
  (x.integrable_sub_of_lipschitzWith 0 (lipschitzWith_val.comp (lipschitzWith_inf S)) :)

end RealFiltration

end

/- Original module Lib.ValuedLattice.RealFiltration.Metric -/
@[expose] public section

/-!
# The distance between filtrations

This file makes the filtrations of a complete metric lattice `L` a complete metric space, in
imitation of `L²`. It is the metric of the CAT(0) cone of filtrations (`RealFiltration.Sum`), in
which the proof takes its limits. A filtration `x` is a decreasing left-continuous family of steps
`x_a ∈ L`, `a ∈ ℝ`, with finite second moment, like the events `{X ≥ a}` of a random variable. Its
*tail* at `a` is the dimension of `x_a` if `a > 0` and its codimension if `a ≤ 0`. The dimension of
`S` modulo `T` is `relVal S T`.

For two flags with the jumps `aᵢ`, `bᵢ` in a common adapted basis, `d(x, y)² = ∑ (aᵢ - bᵢ)²`. To do
without a basis, note that for numbers `X`, `Y` the `(a, b)` with `Y < b < a ≤ X` or `X < a ≤ b ≤ Y`
fill a triangle of area `(X - Y)² / 2`. So `d(x, y)²` is defined as twice the integral over `ℝ²` of
`relVal x_a y_b` for `b < a` and of `relVal y_b x_a` otherwise (`levelGap`). The main results are
the law of cosines for the inner product of `RealFiltration.Lovasz` (`inner_def`), the
instances `MetricSpace` and `IsSortingLattice` (joins and meets contract), and `CompleteSpace`, at
the end. The triangle inequality holds because `‖x + y - z‖²`, multiplied out formally, is the
integral of the defect in the triangle inequality of `L` (`tripleGap`). Completeness follows
from monotone convergence. The file opens with the rules of `IsSortingLattice` for the exponent `2`,
which also serve for ultralimits.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.3.1, 2.3.7, Prop. 2.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace

/-! ### Sorting lattices of exponent two -/

namespace IsSortingLattice

variable {X X' : Type*} [MetricSpace X] [Lattice X] [IsSortingLattice X 2] [MetricSpace X']
  [Lattice X'] [IsSortingLattice X' 2] {x y z : X}

/-- In a chain `x ≤ y ≤ z` the squared distances from `y` to `x` and to `z` add up to at most the
squared distance of `x` and `z`, as in a Euclidean triangle with an angle of at least `π / 2` at
`y`. -/
theorem dist_sq_add_dist_sq_le (hxy : x ≤ y) (hyz : y ≤ z) :
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  simpa [hxy, hyz] using sort x z y y

/-- The distance from `y` to the meet is at most the distance from `x` to the join. -/
theorem dist_inf_le_dist_sup (x y : X) : dist (x ⊓ y) y ≤ dist x (x ⊔ y) := by
  simpa using dist_inf_le x (x ⊔ y) y y

/-- **Pythagoras' theorem** in a sorting lattice of exponent `2`. The squared distances from `x`
to `x ⊓ y` and to `x ⊔ y` add up to the squared distance of `x` and `y`. For random variables,
one of `X - min X Y` and `max X Y - X` is `|X - Y|` and the other is zero. -/
theorem dist_inf_sq_add_dist_sup_sq (x y : X) :
    dist (x ⊓ y) x ^ 2 + dist x (x ⊔ y) ^ 2 = dist x y ^ 2 := by
  refine le_antisymm (by simpa [dist_comm] using sort x x y x) ?_
  grw [← dist_inf_le_dist_sup]
  simpa [dist_comm] using sort x (x ⊓ y) (x ⊓ y) y

/-- A monotone 1-Lipschitz map between sorting lattices of exponent `2` that keeps the distance of
`x` and `y` commutes with their join and their meet. -/
theorem map_sup_and_inf {φ : X → X'} (mono : Monotone φ) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (kept : dist x y ≤ dist (φ x) (φ y)) : φ (x ⊔ y) = φ x ⊔ φ y ∧ φ (x ⊓ y) = φ x ⊓ φ y := by
  -- In the chain `m ≤ u ⊓ v ≤ u ≤ u ⊔ v ≤ M` the squares of the two middle links add up to
  -- `d(u, v)²`, and those of all four links to no more. So the outer links vanish.
  set u := φ x
  set v := φ y
  set m := φ (x ⊓ y)
  set M := φ (x ⊔ y)
  have middle : dist (u ⊓ v) u ^ 2 + dist u (u ⊔ v) ^ 2 = dist u v ^ 2 :=
    dist_inf_sq_add_dist_sup_sq u v
  have lower : dist m (u ⊓ v) ^ 2 + dist (u ⊓ v) u ^ 2 ≤ dist m u ^ 2 :=
    dist_sq_add_dist_sq_le (mono.map_inf_le x y) inf_le_left
  have upper : dist u (u ⊔ v) ^ 2 + dist (u ⊔ v) M ^ 2 ≤ dist u M ^ 2 :=
    dist_sq_add_dist_sq_le le_sup_left (mono.le_map_sup x y)
  have ends : dist m u ^ 2 + dist u M ^ 2 ≤ dist u v ^ 2 := by
    grw [hφ (x ⊓ y) x, hφ x (x ⊔ y), dist_inf_sq_add_dist_sup_sq, kept]
  rw [eq_comm]
  constructor <;> rw [← dist_eq_zero, ← sq_nonpos_iff] <;>
    linarith [sq_nonneg (dist (u ⊔ v) M), sq_nonneg (dist m (u ⊓ v))]

end IsSortingLattice

open IsSortingLattice

/-! ### An integral -/

open Real in
/-- The function `(|a| - R)⁺ exp (C - |a|)` has the integral `2 exp (C - R)` if `0 ≤ R`. -/
theorem Real.integral_posPart_mul_exp (C : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ a, (|a| - R)⁺ * exp (C - |a|) = 2 * exp (C - R) := by
  -- Fold the line at `0`, drop the part `a ≤ R` where the function vanishes, and shift by `R`.
  calc _ = 2 * ∫ a in Ioi R, (a - R)⁺ * exp (C - a) := by
        rw [integral_comp_abs (f := fun a => (a - R)⁺ * exp (C - a)),
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hR)
            fun a mem => by simp [notMem_Ioi.1 mem.2]]
    _ = 2 * ∫ t in Ioi 0, exp (C - R) * (exp (-t) * t ^ (2 - 1 : ℝ)) := by
        rw [← (measurePreserving_add_right _ R).setIntegral_preimage_emb
          (measurableEmbedding_addRight R), preimage_add_const_Ioi, sub_self]
        exact congrArg _ <| setIntegral_congr_fun measurableSet_Ioi fun t (pos : 0 < t) => by
          norm_num [pos.le, exp_sub, exp_add, exp_neg]
          ring
    _ = _ := by rw [integral_const_mul, ← Gamma_eq_integral two_pos, Gamma_two, mul_one]

/-- The function `(|a| - R)⁺ exp (C - |a|)` is integrable if `0 ≤ R`, as its integral is not
zero. -/
theorem Real.integrable_posPart_mul_exp (C : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable fun a => (|a| - R)⁺ * exp (C - |a|) :=
  .of_integral_ne_zero ((integral_posPart_mul_exp C hR).trans_ne (by positivity))

variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}

/-! ### Exponential tails -/

/-- A decreasing family has a finite second moment if its tail at `a` is at most `exp (C - |a|)` for
every `a`. The filtrations of the Gaussian model arise in this way. -/
theorem Antitone.integrable_mul_of_tails_le_exp (anti : Antitone s) {C : ℝ}
    (tails : ∀ a, tail s a ≤ Real.exp (C - |a|)) : Integrable fun a => |a| * tail s a :=
  anti.integrable_mul_tail (Real.integrable_posPart_mul_exp C le_rfl) 0
    fun a _ => by grw [tails, sub_zero, posPart_of_nonneg (abs_nonneg a)]

namespace RealFiltration

variable (x y z : RealFiltration L)

/-! ### The integrand -/

/-- The integrand of half the squared distance of `x` and `y`. At `q = (a, b)` it is the dimension
of `x_a` modulo `y_b` if `b < a`, and of `y_b` modulo `x_a` otherwise. If `x_a` and `y_b` are the
events `{X ≥ a}` and `{Y ≥ b}` for random variables `X` and `Y`, it is the probability that
`Y < b < a ≤ X` or `X < a ≤ b ≤ Y`; these `(a, b)` fill a triangle of area `(X - Y) ^ 2 / 2`. -/
noncomputable def levelGap (q : ℝ × ℝ) : ℝ :=
  if q.2 < q.1 then relVal (x.step q.1) (y.step q.2) else relVal (y.step q.2) (x.step q.1)

theorem levelGap_nonneg (q : ℝ × ℝ) : 0 ≤ levelGap x y q :=
  ite_nonneg (relVal_nonneg ..) (relVal_nonneg ..)

theorem stronglyMeasurable_levelGap : StronglyMeasurable (levelGap x y) := by
  -- The dimension of `S` modulo `T` is the distance from `S ⊓ T` to `S`.
  unfold levelGap
  simp only [relVal_eq_dist]
  exact .ite (by measurability) (by fun_prop) (by fun_prop)

/-- Let `x'` be the truncation of `x` to `[-R, R]`, the analogue of `max (min (X, R), -R)`. For
fixed `a` the integral over `b` of `levelGap x x'` is `(|a| - R)⁺` times the tail of `x` at `a`. -/
theorem integral_levelGap_truncate (R : ℝ≥0) (a : ℝ) :
    ∫ b, levelGap x (x.truncate R) (a, b) = (|a| - R)⁺ * tail x.step a := by
  -- The integrand is the tail at `a` if `a ≤ b ≤ -R` or `R < b < a`, and else zero.
  let I : Set ℝ := if a ≤ 0 then Icc a (-R) else Ioo R a
  have gap (b) : levelGap x (x.truncate R) (a, b) = I.indicator (fun _ => tail x.step a) b := by
    have nonneg := R.coe_nonneg
    rw [levelGap, step_truncate, tail_eq, Set.indicator]
    by_cases low : b ≤ -R
    · -- The step of the truncation is `⊤`: the gap is the codimension of `x_a` if `a ≤ b`.
      grind [relVal, inf_top_eq, top_inf_eq]
    by_cases middle : b ≤ R
    · -- The step is `x_b`: the step at the higher index lies below the other, so the gap is zero.
      grind [= relVal_of_le, x.antitone_step, Antitone]
    · -- The step is `⊥`: the gap is the dimension of `x_a` if `b < a`.
      grind [relVal, inf_bot_eq, bot_inf_eq, val_bot]
  have measurable : MeasurableSet I := .ite' (by simp) (by simp)
  have length : volume I = .ofReal (|a| - R) := by grind [Real.volume_Icc, Real.volume_Ioo]
  simp [gap, measurable, Measure.real, length, ENNReal.toReal_ofReal', posPart_def]

/-- The integrand of the squared distance is integrable, because the second moments are finite. -/
theorem integrable_levelGap : Integrable (levelGap x y) := by
  -- The dimension of `S` modulo `T` is at most the dimension of `S` and the codimension of `T`. So
  -- at `(a, b)` the integrand is at most the tail of `x` at `a` if `|b| < |a|`, that of `y` at `b`
  -- if `|a| < |b|`, and one of the two if `|a| = |b|`.
  let g (x : RealFiltration L) := {q : ℝ × ℝ | |q.2| ≤ |q.1|}.indicator fun q => tail x.step q.1
  have le (S T : L) : relVal S T ≤ val S ∧ relVal S T ≤ val (⊤ : L) - val T :=
    ⟨sub_le_self _ (val_nonneg _), by grw [relVal_eq_val_sup_sub, val_le_val_top (S ⊔ T)]⟩
  have bound : levelGap x y ≤ g x + g y ∘ Prod.swap := fun (a, b) => by
    grind [levelGap, tail_eq, tail_nonneg, Set.indicator, Pi.add_apply,
      le (x.step a) (y.step b), le (y.step b) (x.step a)]
  -- For fixed `a` the first bound has the integral `2 |a|` times the tail of `x` at `a`.
  have integrable (x) : Integrable (g x) := by
    have line (a b) : g x (a, b) = (Icc (-|a|) |a|).indicator (fun _ => tail x.step a) b := by
      simp [g, Set.indicator, abs_le]
    have measurable : AEStronglyMeasurable (g x) :=
      x.integrable_tail.1.comp_fst.indicator (by measurability)
    refine (integrable_prod_iff measurable).2
      ⟨.of_forall fun a => by simp [line, integrable_indicator_iff], ?_⟩
    simpa [line, norm_indicator_eq_indicator_norm, add_mul, abs_of_nonneg (tail_nonneg _)] using
      x.integrable_mul.fun_add x.integrable_mul
  exact ((integrable x).add (integrable y).swap).mono_nonneg
    (stronglyMeasurable_levelGap ..).aestronglyMeasurable (.of_forall (levelGap_nonneg x y))
    (.of_forall bound)

/-! ### The distance -/

/-- The distance of two filtrations is the square root of twice the integral of `levelGap` over the
plane. It imitates the `L²` distance of random variables. -/
@[irreducible] noncomputable instance : Dist (RealFiltration L) :=
  ⟨fun x y => √(2 * ∫ q, levelGap x y q)⟩

unseal instDist

protected theorem dist_nonneg : 0 ≤ dist x y := Real.sqrt_nonneg _

protected theorem dist_comm : dist x y = dist y x := by
  -- Off the diagonal, `levelGap x y (b, a) = levelGap y x (a, b)`.
  have off : ∀ᵐ q : ℝ × ℝ, q.2 ≠ q.1 :=
    (Measure.ae_prod_iff_ae_ae (by measurability)).2 (.of_forall fun a => Measure.ae_ne _ a)
  have swap : ∫ q, levelGap x y q = ∫ q, levelGap y x q := (integral_prod_swap _).symm.trans
    (integral_congr_ae (off.mono fun q ne => by grind [levelGap]))
  exact congr(√(2 * $swap))

/-- The squared distance is twice the integral of `levelGap` over the plane. -/
theorem dist_sq_eq_integral : dist x y ^ 2 = 2 * ∫ q, levelGap x y q :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg (levelGap_nonneg x y)))

protected theorem dist_self : dist x x = 0 := by
  have gap (q) : levelGap x x q = 0 := by
    grind [levelGap, = relVal_of_le, x.antitone_step, Antitone]
  simpa [gap] using x.dist_sq_eq_integral x

/-- The squared distance from `x` to its truncation to `[-R, R]` (the analogue of
`max (min (X, R), -R)`) is twice the integral of `(|a| - R)⁺` times the tail of `x` at `a`. -/
theorem dist_truncate_sq_eq_integral (R : ℝ≥0) :
    dist x (x.truncate R) ^ 2 = 2 * ∫ a : ℝ, (|a| - R)⁺ * tail x.step a := by
  simp only [dist_sq_eq_integral, ← integral_levelGap_truncate]
  exact congrArg _ (integral_prod _ (integrable_levelGap ..))

/-- The squared distance from `x` to the zero filtration is twice the integral of `|a|` times the
tail at `a`. This is the analogue of the layer-cake formula for `E X ^ 2`. -/
theorem dist_zero_sq_eq_integral : dist x 0 ^ 2 = 2 * ∫ a, |a| * tail x.step a := by
  simpa [truncate_zero] using x.dist_truncate_sq_eq_integral 0

/-- **Exponential tails bound the error of truncation.** If the tail of `x` at each `a` is at most
`exp (C - |a|)`, its squared distance from its truncation to `[-R, R]` is at most
`4 exp (C - R)`. -/
theorem dist_truncate_sq_le {C : ℝ} (tails : ∀ a, tail x.step a ≤ Real.exp (C - |a|)) (R : ℝ≥0) :
    dist x (x.truncate R) ^ 2 ≤ 4 * Real.exp (C - R) := by
  have le : ∫ a : ℝ, (|a| - R)⁺ * tail x.step a ≤ ∫ a : ℝ, (|a| - R)⁺ * Real.exp (C - |a|) :=
    integral_mono_of_nonneg (.of_forall fun a => mul_nonneg (posPart_nonneg _) (tail_nonneg a))
      (Real.integrable_posPart_mul_exp C R.coe_nonneg)
      (.of_forall fun a => mul_le_mul_of_nonneg_left (tails a) (posPart_nonneg _))
  linarith [x.dist_truncate_sq_eq_integral R, Real.integral_posPart_mul_exp C R.coe_nonneg]

/-! ### The law of cosines -/

/-- The polarisation identity `2 ⟪x, y⟫ = d(x, 0)² + d(0, y)² - d(x, y)²`, before integrating over
the index `a` of `x`: the left side integrates to `⟪x, y⟫` (`inner_eq_lovasz`), and each `levelGap`
integrates over the plane to half a squared distance. -/
theorem inner_indicator_sub_eq_integral_levelGap (a : ℝ) :
    ⟪indicator (x.step a), y⟫ - ⟪indicator (step 0 a), y⟫ =
      ∫ b, (levelGap x 0 + levelGap 0 y - levelGap x y) (a, b) := by
  -- The product `⟪1_S, y⟫` is the integral of `f S b` over `b`.
  let f (S : L) (b : ℝ) := val (S ⊓ y.step b) - val (S ⊓ step 0 b)
  have gaps (b) :
      (levelGap x 0 + levelGap 0 y - levelGap x y) (a, b) = f (x.step a) b - f (step 0 a) b := by
    -- A gap is the dimension of the step at the higher index, less that of the meet of both steps.
    simp only [f, levelGap, relVal, step_zero, Pi.add_apply, Pi.sub_apply]
    grind [inf_top_eq, inf_bot_eq, val_bot, inf_comm]
  simp only [gaps, f, integral_sub, integrable_val_inf_sub, inner_indicator_eq_lovasz_val_inf,
    lovasz]

/-- The integral that gives `⟪x, y⟫` as a Lovász extension (`inner_eq_lovasz`) converges. -/
theorem integrable_inner_indicator_sub :
    Integrable fun a => ⟪indicator (x.step a), y⟫ - ⟪indicator (step 0 a), y⟫ := by
  simp only [inner_indicator_sub_eq_integral_levelGap]
  exact (((x.integrable_levelGap 0).add (integrable_levelGap 0 y)).sub
    (x.integrable_levelGap y)).integral_prod_left

/-- **The law of cosines** for filtrations, as a polarisation identity; by Fubini's theorem. -/
protected theorem inner_def : ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2 := by
  rw [y.dist_comm 0]
  simp only [inner_eq_lovasz x, lovasz, inner_indicator_sub_eq_integral_levelGap]
  rw [← integral_prod] <;>
    simp only [← Measure.volume_eq_prod, dist_sq_eq_integral, integral_sub', integral_add',
      Integrable.add, Integrable.sub, integrable_levelGap]
  ring

/-- The inner product of filtrations is symmetric. -/
protected theorem inner_comm : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [RealFiltration.inner_def, RealFiltration.dist_comm, add_comm]

protected theorem inner_smul_right (t : ℝ≥0) : ⟪x, t • y⟫ = t * ⟪x, y⟫ := by
  rw [x.inner_comm, y.inner_smul_left, x.inner_comm]

/-- Translating `x` by `c` adds `c` times the mean of `y` to `⟪x, y⟫`. -/
theorem shift_inner (c : ℝ) : ⟪x.shift c, y⟫ = ⟪x, y⟫ + c * y.mean := by
  simpa only [← inner_eq_lovasz, inner_indicator_top, inner_indicator_bot, sub_zero] using
    lovasz_shift (⟪indicator ·, y⟫) (x.integrable_inner_indicator_sub y) c

/-- Translating `y` by `c` adds `c` times the mean of `x` to `⟪x, y⟫`. -/
theorem inner_shift (c : ℝ) : ⟪x, y.shift c⟫ = ⟪x, y⟫ + c * x.mean := by
  simp only [x.inner_comm, shift_inner]

/-! ### Three filtrations -/

/-- The expression `‖x + y - z‖²`, multiplied out formally, like `E (X + Y - Z) ^ 2`. It measures
how far `z` is from being the sum of `x` and `y`. -/
noncomputable def normSqAddSub : ℝ := ⟪x, x⟫ + ⟪y, y⟫ + ⟪z, z⟫ + 2 * (⟪x, y⟫ - ⟪z, x⟫ - ⟪z, y⟫)

/-- The defect in the triangle inequality for the steps `x_a`, `z_{a + b}`, `y_b`, at `q = (a, b)`.
For random variables it is twice the probability that `X < a`, `Y < b`, `a + b ≤ Z` or `a ≤ X`,
`b ≤ Y`, `Z < a + b`; these `(a, b)` fill a triangle of area `(X + Y - Z) ^ 2 / 2`. -/
noncomputable def tripleGap (q : ℝ × ℝ) : ℝ :=
  dist (x.step q.1) (z.step (q.1 + q.2)) + dist (z.step (q.1 + q.2)) (y.step q.2) -
    dist (x.step q.1) (y.step q.2)

/-- The identity `‖x + y - z‖² = (‖x‖² + ‖y‖² - ‖x - y‖²) + ‖z - x‖² + ‖z - y‖² - ‖z‖²` for the
integrands, after two shears of the plane. -/
theorem tripleGap_eq : tripleGap x y z = (2 : ℝ) • (levelGap x 0 + levelGap 0 y - levelGap x y +
    (levelGap z x ∘ fun q => (q.1 + q.2, q.1)) + (levelGap z y ∘ fun q => (q.1 + q.2, q.2)) -
    levelGap z 0 ∘ fun q => (q.1 + q.2, q.2)) := by
  -- On the left, write each distance as `val S + val T - 2 val (S ⊓ T)`: the dimensions of `x_a`
  -- and `y_b` cancel. On the right, a gap is the dimension of the step at the higher index, less
  -- that of the meet of both steps. The meets of `x_a`, `y_b`, `z_{a + b}` in pairs are the same on
  -- both sides. A meet with a step of `0` is the other step or `⊥`, and these terms leave only
  -- `val z_{a + b}`.
  ext ⟨a, b⟩
  simp only [tripleGap, dist_eq_val_add_sub, levelGap, relVal, step_zero, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  grind [inf_top_eq, inf_bot_eq, val_bot, inf_comm]

/-- The expansion of `‖x + y - z‖²` is the integral of `tripleGap x y z` over the plane. -/
theorem integrable_and_integral_tripleGap :
    Integrable (tripleGap x y z) ∧ normSqAddSub x y z = ∫ q, tripleGap x y z q := by
  have expansion : normSqAddSub x y z = dist x 0 ^ 2 + dist 0 y ^ 2 - dist x y ^ 2 +
      dist z x ^ 2 + dist z y ^ 2 - dist z 0 ^ 2 := by
    simp only [normSqAddSub, RealFiltration.inner_def, RealFiltration.dist_self,
      RealFiltration.dist_comm 0]
    ring
  -- The shears `(a, b) ↦ (a + b, a)` and `(a, b) ↦ (a + b, b)` preserve the measure, so integrals.
  have shear {φ : ℝ × ℝ → ℝ × ℝ} (hφ : MeasurePreserving φ) (u) :
      Integrable (levelGap z u ∘ φ) ∧ ∫ q, (levelGap z u ∘ φ) q = ∫ q, levelGap z u q :=
    have gap := integrable_levelGap z u
    ⟨hφ.integrable_comp_of_integrable gap, hφ.hasLaw.integral_comp gap.1⟩
  have first := shear (φ := fun q => (q.1 + q.2, q.1))
    (Measure.measurePreserving_swap.comp (measurePreserving_prod_add ..))
  have second := shear (φ := fun q => (q.1 + q.2, q.2)) (measurePreserving_add_prod ..)
  -- Each of the six gaps in `tripleGap_eq` is integrable; integrate term by term.
  let I (u v : RealFiltration L) := ∫ q, levelGap u v q
  have termwise : Integrable (tripleGap x y z) ∧
      ∫ q, tripleGap x y z q = 2 * (I x 0 + I 0 y - I x y + I z x + I z y - I z 0) := by
    simp (maxDischargeDepth := 6) only [tripleGap_eq, integral_add', integral_sub', Pi.smul_apply,
      smul_eq_mul, integral_const_mul, Integrable.smul, Integrable.add, Integrable.sub,
      integrable_levelGap, first, second, I, and_self]
  -- Twice the integral of a gap is the matching squared distance.
  simp only [expansion, dist_sq_eq_integral, I, termwise, true_and]
  ring

theorem normSqAddSub_nonneg : 0 ≤ normSqAddSub x y z := by
  rw [(integrable_and_integral_tripleGap ..).2]
  exact integral_nonneg fun _ => sub_nonneg.2 (dist_triangle ..)

/-- The distance of filtrations obeys the triangle inequality. -/
noncomputable instance : PseudoMetricSpace (RealFiltration L) where
  dist_self := RealFiltration.dist_self
  dist_comm := RealFiltration.dist_comm
  dist_triangle x y z := by
    -- As for Cauchy–Schwarz: the expansion of `‖t (x - y) - (y - z)‖²` is nonnegative for all `t`.
    have cauchySchwarz : (dist x z ^ 2 - dist x y ^ 2 - dist y z ^ 2) / 2 ≤ dist x y * dist y z :=
      Real.le_mul_of_forall_two_mul_le_sq_add_sq (x.dist_nonneg y) (y.dist_nonneg z) fun t => by
        have expansion := normSqAddSub_nonneg (t • x) z ((t + 1) • y)
        simp only [normSqAddSub, RealFiltration.inner_smul_left, RealFiltration.inner_smul_right,
          y.inner_comm x, NNReal.coe_add, NNReal.coe_one] at expansion
        simp only [RealFiltration.inner_def, RealFiltration.dist_self] at expansion
        linarith
    exact le_of_sq_le_sq (by linarith) (add_nonneg (x.dist_nonneg y) (y.dist_nonneg z))

/-- Replacing pairs of filtrations by their meets and joins does not increase the sum of the squared
distances between two pairs. This is the integral of the same inequality for the dimensions of steps
modulo steps. -/
instance : IsSortingLattice (RealFiltration L) 2 where
  sort x x' y y' := by
    have gaps (q) : levelGap (x ⊓ y) (x' ⊓ y') q + levelGap (x ⊔ y) (x' ⊔ y') q ≤
        levelGap x x' q + levelGap y y' q := by
      simp only [levelGap]
      split_ifs <;> exact relVal_inf_add_relVal_sup_le ..
    simp only [dist_sq_eq_integral, ← mul_add, ← integral_add, integrable_levelGap]
    grw [integral_mono _ _ gaps] <;> exact (integrable_levelGap ..).add (integrable_levelGap ..)

variable {x y} in
/-- Applying a monotone `1`-Lipschitz map that preserves `⊥` and `⊤` to the steps does not increase
distances. -/
theorem dist_mapLipschitz_le {L' : Type*} [CompleteMetricLattice L'] {f : BoundedOrderHom L L'}
    (lipschitz : LipschitzWith 1 f) :
    dist (x.mapLipschitz f lipschitz) (y.mapLipschitz f lipschitz) ≤ dist x y := by
  -- The dimension of `S` modulo `T` is the distance from `S ⊓ T` to `S`, so it does not grow.
  have mono := OrderHomClass.mono f
  have le (S T) := calc relVal (f S) (f T)
    _ ≤ relVal (f S) (f (S ⊓ T)) := relVal_mono le_rfl (mono inf_le_right)
    _ ≤ relVal S T := by simpa [relVal_eq_dist, mono inf_le_left] using lipschitz.dist_le_mul _ S
  have gaps (q) :
      levelGap (x.mapLipschitz f lipschitz) (y.mapLipschitz f lipschitz) q ≤ levelGap x y q := by
    simp only [levelGap]
    split_ifs <;> exact le ..
  grw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_integral, dist_sq_eq_integral,
    integral_mono (integrable_levelGap ..) (integrable_levelGap ..) gaps]

/-- The mean `⟪1_⊤, ·⟫` is continuous, by the polarisation identity. -/
@[fun_prop] theorem continuous_mean : Continuous fun x : RealFiltration L => x.mean := by
  simp only [← inner_indicator_top, RealFiltration.inner_def]
  fun_prop

/-- **Filtrations form a metric space.** -/
noncomputable instance : MetricSpace (RealFiltration L) where
  eq_of_dist_eq_zero {x y} zero := by
    have continuous : Continuous fun z => (x ⊔ z).mean - (x ⊓ z).mean := by fun_prop
    -- This continuous difference vanishes at `x`, hence at `y`. So the meet and the join are equal.
    have means : (x ⊔ y).mean ≤ (x ⊓ y).mean := by
      simpa using ((Metric.inseparable_iff.2 zero).map continuous).eq.ge
    exact inf_eq_sup.1 (eq_of_le_of_mean_le inf_le_sup means)

/-! ### Convergence -/

variable {x y} in
/-- **Dominated convergence.** Filtrations `w i` converge to `x` if at almost all indices their
steps converge to the step of `x` and lie between the meet and the join of the steps of `y` and
`x`. -/
theorem tendsto_of_tendsto_step {w : ℕ → RealFiltration L}
    (lim : ∀ᵐ a, Tendsto (w · |>.step a) atTop (𝓝 (x.step a)))
    (between : ∀ᵐ a, ∀ i, (w i).step a ∈ uIcc (y.step a) (x.step a)) : Tendsto w atTop (𝓝 x) := by
  have bound (i) : ∀ᵐ q, ‖levelGap (w i) x q‖ ≤ levelGap y x q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae between] with (a, b) between
    rw [Real.norm_of_nonneg (levelGap_nonneg ..), levelGap, levelGap]
    split_ifs with lt
    · exact relVal_le_of_le_sup (by grw [(between i).2, x.antitone_step lt.le])
    · exact relVal_le_of_inf_le
        (by grw [← (between i).1, x.antitone_step (not_lt.1 lt), inf_comm])
  have gaps : ∀ᵐ q, Tendsto (fun i => levelGap (w i) x q) atTop (𝓝 (levelGap x x q)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae lim] with q lim
    simp only [levelGap, relVal_eq_dist]
    split_ifs
    · exact (lim.inf_nhds tendsto_const_nhds).dist lim
    · exact (tendsto_const_nhds.inf_nhds lim).dist tendsto_const_nhds
  have integrals := tendsto_integral_of_dominated_convergence _
    (fun _ => (integrable_levelGap ..).1) (integrable_levelGap ..) bound gaps
  -- The distance is the square root of twice the integral of `levelGap`.
  rw [tendsto_iff_dist_tendsto_zero, ← dist_self x]
  exact (integrals.const_mul 2).sqrt

/-- The truncations of `x` to `[-R, R]` converge to `x` as the integer `R` tends to infinity. -/
theorem tendsto_truncate : Tendsto (fun R : ℕ => x.truncate R) atTop (𝓝 x) := by
  have late (a : ℝ) : ∀ᶠ R : ℕ in atTop, x.step a = (x.truncate R).step a :=
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|).mono fun R lt => by
      grind [step_truncate, NNReal.coe_natCast]
  have between (a) (R : ℕ) : (x.truncate R).step a ∈ uIcc (step 0 a) (x.step a) := by
    -- It is one of the two steps.
    grind [step_truncate, step_zero, left_mem_uIcc, right_mem_uIcc, (R : ℝ≥0).coe_nonneg]
  exact tendsto_of_tendsto_step (.of_forall fun a => tendsto_const_nhds.congr' (late a))
    (.of_forall between)

/-- **Monotone convergence.** An increasing or decreasing sequence of filtrations that is bounded
for the distance converges. -/
theorem exists_tendsto_of_monotone_or_antitone {w : ℕ → RealFiltration L}
    (mono : Monotone w ∨ Antitone w) (bounded : Bornology.IsBounded (range w)) :
    ∃ z, Tendsto w atTop (𝓝 z) := by
  -- At each index the steps converge, and lie between the first one and the limit.
  have steps (a) : ∃ S, Tendsto (w · |>.step a) atTop (𝓝 S) ∧
      ∀ n, (w n).step a ∈ uIcc ((w 0).step a) S := by
    obtain mono | anti := mono
    · exact ⟨_, tendsto_atTop_iSup fun _ _ le => mono le a,
        fun n => mem_uIcc_of_le (mono n.zero_le a) (le_iSup (w · |>.step a) n)⟩
    · exact ⟨_, tendsto_atTop_iInf fun _ _ le => anti le a,
        fun n => mem_uIcc_of_ge (iInf_le (w · |>.step a) n) (anti n.zero_le a)⟩
  choose s lim between using steps
  -- The left limits `t` of the limit `s` are left-continuous and agree with `s` almost everywhere.
  have anti : Antitone s :=
    fun a b le => le_of_tendsto_of_tendsto' (lim b) (lim a) fun n => (w n).antitone_step le
  let t (a : ℝ) := ⨅ b ∈ Iio a, s b
  have anti_t : Antitone t := fun _ _ le => biInf_mono (Iio_subset_Iio le)
  have left (a) : ContinuousWithinAt t (Iio a) a :=
    anti_t.continuousWithinAt_Iio_of_iInf_le <| le_iInf₂ fun c (lt : c < a) =>
      have ⟨b, low, high⟩ := exists_between lt
      iInf₂_le_of_le b high (iInf₂_le c low)
  have agree : ∀ᵐ a, s a = t a := by
    filter_upwards [anti.countable_not_continuousAt_of_val.ae_notMem volume] with a continuous
    exact tendsto_nhds_unique (not_not.1 continuous).continuousWithinAt (anti.tendsto_nhdsLT_iInf a)
  -- By Fatou's lemma `t` has a finite second moment.
  obtain ⟨C, le⟩ := bounded.subset_closedBall 0
  have moments (n) : ∫⁻ a, ‖|a| * tail (w n).step a‖ₑ ≤ .ofReal (C ^ 2 / 2) := by
    grw [← ofReal_integral_norm_eq_lintegral_eNorm (w n).integrable_mul,
      ← Metric.mem_closedBall.1 (le (mem_range_self n)), dist_zero_sq_eq_integral]
    simp [abs_of_nonneg (tail_nonneg _)]
  have steps : ∀ᵐ a, Tendsto (w · |>.step a) atTop (𝓝 (t a)) := agree.mono fun a eq => eq ▸ lim a
  have tails : ∀ᵐ a, Tendsto (fun n => |a| * tail (w n).step a) atTop (𝓝 (|a| * tail t a)) :=
    steps.mono fun a lim => (lim.dist tendsto_const_nhds).const_mul _
  have moment := integrable_of_tendsto tails (w · |>.integrable_mul.1) <|
    ne_top_of_le_ne_top (by simp) (liminf_le_of_frequently_le' (.of_forall moments))
  let z : RealFiltration L := ⟨t, anti_t, left, moment⟩
  exact ⟨z, tendsto_of_tendsto_step steps (agree.mono fun a (eq : _ = z.step a) => eq ▸ between a)⟩

/-- **The metric space of filtrations is complete.** -/
instance : CompleteSpace (RealFiltration L) :=
  completeSpace_of_monotone_or_antitone fun mono cauchy =>
    exists_tendsto_of_monotone_or_antitone mono cauchy.isBounded_range

end RealFiltration

end

/- Original module Lib.ValuedLattice.RealFiltration.Sum -/
@[expose] public section

/-!
# The sum of two filtrations

This is the main file of the folder: filtrations have a sum `∔` and form a CAT(0) cone, in which the
proof computes from step 3 of the overview on, much as in a Hilbert space. A filtration `x` of a
complete metric lattice `L` is a decreasing left-continuous family of steps `x_a ∈ L` with finite
second moment, like the events `{X ≥ a}` of a random variable. Joins, meets and order are stepwise,
like `max`, `min` and `≤`; `x.shift c` is like `X + c`, and `const c` like a constant. In a lattice,
`uIcc S T` is the interval `[S ⊓ T, S ⊔ T]`.

For two flags, `∔` adds the jumps in a common adapted basis. In general `x ∔ y` is the only
filtration `z` with `x_a ⊓ y_b ≤ z_{a + b} ≤ x_a ⊔ y_b` (`eq_coneAdd_of_step_mem_uIcc`), and means
add (`mean_coneAdd`). The main result is the instance `CatZeroCone`. The idea is that of least
squares: the expression `‖x + y - z‖²`, multiplied out formally (`normSqAddSub`), is nonnegative and
vanishes at `z = x ∔ y`. Varying `x` and `y` to first order gives the mean of the sum and an upper
bound for its norm. The inequality `⟪w, x⟫ + ⟪w, y⟫ ≤ ⟪w, x ∔ y⟫` is one between means if `w` is an
indicator `1_S`: those of the filtrations induced on `S` (`restrict`); equality gives a distributive
law for steps (`inf_step_coneAdd_le`). In general integrate over the steps of `w`.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.3, 2.2.9, 2.3.5, 2.3.7.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace CatZeroCone

variable {L : Type*} [CompleteMetricLattice L]

namespace RealFiltration

variable {x y z x' y' : RealFiltration L}

/-- The meet `W` of the joins `x_t ⊔ y_s` with `t + s = a + b` contains `(x_a ⊔ W) ⊓ y_b`. -/
theorem sup_inf_le_iInf_sup (x y : RealFiltration L) (a b : ℝ) :
    let W := ⨅ t, x.step t ⊔ y.step (a + b - t)
    (x.step a ⊔ W) ⊓ y.step b ≤ W := le_iInf fun t => by
  obtain le | le := le_total t a
  · exact inf_le_of_left_le (sup_le (le_sup_of_le_left (x.antitone_step le)) (iInf_le _ t))
  · exact inf_le_of_right_le (le_sup_of_le_right (y.antitone_step (by linarith)))

/-- The meet of the joins `x_t ⊔ y_s` with `t + s = a + b` lies between the meet and the join of
`x_a` and `y_b`. -/
theorem iInf_sup_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    ⨅ t, x.step t ⊔ y.step (a + b - t) ∈ uIcc (x.step a) (y.step b) :=
  ⟨(inf_le_inf_right _ le_sup_left).trans (sup_inf_le_iInf_sup ..), iInf_le_of_le a (by simp)⟩

/-- The sum `x ∔ y` is the filtration whose step at `c` is the meet of the `x_a ⊔ y_b` with
`a + b = c`. It is not associative in general. -/
@[irreducible] noncomputable instance : ConeAdd (RealFiltration L) where
  coneAdd x y :=
    have anti : Antitone fun c => ⨅ a, x.step a ⊔ y.step (c - a) :=
      fun _ _ le => iInf_mono fun a => sup_le_sup_left ((y.shift a).antitone_step le) _
    { step c := ⨅ a, x.step a ⊔ y.step (c - a)
      antitone_step := anti
      continuousWithinAt_step c := by
        -- The meet of the earlier steps lies below `x_a ⊔ y_{b - a}` for all `b < c`. Let `b → c`.
        refine anti.continuousWithinAt_Iio_of_iInf_le (le_iInf fun a => ?_)
        exact ge_of_tendsto (tendsto_const_nhds.sup_nhds ((y.shift a).continuousWithinAt_step c))
          (eventually_nhdsWithin_of_forall fun b lt => iInf₂_le_of_le b lt (iInf_le _ a))
      integrable_mul := by
        -- The sum lies between the meet and the join of `2 x` and `2 y`.
        refine anti.integrable_mul_of_mem_uIcc ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) fun c => ?_
        simpa only [add_halves, step_smul two_ne_zero] using!
          iInf_sup_mem_uIcc x y (c / 2) (c / 2) }

unseal instConeAdd

/-- The two inclusions `x_a ⊓ y_b ≤ (x ∔ y)_{a + b} ≤ x_a ⊔ y_b`, which characterise the sum
(`eq_coneAdd_of_step_mem_uIcc`). -/
theorem step_coneAdd_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    (x ∔ y).step (a + b) ∈ uIcc (x.step a) (y.step b) :=
  iInf_sup_mem_uIcc x y a b

/-- The analogue of: if `X ≥ a` and `Y ≥ b`, then `X + Y ≥ a + b`. -/
theorem step_inf_step_le_step_coneAdd (x y : RealFiltration L) (a b : ℝ) :
    x.step a ⊓ y.step b ≤ (x ∔ y).step (a + b) :=
  (step_coneAdd_mem_uIcc ..).1

/-- The analogue of: if `X + Y ≥ a + b`, then `X ≥ a` or `Y ≥ b`. -/
theorem step_coneAdd_le_sup (x y : RealFiltration L) (a b : ℝ) :
    (x ∔ y).step (a + b) ≤ x.step a ⊔ y.step b :=
  (step_coneAdd_mem_uIcc ..).2

/-- Upper bounds add: where `x < a` and `y < b`, the sum is below any `c ≥ a + b`. As for events,
"where `x < a`" means modulo an element `J` above the step `{x ≥ a}`. -/
theorem step_coneAdd_le {J : L} {a b c : ℝ} (hx : x.step a ≤ J) (hy : y.step b ≤ J)
    (le : a + b ≤ c) : (x ∔ y).step c ≤ J :=
  ((x ∔ y).antitone_step le).trans ((step_coneAdd_le_sup ..).trans (sup_le hx hy))

/-- The sum is the greatest filtration `z` with `z_{a + b} ≤ x_a ⊔ y_b` for all `a`, `b`. -/
theorem le_coneAdd (h : ∀ a b, z.step (a + b) ≤ x.step a ⊔ y.step b) : z ≤ x ∔ y :=
  fun c => le_iInf fun a => by simpa using! h a (c - a)

/-- Let `f` keep joins. If it maps the steps of `x`, `y` into those of `u`, `v`, then it maps the
steps of `x ∔ y` into those of `u ∔ v`. -/
theorem map_step_coneAdd_le {L' : Type*} [CompleteMetricLattice L'] {f : L → L'}
    (map_sup : ∀ S T, f (S ⊔ T) = f S ⊔ f T) {u v : RealFiltration L'}
    (hx : ∀ a, f (x.step a) ≤ u.step a) (hy : ∀ a, f (y.step a) ≤ v.step a) (c : ℝ) :
    f ((x ∔ y).step c) ≤ (u ∔ v).step c :=
  le_iInf fun a => calc f ((x ∔ y).step c)
    _ ≤ f (x.step a ⊔ y.step (c - a)) := Monotone.of_map_sup map_sup (iInf_le _ a)
    _ = f (x.step a) ⊔ f (y.step (c - a)) := map_sup ..
    _ ≤ u.step a ⊔ v.step (c - a) := sup_le_sup (hx a) (hy _)

/-- The sum is monotone in both terms. -/
theorem coneAdd_mono (hx : x ≤ x') (hy : y ≤ y') : x ∔ y ≤ x' ∔ y' :=
  map_step_coneAdd_le (f := id) (fun _ _ => rfl) hx hy

/-! ### The sum as a least-squares solution

The expansion `normSqAddSub x y z ≥ 0` of `‖x + y - z‖²` vanishes at the sum. The mean of the sum
and a bound for its norm follow by varying `x` and `y` to first order. -/

/-- The expansion of `‖x + y - z‖²` vanishes at the sum `z = x ∔ y`. -/
theorem normSqAddSub_coneAdd (x y : RealFiltration L) : normSqAddSub x y (x ∔ y) = 0 := by
  have gap (q) : tripleGap x y (x ∔ y) q = 0 :=
    sub_eq_zero.2 (dist_add_dist_eq (sup_inf_le_iInf_sup ..) (step_coneAdd_le_sup ..))
  simp [integrable_and_integral_tripleGap, gap]

/-- Translating `x` by `c` changes the expansion of `‖x + y - z‖²` as for random variables. -/
theorem normSqAddSub_shift (x y z : RealFiltration L) (c : ℝ) :
    normSqAddSub (x.shift c) y z =
      normSqAddSub x y z + 2 * c * (x.mean + y.mean - z.mean) + c ^ 2 * val (⊤ : L) := by
  simp only [normSqAddSub, shift_inner, inner_shift, mean_shift]
  ring

/-- **The mean is additive.** -/
theorem mean_coneAdd (x y : RealFiltration L) : (x ∔ y).mean = x.mean + y.mean := by
  -- The expansion of `‖x + y - (x ∔ y)‖²` is zero, and no translation of `x` lowers it. So this
  -- quadratic function of the shift `t` has no linear term.
  have nonneg (t : ℝ) :
      0 ≤ val (⊤ : L) * (t * t) + 2 * (x.mean + y.mean - (x ∔ y).mean) * t + 0 := by
    linarith [normSqAddSub_nonneg (x.shift t) y (x ∔ y), normSqAddSub_shift x y (x ∔ y) t,
      normSqAddSub_coneAdd x y]
  simpa [discrim, sub_eq_zero, eq_comm (a := (x ∔ y).mean)] using discrim_le_zero nonneg

/-- The squared norm of `x ∔ y` is at most the expansion of `‖x + y‖²`. -/
protected theorem inner_coneAdd_self_le (x y : RealFiltration L) :
    ⟪x ∔ y, x ∔ y⟫ ≤ ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫ := by
  set s := x ∔ y
  set N := ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫
  refine sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := 2 * N) fun t => ?_)
  -- Multiplying `x` and `y` by `t + 1` does not lower the expansion of `‖x + y - s‖²`, which is
  -- zero.
  have grown : normSqAddSub ((t + 1) • x) ((t + 1) • y) s =
      (t + 1) * normSqAddSub x y s + t * (N - ⟪s, s⟫) + t ^ 2 * N := by
    simp only [N, normSqAddSub, RealFiltration.inner_smul_left, RealFiltration.inner_smul_right,
      NNReal.coe_add, NNReal.coe_one]
    ring
  rw [normSqAddSub_coneAdd] at grown
  linarith [normSqAddSub_nonneg ((t + 1) • x) ((t + 1) • y) s]

/-! ### Superadditivity -/

/-- The filtration `S ⊓ x_a` that `x` induces on `S`, as a flag of a space induces one on a
subspace. -/
noncomputable def restrict (x : RealFiltration L) (S : L) : RealFiltration (Iic S) :=
  x.mapLipschitz
    { toFun T := ⟨S ⊓ T, inf_le_left⟩
      monotone' _ _ le := inf_le_inf_left S le
      map_top' := Subtype.ext (inf_top_eq S)
      map_bot' := Subtype.ext (inf_bot_eq S) }
    ((lipschitzWith_inf S).subtype_mk _)

/-- The mean of the filtration that `x` induces on `S` is `⟪1_S, x⟫`. -/
theorem mean_restrict (x : RealFiltration L) (S : L) : (x.restrict S).mean = ⟪indicator S, x⟫ :=
  (lovasz_mapLipschitz val x).trans (inner_indicator_eq_lovasz_val_inf x S).symm

/-- The sum of the filtrations that `x` and `y` induce on `S` lies below the filtration that `x ∔ y`
induces. For three lines `S`, `T`, `U` in a plane, `1_T` and `1_U` induce `0`, but `1_T ∔ 1_U = 1_⊤`
does not. -/
theorem restrict_coneAdd_restrict_le (x y : RealFiltration L) (S : L) :
    x.restrict S ∔ y.restrict S ≤ (x ∔ y).restrict S := fun c =>
  -- Its steps lie below `S`, and the inclusion of the elements below `S` keeps joins.
  le_inf (step _ c : Iic S).2 <| map_step_coneAdd_le (fun _ _ => rfl)
    (fun _ => inf_le_right) (fun _ => inf_le_right) c

/-- Let `δ z = ⟪z, x ∔ y⟫ - (⟪z, x⟫ + ⟪z, y⟫)` be the failure of `⟪z, ·⟫` to be additive on the sum
of `x` and `y`. Then `δ` at the indicator of the step `z_a` is integrable in `a`, with the integral
`δ z`. This reduces superadditivity, and its case of equality, to indicators. -/
theorem integrable_and_inner_coneAdd_sub (x y z : RealFiltration L) :
    let δ (w : RealFiltration L) := ⟪w, x ∔ y⟫ - (⟪w, x⟫ + ⟪w, y⟫)
    Integrable (fun a => δ (indicator (z.step a))) ∧ δ z = ∫ a, δ (indicator (z.step a)) := by
  -- Each `⟪z, u⟫` is the integral of a function `f u` of the level.
  intro δ
  let f (u : RealFiltration L) (a : ℝ) := ⟪indicator (z.step a), u⟫ - ⟪indicator (step 0 a), u⟫
  have integrable (u) : Integrable (f u) := integrable_inner_indicator_sub z u
  have integral (u) : ⟪z, u⟫ = ∫ a, f u a := inner_eq_lovasz z u
  -- The terms for the steps `⊤` and `⊥` of the zero filtration cancel, since means add.
  have cancel (a) : δ (indicator (step 0 a)) = 0 := by
    rw [step_zero]
    split_ifs <;> simp [δ, inner_indicator_top, inner_indicator_bot, mean_coneAdd]
  have layers (a) : δ (indicator (z.step a)) = f (x ∔ y) a - (f x a + f y a) := by
    linear_combination cancel a
  have sum : Integrable fun a => f x a + f y a := (integrable x).add (integrable y)
  rw [funext layers, integral_sub (integrable _) sum, integral_add (integrable x) (integrable y)]
  exact ⟨(integrable _).sub sum, by simp only [δ, integral]⟩

/-- **The inner product with any filtration is superadditive.** -/
protected theorem inner_add_inner_le (z x y : RealFiltration L) :
    ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫ := by
  -- For an indicator `1_S` compare the means of the filtrations induced on `S`.
  have steps (S : L) : ⟪indicator S, x⟫ + ⟪indicator S, y⟫ ≤ ⟪indicator S, x ∔ y⟫ := by
    simpa only [mean_coneAdd, mean_restrict] using mean_mono (restrict_coneAdd_restrict_le x y S)
  -- In general integrate over the steps of `z`.
  have ⟨_, defect⟩ := integrable_and_inner_coneAdd_sub x y z
  exact sub_nonneg.1 ((integral_nonneg fun a => sub_nonneg.2 (steps _)).trans_eq defect.symm)

/-! ### The cone of filtrations -/

/-- **Filtrations form a CAT(0) cone.** The inner product obeys the law of cosines, is positively
homogeneous and superadditive on sums, and `‖x ∔ y‖²` is at most the expansion of `‖x + y‖²`. -/
noncomputable instance : CatZeroCone (RealFiltration L) where
  inner_eq := RealFiltration.inner_def
  inner_smul_left t x y := x.inner_smul_left y t
  inner_add_inner_le := RealFiltration.inner_add_inner_le
  inner_coneAdd_self_le := RealFiltration.inner_coneAdd_self_le

/-- **Additivity gives a distributive law.** If `⟪1_S, ·⟫` is additive on `x` and `y`, then
`S ⊓ (x ∔ y)_{a + b} ≤ S ⊓ x_a ⊔ S ⊓ y_b`, as for events: where `S` holds and `X + Y ≥ a + b`,
either `S` holds and `X ≥ a`, or `S` holds and `Y ≥ b`. -/
theorem inf_step_coneAdd_le {S : L} (additive : CatZeroCone.Splits x y (indicator S))
    (a b : ℝ) :
    S ⊓ (x ∔ y).step (a + b) ≤ S ⊓ x.step a ⊔ S ⊓ y.step b := by
  -- The means agree, so `x ∔ y` induces on `S` the sum of the induced filtrations.
  have induced : x.restrict S ∔ y.restrict S = (x ∔ y).restrict S :=
    eq_of_le_of_mean_le (restrict_coneAdd_restrict_le x y S)
      (by simpa only [mean_coneAdd, mean_restrict] using additive.le)
  exact (induced.ge (a + b)).trans (step_coneAdd_le_sup ..)

/-! ### The two inclusions characterise the sum -/

/-- If `x_a ⊓ y_b ≤ z_{a + b}` for all `a`, `b`, like `X + Y ≤ Z`, the mean of `z` is at least the
sum of the means of `x` and `y`. -/
theorem add_le_mean (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    x.mean + y.mean ≤ z.mean := by
  -- Lower `x` by `t`. The expansion of `‖x + y - z‖²` does not fall, and it changes by `-2 t d` to
  -- first order, so `d ≤ 0`.
  set d := x.mean + y.mean - z.mean
  have lower (t : ℝ≥0) : 2 * (t * d) ≤ t ^ 2 * val (⊤ : L) := by
    let x' := x.shift (-t)
    have gaps : tripleGap x y z ≤ tripleGap x' y z :=
      fun q => dist_add_dist_sub_le (x.antitone_step (by simp)) (h ..)
    have integrals : normSqAddSub x y z ≤ normSqAddSub x' y z := by
      have ⟨integrable, eq⟩ := integrable_and_integral_tripleGap x y z
      have ⟨integrable', eq'⟩ := integrable_and_integral_tripleGap x' y z
      linarith [integral_mono integrable integrable' gaps]
    have change : normSqAddSub x' y z = normSqAddSub x y z - 2 * (t * d) + t ^ 2 * val (⊤ : L) := by
      rw [normSqAddSub_shift]
      ring
    linarith
  exact sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul lower)

/-- The sum is the least filtration `z` with `x_a ⊓ y_b ≤ z_{a + b}` for all `a`, `b`: its meet with
such a `z` has no smaller mean. -/
theorem coneAdd_le (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : x ∔ y ≤ z :=
  inf_eq_left.1 <| eq_of_le_of_mean_le inf_le_left <| (mean_coneAdd x y).trans_le <|
    add_le_mean fun a b => le_inf (step_inf_step_le_step_coneAdd ..) (h a b)

/-- The sum is the only filtration `z` with `x_a ⊓ y_b ≤ z_{a + b} ≤ x_a ⊔ y_b` for all `a`, `b`. -/
theorem eq_coneAdd_of_step_mem_uIcc
    (between : ∀ a b, z.step (a + b) ∈ uIcc (x.step a) (y.step b)) : z = x ∔ y :=
  (le_coneAdd (between · · |>.2)).antisymm (coneAdd_le (between · · |>.1))

/-- The sum of two translates is the translate of the sum. -/
theorem shift_coneAdd_shift (x y : RealFiltration L) (c d : ℝ) :
    x.shift c ∔ y.shift d = (x ∔ y).shift (c + d) :=
  .symm <| eq_coneAdd_of_step_mem_uIcc fun a b => by
    simpa only [step_shift, add_sub_add_comm] using step_coneAdd_mem_uIcc x y (a - c) (b - d)

/-- Translating one term translates the sum. -/
theorem coneAdd_shift (x y : RealFiltration L) (c : ℝ) :
    x ∔ y.shift c = (x ∔ y).shift c := by
  simpa [shift_zero] using shift_coneAdd_shift x y 0 c

theorem shift_coneAdd (x y : RealFiltration L) (c : ℝ) :
    x.shift c ∔ y = (x ∔ y).shift c := by
  simpa [shift_zero] using shift_coneAdd_shift x y c 0

/-- Adding the constant `c` is translating by `c`. -/
theorem coneAdd_const (x : RealFiltration L) (c : ℝ) : x ∔ const c = x.shift c := by
  rw [const, coneAdd_shift, CatZeroCone.coneAdd_zero]

/-- The meet and the join of `x` and `y` have the same sum as `x` and `y`. -/
theorem inf_coneAdd_sup (x y : RealFiltration L) : (x ⊓ y) ∔ (x ⊔ y) = x ∔ y := by
  refine eq_of_le_of_mean_le (le_coneAdd fun a b => ?_)
    (by rw [mean_coneAdd, mean_coneAdd, ← mean_sup_add_mean_inf, add_comm])
  -- Read the meet at the lower index and the join at the higher one.
  grw [← min_add_max, step_coneAdd_le_sup, step_inf, step_sup, x.antitone_step (le_max_left a b),
    y.antitone_step (le_max_right a b)]
  cases le_total a b <;> simp [*]

/-- The sum of the indicators of `S` and `T` has the steps `⊤`, `S ⊔ T`, `S ⊓ T`, `⊥` and the jumps
`0`, `1`, `2`. -/
theorem indicator_coneAdd_indicator (S T : L) :
    indicator S ∔ indicator T = indicator (S ⊔ T) ⊔ (2 : ℝ≥0) • indicator (S ⊓ T) := by
  refine (eq_coneAdd_of_step_mem_uIcc fun a b => ?_).symm
  simp only [uIcc, step_sup, step_smul two_ne_zero, step_indicator, NNReal.coe_two]
  split_ifs <;> first | linarith | simp [*]

/-- The inner product of `x` with the constant `c` is `c` times the mean of `x`. -/
theorem inner_const_right (x : RealFiltration L) (c : ℝ) : ⟪x, const c⟫ = c * x.mean := by
  simp [const, inner_shift]

end RealFiltration

end

/- Original module Lib.ValuedLattice.RealFiltration.Inner -/
@[expose] public section

/-!
# The inner product of filtrations and the lattice order

This file compares the inner product of filtrations with their order and their sum. The foundations
of the proof use it to tell from inner products whether filtrations are compatible with a grading
(`New.Foundations.Filtration.Split`). Here `L` is a complete metric lattice, with the dimension
`val`, and a filtration `x` is a decreasing family of steps `x_a ∈ L`, like the events `{X ≥ a}` of
a random variable. The sum `∔`, the indicator `1_S` and `const c` imitate those of random variables.

Main results. First, `⟪1_S, 1_T⟫ = val (S ⊓ T)` (`inner_indicator_indicator`). Second, if `x ≤ x'`,
then `⟪z, x'⟫ - ⟪z, x⟫` increases with `z` (`monotone_inner_sub`). This needs only the inequality
`d(x ⊓ y, x' ⊓ y')² + d(x ⊔ y, x' ⊔ y')² ≤ d(x, x')² + d(y, y')²` (`IsSortingLattice`), proved for
filtrations in `RealFiltration.Metric`. It gives Hölder's inequality for `L^∞` and `L¹`
(`inner_sub_inner_le`). Third, `⟪x, y ∔ z⟫ ≥ ⟪x, y⟫ + ⟪x, z⟫` is an equality if and only if it is
one with `1_{x_a}` in place of `x`, for all `a` (`splits_iff_forall_step`). It can be strict:
for three distinct lines `S`, `T`, `U` in a plane, `1_T ∔ 1_U = 1_⊤`, so `⟪1_S, 1_T ∔ 1_U⟫ = 1`,
while `⟪1_S, 1_T⟫ = ⟪1_S, 1_U⟫ = 0`.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.3.2, 2.3.5, 2.3.6.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

open IsSortingLattice

variable {X : Type*} [CatZeroCone X] [Lattice X] [IsSortingLattice X 2] {x x' : X}

/-- For `x ≤ x'` the difference `⟪z, x'⟫ - ⟪z, x⟫` increases with `z`. For random variables this is
the inequality `0 ≤ E (Z' - Z) (X' - X)` for `Z ≤ Z'` and `X ≤ X'`. -/
theorem monotone_inner_sub (le : x ≤ x') : Monotone fun z => ⟪z, x'⟫ - ⟪z, x⟫ :=
  fun z z' hz => by
    have sorted : dist z x ^ 2 + dist z' x' ^ 2 ≤ dist z x' ^ 2 + dist z' x ^ 2 := by
      simpa [hz, le] using sort z x' z' x
    simp only [dist_sq_eq] at sorted
    linarith

theorem norm_inf_le (x y : X) : ‖x ⊓ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [inf_idem, norm_def] using dist_inf_le x 0 y 0

theorem norm_sup_le (x y : X) : ‖x ⊔ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [sup_idem, norm_def] using dist_sup_le x 0 y 0

end CatZeroCone

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] (x y : RealFiltration L) (S T : L)

/-! ### Indicators and constants -/

/-- The inner product of the indicators of `S` and `T` is the dimension of `S ⊓ T`. -/
theorem inner_indicator_indicator : ⟪indicator S, indicator T⟫ = val (S ⊓ T) := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz_indicator, val_bot]

/-- The distance of two indicators is the square root of the distance in the lattice. -/
theorem dist_indicator_indicator : dist (indicator S) (indicator T) = √(dist S T) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := indicator S)), CatZeroCone.dist_sq_eq]
  simp only [← inner_self, inner_indicator_indicator, inf_idem, dist_eq_val_add_sub S T]

/-- The mean of `1_S` is the dimension of `S`. -/
theorem mean_indicator : (indicator S).mean = val S := by simp [mean, lovasz_indicator, val_bot]

/-- The indicator `1_S` depends continuously on `S`. -/
@[fun_prop] theorem continuous_indicator : Continuous (indicator : L → RealFiltration L) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_indicator_indicator]
  fun_prop

/-- The constant `c` has norm `|c| * √(val (⊤ : L))`. -/
theorem norm_const (c : ℝ) : ‖(const c : RealFiltration L)‖ = |c| * √(val (⊤ : L)) := by
  rw [← sq_eq_sq₀ (CatZeroCone.norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (val_nonneg ⊤), ← inner_self, inner_const_right]
  simp [mean_const, sq, mul_assoc]

variable {x y} in
/-- If each of two filtrations lies below the translate of the other by `R ≥ 0`, like `|X - Y| ≤ R`,
they are at distance at most `R * √(val (⊤ : L))`. -/
theorem dist_le_of_le_shift {R : ℝ} (hR : 0 ≤ R) (hx : x ≤ y.shift R)
    (hy : y ≤ x.shift R) : dist x y ≤ R * √(val (⊤ : L)) := by
  -- Multiply out `0 ≤ E (Y + R - X) (X + R - Y) = R ^ 2 - E (X - Y) ^ 2`.
  have product : ⟪x, x.shift R⟫ - ⟪x, y⟫ ≤
      ⟪y.shift R, x.shift R⟫ - ⟪y.shift R, y⟫ := monotone_inner_sub hy hx
  have square : dist x y ^ 2 ≤ R ^ 2 * val (⊤ : L) := by
    simp only [shift_inner, inner_shift, mean_shift, inner_self] at product
    linarith [dist_sq_eq x y, inner_comm x y]
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt (val_nonneg ⊤)]

variable {x} in
/-- For `0 ≤ R`, a filtration with jumps in `[-R, R]` has norm at most `R * √(val (⊤ : L))`. -/
theorem IsBounded.norm_le {R : ℝ} (h : x.IsBounded R) (hR : 0 ≤ R) : ‖x‖ ≤ R * √(val (⊤ : L)) :=
  dist_le_of_le_shift hR h.2 fun a => by simpa [const, step_shift] using h.1 (a - R)

/-! ### Tails -/

/-- **Chebyshev's inequality**: the tail of `x` at `a`, like the probability of `X ≥ a` for `a > 0`
and of `X < a` for `a ≤ 0`, times `a ^ 2`, is at most the squared norm of `x`. -/
theorem tail_mul_sq_le (a : ℝ) : tail x.step a * a ^ 2 ≤ ‖x‖ ^ 2 := by
  -- Integrate only between `0` and `a`, where the tails are at least that at `a`.
  have le (b) (mem : b ∈ uIoc 0 a) : tail x.step a ≤ tail x.step b := by
    obtain ⟨_, le⟩ | ⟨lt, _⟩ := mem_uIoc.1 mem
    · grind [tail_eq, val_mono (x.antitone_step le)]
    · grind [tail_eq, val_mono (x.antitone_step lt.le)]
  calc _ = 2 * ∫ b in uIoc 0 a, |b - 0| ^ 1 * tail x.step a := by
        rw [integral_mul_const, integral_pow_abs_sub_uIoc]
        grind [sq_abs]
    _ ≤ 2 * ∫ b in uIoc 0 a, |b| * tail x.step b := by
        grw [setIntegral_mono_on (Continuous.integrableOn_uIoc (by fun_prop))
          x.integrable_mul.integrableOn measurableSet_uIoc fun b mem => by grw [le b mem]; simp]
    _ ≤ _ := by
        grw [norm_def, dist_zero_sq_eq_integral, setIntegral_le_integral x.integrable_mul
          (.of_forall fun b => mul_nonneg (abs_nonneg b) (tail_nonneg b))]

/-! ### Comparing inner products -/

/-- The difference `⟪x, y⟫ - ⟪x, y'⟫` is the Lovász extension at `x` of
`S ↦ ⟪1_S, y⟫ - ⟪1_S, y'⟫`. -/
theorem inner_sub_inner_eq_lovasz (y' : RealFiltration L) :
    ⟪x, y⟫ - ⟪x, y'⟫ = lovasz (fun S => ⟪indicator S, y⟫ - ⟪indicator S, y'⟫) x := by
  simp only [inner_eq_lovasz x, lovasz, ← integral_sub, integrable_inner_indicator_sub]
  simp only [sub_sub_sub_comm ⟪indicator (x.step _), y⟫ ⟪_, y⟫]

/-- **Hölder's inequality** for `L^∞` and `L¹`: if `z` lies between `-R` and `R`, then
`⟪z, x⟫ - ⟪z, y⟫ ≤ R E|x - y|`. Here `relVal x y`, the integral over `a` of the dimension of `x_a`
modulo `y_a`, stands for `E (x - y)⁺`. -/
theorem IsBounded.inner_sub_inner_le {z : RealFiltration L} {R : ℝ} (bounded : z.IsBounded R)
    (x y : RealFiltration L) : ⟪z, x⟫ - ⟪z, y⟫ ≤ R * (relVal x y + relVal y x) := by
  -- Compare `z` with `R` on the positive part of `x - y`, and with `-R` on the negative part.
  have positive : ⟪z, x⟫ - ⟪z, x ⊓ y⟫ ≤ ⟪const R, x⟫ - ⟪const R, x ⊓ y⟫ :=
    monotone_inner_sub inf_le_left bounded.2
  have negative : ⟪const (-R), y⟫ - ⟪const (-R), x ⊓ y⟫ ≤ ⟪z, y⟫ - ⟪z, x ⊓ y⟫ :=
    monotone_inner_sub inf_le_right bounded.1
  simp only [inner_comm (const _), inner_const_right] at positive negative
  simp only [relVal, val_eq_mean, inf_comm y]
  linarith

variable {x} in
/-- If `x` is nonnegative, that is `x_0 = ⊤`, then `⟪1_S, x⟫` increases with `S`. -/
theorem monotone_inner_indicator (h : x.step 0 = ⊤) : Monotone fun S => ⟪indicator S, x⟫ := by
  have mono : Monotone (indicator (L := L)) := fun S T le a => by grind [step_indicator]
  have sub_mono : Monotone fun S => ⟪indicator S, x⟫ - ⟪indicator S, const 0⟫ :=
    (monotone_inner_sub (const_le_iff.2 h)).comp mono
  simpa [const_zero] using sub_mono

variable {x T} in
/-- The filtration that `x` induces on `T` lies above the constant `c` if and only if `T ≤ x_c`,
like `X ≥ c` on the event `T`. -/
theorem const_le_restrict_iff {c : ℝ} : const c ≤ x.restrict T ↔ T ≤ x.step c :=
  const_le_iff.trans (Subtype.ext_iff.trans inf_eq_left)

variable {x T} in
/-- **The estimate behind Markov's inequality**: if `T ≤ x_c`, then `⟪1_T, x⟫`, the mean of the
filtration that `x` induces on `T`, is at least `c * val T`. -/
theorem mul_val_le_inner_indicator {c : ℝ} (h : T ≤ x.step c) : c * val T ≤ ⟪indicator T, x⟫ := by
  simpa only [mean_const, mean_restrict] using! mean_mono (const_le_restrict_iff.2 h)

/-- The filtrations whose step at `c` contains `T` form a closed set, as the filtration induced on
`T` depends continuously on `x`. -/
theorem isClosed_setOf_le_step (c : ℝ) : IsClosed {x : RealFiltration L | T ≤ x.step c} := by
  have continuous : Continuous (restrict · T) :=
    (LipschitzWith.mk_one fun _ _ => dist_mapLipschitz_le _).continuous
  simpa only [← const_le_restrict_iff] using isClosed_le continuous_const continuous

/-! ### Additivity -/

variable {x y} in
/-- **Additivity is tested on the steps.** One has `⟪x, y ∔ z⟫ = ⟪x, y⟫ + ⟪x, z⟫` if and only if
`⟪1_S, y ∔ z⟫ = ⟪1_S, y⟫ + ⟪1_S, z⟫` for every step `S` of `x`. -/
theorem splits_iff_forall_step {z : RealFiltration L} :
    Splits y z x ↔ ∀ a, Splits y z (indicator (x.step a)) := by
  -- The defect of additivity at `x` is the integral of the defects at its steps. These are
  -- nonnegative, so the integral vanishes if and only if almost all of them do.
  have ⟨integrable, defect⟩ := integrable_and_inner_coneAdd_sub y z x
  have ae : Splits y z x ↔ ∀ᵐ a, Splits y z (indicator (x.step a)) := by
    simpa only [← defect, EventuallyEq, Pi.zero_apply, sub_eq_zero] using
      integral_eq_zero_iff_of_nonneg (fun _ => sub_nonneg.2 (inner_add_inner_le ..)) integrable
  -- By left continuity pass from almost all steps to all.
  have closed : IsClosed {S | Splits y z (indicator S)} := isClosed_eq (by fun_prop) (by fun_prop)
  exact ae.trans ⟨x.step_mem_of_ae closed, .of_forall⟩

end RealFiltration

end

/- Original module Lib.ValuedLattice.RealFiltration.IntegerJumps -/
@[expose] public section

/-!
# Filtrations with integer jumps, and approximation by them

This file reduces statements on filtrations to those whose jumps are integers in `[-R, R]`
(`HasIntegerJumps`), for which Harder–Narasimhan filtrations on `ℙ¹` are defined (steps 4 and 5 of
the overview). Here `L` is a complete metric lattice, with the dimension `val`, and a filtration `x`
is a decreasing family of steps `x_a ∈ L`, like the events `{X ≥ a}` of a random variable.

Main results: every filtration is at a bounded distance from one with integer jumps and no new steps
other than `⊤` and `⊥` (`StepsIn.exists_hasIntegerJumps`), so those with finitely many steps are
dense (`dense_isFinite`). For this, cut the jumps off at `± R` (`truncate`) and round them. Given
thresholds `b k ∈ (k - 1, k]`, the rounding has the step `x_{b k}` on `(k - 1, k]`
(`IsBounded.exists_rounding`). For integer jumps the Lovász extension
`lovasz χ x = ∫ (χ x_a - χ 0_a) da` of a function `χ` on `L` is a finite sum (`lovasz_eq_sum`); so
are the inner product with an indicator (`inner_indicator_eq_sum`) and the squared norm
(`norm_sq_eq_sum`).

Reference: Cornut, *On Harder-Narasimhan filtrations and their compatibility with tensor products*,
2018 (arXiv 1703.08047), 2.2.10; Lovász, *Submodular functions and convexity*, 1983.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

/-- The sum of the `n` odd steps `2 (c - j) - 1 = (c - j)² - (c - j - 1)²` telescopes. -/
theorem Finset.sum_range_two_mul_sub_sub_one (c : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (2 * (c - j) - 1) = c ^ 2 - (c - n) ^ 2 := by
  induction n <;> grind [sum_range_succ, sum_range_zero]

/-! ### Integer jumps -/

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {R S : ℕ}

/-- All jumps of the filtration are integers in `[-R, R]`, like the values of a bounded
integer-valued random variable. It is then determined by its steps at the integers. -/
structure HasIntegerJumps (x : RealFiltration L) (R : ℕ) : Prop where
  /-- The steps are constant on each interval `(k - 1, k]` with `k` an integer. -/
  step_ceil : ∀ a : ℝ, x.step ⌈a⌉ = x.step a
  /-- All jumps lie in `[-R, R]`. -/
  isBounded : x.IsBounded R

/-- A filtration with integer jumps in `[-R, R]` has finitely many steps. -/
theorem HasIntegerJumps.isFinite (hx : x.HasIntegerJumps R) : x.IsFinite := by
  -- Apart from `⊤` and `⊥`, the steps are taken at the finitely many integers in `(-R, R]`.
  refine StepsIn.isFinite (fun a => ?_)
    ((toFinite {⊤, ⊥}).union ((finite_Ioc (-R : ℤ) R).image fun k : ℤ => x.step k))
  by_cases mem : a ∈ Ioc (-R : ℝ) R
  · exact .inr ⟨⌈a⌉, by simpa [Int.lt_ceil, Int.ceil_le] using mem, hx.step_ceil a⟩
  · grind [hx.isBounded.top a, hx.isBounded.bot a]

/-! ### Constructions -/

/-- The filtration with steps `s ⌈a⌉` has its jumps in `[-R, S]` if `s (-R) = ⊤` and
`s (S + 1) = ⊥`. -/
theorem ofInt_mem_Icc {s : ℤ → L} (anti : Antitone s) (top : s (-R) = ⊤) (bot : s (S + 1) = ⊥) :
    ofInt anti top bot ∈ Icc (const (-R)) (const S) :=
  ⟨const_le_iff.2 (by simpa [ofInt, Int.ceil_neg]),
    le_const_iff.2 fun a ha => eq_bot_mono (anti (Int.lt_ceil.2 (by simpa using ha))) bot⟩

/-- The filtration with steps `s ⌈a⌉` has integer jumps in `[-R, R]` if `s (-R) = ⊤` and
`s (R + 1) = ⊥`. -/
theorem hasIntegerJumps_ofInt {s : ℤ → L} (anti : Antitone s) (top : s (-R) = ⊤)
    (bot : s (R + 1) = ⊥) : (ofInt anti top bot).HasIntegerJumps R :=
  ⟨by simp [ofInt], ofInt_mem_Icc ..⟩

/-- **Rounding.** Let `x` have jumps in `[-R, R]`, and choose a threshold `b k` in each interval
`(k - 1, k]`, `k ∈ ℤ`. There is a filtration `z` with integer jumps in `[-R, R]` whose step on
`(k - 1, k]` is the step of `x` at `b k`; for `b k = k` it has the jumps of `x` rounded down. Each
jump moves by at most `1`, so `dist x z` is at most the square root of the total dimension. -/
theorem IsBounded.exists_rounding (h : x.IsBounded R) (b : ℤ → ℝ)
    (hb : ∀ k : ℤ, b k ∈ Ioc (k - 1 : ℝ) k) : ∃ z : RealFiltration L,
    z.HasIntegerJumps R ∧ (∀ a, z.step a = x.step (b ⌈a⌉)) ∧ dist x z ≤ √(val (⊤ : L)) := by
  let z := ofInt (s := fun k => x.step (b k)) (m := -R) (n := R + 1)
    (antitone_int_of_succ_le fun k => x.antitone_step (by grind [hb k, hb (k + 1)]))
    (h.top _ (by simpa using (hb (-R)).2)) (h.bot _ (by simpa using (hb (R + 1)).1))
  -- The threshold `b ⌈a⌉` lies between `a - 1` and `a + 1`.
  have above : x ≤ z.shift 1 :=
    fun a => x.antitone_step (by linarith [(hb ⌈a - 1⌉).2, Int.ceil_lt_add_one (a - 1)])
  have below : z ≤ x.shift 1 :=
    fun a => x.antitone_step (by linarith [(hb ⌈a⌉).1, Int.le_ceil a])
  exact ⟨z, hasIntegerJumps_ofInt .., fun _ => rfl,
    by simpa using dist_le_of_le_shift zero_le_one above below⟩

/-- A finite filtration can be rounded to integer jumps without lowering a Lovász extension. Let `x`
have finitely many steps, all in `𝒟`, and jumps in `[-R, R]`. There is a filtration `z` with integer
jumps in `[-R, R]` and steps in `𝒟`, with `lovasz χ x ≤ lovasz χ z` and
`dist x z ≤ √(val (⊤ : L))`. -/
theorem IsFinite.exists_hasIntegerJumps_lovasz_le (fin : x.IsFinite) (bounded : x.IsBounded R)
    {𝒟 : Set L} (steps : x.StepsIn 𝒟) (χ : L → ℝ) :
    ∃ z : RealFiltration L, z.HasIntegerJumps R ∧ z.StepsIn 𝒟 ∧
      lovasz χ x ≤ lovasz χ z ∧ dist x z ≤ √(val (⊤ : L)) := by
  -- Choose each threshold `b k` where `χ` is largest on the steps of `x` over `(k - 1, k]`.
  have best (k : ℤ) : ∃ b ∈ Ioc (k - 1 : ℝ) k, ∀ a ∈ Ioc (k - 1 : ℝ) k, χ (x.step a) ≤
      χ (x.step b) := by
    simpa only [exists_mem_image, forall_mem_image] using! exists_max_image
      (x.step '' Ioc (k - 1 : ℝ) k) χ (fin.subset (image_subset_range ..)) (by simp)
  choose b mem max using best
  obtain ⟨z, integer, step_eq, near⟩ := bounded.exists_rounding b mem
  have le (a) : χ (x.step a) ≤ χ (z.step a) := step_eq a ▸ max ⌈a⌉ a (Int.ceil_eq_iff.1 rfl)
  refine ⟨z, integer, fun a => step_eq a ▸ steps _, ?_, near⟩
  exact integral_mono (fin.integrable_sub χ) (integer.isFinite.integrable_sub χ) fun a =>
    sub_le_sub_right (le a) _

/-- The dimension of one filtration modulo another, `relVal x y = ∫ relVal x_a y_a da`, is
positively homogeneous. -/
theorem relVal_smul (c : ℝ≥0) (x y : RealFiltration L) :
    relVal (c • x) (c • y) = c * relVal x y := by
  simp [relVal, val_eq_mean, ← RealFiltration.smul_inf, mean_smul, mul_sub]

/-! ### Integrals as finite sums

Let the jumps of `x` be integers (`ceil`) in `[-R, S]` (`bounds`). The integers `c` of `(-R, S]` are
counted downwards, as `c = S - j` with `j < S + R`. This suits the Harder–Narasimhan filtrations of
`New.Foundations.Sections`, whose step at `S - j` is spanned by polynomials of degree at most
`j`. -/

section Sum

variable (ceil : ∀ a : ℝ, x.step ⌈a⌉ = x.step a) (bounds : x ∈ Icc (const (-R)) (const S))
  {χ : L → ℝ} (bot : χ ⊥ = 0)
include ceil bot

/-- **Integrals over the levels as finite sums.** Let `χ ⊥ = 0`, let the jumps of `x` be integers
`≥ -R`, and let `χ x_a = 0` for `a > S`, as holds if the jumps are at most `S`. The integral of
`χ x_a - χ 0_a` against a continuous weight `w` is the sum of the `χ x_c` at the integers
`c = S - j` of `(-R, S]`, times the integrals of `w` over `(c - 1, c]`, less `χ ⊤` times the
integral of `w` over `(-R, 0]`. The weight `1` gives the Lovász extension; for `χ = val` the weight
`2 a` gives the squared norm. -/
theorem integral_mul_sub_eq_sum (low : const (-R) ≤ x)
    (high : ∀ a > (S : ℝ), χ (x.step a) = 0) {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ a, w a * (χ (x.step a) - χ (step 0 a)) =
      ∑ j ∈ Finset.range (S + R), (∫ a in (S - j - 1)..(S - j), w a) * χ (x.step (S - j)) -
        (∫ a in -R..0, w a) * χ ⊤ := by
  -- The integrand is a combination of the restrictions of `w` to these intervals.
  let box (p q : ℝ) := (Ioc p q).indicator w
  have steps (a) : box (-R) S a * χ (x.step a) =
      ∑ j ∈ Finset.range (S + R), box (S - j - 1) (S - j) a * χ (x.step (S - j)) := by
    have unit (j : ℕ) : a ∈ Ioc (S - j - 1 : ℝ) (S - j) ↔ ⌈a⌉ = S - j := by simp [Int.ceil_eq_iff]
    have range : a ∈ Ioc (-R : ℝ) S ↔ ⌈a⌉ ∈ Ioc (-R : ℤ) S := by simp [Int.lt_ceil, Int.ceil_le]
    simp only [box, indicator_apply, unit, range]
    split_ifs with inside
    · -- Only the unit interval that holds `a` counts, and there `x_a = x_{S - j}`.
      obtain ⟨j, lt, top⟩ : ∃ j < S + R, ⌈a⌉ = S - j := ⟨(S - ⌈a⌉).toNat, by grind⟩
      simp [top, lt, ← ceil a]
    · -- No unit interval holds `a`.
      rw [zero_mul, Finset.sum_eq_zero (by grind)]
  have boxes (a) : w a * (χ (x.step a) - χ (step 0 a)) =
      box (-R) S a * χ (x.step a) - box (-R) 0 a * χ ⊤ := by
    -- Here `χ 0_a` is `χ ⊤` for `a ≤ 0` and zero after. Compare on `(-R, 0]` and `(0, S]`; outside
    -- them `χ x_a = χ 0_a`, by `top` on the left and by `high` on the right.
    have top (le : a ≤ -R) : x.step a = ⊤ := const_le_iff.1 ((const_mono le).trans low)
    simp only [box, indicator_apply, step_zero, apply_ite χ, bot]
    grind [R.cast_nonneg (α := ℝ), S.cast_nonneg (α := ℝ)]
  have integrable (p q c) : Integrable (box p q · * c) :=
    (hw.integrableOn_Ioc.integrable_indicator measurableSet_Ioc).mul_const c
  have value {p q} (le : p ≤ q) (c) : ∫ a, box p q a * c = (∫ a in p..q, w a) * c := by
    simp [box, integral_mul_const, integral_indicator, intervalIntegral.integral_of_le le]
  -- Write the integrand as the combination of boxes, split the integral, and evaluate each term.
  simp only [boxes]
  simp only [steps]
  simp [integral_sub, integral_finsetSum, integrable_finsetSum, integrable, value]

include bounds

/-- **The Lovász extension as a finite sum.** Let `χ ⊥ = 0`, and let the jumps of `x` be integers in
`[-R, S]`. Then `lovasz χ x = ∑ χ x_c - R * χ ⊤`, summed over the integers `c = S - j` of
`(-R, S]`. -/
theorem lovasz_eq_sum_of_mem_Icc :
    lovasz χ x = ∑ j ∈ Finset.range (S + R), χ (x.step (S - j)) - R * χ ⊤ := by
  simpa [lovasz] using integral_mul_sub_eq_sum ceil bot bounds.1
    (le_const_iff.1 bounds.2 · · ▸ bot) continuous_one

omit bot in
/-- **The total weight of `T` as a finite sum.** For integer jumps in `[-R, S]` the inner product
with the indicator of `T` is `∑ val (T ⊓ x_c) - R * val T`, summed over the integers of
`(-R, S]`. -/
theorem inner_indicator_eq_sum (T : L) :
    ⟪indicator T, x⟫ = ∑ j ∈ Finset.range (S + R), val (T ⊓ x.step (S - j)) - R * val T := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz_eq_sum_of_mem_Icc ceil bounds, val_bot]

omit bot in
/-- **The squared norm as a finite sum.** For integer jumps in `[-R, S]` it is
`∑ (2 c - 1) val x_c + R² val ⊤`, summed over the integers `c = S - j` of `(-R, S]`; here `val x_c`
is the dimension of the step at `c` and `val ⊤` the total dimension. This is how squared norms
enter height bounds (`New.Model.Adelic.Pencil.Capacity`) and counts of linear conditions on
polynomials (`New.ModP.Plane.Inequality`). -/
theorem norm_sq_eq_sum : ‖x‖ ^ 2 =
    ∑ j ∈ Finset.range (S + R), (2 * (S - j) - 1) * val (x.step (S - j)) + R ^ 2 * val (⊤ : L) := by
  -- The squared norm is the second moment, and `2 a` has the integral `2 c - 1` over `(c - 1, c]`.
  have unit (c : ℝ) : 2 * ∫ a in (c - 1)..c, a = 2 * c - 1 := by grind [integral_id]
  have negative : 2 * ∫ a in (-R : ℝ)..0, a = -R ^ 2 := by grind [integral_id]
  have signs (a : ℝ) : |a| * tail x.step a = a * (val (x.step a) - val (step (L := L) 0 a)) := by
    grind [tail_eq, step_zero, val_bot]
  simp only [norm_def, dist_zero_sq_eq_integral, signs]
  rw [integral_mul_sub_eq_sum ceil val_bot bounds.1
    (le_const_iff.1 bounds.2 · · ▸ val_bot) continuous_id', mul_sub, Finset.mul_sum]
  simp only [← mul_assoc, unit, negative, neg_mul, sub_neg_eq_add]

end Sum

namespace HasIntegerJumps

/-! ### Closure properties -/

theorem zero : (0 : RealFiltration L).HasIntegerJumps 0 where
  step_ceil a := by simp [step_zero, Int.ceil_le]
  isBounded := by simp [IsBounded, const_zero]

theorem mono (hx : x.HasIntegerJumps R) (le : R ≤ S) : x.HasIntegerJumps S :=
  ⟨hx.step_ceil, hx.isBounded.mono (mod_cast le)⟩

theorem inf (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R) : (x ⊓ y).HasIntegerJumps R where
  step_ceil := by simp [step_inf, hx.step_ceil, hy.step_ceil]
  isBounded := ⟨le_inf hx.isBounded.1 hy.isBounded.1, inf_le_of_left_le hx.isBounded.2⟩

theorem sup (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R) : (x ⊔ y).HasIntegerJumps R where
  step_ceil := by simp [step_sup, hx.step_ceil, hy.step_ceil]
  isBounded := ⟨le_sup_of_le_left hx.isBounded.1, sup_le hx.isBounded.2 hy.isBounded.2⟩

/-- The truncation to `[-R, R]` of a filtration with integer jumps has integer jumps in
`[-R, R]`. -/
theorem truncate (hx : x.HasIntegerJumps S) (R : ℕ) : (x.truncate R).HasIntegerJumps R := by
  refine ⟨fun a => ?_, x.isBounded_truncate R⟩
  have low : (⌈a⌉ : ℝ) ≤ -R ↔ a ≤ -R := mod_cast Int.ceil_le (z := -R)
  have high : (⌈a⌉ : ℝ) ≤ R ↔ a ≤ R := mod_cast Int.ceil_le (z := R)
  simp [step_truncate, low, high, hx.step_ceil]

/-- Scaling by a natural number `n` turns integer jumps in `[-R, R]` into integer jumps in
`[-n R, n R]`. -/
theorem natCast_smul (hx : x.HasIntegerJumps R) (n : ℕ) :
    ((n : ℝ≥0) • x).HasIntegerJumps (n * R) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simpa using zero
  refine ⟨fun a => ?_, by simpa using hx.isBounded.smul n⟩
  -- An integer is at least `⌈a⌉ / n` if and only if it is at least `a / n`.
  have ceil : ⌈(⌈a⌉ / n : ℝ)⌉ = ⌈a / n⌉ := eq_of_forall_ge_iff fun k => by
    simp only [Int.ceil_le, div_le_iff₀ (Nat.cast_pos.2 pos : (0 : ℝ) < n)]
    exact_mod_cast Int.ceil_le
  simp [step_smul, pos.ne', ← hx.step_ceil (_ / _), ceil]

/-- Let the jumps of `x` be integers in `[-R, R]` and `c ≠ 0`. Then `y = c • x` if the means agree
and each step `R - j` of `x` lies in the step `c (R - j)` of `y`. -/
theorem eq_smul (hx : x.HasIntegerJumps R) {c : ℝ≥0} (ne : c ≠ 0) (means : y.mean = c * x.mean)
    (le : ∀ j : ℕ, x.step (R - j) ≤ y.step (c * (R - j))) : y = c • x := by
  -- The means agree, so the inclusion `c • x ≤ y` suffices.
  refine (eq_of_le_of_mean_le (fun a => ?_) (by rw [mean_smul, means])).symm
  rw [step_smul ne]
  obtain high | low := lt_or_ge (R : ℝ) (a / c)
  · simp [hx.isBounded.bot _ high]
  -- The step at `a / c` is that at its ceiling `R - j`.
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌈a / c⌉ + j = R := Int.le.dest (Int.ceil_le.2 (mod_cast low))
  have ceil_eq : (⌈a / c⌉ : ℝ) = R - j := eq_sub_of_add_eq (mod_cast hj)
  have level : a ≤ c * (R - j) :=
    (div_le_iff₀' (by positivity)).1 ((Int.le_ceil _).trans_eq ceil_eq)
  grw [← hx.step_ceil, ceil_eq, le, y.antitone_step level]

/-! ### Sums over `(-R, R]` -/

/-- For integer jumps in `[-R, R]` and `χ ⊥ = 0` the Lovász extension is
`∑ χ x_c - R * χ ⊤`, summed over the integers `c = R - j` of `(-R, R]`. -/
theorem lovasz_eq_sum (hx : x.HasIntegerJumps R) {χ : L → ℝ} (bot : χ ⊥ = 0) :
    lovasz χ x = ∑ j ∈ Finset.range (2 * R), χ (x.step (R - j)) - R * χ ⊤ :=
  two_mul R ▸ lovasz_eq_sum_of_mem_Icc hx.step_ceil hx.isBounded bot

/-- If `x` and `x ⊓ y` have integer jumps in `[-R, R]`, the dimension of `x` modulo `y` is the sum
of those of the steps at the integers of `(-R, R]`. -/
theorem relVal_eq_sum (hx : x.HasIntegerJumps R) (meet : (x ⊓ y).HasIntegerJumps R) :
    relVal x y = ∑ j ∈ Finset.range (2 * R), relVal (x.step (R - j)) (y.step (R - j)) := by
  simp [relVal, val_eq_mean, mean, hx.lovasz_eq_sum val_bot, meet.lovasz_eq_sum val_bot, step_inf]

end HasIntegerJumps

/-! ### Density -/

section StepsIn

variable {𝒟 : Set L} (steps : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
include steps top bot

/-- A filtration with steps in a set `𝒟` that contains `⊤` and `⊥` is within `1 + √(val ⊤)` of a
filtration with integer jumps and steps in `𝒟`. The two terms are the errors of truncating and of
rounding, which make no new steps other than `⊤` and `⊥`. -/
theorem StepsIn.exists_hasIntegerJumps :
    ∃ y R, HasIntegerJumps y R ∧ y.StepsIn 𝒟 ∧ dist x y ≤ 1 + √(val (⊤ : L)) := by
  obtain ⟨R, cut : dist (x.truncate R) x < 1⟩ :=
    (Metric.tendsto_nhds.1 x.tendsto_truncate 1 one_pos).exists
  obtain ⟨y, integer, step_eq, rounded⟩ := (x.isBounded_truncate R).exists_rounding (↑) (by simp)
  refine ⟨y, R, integer, fun a => step_eq a ▸ steps.truncate top bot R _, ?_⟩
  grw [dist_triangle_left x y (x.truncate R), cut, rounded]

/-- A filtration with steps in a set `𝒟` that contains `⊤` and `⊥` is a limit of bounded filtrations
with finitely many distinct steps, all in `𝒟`. -/
theorem StepsIn.mem_closure :
    x ∈ closure {y : RealFiltration L | y.IsFinite ∧ y.StepsIn 𝒟 ∧ ∃ R, y.IsBounded R} := by
  -- Approximate a large multiple of `x`, and divide.
  refine Metric.mem_closure_iff.2 fun ε pos => ?_
  obtain ⟨t, t_pos, small⟩ := exists_pos_mul_lt pos (1 + √(val (⊤ : L)))
  lift t to ℝ≥0 using t_pos.le
  obtain ⟨y, R, integer, mem, near⟩ := (steps.smul top bot t⁻¹).exists_hasIntegerJumps top bot
  refine ⟨t • y, ⟨integer.isFinite.smul t, mem.smul top bot t, _, integer.isBounded.smul t⟩, ?_⟩
  grw [← smul_inv_smul₀ (mod_cast t_pos.ne' : t ≠ 0) x, dist_smul_smul, near, mul_comm, small]

end StepsIn

/-- The filtrations with finitely many distinct steps are dense. -/
theorem dense_isFinite : Dense {x : RealFiltration L | x.IsFinite} := fun _ =>
  closure_mono (fun _ => And.left) (StepsIn.mem_closure (𝒟 := univ) mem_univ trivial trivial)

end RealFiltration

end

/- Original module Lib.ValuedLattice.RealFiltration.Map -/
@[expose] public section

/-!
# Push-forward of filtrations

This file applies a map of lattices to a filtration, step by step. The proof reduces filtrations
modulo a prime in this way (steps 4 and 6 of the overview). Let `f : MetricLatticeHom L L'` be a
monotone map of complete metric lattices that preserves the dimension `val` and `⊤`; it need not
preserve joins or meets. The *push-forward* `x.map f` has the steps `f x_a`. It preserves means and
norms and is 1-Lipschitz (`isNormPreservingContraction_map`), because `f` does not increase the
dimension of one element modulo another. If `f` also preserves meets, the push-forward preserves
inner products, distances and the sum `∔` (`isConeEmbedding_map`).

The extension of scalars of subspaces preserves meets. The reduction `S ↦ (S ∩ ℤⁿ) mod p` of
subspaces of `ℚⁿ` does not, and can lower distances: the lines through `(1, 0)` and `(1, p)` have
the same reduction.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.5, 2.3.2.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']

namespace RealFiltration

variable (f : MetricLatticeHom L L') (x y : RealFiltration L)

/-- The push-forward of `x`, with the steps `f (x_a)`, along a monotone map `f` that preserves the
dimension `val` and `⊤`. -/
noncomputable def map : RealFiltration L' :=
  x.mapLipschitz f.toBoundedOrderHom f.lipschitzWith

theorem step_map (a : ℝ) : (x.map f).step a = f (x.step a) := rfl

/-! ### Operations and push-forward -/

/-- The push-forward of the indicator of `S` is the indicator of `f S`. -/
theorem map_indicator (S : L) : (indicator S).map f = indicator (f S) := by
  ext a
  simp only [step_map, step_indicator, apply_ite f.toFun, f.map_top', f.map_bot']

theorem map_zero : (0 : RealFiltration L).map f = 0 :=
  (map_indicator f ⊥).trans (congrArg indicator f.map_bot')

/-- The Lovász extension of `χ` at the push-forward of `x` is that of `χ ∘ f` at `x`. -/
theorem lovasz_map (χ : L' → ℝ) : lovasz χ (x.map f) = lovasz (fun a => χ (f a)) x :=
  lovasz_mapLipschitz ..

/-- The push-forward preserves means. -/
theorem mean_map : (x.map f).mean = x.mean := by simp only [mean, lovasz_map, f.val_map]

/-- The push-forward preserves norms, as it preserves tails. -/
theorem norm_map : ‖x.map f‖ = ‖x‖ := by
  have tails (a) : tail (x.map f).step a = tail x.step a := by
    simp only [tail_eq, step_map, ← f.map_top', f.val_map]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simp only [dist_zero_sq_eq_integral, tails])

/-- The push-forward commutes with translation. -/
theorem map_shift (c : ℝ) : (x.shift c).map f = (x.map f).shift c := rfl

/-- The push-forward of the constant `c` is the constant `c`. -/
theorem map_const (c : ℝ) : (const c : RealFiltration L).map f = const c := by
  rw [const, const, map_shift, map_zero]

/-- The push-forward preserves the order of filtrations. -/
theorem map_mono : Monotone (map f) := fun _ _ le a => f.monotone' (le a)

variable {x}

/-- If `x` has finitely many steps, so has its push-forward. -/
theorem IsFinite.map (h : x.IsFinite) : (x.map f).IsFinite :=
  (h.image f).subset (range_comp f x.step).subset

/-- If `x` has integer jumps in `[-R, R]`, so has its push-forward. -/
theorem HasIntegerJumps.map {R : ℕ} (h : x.HasIntegerJumps R) : (x.map f).HasIntegerJumps R where
  step_ceil a := congrArg f (h.step_ceil a)
  isBounded := by simpa only [IsBounded, map_const] using (map_mono f).mapsTo_Icc h.isBounded

variable (x)

/-! ### Distances and inner products -/

/-- The push-forward does not increase the distance between filtrations. -/
theorem dist_map_le : dist (x.map f) (y.map f) ≤ dist x y := dist_mapLipschitz_le f.lipschitzWith

theorem lipschitzWith_map : LipschitzWith 1 (map f) :=
  LipschitzWith.mk_one (dist_map_le f)

@[fun_prop] theorem continuous_map : Continuous (map f) := (lipschitzWith_map f).continuous

/-- **The push-forward is a contraction**: it preserves norms and is 1-Lipschitz. -/
theorem isNormPreservingContraction_map :
    IsNormPreservingContraction (map f) := ⟨norm_map f, dist_map_le f⟩

/-- The push-forward commutes with multiplying all jumps by `t ≥ 0`. -/
theorem map_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).map f = t • x.map f :=
  (isNormPreservingContraction_map f).map_smul ..

/-- If `f` preserves meets, the push-forward is a cone embedding: it preserves inner products, and
hence distances and sums. -/
theorem isConeEmbedding_map (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) : IsConeEmbedding (map f) :=
  ⟨fun _ _ => by simp only [inner_eq_lovasz_lovasz, lovasz_map, ← map_inf, f.val_map]⟩

end RealFiltration

end

/- Original module Lib.ValuedLattice.RealFiltration.LimitMap -/
@[expose] public section

/-!
# Push-forward in an ultralimit of filtrations

This file extends the push-forward of filtrations to ultralimits. The proof uses it to take the
fibre of a limit of filtrations by subbundles at a point of `ℙ¹` (step 5 of the overview, Digits),
and to reduce a limit of filtrations modulo a fixed prime (step 6, Lift). A point of the ultrapower
(`Ultrapower`) is a bounded sequence of filtrations, two sequences being identified when their
distance tends to zero along a fixed nonprincipal ultrafilter on `ℕ`.

Let `f : MetricLatticeHom L L'` be a monotone map of complete metric lattices that preserves the
dimension `val` and `⊤`. Applying `f` to every step of every term gives a map of ultralimits
(`MetricLatticeHom.mapUltralimit`). It preserves norms and is 1-Lipschitz, as on each term
(`isNormPreservingContraction_mapUltralimit`), so by the law of cosines it does not decrease inner
products. It may increase them, as `f` need not preserve meets: two distinct lines in `ℚ²` can have
the same reduction modulo `p`. The file also names the limits of filtrations with integer jumps,
divided by given scales (`RealFiltration.IsIntegralApproximation`).
-/

open Filter Topology CatZeroCone CatZeroCone.Ultralimit
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace MetricLatticeHom

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
  (f : MetricLatticeHom L L') (ξ : Ultrapower (RealFiltration L)) {x : ℕ → RealFiltration L}

/-- The push-forward of a point of an ultralimit of filtrations: apply `f` to every step of every
term of a chosen representative. The choice does not matter (`represents_mapUltralimit`). -/
def mapUltralimit : Ultrapower (RealFiltration L') := ξ.map fun _ => RealFiltration.map f

variable {ξ} in
/-- If the bounded sequence `x` has the class `ξ`, the sequence of its push-forwards is bounded and
has the class `mapUltralimit f ξ`. -/
theorem represents_mapUltralimit (hx : Represents x ξ) :
    Represents (fun i => (x i).map f) (mapUltralimit f ξ) :=
  hx.map (fun _ => RealFiltration.lipschitzWith_map f) fun _ => RealFiltration.map_zero f

variable {f} in
/-- Push-forwards compose: if `h` is `g` after `f`, the same holds on ultralimits. -/
theorem mapUltralimit_mapUltralimit {L'' : Type*} [CompleteMetricLattice L'']
    {g : MetricLatticeHom L' L''} {h : MetricLatticeHom L L''} (eq : ∀ a, g (f a) = h a) :
    g.mapUltralimit (f.mapUltralimit ξ) = h.mapUltralimit ξ :=
  (g.represents_mapUltralimit (f.represents_mapUltralimit ξ.represents_out)).unique
    (h.represents_mapUltralimit ξ.represents_out) fun _ => RealFiltration.ext fun _ => eq _

/-- **The push-forward of ultralimits is a contraction**: it preserves norms and does not increase
distances. So it commutes with scaling and does not decrease inner products. -/
theorem isNormPreservingContraction_mapUltralimit :
    IsNormPreservingContraction f.mapUltralimit where
  map_norm ξ := tendsto_nhds_unique (represents_mapUltralimit f ξ.represents_out).tendsto_norm <| by
    simpa only [RealFiltration.norm_map] using ξ.represents_out.tendsto_norm
  dist_le ξ η := by
    simpa using! dist_map_le (fun _ => RealFiltration.lipschitzWith_map f)
      (fun _ => RealFiltration.map_zero f) ξ η

end MetricLatticeHom

/-! ### Integral approximations -/

namespace RealFiltration

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L'] {q : ℕ → ℝ≥0}
  {ξ : Ultrapower (RealFiltration L)} {w : ℕ → RealFiltration L} {R : ℕ → ℕ}

variable (q ξ w R) in
/-- The filtrations `w i`, with integer jumps in `[-R i, R i]`, are an *integral approximation* of
the limit `ξ` at the scales `q i`: the quotients `w i / q i` have the ultralimit `ξ` (`Represents`).
Example: if `ξ = lim x_i` and `q i → ∞`, cut the jumps of `q i • x_i` off at `± R i` for a large
`R i` and round them down. Statements on real weights are proved for such families and pass to the
limit.
-/
structure IsIntegralApproximation : Prop where
  hasIntegerJumps i : (w i).HasIntegerJumps (R i)
  /-- The `w i`, divided by `q i`, are bounded and have the ultralimit `ξ`. -/
  represents : Represents (fun i => (q i)⁻¹ • w i) ξ

namespace IsIntegralApproximation

variable (h : IsIntegralApproximation q ξ w R)
include h

theorem map (f : MetricLatticeHom L L') :
    IsIntegralApproximation q (f.mapUltralimit ξ) (fun i => (w i).map f) R :=
  ⟨fun i => (h.hasIntegerJumps i).map f, by
    simpa only [map_smul] using f.represents_mapUltralimit h.represents⟩

theorem natCast_smul (m : ℕ) :
    IsIntegralApproximation q ((m : ℝ≥0) • ξ) (fun i => (m : ℝ≥0) • w i) (m * R ·) :=
  ⟨fun i => (h.hasIntegerJumps i).natCast_smul m, by
    simpa only [smul_comm (m : ℝ≥0)] using h.represents.smul m⟩

end IsIntegralApproximation

end RealFiltration

end
end

/- Original module New.Foundations.Filtration.FiltrationPairing -/
@[expose] public section

/-!
# Local height pairings of filtrations

This is the main file of the folder (*Basics* of the overview): heights of filtrations are sums over
places of local terms, and the file gives their rules and their construction. The model: `V` is a
vector space over a discretely valued field with uniformiser `π`, and `o ⊆ V` is a lattice (a
module). A flag `x` with integer jumps stands for the lattice `Λ = ∑ π ^ (-k) (o ∩ x_k)`, `k ∈ ℤ`;
if a basis `e_i` of `o` is adapted to `x`, with jumps `a_i`, the `π ^ (-a_i) e_i` span `Λ`. The
*degree change* `χ T` of a subspace `T` is the length of `T ∩ Λ` less that of `T ∩ o`, both modulo
`T ∩ Λ ∩ o`. The pairing `b (y, x)` sums jump times change of `χ` over the graded
pieces of `y`: for the jumps `c` on `V / T` and `c' > c` on `T` it is `c (χ V - χ T) + c' χ T`. It
is at least `⟪y, x⟫`.

A `FiltrationPairing` with the factor `ν ≥ 0` has the rules of `ν b`, for real jumps and with an
*order lattice* `L` with a real dimension in place of the subspaces. Main construction (`ofTower`):
a limit of inner products of reductions modulo `π ^ n`, with the factor one. It gives the pairing at
a prime (`Place.Pairing`; step 4 scales it by a normalised `log N𝔭`) and at a point of `ℙ¹`
(`Sections.LocalDegree`, steps 4 and 5). Main rule (`shift_right`): raising the jumps of `x` by
`c` adds `c ν` times `y.mean`, the sum of the jumps of `y` with multiplicity. Limits of filtrations
are paired by the limit of `b (y, q • x) / q` along scales `q` (`atScales`).
-/

open Filter Topology RealFiltration CatZeroCone.Ultralimit CatZeroCone
open scoped NNReal RealInnerProductSpace

/-- A real function `b (y, x)` of two filtrations (decreasing families `x_a ∈ L`, the steps) that
behaves like `ν` times the inner product. As a `BusemannPairing` it has `b (y, x) ≥ ν ⟪y, x⟫`,
`b (t y, x) = t b (y, x)` and an inequality in four points, which bounds
`b (y, x) - b (y', x) - b (y, x') + b (y', x')` by `ν d(y, y') d(x, x')`. Two more axioms tie it to
the steps and the order. It imitates a local height pairing of two flags. The example, with the
factor one, is the model in the head: `b (1_T, x)` is the degree change of `T` from the lattice `o`
to the lattice `Λ` of `x`, and `eq_lovasz` extends it to all `y`. Then
`b (1_T, 1_S) = dim (T̄ ∩ S̄)`, with bars for the reductions modulo `π`. With `q` residue classes,
the factor `ν = log q` makes the degree change `log [T ∩ Λ : T ∩ o]`, the gain in the Arakelov
degree of `T` when `Λ` replaces `o` at this place. -/
structure FiltrationPairing (L : Type*) [CompleteMetricLattice L] (ν : ℝ) extends
    BusemannPairing (RealFiltration L) ν where
  /-- Let `χ T = b (1_T, x)` be the degree change of `T`, where `1_T` has steps `⊤, T, ⊥` and jumps
  `0, 1`. If `y` has finitely many steps `⊤ = T_1 > ⋯ > T_r > T_(r + 1) = ⊥` and jumps
  `c_1 < ⋯ < c_r`, then `b (y, x) = ∑ c_i (χ T_i - χ T_(i + 1))`. This sum is the Lovász extension
  of `χ` at `y` (`RealFiltration.lovasz`). -/
  eq_lovasz : ∀ {y}, y.IsFinite → ∀ x, pair y x = y.lovasz fun T => pair (indicator T) x
  /-- If `x ≤ x'`, the difference `b (y, x') - b (y, x)` is monotone in `y`. In the example
  `Λ ⊆ Λ'`, and the length of `(T ∩ Λ') / (T ∩ Λ)` is monotone in `T`. -/
  monotone_sub : ∀ {x x'}, x ≤ x' → Monotone fun y => pair y x' - pair y x

namespace FiltrationPairing

variable {L : Type*} [CompleteMetricLattice L] {ν : ℝ} (P : FiltrationPairing L ν)
    (x y : RealFiltration L)
  (c : ℝ)

@[simp] theorem pair_indicator_bot : P.pair (indicator ⊥) x = 0 := P.zero_left x

/-- Moving the jumps of `y` up by `c` adds `c` times the degree change of `⊤`. -/
theorem shift_left : P.pair (y.shift c) x = P.pair y x + c * P.pair (indicator ⊤) x := by
  -- Both sides are continuous in `y`, so let `y` have finitely many steps.
  have continuous : Continuous (shift (L := L) · c) := by
    simp only [← coneAdd_const]
    fun_prop
  refine dense_isFinite.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) y
  rw [P.eq_lovasz (hy.shift c), P.eq_lovasz hy, lovasz_shift _ (hy.integrable_sub _),
    pair_indicator_bot, sub_zero]

/-- The degree change of the whole space is `ν` times the mean of `x`, the sum of its jumps weighted
by the dimensions of the graded pieces. -/
@[simp] theorem pair_indicator_top : P.pair (indicator ⊤) x = ν * x.mean := by
  -- The pairing is linear in a constant, and at least the inner product at `1` and at `-1`.
  have le (c : ℝ) : ν * (c * x.mean) ≤ c * P.pair (indicator ⊤) x := by
    simpa [inner_comm (const c), inner_const_right] using
      (P.inner_le (const c) x).trans_eq (P.shift_left x 0 c)
  linarith [le 1, le (-1)]

/-- **Homotheties.** Moving the jumps of `x` up by `c`, which in the model multiplies its lattice by
`π ^ (-c)`, gives `b (y, x + c) = b (y, x) + c ν mean y`. -/
theorem shift_right : P.pair y (x.shift c) = P.pair y x + c * (ν * y.mean) := by
  -- For a constant the pairing is `ν` times the inner product. This gives `≥` on adding `c`, and
  -- again on adding `-c`.
  have constant (x c) : P.pair (const c) x = ν * ⟪const c, x⟫ := by
    rw [inner_comm, inner_const_right, const, shift_left, P.zero_left, pair_indicator_top]
    ring
  have le (x c) : P.pair y x + ν * (c * y.mean) ≤ P.pair y (x.shift c) := by
    simpa only [coneAdd_const, inner_comm (const c), inner_const_right] using
      P.pair_add_inner_le_pair_coneAdd_of_pair_le y (constant x c).le
  have back := le (x.shift c) (-c)
  rw [x.shift_shift, add_neg_cancel, x.shift_zero] at back
  linarith [le x c]

/-! ### Constructions -/

/-- The pairing `c b (y, e • x)` for `c, e ≥ 0`, with the factor `c e ν`. Its four-point inequality
is that of `b` with all arguments scaled by `e`, multiplied by `c / e`. -/
noncomputable def scale (e : ℝ≥0) {c ν' : ℝ} (hc : 0 ≤ c) (weight : ν' = c * e * ν) :
    FiltrationPairing L ν' where
  pair y x := c * P.pair y (e • x)
  weight_nonneg := weight ▸ by positivity [P.weight_nonneg]
  inner_le y x := by
    grw [← P.inner_le, CatZeroCone.inner_smul_right, weight, mul_left_comm ν, mul_assoc,
      mul_assoc]
  smul_left t y x := by rw [P.smul_left, mul_left_comm]
  four_points y y' x x' := by
    obtain rfl | pos := eq_zero_or_pos e
    · simp [BusemannPairing.zero_right, weight]
    have law := P.four_points (e • y) (e • y') (e • x) (e • x')
    simp only [P.smul_left, dist_smul_smul, CatZeroCone.norm_smul] at law
    refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
    rw [weight]
    linear_combination c * law
  eq_lovasz hy x := by simp only [lovasz_const_mul, ← P.eq_lovasz hy]
  monotone_sub le := by
    simpa only [mul_sub] using! (P.monotone_sub (smul_le_smul_of_le e le)).const_mul hc

section

variable {q : ℕ → ℝ≥0} (pos : ∀ i, 0 < q i)

/-- The pairing `b = P.pair` seen at a sequence of scales `q i > 0` (`pos`). It lives on the
ultrapower of the cone of filtrations (`Ultralimit`: bounded sequences, up to distance tending to
zero) and pairs the classes of `y`, `x` by the limit of `b (y i, q i • x i) / q i` along the
nonprincipal ultrafilter `hyperfilter ℕ`. For `q i → ∞` it keeps the part of `b (y, ·)` that grows
linearly and forgets bounded errors. In the model let `y i`, `x i` be indicators of two lines that
agree modulo `π ^ m i` and no further; if `m i / q i → c` it is `min 1 c`, so a fixed congruence is
not seen. Steps 5 and 6 of the overview pair limits of filtrations in this way
(`localParabolicDegree`, `HeightOneSpectrum.pairing`). -/
noncomputable def atScales : BusemannPairing (Ultrapower (RealFiltration L)) ν :=
  .ultralimit _ fun i =>
    (P.scale (q i) (inv_nonneg.2 (q i).2) (by simp [(pos i).ne'])).toBusemannPairing

/-- The pairing `atScales` may be computed on any families that represent the two points. -/
theorem tendsto_atScales {x y : ℕ → RealFiltration L} {ξ η} (hy : Represents y η)
    (hx : Represents x ξ) :
    Tendsto (fun i => P.pair (y i) (q i • x i) / q i) (hyperfilter ℕ)
      (𝓝 ((P.atScales pos).pair η ξ)) := by
  simpa only [div_eq_inv_mul] using! BusemannPairing.tendsto_pair _ hy hx

variable {P} in
/-- A map of lattices that keeps the pairings of filtrations keeps their limits `atScales`. -/
theorem atScales_mapUltralimit {L' : Type*} [CompleteMetricLattice L'] {P' : FiltrationPairing L' ν}
    {f : MetricLatticeHom L L'} (eq : ∀ y x, P'.pair (y.map f) (x.map f) = P.pair y x) (η ξ) :
    (P'.atScales pos).pair (f.mapUltralimit η) (f.mapUltralimit ξ) = (P.atScales pos).pair η ξ := by
  -- Both sides are limits of pairings of representatives, and these agree term by term.
  have out (ξ : Ultrapower (RealFiltration L)) := ξ.represents_out
  refine tendsto_nhds_unique (P'.tendsto_atScales pos (f.represents_mapUltralimit (out η))
    (f.represents_mapUltralimit (out ξ))) ?_
  simpa only [← RealFiltration.map_smul, eq] using P.tendsto_atScales pos (out η) (out ξ)

end

open Finset in
/-- The sum of finitely many pairings; the factors add. The axioms are linear in the pairing, so
they add up. -/
noncomputable def sum {ι : Type*} (s : Finset ι) {μ : ι → ℝ} (P : ∀ i, FiltrationPairing L (μ i))
    (hν : ν = ∑ i ∈ s, μ i) : FiltrationPairing L ν where
  pair y x := ∑ i ∈ s, (P i).pair y x
  weight_nonneg := hν ▸ sum_nonneg fun i _ => (P i).weight_nonneg
  inner_le y x := by simpa only [hν, sum_mul] using sum_le_sum fun i _ => (P i).inner_le y x
  smul_left t y x := by simp only [BusemannPairing.smul_left, mul_sum]
  four_points y y' x x' := by
    simpa only [hν, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_add_distrib] using
      sum_le_sum fun i _ => (P i).four_points y y' x x'
  eq_lovasz hy x :=
    (sum_congr rfl fun i _ => (P i).eq_lovasz hy x).trans (hy.lovasz_sum ..).symm
  monotone_sub le _ _ h := by
    simpa only [sum_sub_distrib] using! sum_le_sum fun i _ => (P i).monotone_sub le h

variable {L' : ℕ+ → Type*} [∀ n, CompleteMetricLattice (L' n)]
  (f : ∀ n, MetricLatticeHom L (L' n)) (Ξ : ∀ n, RealFiltration (L' n))

/-- **The pairing of a tower.** Let `f n` be monotone maps to order lattices `L' n` that preserve
the dimension `val` and `⊤`, and `Ξ n` filtrations of the `L' n`. This *tower* is only a sequence;
no maps between the `L' n` are asked for. The pairing of `y` and `x`, with the factor one, is the
limit over `n` of `⟪f y, Ξ ∔ f x⟫ - ⟪f y, Ξ⟫` along a nonprincipal ultrafilter; `f` acts step by
step, and `∔` is the sum of filtrations, which for flags adds the jumps in a common adapted basis.
The terms are bounded by `‖x‖ ‖y‖`, even if the base points `Ξ n` tend to infinity.

In the model `L' n` holds the submodules of `o / π ^ n o` with `val = length / n`, and `f n T` is
the image of `T ∩ o`. Up to a shift of all jumps by `-n`, which cancels in the difference, the
step of `Ξ n` at `k` is the image of `π ^ k o`, and that of `Ξ n ∔ f x` is the image of
`π ^ k Λ ∩ o`. For `y = 1_T` the term sums over `k` the difference of the `val` of `T` in these two
steps. For all but boundedly many of the `n` values of `k` this is `χ T / n`, so the limit is `χ T`.
In rank one, if `x` has the jump `a`, then `Ξ n ∔ f x` is `Ξ n` with all jumps raised by `a`, and
for `y = 1_V` each term is `a`, the length of `π ^ (-a) o` relative to `o`. A second example is
given by polynomials of degree less than `n`, with the order of vanishing at a point. -/
noncomputable def ofTower : FiltrationPairing L 1 :=
  let Q (n) := (BusemannPairing.ofPoint (Ξ n)).comap (isNormPreservingContraction_map (f n))
  let P := (BusemannPairing.ultralimit (hyperfilter ℕ+) Q).comap
    isConeEmbedding_ofConst.isNormPreservingContraction
  have pair (y x) : Tendsto (Q · |>.pair y x) (hyperfilter ℕ+) (𝓝 (P.pair y x)) :=
    BusemannPairing.tendsto_pair _ (.const y) (.const x)
  { toBusemannPairing := P
    eq_lovasz {y} hy x := by
      have level (n) : (Q n).pair y x = lovasz (fun S => (Q n).pair (indicator S) x) y := by
        simpa only [lovasz_map, ← RealFiltration.map_indicator] using!
          inner_sub_inner_eq_lovasz (y.map (f n)) (Ξ n ∔ x.map (f n)) (Ξ n)
      have limit := (hy.continuous_lovasz.tendsto _).comp
        (tendsto_pi_nhds.2 fun S => pair (indicator S) x)
      exact tendsto_nhds_unique ((pair y x).congr level) limit
    monotone_sub {x x'} le := by
      have level (n) : Monotone fun y => (Q n).pair y x' - (Q n).pair y x := by
        simpa only [Q, BusemannPairing.comap, BusemannPairing.ofPoint, sub_sub_sub_cancel_right]
          using! (monotone_inner_sub (coneAdd_mono le_rfl (map_mono _ le))).comp (map_mono _)
      exact monotone_of_frequently_monotone_of_tendsto (.of_forall level)
        fun _ => (pair ..).sub (pair ..) }

/-- The pairing of a tower is the limit of the pairings seen from the base points. -/
theorem tendsto_ofTower :
    Tendsto (fun n => ⟪y.map (f n), Ξ n ∔ x.map (f n)⟫ - ⟪y.map (f n), Ξ n⟫) (hyperfilter ℕ+)
      (𝓝 ((ofTower f Ξ).pair y x)) :=
  BusemannPairing.tendsto_pair _ (.const y) (.const x)

/-- Positive integers tend to infinity along the nonprincipal ultrafilter. -/
theorem _root_.PNat.tendsto_hyperfilter_atTop : Tendsto PNat.val (hyperfilter ℕ+) atTop := by
  simpa only [Nat.cofinite_eq_atTop] using
    PNat.coe_injective.tendsto_cofinite.mono_left hyperfilter_le_cofinite

variable {f} in
/-- **The limit does not see small changes.** The degree change `b (1_S, x)` for the pairing of a
tower may be computed on any elements `A n` within `O(1 / n)` of the images `f n S`. This is needed
as reduction modulo `π ^ n` commutes with images and kernels only up to such errors. -/
theorem tendsto_ofTower_indicator {S} {A : ∀ n, L' n} {C : ℝ}
    (near : ∀ n : ℕ+, n * dist (f n S) (A n) ≤ C) :
    Tendsto (fun n => ⟪indicator (A n), Ξ n ∔ x.map (f n)⟫ - ⟪indicator (A n), Ξ n⟫)
      (hyperfilter ℕ+) (𝓝 ((ofTower f Ξ).pair (indicator S) x)) := by
  -- The pairings are `‖x‖`-Lipschitz, and the indicators are within `√(C / n)`.
  let b (n y) := (BusemannPairing.ofPoint (Ξ n)).pair y (x.map (f n))
  have error (n : ℕ+) := calc |b n ((indicator S).map (f n)) - b n (indicator (A n))|
    _ ≤ ‖x‖ * √(dist (f n S) (A n)) := by
        grw [BusemannPairing.abs_pair_sub_le]
        simp [RealFiltration.norm_map, RealFiltration.map_indicator, dist_indicator_indicator]
    _ ≤ ‖x‖ * √(C / n) := by
        grw [(le_div_iff₀' (by simp)).2 (near n)]
        exact CatZeroCone.norm_nonneg x
  have small : Tendsto (fun n : ℕ => ‖x‖ * √(C / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).sqrt.const_mul ‖x‖
  exact (tendsto_ofTower ..).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) error (small.comp PNat.tendsto_hyperfilter_atTop))

end FiltrationPairing

end
