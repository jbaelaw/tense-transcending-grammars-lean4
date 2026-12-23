module
public import Mathlib
public import ArithmeticBlocks.Fields
public import ArithmeticBlocks.Foundations
public import ArithmeticBlocks.Analysis

/- Derived from abc-lean 6b1a33c. Imports grouped and file scopes isolated.
   See LICENSE, NOTICE and the provenance manifest. -/

/- Original module Lib.CommAlg.Localization.HomOn -/
@[expose] public section

/-!
# Functions that are homomorphisms on a subring

This file gives the rules for computing with a partially defined homomorphism, such as the value of
a rational function at a point or the residue at a valuation. Such a map is a homomorphism only on
the subring `A` of the functions that are regular there. We regard it as a function `z : K → F` on
the whole ring, with arbitrary values outside `A`, and state the property as `IsRingHomOn z A`, or
as `IsAlgHomOn R z A` if `A` contains the scalars `R` and `z` is compatible with them.

On elements of `A` such a function commutes with sums, products, determinants and polynomials
(`IsRingHomOn.map_det`, `IsAlgHomOn.map_aeval`), and for fields with the inverses of units of `A`.
The rules follow from those for the restriction `A →+* F` (`IsRingHomOn.toRingHom`). They are used
for places of curves (`Lib.Curve.Place`), values of rational functions on schemes
(`Lib.Scheme.FunctionValue`) and values of meromorphic functions. The file opens with the case
without poles, evaluation on an algebra of functions (`Subalgebra.eval`).
-/

/-- Evaluation at the point `x`, as a homomorphism on an algebra `S` of functions. -/
def Subalgebra.eval {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Subalgebra R (X → A)} (x : X) : S →ₐ[R] A :=
  (Pi.evalAlgHom R _ x).comp S.val

@[simp] theorem Subalgebra.eval_apply {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Subalgebra R (X → A)} (x : X) (f : S) : S.eval x f = f.1 x := rfl

variable {R K F S ι : Type*} [CommRing R] [SetLike S K]

/-- The function `z`, defined on all of `K`, restricts to a ring homomorphism on the subring `A`;
its values outside `A` are arbitrary. The model is evaluation of rational functions at a point, with
`A` the local ring of the point. -/
structure IsRingHomOn [CommRing K] [CommRing F] (z : K → F) (A : S) : Prop where
  map_one : z 1 = 1
  /-- The function is additive on `A`. -/
  map_add {f g : K} : f ∈ A → g ∈ A → z (f + g) = z f + z g
  /-- The function is multiplicative on `A`. -/
  map_mul {f g : K} : f ∈ A → g ∈ A → z (f * g) = z f * z g

variable (R) in
/-- The subring `A` of the `R`-algebra `K` contains the scalars, and the function `z` on `K`
restricts to a homomorphism of `R`-algebras on `A`. -/
structure IsAlgHomOn [CommRing K] [CommRing F] [Algebra R K] [Algebra R F] (z : K → F) (A : S) :
    Prop extends IsRingHomOn z A where
  /-- The scalars lie in `A`. -/
  algebraMap_mem (c : R) : algebraMap R K c ∈ A
  /-- Each scalar is its own value. -/
  map_algebraMap (c : R) : z (algebraMap R K c) = algebraMap R F c

/-! ### Ring homomorphisms -/

namespace IsRingHomOn

section Ring

variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f g : K}

/-- A function that agrees on `A` with a ring homomorphism is a homomorphism on `A`. -/
theorem of_ringHom (ψ : A →+* F) (eq : ∀ a : A, z a = ψ a) : IsRingHomOn z A where
  map_one := (eq 1).trans ψ.map_one
  map_add {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_add, ← eq, AddMemClass.coe_add]
  map_mul {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_mul, ← eq, MulMemClass.coe_mul]

variable (h : IsRingHomOn z A)

/-- The restriction of `z` to the subring `A`, as a ring homomorphism. -/
def toRingHom : A →+* F :=
  RingHom.mk' ⟨⟨fun f ↦ z f, h.map_one⟩, fun f g ↦ h.map_mul f.2 g.2⟩ fun f g ↦ h.map_add f.2 g.2

@[simp] theorem toRingHom_apply (f : A) : h.toRingHom f = z f := rfl

include h

theorem map_zero : z 0 = 0 :=
  h.toRingHom.map_zero

theorem map_neg (hf : f ∈ A) : z (-f) = -z f :=
  h.toRingHom.map_neg ⟨f, hf⟩

theorem map_sub (hf : f ∈ A) (hg : g ∈ A) : z (f - g) = z f - z g :=
  h.toRingHom.map_sub ⟨f, hf⟩ ⟨g, hg⟩

theorem map_pow (hf : f ∈ A) (n : ℕ) : z (f ^ n) = z f ^ n :=
  h.toRingHom.map_pow ⟨f, hf⟩ n

theorem map_sum {I : Finset ι} {u : ι → K} (hu : ∀ i ∈ I, u i ∈ A) :
    z (∑ i ∈ I, u i) = ∑ i ∈ I, z (u i) := by
  rw [← I.sum_coe_sort, ← I.sum_coe_sort]
  simpa only [toRingHom_apply, AddSubmonoidClass.coe_finsetSum] using
    _root_.map_sum h.toRingHom (fun i : I ↦ ⟨u i, hu i i.2⟩) Finset.univ

/-- The function `z` commutes with sums of products of elements of `A`. -/
theorem map_sum_mul [Fintype ι] {u v : ι → K} (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∈ A) :
    z (∑ i, u i * v i) = ∑ i, z (u i) * z (v i) := by
  simp only [h.map_sum fun i _ ↦ mul_mem (hu i) (hv i), h.map_mul (hu _) (hv _)]

/-- The function `z` commutes with the determinant of a matrix with entries in `A`. -/
theorem map_det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} (hM : ∀ i j, M i j ∈ A) :
    z M.det = (M.map z).det := by
  let N : Matrix ι ι A := .of fun i j ↦ ⟨M i j, hM i j⟩
  calc z M.det = z (N.det : A) := congrArg z ((SubringClass.subtype A).map_det N).symm
    _ = (M.map z).det := h.toRingHom.map_det N

end Ring

section Field

variable [Field K] [Field F] {z : K → F} {A : S} {f g : K} (h : IsRingHomOn z A)
include h

theorem map_mul_map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) (ne : f ≠ 0) : z f * z f⁻¹ = 1 := by
  rw [← h.map_mul hf inv, mul_inv_cancel₀ ne, h.map_one]

/-- A unit of `A` has a nonzero value. -/
theorem map_ne_zero (hf : f ∈ A) (inv : f⁻¹ ∈ A) (ne : f ≠ 0) : z f ≠ 0 :=
  left_ne_zero_of_mul_eq_one (h.map_mul_map_inv hf inv ne)

variable [SubringClass S K]

theorem map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) : z f⁻¹ = (z f)⁻¹ := by
  obtain rfl | ne := eq_or_ne f 0
  · rw [inv_zero, h.map_zero, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (h.map_mul_map_inv hf inv ne)

theorem map_div (hf : f ∈ A) (hg : g ∈ A) (inv : g⁻¹ ∈ A) : z (f / g) = z f / z g := by
  rw [div_eq_mul_inv, h.map_mul hf inv, h.map_inv hg inv, div_eq_mul_inv]

theorem map_zpow (hf : f ∈ A) (inv : f⁻¹ ∈ A) (n : ℤ) : z (f ^ n) = z f ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.map_pow hf n
  · simpa [h.map_inv hf inv] using h.map_pow inv n

end Field

end IsRingHomOn

/-! ### Algebra homomorphisms -/

namespace IsAlgHomOn

variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f : K}
  [Algebra R K] [Algebra R F] (h : IsAlgHomOn R z A)

/-- The subring `A`, which contains the scalars, as an `R`-subalgebra of `K`. -/
def subalgebra : Subalgebra R K := { Subring.ofClass A with algebraMap_mem' := h.algebraMap_mem }

/-- Let the function `z` be an algebra homomorphism on the subring `A`. This is its restriction to a
subalgebra `B ⊆ A`, as a homomorphism of `R`-algebras. -/
def toAlgHom {B : Subalgebra R K} (le : (B : Set K) ⊆ A) : B →ₐ[R] F where
  __ := h.toRingHom.comp (B.val.toRingHom.codRestrict A fun f ↦ le f.2)
  commutes' := h.map_algebraMap

@[simp] theorem toAlgHom_apply {B : Subalgebra R K} (le : (B : Set K) ⊆ A) (f : B) :
    h.toAlgHom le f = z f := rfl

include h

omit [SubringClass S K] in
theorem restrictScalars (R₀ : Type*) [CommRing R₀] [Algebra R₀ R] [Algebra R₀ K] [Algebra R₀ F]
    [IsScalarTower R₀ R K] [IsScalarTower R₀ R F] : IsAlgHomOn R₀ z A where
  __ := h.toIsRingHomOn
  algebraMap_mem c := IsScalarTower.algebraMap_apply R₀ R K c ▸ h.algebraMap_mem _
  map_algebraMap c := by
    rw [IsScalarTower.algebraMap_apply R₀ R K, h.map_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem map_smul (c : R) (hf : f ∈ A) : z (c • f) = c • z f :=
  _root_.map_smul (h.toAlgHom (B := h.subalgebra) subset_rfl) c ⟨f, hf⟩

theorem map_sum_smul {I : Finset ι} (c : ι → R) {u : ι → K} (hu : ∀ i ∈ I, u i ∈ A) :
    z (∑ i ∈ I, c i • u i) = ∑ i ∈ I, c i • z (u i) := by
  rw [h.map_sum fun i hi ↦ h.subalgebra.smul_mem (hu i hi) (c i)]
  exact Finset.sum_congr rfl fun i hi ↦ h.map_smul (c i) (hu i hi)

open MvPolynomial

theorem aeval_mem {u : ι → K} (hu : ∀ i, u i ∈ A) (P : MvPolynomial ι R) : aeval u P ∈ A :=
  eval₂_mem (fun _ _ ↦ h.algebraMap_mem _) hu

/-- For elements `u i` of `A` and a polynomial `P` over `R`, the value of `P(u)` is `P(z ∘ u)`. -/
theorem map_aeval {u : ι → K} (hu : ∀ i, u i ∈ A) (P : MvPolynomial ι R) :
    z (aeval u P) = aeval (fun i ↦ z (u i)) P := by
  -- Evaluate `P` in the subalgebra `A`, on which `z` is an algebra homomorphism.
  lift u to ι → h.subalgebra using hu
  rw [Subalgebra.mvPolynomial_aeval_coe]
  exact comp_aeval_apply u (h.toAlgHom subset_rfl) P

end IsAlgHomOn

end

/- Original module Lib.CommAlg.Etale.Trdeg -/
@[expose] public section

/-!
# Unramified extensions and transcendence degrees

This file provides what is needed to compute the dimension of a variety, as a transcendence degree,
from an étale map to affine space. An unramified extension of domains, essentially of finite type,
is algebraic (`Algebra.isAlgebraic_of_formallyUnramified`), because such an extension of fields is
separable. An algebraic extension does not change the transcendence degree
(`Algebra.trdeg_eq_of_isAlgebraic`), so a domain has that of its fraction field. This is used for
étale coordinates and for the function fields of curves and varieties.
-/

namespace Algebra

/-- An extension of domains that is formally unramified and essentially of finite type is
algebraic. -/
theorem isAlgebraic_of_formallyUnramified (D S : Type*) [CommRing D] [IsDomain D] [CommRing S]
    [IsDomain S] [Algebra D S] [FaithfulSMul D S] [FormallyUnramified D S] [EssFiniteType D S] :
    Algebra.IsAlgebraic D S := by
  -- The extension of fraction fields is unramified, hence separable.
  let := FractionRing.liftAlgebra D (FractionRing S)
  have : FormallyUnramified (FractionRing D) (FractionRing S) := .of_restrictScalars D _ _
  have : EssFiniteType (FractionRing D) (FractionRing S) := .of_comp D _ _
  have separable := FormallyUnramified.isSeparable (FractionRing D) (FractionRing S)
  exact (IsFractionRing.isAlgebraic_iff' D S (FractionRing S)).2
    (IsFractionRing.comap_isAlgebraic_iff.2 separable.isAlgebraic)

/-- An algebraic extension of domains does not change the transcendence degree. -/
theorem trdeg_eq_of_isAlgebraic.{u} (F : Type*) (R S : Type u) [CommRing F] [CommRing R]
    [CommRing S] [IsDomain S] [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
    [FaithfulSMul F R] [FaithfulSMul R S] [Algebra.IsAlgebraic R S] : trdeg F S = trdeg F R := by
  have : Nontrivial F := (algebraMap F S).domain_nontrivial
  rw [← trdeg_add_eq F R (A := S), trdeg_eq_zero (R := R) (A := S), add_zero]

/-- A domain `S` and its fraction field `K` have the same transcendence degree over a subring
`R`. -/
theorem trdeg_eq_of_isFractionRing.{u} (R : Type*) (S K : Type u) [CommRing R] [CommRing S]
    [Field K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [FaithfulSMul R S]
    [IsFractionRing S K] : trdeg R S = trdeg R K :=
  have : Nontrivial S := (algebraMap S K).domain_nontrivial
  have : Algebra.IsAlgebraic S K := IsLocalization.isAlgebraic K (nonZeroDivisors S)
  (trdeg_eq_of_isAlgebraic R S K).symm

end Algebra

end

/- Original module Definitions.Variety.RationalFunction -/
@[expose] public section

/-!
# Rational functions on an integral scheme

The local rings of an integral scheme are viewed as subrings of its function field, so that regular
functions are special rational functions. This file defines the constant functions, the local ring
at a point, and what it means for a rational function to vanish, to be a unit or to take a value at
a point. Curves (`SmoothCurve`) and smooth proper varieties (`SmoothProperVariety`) rest on it.

For points with values in rings, as on abelian varieties, `AlgebraicGeometry.sectionValue` evaluates
sections over open sets instead.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- For an integral scheme `X` over `Spec R`, the homomorphism that sends an element of `R` to the
constant rational function on `X`, its pull-back along `t`. It is injective when `R` is a field. -/
def constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

variable {X : Scheme.{0}} [IsIntegral X]

/-- The local ring of an integral scheme at `x`, as the subring of the function field that consists
of the rational functions regular at `x`. -/
def localRing (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- The rational function `f` is regular at `x` and vanishes there: it lies in the maximal ideal of
the local ring at `x`. -/
def VanishesAt (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

/-- The rational function `f` is a unit of the local ring at `x`: it is regular at `x` and does not
vanish there. -/
def IsUnitAt (x : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ localRing x ∧ f⁻¹ ∈ localRing x

/-- The rational function `f` is regular at the `L`-valued point `p` and takes the value `z`
there. This holds for exactly one `z` if `f` is regular at the image of `p`, and else for none. -/
def HasValue {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

end AlgebraicGeometry.Scheme

end
end

/- Original module Definitions.Curve.Basic -/
@[expose] public section

/-!
# Smooth proper curves over a field

A curve over a field `F` is a smooth, proper, geometrically integral scheme of dimension one over
`F` (`SmoothCurve`). This file defines its function field, its regular differentials and genus,
its rational points, extension of the ground field, and good reduction at a valuation ring.
Local rings of an integral scheme are viewed as subrings of its function field, so that regular
functions and regular differentials are special rational ones.

`SmoothCurve` is a structure of its own rather than a `SmoothProperVariety` of dimension one: it
asks more, that the curve be geometrically integral, so that the genus and base change behave as
usual.
-/

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

noncomputable section

/-- The span over `k` of the differentials `c du` with `c` and `u` in `A`. For the local ring `A`
of a smooth point of a variety with function field `K`, these are the rational differentials that
are regular at the point. -/
def Curve.formsOn (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (A : Set K) :
    Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

/-- A smooth, proper, geometrically integral curve over the field `F`. -/
structure SmoothCurve (F : Type) [Field F] : Type 1 where
  /-- The underlying scheme. -/
  X : Scheme.{0}
  /-- The structure morphism. -/
  hom : X ⟶ Spec (.of F)
  /-- The curve is smooth of dimension one over `F`. -/
  [smooth : SmoothOfRelativeDimension 1 hom]
  /-- The curve is proper over `F`. -/
  [proper : IsProper hom]
  /-- The curve stays integral after every extension of the ground field. -/
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve

attribute [instance] smooth proper integral

variable {F : Type} [Field F] (C : SmoothCurve F)

/-- A geometrically integral scheme over a field is integral. -/
instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

/-- The function field `F(C)`. -/
abbrev field : Type := C.X.functionField

/-- The function field contains `F` as the constant functions. -/
instance : Algebra F C.field := (Scheme.constants C.hom).toAlgebra

/-- The space `H⁰(C, Ω¹)` of the rational differentials that are regular at every point. -/
def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, Curve.formsOn F (Scheme.localRing x)

/-- The genus: the dimension over `F` of the space of regular differentials. This space is
finite-dimensional as `C` is proper, so the default value `0` of `finrank` does not occur. See
`Theorems.riemannRoch_genus` and `Theorems.genus_eq_of_isBaseChange`. -/
def genus : ℕ := finrank F C.forms

/-- The set `C(F)` of rational points: the sections of `C ⟶ Spec F`. -/
def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

/-- The closed point of the scheme that underlies a rational point. -/
def Point.centre {C : SmoothCurve F} (x : C.Point) : C.X := x.1 (IsLocalRing.closedPoint F)

variable {C} in
/-- The curve `C'` over `E` is the base change `C ×_F E`, and `p` is its projection to `C`. -/
def IsBaseChange {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

/-- The curve has good reduction at the valuation ring `O` of `F`: it is the generic fibre of a
smooth proper scheme over `O`. No extension of `F` is allowed, and the notion concerns the curve,
not its Jacobian. For `O = F` it always holds. -/
def HasGoodReduction (O : ValuationSubring F) : Prop :=
  ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
    Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

/-- A curve over a number field has good reduction at every prime outside the finite set `S`.
The set `S` may also contain primes of good reduction. -/
def IsGoodOutside {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, C.HasGoodReduction (l.valuation F).valuationSubring

end SmoothCurve

end
end

/- Original module Lib.Curve.Defs -/
@[expose] public section

/-!
# Function fields of one variable: definitions

This file defines the basic notions of the theory of algebraic curves in the language of function
fields. Let `K / k` be a field extension. It is a function field of one variable (`IsFunctionField`)
if `K` is finite and separable over `k(t)` for some transcendental `t`. A place (`Place`) is a
normalised discrete valuation of `K` that is trivial on `k`, written multiplicatively: it sends
`f ≠ 0` to `exp (-ord f)`, so `f` is regular at the place if and only if its valuation is at most
`1`.

The file defines divisors, their degrees and Riemann–Roch spaces (`Divisor.sections`), the divisors
of functions and of Kähler differentials (`div`, `divForm`), and the genus as the dimension of the
space of regular differentials (`genus`). The notions that involve differentials are the classical
ones when `k` is perfect. The field `k` is not assumed to be algebraically closed in `K`; that is
the separate hypothesis `IsIntegrallyClosedIn k K`, which the genus also needs to be the classical
one. The rest of the theory of curves is built on this file.

Reference: Dedekind, Weber, Theorie der algebraischen Functionen einer Veränderlichen, 1882;
Stichtenoth, Algebraic Function Fields and Codes, 1993 (2nd edition 2009).
-/

open IntermediateField Module WithZero
open scoped TensorProduct

noncomputable section

namespace Curve

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

/-- The element `t` is a separating element of `K / k`: it is transcendental over `k`, and `K` is a
finite separable extension of `k(t)`. -/
structure IsSeparating (t : K) : Prop where
  transcendental : Transcendental k t
  finite : FiniteDimensional k⟮t⟯ K
  separable : Algebra.IsSeparable k⟮t⟯ K

variable (K) in
/-- The extension `K / k` is a separably generated function field of one variable: it has a
separating element. -/
class IsFunctionField : Prop where
  exists_isSeparating : ∃ t : K, IsSeparating k t

/-! ### Places -/

variable (K) in
/-- A place of `K / k`, that is, a closed point of the curve: a discrete valuation of `K` with value
group `ℤ` that is trivial on `k`. It is written multiplicatively, with the value `exp (-1)` at a
uniformiser. -/
def Place := {v : Valuation K ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k K a) = 1}

namespace Place

variable {k} (P : Place k K)

/-- The order of vanishing of `f` at `P` (with `ord 0 = 0`). The rules for products, quotients and
powers are those of `Valuation.ord`. -/
abbrev ord (f : K) : ℤ := P.1.ord f

/-- The valuation ring of `P`: the functions regular at `P`. -/
def ring : ValuationSubring K := P.1.valuationSubring

instance : P.1.IsTrivialOn k where
  eq_one := P.2.2

theorem algebraMap_mem_ring (a : k) : algebraMap k K a ∈ P.ring :=
  Valuation.IsTrivialOn.valuation_algebraMap_le_one P.1 a

/-- Multiplication by a constant, possibly zero, does not increase the valuation. -/
theorem valuation_smul_le (a : k) (f : K) : P.1 (a • f) ≤ P.1 f := by
  rw [Algebra.smul_def, map_mul]
  exact mul_le_of_le_one_left' (P.algebraMap_mem_ring a)

instance : Algebra k P.ring := (ValuationSubring.IsOver.toSubalgebra P.algebraMap_mem_ring).algebra

instance : IsScalarTower k P.ring K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The residue field of `P`. -/
abbrev ResidueField : Type _ := IsLocalRing.ResidueField P.ring

/-- The degree of `P`: the degree of its residue field over `k`, and `0` if that is infinite. -/
def deg : ℕ := finrank k P.ResidueField

/-- A chosen uniformiser at `P`: a function with a simple zero there. -/
def uniformizer : K := (P.2.1 (exp (-1))).choose

/-- The value `f(P) ∈ k` of a function regular at a place of degree one: its residue class, which
is a constant. The two left inverses, which read a function in the valuation ring and a residue
class in `k`, extend the value in an arbitrary `k`-linear way to the other functions. -/
def value : K →ₗ[k] k :=
  (Algebra.linearMap k P.ResidueField).leftInverse ∘ₗ
    (IsScalarTower.toAlgHom k P.ring P.ResidueField).toLinearMap ∘ₗ
      (IsScalarTower.toAlgHom k P.ring K).toLinearMap.leftInverse

/-- The functions regular off `P`: the coordinate ring of the affine curve that is left when the
place `P` is removed. -/
def affineRing : Subalgebra k K where
  carrier := {f | ∀ Q ≠ P, Q.1 f ≤ 1}
  mul_mem' hf hg Q ne := Q.ring.mul_mem _ _ (hf Q ne) (hg Q ne)
  add_mem' hf hg Q ne := Q.1.map_add_le (hf Q ne) (hg Q ne)
  algebraMap_mem' a Q _ := Q.algebraMap_mem_ring a

end Place

/-! ### Divisors -/

variable (K) in
/-- The divisors of `K / k`: the finite formal sums of places with integer coefficients. -/
abbrev Divisor := Place k K →₀ ℤ

namespace Divisor

variable {k}

/-- The degree `∑ D(P) deg P` of a divisor. -/
def deg : Divisor k K →+ ℤ := Finsupp.weight fun P ↦ (P.deg : ℤ)

/-- The Riemann–Roch space `L(D)`: zero and the nonzero functions `f` with `div f + D ≥ 0`. -/
def sections (D : Divisor k K) : Submodule k K where
  carrier := {f | ∀ P : Place k K, P.1 f ≤ exp (D P)}
  add_mem' hf hg P := P.1.map_add_le (hf P) (hg P)
  zero_mem' P := by simp
  smul_mem' a f hf P := (P.valuation_smul_le a f).trans (hf P)

/-- The dimension `ℓ(D)` over `k` of the Riemann–Roch space of `D`, and `0` if that is infinite. -/
def ell (D : Divisor k K) : ℕ := finrank k D.sections

end Divisor

/-- The principal divisor `∑ ord_P(f) P` of a function; it is zero for `f = 0`, and if `f` has
infinitely many zeros or poles. -/
def div (f : K) : Divisor k K := ∑ᶠ P, .single P (P.ord f)

/-- The divisor of poles of a function: the negative part of its principal divisor, an effective
divisor. Like `div`, it is zero if `f` has infinitely many zeros or poles. -/
def poles (f : K) : Divisor k K := (div k f)⁻

/-! ### Differentials -/

/-- The Kähler differential `df` of a function `f`, relative to the constant field `k`. -/
abbrev diff (f : K) : Ω[K⁄k] := KaehlerDifferential.D k K f

/-- The ratio `ω / η` of two differentials: for `η ≠ 0`, the function `c` with `ω = c • η`. It
exists in a function field of one variable; in general the definition takes a linear left inverse of
`c ↦ c • η`. It is zero for `η = 0`. -/
def formRatio {k : Type*} [Field k] [Algebra k K] (ω η : Ω[K⁄k]) : K :=
  (LinearMap.toSpanSingleton K _ η).leftInverse ω

variable {k} in
/-- The vector field dual to a nonzero differential `η`: the derivation `f ↦ df / η`. It is zero
for `η = 0`. -/
def dualVectorField (η : Ω[K⁄k]) : Derivation k K K :=
  (LinearMap.toSpanSingleton K _ η).leftInverse.compDer (KaehlerDifferential.D k K)

/-- The derivation `d/dt`, which sends `f` to `df / dt`, for a separating element `t`. It is zero if
`dt = 0`. -/
def derivation (t : K) : Derivation k K K := dualVectorField (diff k t)

variable (K) in
/-- The differentials regular at every place: those that are, at each place, a sum of terms `c du`
with `c` and `u` regular there. -/
def regularForms : Submodule k Ω[K⁄k] := ⨅ P : Place k K, formsOn k (P.ring : Set K)

variable (K) in
/-- The genus: the dimension over `k` of the space of regular differentials, and `0` if that is
infinite. -/
def genus : ℕ := finrank k (regularForms k K)

variable {k} in
/-- The order of a differential `ω` at `P`: the order of `f`, where `ω = f du` for the chosen
uniformiser `u` at `P`. It is `0` for `ω = 0` and for `du = 0`. -/
def Place.ordForm (P : Place k K) (ω : Ω[K⁄k]) : ℤ := P.ord (formRatio ω (diff k P.uniformizer))

variable {k} in
/-- The divisor of a differential. For `dt ≠ 0`, the form `h (dt)ⁿ` is regular if and only if `h`
lies in the Riemann–Roch space of `n • divForm (diff k t)`. The divisor is zero for `ω = 0`, and if
the order is nonzero at infinitely many places. -/
def divForm (ω : Ω[K⁄k]) : Divisor k K := ∑ᶠ P, .single P (P.ordForm ω)

end Curve

end
end

/- Original module Lib.Curve.FunctionField -/
@[expose] public section

/-!
# Function fields and separating elements

This file gives criteria for a field extension `K/k` to be a function field of one variable, and for
an element to be separating. An element `t` is separating if it is transcendental over `k` and
`K/k(t)` is finite and separable (`IsSeparating`); `K/k` is a function field if it has such an
element (`IsFunctionField`).

A function field is finitely generated of transcendence degree one (`IsFunctionField.trdeg_eq`), so
it is finite over `k(f)` for every transcendental `f` (`finiteDimensional_adjoin`). Such an `f` is
separating if it is tame (`IsTame`), that is, if `[K : k(f)]!` is nonzero in `k`, as always in
characteristic zero (`isSeparating_of_tame`). Conversely, over a perfect field every finitely
generated extension of transcendence degree one is a function field
(`IsFunctionField.of_trdeg_eq_one`), because it has a separating transcendence basis. The theory of
places in `Lib.Curve.Place` starts from here.
-/

open IntermediateField Module

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Transcendence degree one -/

/-- An algebraic extension of `k(x)`, `x` transcendental, has transcendence degree one. -/
theorem trdeg_eq_one_of_isAlgebraic_adjoin {x : K} (hx : Transcendental k x)
    [Algebra.IsAlgebraic k⟮x⟯ K] : Algebra.trdeg k K = 1 := by
  have basis : IsTranscendenceBasis k fun _ : Unit ↦ x := by
    rwa [(algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const, ← isAlgebraic_adjoin_iff_top]
  simpa using basis.lift_cardinalMk_eq_trdeg.symm

/-- In transcendence degree one, each transcendental element is a transcendence basis. -/
theorem _root_.Transcendental.isTranscendenceBasis (σ : Type*) [Unique σ] {x : K}
    (hx : Transcendental k x) (trdeg : Algebra.trdeg k K = 1) :
    IsTranscendenceBasis k fun _ : σ ↦ x :=
  (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_lift_trdeg_le_of_finite
    (by simp [trdeg])

theorem IsSeparating.isTranscendenceBasis {t : K} (ht : IsSeparating k t) :
    IsTranscendenceBasis k fun _ : Unit ↦ t :=
  have := ht.finite
  ht.transcendental.isTranscendenceBasis Unit (trdeg_eq_one_of_isAlgebraic_adjoin ht.transcendental)

variable (k K) in
/-- A function field has transcendence degree one. -/
theorem IsFunctionField.trdeg_eq [IsFunctionField k K] : Algebra.trdeg k K = 1 :=
  have ⟨_, transcendental, _, _⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  trdeg_eq_one_of_isAlgebraic_adjoin transcendental

/-- A function field is finitely generated. -/
instance IsFunctionField.essFiniteType (k K : Type*) [Field k] [Field K] [Algebra k K]
    [IsFunctionField k K] : Algebra.EssFiniteType k K :=
  have ⟨t, _, _, _⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  .comp k k⟮t⟯ K

/-- A function field is finite over `k(f)` for every transcendental `f`. -/
theorem finiteDimensional_adjoin [IsFunctionField k K] {f : K} (hf : Transcendental k f) :
    FiniteDimensional k⟮f⟯ K :=
  have basis := hf.isTranscendenceBasis Unit (IsFunctionField.trdeg_eq k K)
  Set.range_const (ι := Unit) ▸ basis.finiteDimensional_adjoin

/-- A finitely generated field of transcendence degree one over a perfect field is a function
field. -/
theorem IsFunctionField.of_trdeg_eq_one [PerfectField k] [Algebra.EssFiniteType k K]
    (trdeg : Algebra.trdeg k K = 1) : IsFunctionField k K := by
  -- There is a separating transcendence basis, and it has one element.
  obtain ⟨s, basis, separable⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  obtain ⟨t, rfl⟩ : ∃ t, s = {t} := by
    rw [← Finset.card_eq_one]
    simpa [trdeg] using basis.cardinalMk_eq_trdeg
  rw [Finset.coe_singleton] at separable
  have fg_adjoin : Algebra.EssFiniteType k⟮t⟯ K := .of_comp k k⟮t⟯ K
  exact ⟨t,
    { transcendental := basis.1.transcendental ⟨t, Finset.mem_singleton_self t⟩
      finite := Algebra.finite_of_essFiniteType_of_isAlgebraic
      separable := separable }⟩

/-- Over a perfect field `k`, a finite extension of `k(x)` with `x` transcendental is a function
field: it has a separating element, which need not be `x`. -/
theorem IsFunctionField.of_finiteDimensional [PerfectField k] {x : K} (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ K] : IsFunctionField k K :=
  have : Algebra.EssFiniteType k K := .comp k k⟮x⟯ K
  .of_trdeg_eq_one (trdeg_eq_one_of_isAlgebraic_adjoin hx)

/-! ### Separating elements -/

variable (k) in
/-- A function `x` is *tame* if `[K : k(x)]!` is nonzero in `k`, that is, if the characteristic is
zero or exceeds the degree of `x`. Then all ramification indices of `x` are nonzero in `k`. If `K`
is infinite over `k(x)`, as for a constant `x`, the degree reads `0` and `x` counts as tame. -/
abbrev IsTame (x : K) : Prop := NeZero ((finrank k⟮x⟯ K).factorial : k)

/-- Factorials are nonzero in characteristic zero, so every function is tame there. -/
instance [CharZero k] (n : ℕ) : NeZero (n.factorial : k) := ⟨mod_cast n.factorial_ne_zero⟩

/-- The nonzero integers up to the degree of a tame function in size are nonzero in `k`. -/
theorem IsTame.intCast_ne_zero {x : K} [IsTame k x] {e : ℤ} (ne : e ≠ 0)
    (le : |e| ≤ finrank k⟮x⟯ K) : (e : k) ≠ 0 :=
  have dvd : e ∣ (finrank k⟮x⟯ K).factorial :=
    Int.natAbs_dvd.1 (mod_cast Nat.dvd_factorial (by omega) (by grind))
  ne_zero_of_dvd_ne_zero (mod_cast NeZero.ne _) (Int.cast_dvd_cast _ _ dvd)

/-- The degree of a tame transcendental element is nonzero in `k`. -/
theorem IsTame.cast_finrank_ne_zero [IsFunctionField k K] {x : K} [IsTame k x]
    (hx : Transcendental k x) : (finrank k⟮x⟯ K : k) ≠ 0 :=
  have := finiteDimensional_adjoin hx
  ne_zero_of_dvd_ne_zero (NeZero.ne _) (Nat.cast_dvd_cast (Nat.dvd_factorial finrank_pos le_rfl))

/-- A tame transcendental element is separating. -/
theorem isSeparating_of_tame [IsFunctionField k K] {f : K} [IsTame k f]
    (hf : Transcendental k f) : IsSeparating k f := by
  -- The trace of an inseparable extension is zero, but the trace of `1` is the degree.
  have := finiteDimensional_adjoin hf
  refine ⟨hf, this, by_contra fun inseparable ↦ ?_⟩
  have trace : algebraMap k k⟮f⟯ (finrank k⟮f⟯ K) = 0 := by
    simpa [Algebra.trace_eq_zero_of_not_isSeparable inseparable] using
      (Algebra.trace_algebraMap (S := K) (1 : k⟮f⟯)).symm
  exact IsTame.cast_finrank_ne_zero hf ((map_eq_zero _).1 trace)

theorem IsSeparating.inv {t : K} (ht : IsSeparating k t) : IsSeparating k t⁻¹ where
  transcendental := IsAlgebraic.inv_iff.not.mpr ht.transcendental
  finite := adjoin_simple_inv (k := k) t ▸ ht.finite
  separable := adjoin_simple_inv (k := k) t ▸ ht.separable

/-- Each valuation ring of a function field contains a separating element. -/
theorem IsFunctionField.exists_isSeparating_mem (k : Type*) [Field k] [Algebra k K]
    [IsFunctionField k K] (V : ValuationSubring K) : ∃ t ∈ V, IsSeparating k t := by
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  obtain mem | inv_mem := V.mem_or_inv_mem t
  · exact ⟨t, mem, ht⟩
  · exact ⟨t⁻¹, inv_mem, ht.inv⟩

/-- If `K = k(t)` with `t` transcendental, then `t` is a separating element. -/
theorem IsSeparating.of_adjoin_eq_top {t : K} (ht : Transcendental k t) (top : k⟮t⟯ = ⊤) :
    IsSeparating k t where
  transcendental := ht
  finite := Module.finite_of_finrank_eq_succ (finrank_eq_one_iff_eq_top.2 top)
  separable := ⟨fun x ↦ isSeparable_algebraMap (⟨x, top.ge trivial⟩ : k⟮t⟯)⟩

variable (k) in
theorem isSeparating_X : IsSeparating k (RatFunc.X : RatFunc k) :=
  .of_adjoin_eq_top RatFunc.transcendental_X RatFunc.adjoin_X

instance : IsFunctionField k (RatFunc k) := ⟨_, isSeparating_X k⟩

end Curve

end

/- Original module Lib.Curve.Place -/
@[expose] public section

/-!
# Places of a function field

This file gives the rules for computing with orders, residues and values of functions at a place.
Let `K/k` be a field extension and `P` a place of it, that is, a normalised discrete valuation `P.1`
of `K` that is trivial on `k`. The valuation is written multiplicatively: `P.1 f = exp (-P.ord f)`
for `f ≠ 0`, where `P.ord f` is the order of vanishing. So `f` is regular at `P` if `P.1 f ≤ 1`, and
vanishes there if `P.1 f < 1`.

The regular functions form a discrete valuation ring `P.ring`, which determines the place
(`Place.eq_of_ring_le`). A function `f` has the value `a ∈ k` at `P` if `f - a` vanishes there
(`P ∈ fibre k f a`); the value of a polynomial in such functions is that polynomial in the values
(`Place.aeval_mem_fibre`). If `P` has degree one, that is, its residue field is `k`, every regular
function `f` has a value `P.value f`, and evaluation is a `k`-algebra homomorphism on `P.ring`
(`Place.isAlgHomOn_value`). These rules are used in most later files on function fields.
-/

open IntermediateField Module Polynomial WithZero

noncomputable section

/-- The values are discrete: below `exp n` means at most `exp (n - 1)`. -/
theorem WithZero.lt_exp_iff_le_exp_sub_one {a : ℤᵐ⁰} {n : ℤ} : a < exp n ↔ a ≤ exp (n - 1) := by
  rw [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add, sub_add_cancel]

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- The fibre of `f` above `a`: the places at which `f` has the value `a`, that is, the zeros of
`f - a`. -/
def fibre (f : K) (a : k) : Set (Place k K) := {P | P.1 (f - algebraMap k K a) < 1}

section Fibre

variable {P : Place k K} {f g : K} {a b : k}

theorem mem_fibre : P ∈ fibre k f a ↔ P.1 (f - algebraMap k K a) < 1 := .rfl

/-- If the `z i` have the values `p i` at `P`, then `H(z)` has the value `H(p)`. -/
theorem Place.aeval_mem_fibre {σ : Type*} {z : σ → K} {p : σ → k}
    (hP : ∀ i, P ∈ fibre k (z i) (p i)) (H : MvPolynomial σ k) :
    P ∈ fibre k (MvPolynomial.aeval z H) (MvPolynomial.eval p H) :=
  P.1.map_aeval_sub_eval_lt_one P.algebraMap_mem_ring hP H

variable (hf : P ∈ fibre k f a)
include hf

/-- A function that has a value at `P` is regular at `P`. -/
theorem fibre.valuation_le_one : P.1 f ≤ 1 := by
  simpa using P.1.map_add_le hf.le (P.algebraMap_mem_ring a)

/-- A function that has a nonzero value at `P` is a unit at `P`. -/
theorem fibre.valuation_eq_one (ne : a ≠ 0) : P.1 f = 1 := by
  have unit : P.1 (algebraMap k K a) = 1 := P.2.2 a ne
  simpa using (P.1.map_add_eq_of_lt_right (hf.trans_eq unit.symm)).trans unit

/-- A function that has the value `a` at `P`, other than the constant `a`, is transcendental. -/
theorem fibre.transcendental (ne : f ≠ algebraMap k K a) : Transcendental k f := fun algebraic ↦
  P.1.transcendental_of_ne_one k _ (sub_ne_zero.2 ne) hf.ne
    (algebraic.sub (isAlgebraic_algebraMap a))

/-- The value of a product at a place is the product of the values. -/
theorem mul_mem_fibre (hg : P ∈ fibre k g b) : P ∈ fibre k (f * g) (a * b) := by
  simpa [mem_fibre] using
    P.1.map_mul_sub_mul_lt hf hg (P.algebraMap_mem_ring a) (P.algebraMap_mem_ring b)

/-- If `f` has the value `a` at `P`, then `c f` has the value `c a` there. -/
theorem smul_mem_fibre (c : k) : P ∈ fibre k (c • f) (c * a) := by
  rw [Algebra.smul_def]
  exact mul_mem_fibre (by simp [mem_fibre]) hf

/-- The value of a power at a place is the power of the value. -/
theorem pow_mem_fibre (n : ℕ) : P ∈ fibre k (f ^ n) (a ^ n) := by
  simpa [mem_fibre] using P.1.map_pow_sub_pow_lt hf (P.algebraMap_mem_ring a) n

/-- If `f` has the value `a ≠ 0` at `P`, then `f⁻¹` has the value `a⁻¹` there. -/
theorem inv_mem_fibre (ne : a ≠ 0) : P ∈ fibre k f⁻¹ a⁻¹ := by
  simpa [mem_fibre] using P.1.inversion_estimate (γ := 1) (by simpa)
    (by simpa [P.2.2 a ne] using mem_fibre.1 hf)

end Fibre

namespace Place

variable (P : Place k K)

/-! ### Orders -/

variable {f g : K}

/-- The valuation ring of `P` consists of the functions of valuation at most one. -/
theorem mem_ring_iff : f ∈ P.ring ↔ P.1 f ≤ 1 := Iff.rfl

/-- The maximal ideal of the ring of `P` consists of the functions that vanish at `P`. -/
theorem valuation_ring_lt_one_iff : P.ring.valuation f < 1 ↔ P.1 f < 1 :=
  P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.symm

/-- The valuation of a nonzero function is the exponential of minus its order. -/
theorem valuation_eq_exp_neg_ord (hf : f ≠ 0) : P.1 f = exp (-P.ord f) :=
  P.1.apply_eq_exp_neg_ord hf

/-- A function of valuation `exp n` has order `-n`. -/
theorem ord_eq_neg_of_valuation_eq_exp {n : ℤ} (hf : P.1 f = exp n) : P.ord f = -n := by
  rw [ord, Valuation.ord, hf, log_exp]

/-- A function of valuation `exp n` is not zero. -/
theorem ne_zero_of_valuation_eq {n : ℤ} (hf : P.1 f = exp n) : f ≠ 0 :=
  P.1.ne_zero_iff.1 (hf.trans_ne exp_ne_zero)

/-- A nonzero function has valuation at most `exp n` if and only if its order is at least `-n`. -/
theorem valuation_le_exp_iff (hf : f ≠ 0) {n : ℤ} : P.1 f ≤ exp n ↔ -n ≤ P.ord f := by
  rw [P.valuation_eq_exp_neg_ord hf, exp_le_exp, neg_le]

/-- A function is regular at `P` if and only if its order is nonnegative. This includes the zero
function, whose order is `0` by convention. -/
theorem valuation_le_one_iff : P.1 f ≤ 1 ↔ 0 ≤ P.ord f := P.1.ord_nonneg_iff.symm

/-- A nonzero function vanishes at `P` if and only if its order is positive. -/
theorem valuation_lt_one_iff (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.ord f := (P.1.ord_pos_iff hf).symm

/-- A function has a pole at `P` if and only if its order is negative. -/
theorem one_lt_valuation_iff : 1 < P.1 f ↔ P.ord f < 0 := by
  simpa only [not_le] using P.valuation_le_one_iff.not

/-- A function of positive order vanishes at `P`. It is not zero, since zero has order `0`. -/
theorem valuation_lt_one_of_ord_pos (pos : 0 < P.ord f) : P.1 f < 1 :=
  (P.valuation_lt_one_iff fun zero ↦ by simp [zero] at pos).2 pos

/-- Multiplication by a nonzero constant does not change the valuation. -/
theorem valuation_smul {a : k} (ha : a ≠ 0) (f : K) : P.1 (a • f) = P.1 f := by
  rw [Algebra.smul_def, map_mul, Valuation.IsTrivialOn.eq_one a ha, one_mul]

/-- Multiplication by a nonzero constant does not change the order. -/
theorem ord_smul {a : k} (ha : a ≠ 0) (f : K) : P.ord (a • f) = P.ord f :=
  P.1.ord_congr (P.valuation_smul ha f)

@[simp] theorem valuation_uniformizer : P.1 P.uniformizer = exp (-1) :=
  (P.2.1 (exp (-1))).choose_spec

@[simp] theorem ord_uniformizer : P.ord P.uniformizer = 1 :=
  P.ord_eq_neg_of_valuation_eq_exp P.valuation_uniformizer

theorem uniformizer_ne_zero : P.uniformizer ≠ 0 := P.ne_zero_of_valuation_eq P.valuation_uniformizer

/-- A uniformiser at `P` is regular at `P`. -/
theorem mem_ring_of_ord_eq_one (hf : P.ord f = 1) : f ∈ P.ring :=
  P.valuation_le_one_iff.2 (by omega)

/-- The chosen uniformiser at `P` is regular at `P`. -/
theorem uniformizer_mem_ring : P.uniformizer ∈ P.ring := P.mem_ring_of_ord_eq_one P.ord_uniformizer

/-- A bound for the valuation of `f * g`, with `g ≠ 0`, is equivalent to the bound for `f` shifted
by the order of `g`. -/
theorem valuation_mul_le_exp_iff (hg : g ≠ 0) {n : ℤ} :
    P.1 (f * g) ≤ exp n ↔ P.1 f ≤ exp (P.ord g + n) := by
  rw [map_mul, P.valuation_eq_exp_neg_ord hg, exp_neg, mul_inv_le_iff₀' exp_pos, exp_add]

/-- An element that is algebraic over `k` has order zero at every place. -/
theorem ord_eq_zero_of_isAlgebraic (hf : IsAlgebraic k f) : P.ord f = 0 := by
  obtain rfl | hf₀ := eq_or_ne f 0
  · simp
  exact (P.1.ord_eq_zero_iff hf₀).2 (by_contra (P.1.transcendental_of_ne_one k f hf₀ · hf))

@[simp] theorem ord_algebraMap (a : k) : P.ord (algebraMap k K a) = 0 :=
  P.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap a)

/-- A function with a zero or a pole is transcendental. -/
theorem transcendental_of_ord_ne_zero (hf : P.ord f ≠ 0) : Transcendental k f :=
  mt P.ord_eq_zero_of_isAlgebraic hf

/-- The chosen uniformiser at a place is nonconstant. -/
theorem transcendental_uniformizer : Transcendental k P.uniformizer :=
  P.transcendental_of_ord_ne_zero (by simp)

/-- A polynomial over `k` in a function that is regular at `P` is regular at `P`. -/
theorem valuation_aeval_le_one (hf : P.1 f ≤ 1) (p : k[X]) : P.1 (aeval f p) ≤ 1 :=
  aeval_algebraMap_apply K (⟨f, hf⟩ : P.ring) p ▸ (aeval (⟨f, hf⟩ : P.ring) p).2

/-- A function of order one has valuation `exp (-1)`. -/
theorem valuation_eq_exp_neg_one_of_ord_eq_one {u : K} (hu : P.ord u = 1) : P.1 u = exp (-1) := by
  rw [P.valuation_eq_exp_neg_ord (Valuation.ne_zero_of_ord_eq_one hu), hu]

/-- A function that vanishes at `P` is zero or has order at least one. -/
theorem valuation_le_exp_neg_one (hf : P.1 f < 1) : P.1 f ≤ exp (-1) :=
  (lt_exp_iff_le_exp_sub_one (n := 0)).1 hf

/-- At a pole of `f`, the valuation of `p(f)` for a nonzero polynomial `p` over `k` is that of
`f ^ deg p`. -/
theorem valuation_aeval_of_one_lt (hf : 1 < P.1 f) {p : k[X]} (hp : p ≠ 0) :
    P.1 (aeval f p) = P.1 f ^ p.natDegree :=
  valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X f hf hp

/-! ### Valuation rings and residue fields -/

instance : P.1.IsNontrivial := ⟨P.uniformizer, by simp, by simp⟩

/-- Some function has a pole at `P`. -/
theorem ring_ne_top : P.ring ≠ ⊤ := P.1.valuationSubring_eq_top_iff.not_left.2 inferInstance

instance : IsDiscreteValuationRing P.ring := P.1.valuationSubring_isDiscreteValuationRing

/-- If the valuation ring of `P` is contained in that of `Q`, then `P = Q`. -/
theorem eq_of_ring_le {P Q : Place k K} (hPQ : P.ring ≤ Q.ring) : P = Q := by
  -- A discrete valuation ring is a maximal proper subring.
  have equiv : P.1.IsEquiv Q.1 := (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    (ValuationSubring.eq_of_le_of_ne_top P.ring hPQ Q.ring_ne_top)
  exact Subtype.ext (equiv.eq_of_ord_eq_one P.ord_uniformizer Q.ord_uniformizer)

/-- A function of order one generates the maximal ideal of the ring of the place. -/
theorem maximalIdeal_eq_span {u : P.ring} (hu : P.ord u = 1) :
    IsLocalRing.maximalIdeal P.ring = Ideal.span {u} :=
  Valuation.IsUniformizer.is_generator (v := P.1) <| by
    simp [Valuation.IsUniformizer.iff, P.valuation_eq_exp_neg_one_of_ord_eq_one hu,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective P.2.1]

/-- A regular function has residue class zero if and only if it vanishes at `P`. -/
theorem residue_eq_zero_iff (f : P.ring) : IsLocalRing.residue P.ring f = 0 ↔ P.1 f < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact P.1.mem_maximalIdeal_iff

/-- The residue class of a regular function `f` is the constant `a` if and only if `f` has the value
`a` at `P`. -/
theorem algebraMap_eq_residue_iff (a : k) (f : P.ring) :
    algebraMap k P.ResidueField a = IsLocalRing.residue P.ring f ↔ P ∈ fibre k f.1 a := by
  rw [eq_comm, ← sub_eq_zero]
  exact P.residue_eq_zero_iff (f - algebraMap k P.ring a)

/-- A place has degree one if and only if every function that is regular there has a value. -/
theorem deg_eq_one_iff : P.deg = 1 ↔ ∀ f, P.1 f ≤ 1 → ∃ a, P ∈ fibre k f a := by
  rw [deg, Algebra.finrank_eq_one_iff_bijective_algebraMap, Function.Bijective,
    and_iff_right (algebraMap k P.ResidueField).injective, Function.Surjective,
    IsLocalRing.residue_surjective.forall]
  simp only [algebraMap_eq_residue_iff, Subtype.forall, mem_ring_iff]

/-! ### Values at a place of degree one -/

variable {P} in
/-- If `f` has the value `a` at `P`, then `P.value f = a`. The place may have any degree. -/
theorem _root_.Curve.fibre.value_eq {a : k} (ha : P ∈ fibre k f a) : P.value f = a := by
  -- The function is regular, so the first left inverse reads it in the valuation ring.
  lift f to P.ring using fibre.valuation_le_one ha
  have regular : (IsScalarTower.toAlgHom k P.ring K).toLinearMap.leftInverse f = f :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 Subtype.val_injective) f
  -- Its residue class is the constant `a`, which the second left inverse reads in `k`.
  have constant : IsScalarTower.toAlgHom k P.ring P.ResidueField f = algebraMap k _ a :=
    ((P.algebraMap_eq_residue_iff a f).2 ha).symm
  simp only [value, LinearMap.comp_apply, regular, AlgHom.toLinearMap_apply, constant]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 (algebraMap k _).injective) a

variable {P} in
/-- A function has at most one value at a place. -/
theorem _root_.Curve.fibre.unique {a b : k} (ha : P ∈ fibre k f a) (hb : P ∈ fibre k f b) : a = b :=
  (fibre.value_eq ha).symm.trans (fibre.value_eq hb)

/-- A function with value `a` at `P` vanishes there exactly when `a = 0`. -/
theorem valuation_lt_one_iff_of_mem_fibre {a : k} (ha : P ∈ fibre k f a) : P.1 f < 1 ↔ a = 0 :=
  ⟨fun hf ↦ by_contra fun ne ↦ hf.ne (fibre.valuation_eq_one ha ne),
    fun zero ↦ by simpa [mem_fibre, zero] using ha⟩

/-- A function that vanishes at `P` has the value zero there. -/
theorem value_eq_zero (hf : P.1 f < 1) : P.value f = 0 :=
  fibre.value_eq (by simpa [mem_fibre])

@[simp] theorem value_algebraMap (a : k) : P.value (algebraMap k K a) = a :=
  fibre.value_eq (by simp [mem_fibre])

@[simp] theorem value_one : P.value 1 = 1 := by simpa using P.value_algebraMap 1

variable (hP : P.deg = 1)
include hP

/-- If `K/k` has a place of degree one, then `k` is algebraically closed in `K`. -/
theorem isIntegrallyClosedIn_of_deg_eq_one : IsIntegrallyClosedIn k K := by
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k K).injective, fun {f} hf ↦ ?_⟩
  have regular : P.1 f ≤ 1 :=
    P.valuation_le_one_iff.mpr (P.ord_eq_zero_of_isAlgebraic hf.isAlgebraic).ge
  -- So `f` has a value `a`. It is the constant `a`, as it would otherwise be transcendental.
  obtain ⟨a, value⟩ := P.deg_eq_one_iff.mp hP f regular
  exact ⟨a, by_contra fun ne ↦ fibre.transcendental value (Ne.symm ne) hf.isAlgebraic⟩

/-- If `f` is regular at a place `P` of degree one, then it has the value `P.value f` there. -/
theorem mem_fibre_value (hf : P.1 f ≤ 1) : P ∈ fibre k f (P.value f) := by
  obtain ⟨a, ha⟩ := P.deg_eq_one_iff.mp hP f hf
  rwa [fibre.value_eq ha]

/-- At a place of degree one, a regular function has value zero if and only if it vanishes. -/
theorem value_eq_zero_iff (hf : P.1 f ≤ 1) : P.value f = 0 ↔ P.1 f < 1 :=
  (P.valuation_lt_one_iff_of_mem_fibre (P.mem_fibre_value hP hf)).symm

/-- Evaluation at a place of degree one is multiplicative on regular functions. -/
theorem value_mul (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) : P.value (f * g) = P.value f * P.value g :=
  fibre.value_eq (mul_mem_fibre (P.mem_fibre_value hP hf) (P.mem_fibre_value hP hg))

/-- Evaluation at a place of degree one, as a function on all of `K`, restricts to a `k`-algebra
homomorphism on the valuation ring. -/
theorem isAlgHomOn_value : IsAlgHomOn k P.value P.ring where
  map_one := P.value_one
  map_add _ _ := map_add ..
  map_mul := P.value_mul hP
  algebraMap_mem := P.algebraMap_mem_ring
  map_algebraMap := P.value_algebraMap

/-- At a place of degree one, the value of a power of a regular function is that power of its
value. -/
theorem value_pow (hf : P.1 f ≤ 1) (n : ℕ) : P.value (f ^ n) = P.value f ^ n :=
  (P.isAlgHomOn_value hP).map_pow hf n

/-- A unit at a place of degree one has a nonzero value there. -/
theorem value_ne_zero (hf : P.1 f = 1) : P.value f ≠ 0 :=
  (P.value_eq_zero_iff hP hf.le).not.2 hf.not_lt

end Place

end Curve

end
end

/- Original module Definitions.Variety.DisjointCompositum -/
@[expose] public section

/-!
# Extension of the constants of a function field

If `K` is the function field of a geometrically integral variety over `k` and `F` is an extension
of `k`, then the function field of the base change to `F` is the linearly disjoint compositum of `F`
and `K` over `k`.
-/

/-- The extension `L / F` arises from `K / k` by extension of the constants along `a : k → F`, with
the embedding `φ` of `K` in `L`. That is, `L` is a *linearly disjoint compositum* of `F` and `K`
over `k`, or equivalently the fraction field of `F ⊗[k] K`: the images of `F` and `K` are linearly
disjoint over `k` (Mathlib's `IntermediateField.LinearDisjoint`, when `F` and `K` are intermediate
fields of `L / k`) and generate `L`. Such an `L` exists if and only if `F ⊗[k] K` is a domain. The
simplest example is `K = k(t)` and `L = F(t)`. -/
structure Field.IsDisjointCompositum {k F K L : Type*} [Field k] [Field F] [Field K] [Field L]
    [Algebra k K] [Algebra F L] (a : k →+* F) (φ : K →+* L) : Prop where
  /-- The two embeddings of `k` in the compositum agree. -/
  comp_eq : φ.comp (algebraMap k K) = (algebraMap F L).comp a
  /-- Finitely many elements of `K` that are linearly independent over `k` have images under `φ`
    that are linearly independent over `F`. -/
  linearIndependent_fin (n) (x : Fin n → K) : LinearIndependent k x → LinearIndependent F (φ ∘ x)
  /-- The image of `K` generates the compositum as a field over `F`. -/
  adjoin_eq_top : IntermediateField.adjoin F (Set.range φ) = ⊤

end

/- Original module Lib.Field.LinearDisjointness.Basic -/
@[expose] public section

/-!
# Linearly disjoint composita

This file describes the extension of the constants of a function field. Let `F` and `K` be
extensions of a field `k`, both embedded in a field `L`. Then `L` is their *linearly disjoint
compositum* (`Field.IsDisjointCompositum`) if they generate `L` and elements of `K` that are
linearly independent over `k` remain so over `F`. Equivalently, `L` is the fraction field of
`F ⊗[k] K`.

The second condition is Mathlib's `IntermediateField.LinearDisjoint` (`of_linearDisjoint`,
`AlgHom.linearDisjoint_fieldRange`), so it is symmetric in `F` and `K` (`symm`). The passage from
`K / k` to `L / F` preserves intersections of subspaces and transcendence bases. The idea is to
expand in a basis of one factor and compare the coefficients, which lie in the other
(`Submodule.exists_basis_repr_mem_span`). If `F / k` is algebraic, then `L` is the tensor product
itself (`exists_algEquiv`), so it embeds in each linearly disjoint compositum of `K` with an
extension of `F` (`exists_lift`). This is used for base change of curves and abelian varieties.

Reference: Weil, Foundations of Algebraic Geometry, 1946; Lang, Algebra, 3rd ed., ch. VIII, §3.
-/

open IntermediateField Module Set
open Submodule (span)
open scoped TensorProduct

/-! ### Comparing coefficients -/

namespace Submodule

variable {K A C M : Type*} [Field K] [Field A] [CommRing C] [Field M] [Algebra K A] [Algebra K M]
  [Algebra A M] [IsScalarTower K A M] [Algebra C M] {x : M}

omit [Algebra K A] [Algebra K M] [IsScalarTower K A M] in
theorem smul_algebraMap_comm (t : C) (a : A) : t • algebraMap A M a = a • algebraMap C M t := by
  simp only [Algebra.smul_def, mul_comm]

omit [Algebra K M] [IsScalarTower K A M] in
/-- An `A`-linear form with values in `K` on `C` maps the `C`-span of each `S ⊆ A` into its
`K`-span. -/
theorem apply_mem_span_of_forall_mem_one {ρ : Dual A M}
    (values : ∀ t : C, ρ (algebraMap C M t) ∈ (1 : Submodule K A)) (S : Set A) (y : M)
    (hy : y ∈ span C (algebraMap A M '' S)) : ρ y ∈ span K S := by
  obtain ⟨_, subset, t, rfl⟩ := (mem_span_image_iff_exists_fun _).1 hy
  rw [map_sum]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [smul_algebraMap_comm, map_smul, ← mul_one (span K S)]
  exact mul_mem_mul (subset_span (subset a.2)) (values (t a))

/- The field generated by `C` is linearly disjoint from `A` over `K`. The example is `M` the
fraction field of `A ⊗[K] C`, for a field `A` and a ring `C` over `K`. -/
variable (disjoint : (adjoin K (range (algebraMap C M))).LinearDisjoint A)
include disjoint

/-- **Comparing coefficients.** Let `A` and the field generated by `C` be linearly disjoint over `K`
in `M`, and let `T ⊆ C`. There is a basis `e` of `M` over `A` with these properties:
* for every `S ⊆ A`, if `x` is in the `C`-span of `S` in `M`, then the coordinates of `x` in the
  basis `e`, which are elements of `A`, lie in the `K`-span of `S`;
* if `x` is in the `A`-span of `T` in `M`, then only members of `T` occur in its expansion. -/
theorem exists_basis_repr_mem_span (T : Set C) : ∃ (ι : Set M) (e : Basis ι A M),
    (∀ i S, ∀ x ∈ span C (algebraMap A M '' S), e.repr x i ∈ span K S) ∧
    ∀ x ∈ span A (algebraMap C M '' T), ∀ i ∈ (e.repr x).support, e i ∈ algebraMap C M '' T := by
  -- Extend a basis `b₀ ⊆ T` of the span of `T` over `K` to a basis `b` of `C`. It is independent
  -- over `A`, so it is part of a basis `e` of `M`.
  obtain ⟨b₀, subset₀, -, spans₀, independent₀⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K (algebraMap C M)) T.empty_subset
  obtain ⟨b, -, le, spans, independent⟩ :=
    exists_linearIndepOn_extension independent₀ b₀.subset_univ
  have over_A : LinearIndepOn A (algebraMap C M) b :=
    disjoint.linearIndependent_left (a := fun t : b ↦ ⟨_, subset_adjoin K _ ⟨t, rfl⟩⟩)
      (.of_comp (IntermediateField.val _).toLinearMap independent)
  let e := Basis.extend over_A.id_image
  have part : algebraMap C M '' b ⊆ range e := by simp [e, LinearIndepOn.subset_extend]
  -- The members of `C` are combinations of `e` over `K`, so their coefficients lie in `K`.
  have rational (t : C) : algebraMap C M t ∈ span K (range e) :=
    span_mono part (spans ⟨t, trivial, rfl⟩)
  have values (i) (t : C) : e.coord i (algebraMap C M t) ∈ (1 : Submodule K A) :=
    mem_one.2 ((e.mem_span_iff_repr_mem K _).1 (rational t) i)
  -- The members of `T` are combinations of `b₀`, which consists of some `e i ∈ T`.
  let J := e ⁻¹' (algebraMap C M '' T)
  have adapted : algebraMap C M '' T ⊆ span A (e '' J) := by
    grw [spans₀, span_subset_span K A, image_preimage_eq_inter_range]
    exact span_mono (subset_inter (image_mono subset₀) ((image_mono le).trans part))
  exact ⟨_, e, fun i ↦ apply_mem_span_of_forall_mem_one (values i),
    fun x hx i hi ↦ e.repr_support_subset_of_mem_span J (span_le.2 adapted hx) hi⟩

/-- Let `C` and `A` be linearly disjoint over `K`, and let `x` be outside the `A`-span of `T ⊆ C`.
Then some `A`-linear form vanishes on `T`, not at `x`, and maps the `C`-span of each `S ⊆ A` into
its `K`-span. -/
theorem exists_dual_apply_ne_zero {T : Set C} (notMem : x ∉ span A (algebraMap C M '' T)) :
    ∃ ρ : Dual A M, ρ x ≠ 0 ∧ (∀ t ∈ T, ρ (algebraMap C M t) = 0) ∧
      ∀ S, ∀ y ∈ span C (algebraMap A M '' S), ρ y ∈ span K S := by
  -- The expansion of `x` has a nonzero coefficient at some `e i ∉ T`.
  obtain ⟨_, e, values, adapted⟩ := exists_basis_repr_mem_span disjoint T
  obtain ⟨i, ne, outside⟩ : ∃ i ∈ (e.repr x).support, e i ∉ algebraMap C M '' T := by
    by_contra! inside
    exact notMem (span_mono (forall_mem_image.2 inside) (e.mem_span_repr_support x))
  refine ⟨e.coord i, by simpa using ne, fun t ht ↦ ?_, values i⟩
  simpa using mt (adapted _ (subset_span ⟨t, ht, rfl⟩) i) outside

/-- **A retraction onto `A`.** Let `C` and `A` be linearly disjoint over `K`. Some `A`-linear form
with `ρ 1 = 1` maps the `C`-span of each `S ⊆ A` into its `K`-span. -/
theorem exists_dual_apply_one :
    ∃ ρ : Dual A M, ρ 1 = 1 ∧ ∀ S, ∀ y ∈ span C (algebraMap A M '' S), ρ y ∈ span K S := by
  -- Take `T = {1}`. Only `1` occurs in the expansion of `1`, so it is some `e i`; take the
  -- coefficient of `e i`.
  obtain ⟨_, e, values, adapted⟩ := exists_basis_repr_mem_span disjoint {1}
  obtain ⟨i, occurs⟩ := Finsupp.support_nonempty_iff.2 (e.repr.map_ne_zero_iff.2 one_ne_zero)
  have one : e i = 1 := by simpa using adapted 1 (by simp) i occurs
  exact ⟨e.coord i, by simp [← one], values i⟩

/-- Let `C` and `A` be linearly disjoint over `K`. An element of `A` that is a combination of
`S ⊆ A` over `C` is one over `K`. -/
theorem mem_span_of_algebraMap_mem_span {a : A} {S : Set A}
    (ha : algebraMap A M a ∈ span C (algebraMap A M '' S)) : a ∈ span K S := by
  obtain ⟨ρ, one, values⟩ := exists_dual_apply_one disjoint
  simpa [Algebra.algebraMap_eq_smul_one, one] using values S _ ha

/-- **Descent of linear conditions.** Let `C` and `A` be linearly disjoint over `K` in `M`, and let
`g x` be a combination over `C` of elements of `A`, for some `g ≠ 0` in `A`. Say that `a ∈ A` obeys
the conditions on `x` if `μ a ∈ V` whenever `μ ∈ A` and `μ x` lies in the `C`-span of a `K`-subspace
`V` of `A`. If all such `a` lie in `T`, then `x` lies in the `C`-span of `T`. -/
theorem mem_span_image_of_forall_mul_mem {g : A} (ne : g ≠ 0) {S T : Set A}
    (hx : g • x ∈ span C (algebraMap A M '' S)) (contains : ∀ a, (∀ (μ : A) (V : Submodule K A),
      μ • x ∈ span C (algebraMap A M '' V) → μ * a ∈ V) → a ∈ T) :
    x ∈ span C (algebraMap A M '' T) := by
  -- With `g x`, also `x` is a combination over `A` of elements of `C`.
  obtain ⟨_, e, values, adapted⟩ := exists_basis_repr_mem_span disjoint univ
  have combination : x ∈ span A (algebraMap C M '' univ) := by
    obtain ⟨_, -, t, eq⟩ := (mem_span_image_iff_exists_fun _).1 hx
    rw [← smul_mem_iff _ ne, ← eq]
    simp only [smul_algebraMap_comm]
    exact sum_mem fun a _ ↦ smul_mem _ _ (subset_span ⟨_, trivial, rfl⟩)
  -- Each coefficient `a` of `x` obeys the conditions, as `μ a` is the coefficient of `μ x`.
  have mem (i) : e.repr x i ∈ T := contains _ fun μ V bound ↦ by simpa using values i V _ bound
  rw [← e.linearCombination_repr x]
  refine sum_mem fun i hi ↦ ?_
  obtain ⟨t, -, eq⟩ := adapted x combination i hi
  simpa [← eq, ← smul_algebraMap_comm] using smul_mem _ t (subset_span (mem_image_of_mem _ (mem i)))

/-- Let `C` and `A` be linearly disjoint over `K`. A combination over `C` of elements of `A` that
lies in the `C`-span of each of the `K`-subspaces `V i` lies in that of their intersection. -/
theorem mem_span_image_iInf {ι : Type*} {V : ι → Submodule K A} {S : Set A}
    (hx : x ∈ span C (algebraMap A M '' S)) (each : ∀ i, x ∈ span C (algebraMap A M '' V i)) :
    x ∈ span C (algebraMap A M '' ↑(⨅ i, V i)) :=
  mem_span_image_of_forall_mul_mem disjoint one_ne_zero (by simpa) fun a bounded ↦
    (mem_iInf V).2 fun i ↦ by simpa using bounded 1 (V i) (by simpa using each i)

end Submodule

/-! ### The compositum -/

namespace Field

variable {k F K L F' L' : Type*} [Field k] [Field F] [Field K] [Field L] [Field F'] [Field L']

variable [Algebra k K] [Algebra F L]

namespace IsDisjointCompositum

variable {a : k →+* F} {φ : K →+* L}

/-- A field `K` over `k` is the linearly disjoint compositum of `k` and `K` over `k`. -/
theorem refl : IsDisjointCompositum (.id k) (.id K) :=
  ⟨rfl, fun _ _ independent ↦ independent, by simp⟩

/-! ### Linear algebra -/

section Linear

variable (h : IsDisjointCompositum a φ)
include h

theorem commutes (t : k) : φ (algebraMap k K t) = algebraMap F L (a t) :=
  RingHom.congr_fun h.comp_eq t

/-- The embedding of `K` in the compositum is semilinear for the embedding of `k` in `F`. -/
theorem apply_smul (t : k) (x : K) : φ (t • x) = a t • φ x := by
  simp [Algebra.smul_def, h.commutes]

/-- A family in `K`, finite or not, that is linearly independent over `k` remains so over `F`. -/
theorem linearIndependent {ι : Type*} {x : ι → K} (hx : LinearIndependent k x) :
    LinearIndependent F (φ ∘ x) := by
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ ?_
  rw [← linearIndependent_equiv s.equivFin.symm]
  exact h.linearIndependent_fin _ _ <|
    hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)

/-! ### Algebraic independence and generators -/

/-- A family in `K` that is algebraically independent over `k` remains so over `F`. -/
theorem algebraicIndependent {ι : Type*} {x : ι → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent F (φ ∘ x) := by
  rw [algebraicIndependent_iff_linearIndependent_monomials] at hx ⊢
  simpa [Function.comp_def, map_finsuppProd] using h.linearIndependent hx

/-- An element of `K` that is transcendental over `k` remains so over `F`. -/
theorem transcendental {t : K} (ht : Transcendental k t) : Transcendental F (φ t) := by
  rw [← algebraicIndependent_unique_type_iff (x := fun _ : Unit ↦ _)] at ht ⊢
  exact h.algebraicIndependent ht

/-- Generators of `K / k` generate `L / F`. -/
theorem adjoin_image_eq_top {S : Set K} (top : adjoin k S = ⊤) : adjoin F (φ '' S) = ⊤ := by
  algebraize [a, (algebraMap F L).comp a]
  exact (adjoin_image_of_adjoin_eq_top ⟨φ, h.commutes⟩ top).trans h.adjoin_eq_top

/-- A transcendence basis of `K / k` is one of `L / F`. -/
theorem isTranscendenceBasis {ι : Type*} {x : ι → K} (hx : IsTranscendenceBasis k x) :
    IsTranscendenceBasis F (φ ∘ x) := by
  algebraize [a, (algebraMap F L).comp a]
  refine (h.algebraicIndependent hx.1).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  exact Subalgebra.isAlgebraic_of_adjoin_eq_top _ h.adjoin_eq_top <| forall_mem_range.2 <|
    hx.isAlgebraic_apply ⟨φ, h.commutes⟩ _ fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩

end Linear

/-! ### Symmetry -/

section LinearDisjoint

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L}

/-- If a basis of `K / k` stays linearly independent over `F`, then `F` and the copy of `K` are
linearly disjoint over `k` in the sense of `IntermediateField.LinearDisjoint`. -/
theorem _root_.AlgHom.linearDisjoint_fieldRange {ι : Type*} (v : Basis ι k K)
    (independent : LinearIndependent F (j ∘ v)) : j.fieldRange.LinearDisjoint F :=
  .of_basis_left (v.map j.equivFieldRange.toLinearEquiv) independent

/-- If `L` is generated by `F` and a copy of `K`, and these are linearly disjoint over `k` in the
sense of `IntermediateField.LinearDisjoint`, then `L` is their linearly disjoint compositum. -/
theorem of_linearDisjoint (disjoint : j.fieldRange.LinearDisjoint F)
    (top : adjoin F (range j) = ⊤) : IsDisjointCompositum (algebraMap k F) (j : K →+* L) where
  comp_eq := by
    ext
    simp [← IsScalarTower.algebraMap_apply]
  linearIndependent_fin _ _ hx :=
    disjoint.linearIndependent_left (hx.map' _ j.equivFieldRange.toLinearEquiv.ker)
  adjoin_eq_top := top

end LinearDisjoint

/-- Linear disjointness is symmetric: `L / K` arises from `F / k` by extension of the constants to
`K`. -/
theorem symm [Algebra k F] [Algebra K L]
    (h : IsDisjointCompositum (algebraMap k F) (algebraMap K L)) :
    IsDisjointCompositum (algebraMap k K) (algebraMap F L) := by
  algebraize [(algebraMap F L).comp (algebraMap k F)]
  have : IsScalarTower k K L := .of_algebraMap_eq' h.comp_eq.symm
  let v := Basis.ofVectorSpace k K
  have disjoint : (IsScalarTower.toAlgHom k K L).fieldRange.LinearDisjoint F :=
    AlgHom.linearDisjoint_fieldRange v (h.linearIndependent v.linearIndependent)
  exact of_linearDisjoint disjoint.symm' (adjoin_range_algebraMap_comm h.adjoin_eq_top)

/-! ### The tensor product -/

section Tensor

variable [Algebra k F] (h : IsDisjointCompositum (algebraMap k F) φ)
include h

/-- The map `t ⊗ x ↦ t x` embeds `F ⊗ K` in the compositum. -/
theorem exists_algHom_tensorProduct_injective :
    ∃ μ : F ⊗[k] K →ₐ[F] L, Function.Injective μ ∧ ∀ t x, μ (t ⊗ₜ x) = algebraMap F L t * φ x := by
  algebraize [(algebraMap F L).comp (algebraMap k F)]
  let μ : F ⊗[k] K →ₐ[F] L :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F L) ⟨φ, h.commutes⟩
  -- A basis of `K` is one of `F ⊗ K`, and it stays independent in `L`.
  let v := Basis.ofVectorSpace k K
  refine ⟨μ, μ.toLinearMap.injective_of_linearIndependent (v.baseChange F).span_eq ?_,
    fun _ _ ↦ rfl⟩
  simpa [Function.comp_def, μ] using h.linearIndependent v.linearIndependent

variable [Algebra.IsAlgebraic k F]

/-- If `F / k` is algebraic, then `t ⊗ x ↦ t x` is an isomorphism of `F`-algebras from `F ⊗[k] K`
onto the compositum. -/
theorem exists_algEquiv :
    ∃ e : F ⊗[k] K ≃ₐ[F] L, ∀ t x, e (t ⊗ₜ x) = algebraMap F L t * φ x := by
  -- The domain `F ⊗ K` is a field, so its image is a subfield. It contains `K`.
  obtain ⟨μ, injective, hμ⟩ := h.exists_algHom_tensorProduct_injective
  have := injective.isDomain μ.toRingHom
  let := (Algebra.TensorProduct.isField_of_isAlgebraic k F K (.inl ‹_›)).toField
  have onto : μ.fieldRange = ⊤ := eq_top_mono
    (adjoin_le_iff.2 (range_subset_iff.2 fun x ↦ ⟨1 ⊗ₜ x, by simp [hμ]⟩)) h.adjoin_eq_top
  exact ⟨.ofBijective μ ⟨injective, AlgHom.fieldRange_eq_top.1 onto⟩, hμ⟩

/-- Let `F / k` be algebraic. An automorphism of `F` over `k` extends to an automorphism of the
compositum that fixes `K` pointwise. -/
theorem exists_ringEquiv_extends (γ : F ≃ₐ[k] F) : ∃ τ : L ≃+* L,
    (∀ t, τ (algebraMap F L t) = algebraMap F L (γ t)) ∧ ∀ x, τ (φ x) = φ x := by
  -- Take the automorphism `γ ⊗ 1` of `L = F ⊗ K`.
  obtain ⟨e, he⟩ := h.exists_algEquiv
  let e₀ := e.toRingEquiv
  let τ := e₀.symm.trans ((Algebra.TensorProduct.congr γ .refl).toRingEquiv.trans e₀)
  have product (t x) : τ (algebraMap F L t * φ x) = algebraMap F L (γ t) * φ x := by
    simp [← he, τ, e₀]
  exact ⟨τ, (by simpa using product · 1), (by simpa using product 1 ·)⟩

/-- Let `F / k` be algebraic, let `F'` be an extension of `F`, and let `L'` be a linearly disjoint
compositum of `F'` and `K` over `k`. Then the embedding of `K` in `L'` extends to `L` and makes `L'`
a linearly disjoint compositum of `F'` and `L` over `F`. -/
theorem exists_lift [Algebra F F'] [Algebra F' L'] {ψ : K →+* L'}
    (h' : IsDisjointCompositum ((algebraMap F F').comp (algebraMap k F)) ψ) :
    ∃ φ' : L →+* L', IsDisjointCompositum (algebraMap F F') φ' ∧ φ'.comp φ = ψ := by
  -- The embedding `j` of `L = F ⊗ K` sends `t ⊗ x` to `t ψ(x)`.
  algebraize [(algebraMap F' L').comp (algebraMap F F'),
    ((algebraMap F' L').comp (algebraMap F F')).comp (algebraMap k F)]
  obtain ⟨e, he⟩ := h.exists_algEquiv
  let j : L →ₐ[F] L' := (AlgHom.liftEquiv k F K L' ⟨ψ, h'.commutes⟩).comp e.symm
  have extension (x) : j (φ x) = ψ x := by simp [j, show φ x = e (1 ⊗ₜ x) by simp [he]]
  -- A basis `v` of `K / k` is a basis `w` of `L / F`, and it is independent over `F'`.
  let v := Basis.ofVectorSpace k K
  let w := (v.baseChange F).map e.toLinearEquiv
  have image : j ∘ w = ψ ∘ v := funext fun i ↦ by simp [w, he, extension]
  have disjoint : j.fieldRange.LinearDisjoint F' :=
    j.linearDisjoint_fieldRange w (image ▸ h'.linearIndependent v.linearIndependent)
  -- Already the image of `K` generates `L' / F'`.
  have top : adjoin F' (range j) = ⊤ :=
    eq_top_mono (adjoin.mono _ _ _ (range_subset_iff.2 fun x ↦ ⟨_, extension x⟩)) h'.adjoin_eq_top
  exact ⟨j, of_linearDisjoint disjoint top, RingHom.ext extension⟩

end Tensor

end IsDisjointCompositum

end Field

end

/- Original module Lib.CommAlg.Affine.Nullstellensatz -/
@[expose] public section

/-!
# Hilbert's Nullstellensatz

Let `B` be an algebra of finite type over a Jacobson ring `A`, such as a field or `ℤ`, and `I` an
ideal of `B`. If `b` is not in the radical of `I`, some maximal ideal contains `I` but not `b`, and
its residue field is finite over `A` (`Ideal.exists_isMaximal_notMem_finite`).

Over a field `k` this gives a point with values in any algebraically closed extension of `k` that
lies on `I` and off `b = 0` (`IsAlgClosed.exists_algHom_apply_ne_zero`). So a proper ideal has a
zero, and in the reduced case only `0` vanishes at all points. Over `ℤ` it gives a finite quotient
of a finitely generated domain in which a given nonzero element survives
(`Ideal.exists_finite_quotient_notMem`), which is used to find finite quotients of finitely
generated groups of matrices.

Reference: Hilbert, Ueber die vollen Invariantensysteme, Math. Ann. 42, 1893, §3 (for homogeneous
polynomials); Bourbaki, Commutative Algebra, 1972, ch. V §3.4 (over a Jacobson ring).
-/

/-- **Nullstellensatz over a Jacobson ring.** Let `B` be of finite type over a Jacobson ring `A`. If
`b` is not in the radical of the ideal `I`, some maximal ideal `𝔪` contains `I` but not `b`, and
`B ⧸ 𝔪` is a finite `A`-module. -/
theorem Ideal.exists_isMaximal_notMem_finite (A : Type*) {B : Type*} [CommRing A] [IsJacobsonRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] {I : Ideal B} {b : B} (hb : b ∉ I.radical) :
    ∃ 𝔪 : Ideal B, I ≤ 𝔪 ∧ 𝔪.IsMaximal ∧ b ∉ 𝔪 ∧ Module.Finite A (B ⧸ 𝔪) := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := A)
  obtain ⟨𝔪, le, maximal, notMem⟩ : ∃ 𝔪 : Ideal B, I ≤ 𝔪 ∧ 𝔪.IsMaximal ∧ b ∉ 𝔪 := by
    simpa [radical_eq_jacobson, jacobson] using hb
  let := Quotient.field 𝔪
  exact ⟨𝔪, le, maximal, notMem, finite_of_finite_type_of_isJacobsonRing A _⟩

section Points

variable (k L : Type*) {B : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [CommRing B]
  [Algebra k B] [Algebra.FiniteType k B] {I : Ideal B}

/-- **Nullstellensatz.** Let `B` be of finite type over a field `k`, and `L` an algebraically closed
extension of `k`. If `b` is not in the radical of the ideal `I`, there is a `k`-algebra homomorphism
`B → L` that vanishes on `I` but not at `b`. -/
theorem IsAlgClosed.exists_algHom_apply_ne_zero {b : B} (hb : b ∉ I.radical) :
    ∃ φ : B →ₐ[k] L, I ≤ RingHom.ker φ ∧ φ b ≠ 0 := by
  -- A residue field is finite over `k`, so it embeds in `L`.
  obtain ⟨𝔪, le, _, notMem, _⟩ := Ideal.exists_isMaximal_notMem_finite k hb
  let := Ideal.Quotient.field 𝔪
  let φ := (IsAlgClosed.lift : B ⧸ 𝔪 →ₐ[k] L).comp (Ideal.Quotient.mkₐ k 𝔪)
  have eq_zero_iff (x : B) : φ x = 0 ↔ x ∈ 𝔪 := by simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨φ, fun x hx ↦ (eq_zero_iff x).2 (le hx), mt (eq_zero_iff b).1 notMem⟩

/-- **Weak Nullstellensatz.** A proper ideal of a finitely generated algebra has a zero with values
in `L`. -/
theorem IsAlgClosed.exists_algHom_le_ker (proper : I ≠ ⊤) :
    ∃ φ : B →ₐ[k] L, I ≤ RingHom.ker φ :=
  have one_notMem : 1 ∉ I.radical := by simpa [← Ideal.eq_top_iff_one]
  (exists_algHom_apply_ne_zero k L one_notMem).imp fun _ ↦ And.left

variable {k L}

instance [Nontrivial B] : Nonempty (B →ₐ[k] L) :=
  (IsAlgClosed.exists_algHom_le_ker k L bot_ne_top).nonempty

/-- In a reduced finitely generated algebra only zero vanishes at all points with values in `L`. -/
theorem IsAlgClosed.eq_zero_of_forall_algHom_eq_zero [IsReduced B] {b : B}
    (hb : ∀ φ : B →ₐ[k] L, φ b = 0) : b = 0 := by
  by_contra ne
  obtain ⟨φ, -, hφ⟩ := exists_algHom_apply_ne_zero k L (I := ⊥) (b := b) (by simpa)
  exact hφ (hb φ)

end Points

/-- Every prime ideal of `ℤ` is an intersection of maximal ideals. -/
instance : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P _ ↦ by
  obtain rfl | ne := eq_or_ne P ⊥
  · refine eq_bot_iff.2 fun x hx ↦ show x = 0 from ?_
    obtain one | neg_one :=
      Int.isUnit_iff.1 (Ring.mem_jacobson_iff.1 (Ideal.jacobson_bot.le hx) x) <;> nlinarith
  · have := IsPrime.to_maximal_ideal ne
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A nonzero element `a` of a finitely generated domain lies outside some ideal of finite index. -/
theorem Ideal.exists_finite_quotient_notMem {A : Type*} [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] {a : A} (ne : a ≠ 0) : ∃ I : Ideal A, Finite (A ⧸ I) ∧ a ∉ I := by
  -- A residue field is finite over `ℤ`, which is not a field. So it is killed by some `l ≠ 0`.
  obtain ⟨𝔪, -, _, notMem, _⟩ := exists_isMaximal_notMem_finite ℤ (I := ⊥) (b := a) (by simpa)
  let := Ideal.Quotient.field 𝔪
  have maximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ (A ⧸ 𝔪)
  obtain ⟨l, zero : (l : A ⧸ 𝔪) = 0, l_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ring.ne_bot_of_isMaximal_of_not_isField maximal Int.not_isField)
  have torsion : Module.IsTorsion ℤ (A ⧸ 𝔪) := fun _ ↦
    ⟨⟨l, mem_nonZeroDivisors_of_ne_zero l_ne⟩, by simp [zero]⟩
  exact ⟨𝔪, Module.finite_of_fg_torsion _ torsion, notMem⟩

end

/- Original module Lib.Polynomial.Multivariate.Descent -/
@[expose] public section

/-!
# Descent of polynomial conditions to the base field

This file replaces a condition given by a polynomial `f` over a commutative `k`-algebra `L` by
conditions given by polynomials over the field `k`. Expanding the coefficients of `f` in a basis of
`L` over `k` writes `f` as a combination of polynomials over `k`. Each of these polynomials vanishes
at every zero of `f` with coordinates in `k`, or in a ring that is linearly disjoint from `L`.

So if `f(x) ≠ 0` at a point `x`, there is a polynomial `g` over `k` with `g(x) ≠ 0` that vanishes at
all such zeros of `f` (`exists_aeval_ne_zero_of_linearIndependent`). This is used in
`Lib.Field.Automorphism.GenericPoint` and `Lib.Abelian.Theta.Embedding`, among others. Over a
localisation it suffices to clear the denominators (`exists_map_eq_smul`, `exists_C_mul_mem`).
-/

namespace MvPolynomial

section

variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S] (N : Submonoid R)
  [IsLocalization N S]

attribute [local instance] algebraMvPolynomial

/-- **Clearing denominators.** A polynomial over a localisation `S` of `R` has a multiple, by one of
the inverted elements, that has coefficients in `R`. -/
theorem exists_map_eq_smul (P : MvPolynomial σ S) :
    ∃ n ∈ N, ∃ Q : MvPolynomial σ R, Q.map (algebraMap R S) = n • P := by
  obtain ⟨⟨Q, _, n, hn, rfl⟩, eq⟩ := IsLocalization.surj (N.map (C (σ := σ))) P
  exact ⟨n, hn, Q, by simpa [mul_comm, Algebra.smul_def] using eq.symm⟩

/-- **Clearing denominators in an ideal.** If `f` lies in the extension of the ideal `J` to a
localisation `S` of the coefficients `R`, then one of the inverted elements multiplies `f` into
`J`. -/
theorem exists_C_mul_mem {J : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (mem : f.map (algebraMap R S) ∈ J.map (map (algebraMap R S))) : ∃ n ∈ N, C n * f ∈ J := by
  simpa using
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (N.map C) (MvPolynomial σ S) J f).1 mem

end

variable (k : Type*) {L M σ : Type*} [Field k] [CommRing L] [CommRing M] [Algebra k L] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] {f : MvPolynomial σ L} {x : σ → M}

/-- **Descent of an inequation.** Let `φ` map `L` to an algebra `S` over the `k`-algebra `B`, so
that a basis `e` of `L` over `k` stays linearly independent over `B`; the example is `S = L ⊗[k] B`.
If `f(x) ≠ 0` at a point `x` over an `L`-algebra, there is a polynomial `g` over `k`, whose
monomials all occur in `f`, such that `g(x) ≠ 0`, and `g` vanishes at all points `y` over `B` with
`f(y) = 0` in `S`. -/
theorem exists_aeval_ne_zero_of_linearIndependent {B S ι : Type*} [CommRing B] [CommRing S]
    [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] (φ : L →ₐ[k] S)
    {e : Module.Basis ι k L} (independent : LinearIndependent B (φ ∘ e)) (ne : aeval x f ≠ 0) :
    ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧ aeval x g ≠ 0 ∧
      ∀ y : σ → B, f.eval₂ φ (algebraMap B S ∘ y) = 0 → aeval y g = 0 := by
  -- Write `f = ∑ e i ⊗ g i` in `L ⊗ k[X]`, and take a term `g i` that does not vanish at `x`.
  obtain ⟨t, rfl⟩ := (algebraTensorAlgEquiv k L).surjective f
  obtain ⟨g, rfl⟩ := t.eq_repr_basis_left e
  obtain ⟨i, hi, term_ne⟩ : ∃ i ∈ g.support, aeval x (g i) ≠ 0 := by
    by_contra! zero
    simp +contextual [Finsupp.sum, aeval_map_algebraMap, zero, -Finsupp.mem_support_iff] at ne
  refine ⟨g i, fun m ↦ ?_, term_ne, fun y zero ↦ ?_⟩
  · -- Where a coefficient of `f` is zero, those of the `g j` are a relation among the `e j`.
    have trivial : ∑ j ∈ g.support, (g j).coeff m • e j = 0 → (g i).coeff m = 0 :=
      (linearIndependent_iff'.1 e.linearIndependent _ _ · i hi)
    simpa [Finsupp.sum, coeff_map, Algebra.smul_def, mul_comm, not_imp_not] using trivial
  · -- At a zero of `f` the values of the `g j` are a relation among the `φ (e j)`.
    have relation : ∑ j ∈ g.support, aeval y (g j) • φ (e j) = 0 := by
      simpa [Finsupp.sum, ← aeval_def, aeval_algebraMap_apply, Algebra.smul_def,
        mul_comm] using zero
    exact linearIndependent_iff'.1 independent _ _ relation i hi

/-- If `f(x) ≠ 0` at a point `x` over an `L`-algebra, there is a polynomial `g` over `k`, whose
monomials all occur in `f`, such that `g(x) ≠ 0`, and `g` vanishes at all zeros `y` of `f` over
`k`. -/
theorem exists_aeval_ne_zero_forall_eval_imp (ne : aeval x f ≠ 0) :
    ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧ aeval x g ≠ 0 ∧
      ∀ y : σ → k, eval (algebraMap k L ∘ y) f = 0 → aeval y g = 0 :=
  exists_aeval_ne_zero_of_linearIndependent k (.id k L)
    (Module.Basis.ofVectorSpace k L).linearIndependent ne

/-- For a `k`-linear form `π` on `L`, the function `y ↦ π (f(y))` on points over `k` is given by a
polynomial over `k` whose monomials all occur in `f`. -/
theorem exists_eval_eq_dual (π : Module.Dual k L) : ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧
    ∀ y : σ → k, eval y g = π (eval (algebraMap k L ∘ y) f) := by
  classical
  refine ⟨∑ m ∈ f.support, monomial m (π (f.coeff m)), fun m => ?_, fun y => ?_⟩
  · simp +contextual [coeff_monomial]
  · simp [eval_eq _ f, eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, mul_comm,
      ← Algebra.smul_def]

end MvPolynomial

end

/- Original module Lib.CommAlg.Localization.Specialization -/
@[expose] public section

/-!
# Specialization of tuples

This file sets up specialization in the sense of Weil, a way to say in coordinates that one point
lies in the Zariski closure of another. Let `x` and `y` be tuples with the same index set in two
`R`-algebras `K` and `L`. Then `x` *specializes* to `y` over `R` if every polynomial over `R` that
vanishes at `x` vanishes at `y` (`SpecializesOver R x y`).

In that case `x ↦ y` extends to a homomorphism `R[x] → L` (`SpecializesOver.exists_algHom`), because
evaluation at `y` vanishes on the kernel of evaluation at `x`. Specialization is transitive, and is
preserved by polynomial maps and by the passage from `ℤ` to `ℚ`. It is used for points of varieties
(`Lib.Field.PointSpecialization`) and for the extension of specializations to places
(`Lib.Valuation.Place.SpecializationExtension`).
-/

open MvPolynomial

/-- The tuple `x` specializes to `y` over `R`, in the sense of Weil: every polynomial over `R` that
vanishes at `x` vanishes at `y`. For example, a generic point of a variety specializes to each of
its points. -/
def SpecializesOver (R : Type*) {K L σ : Type*} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] (x : σ → K) (y : σ → L) : Prop :=
  ∀ q : MvPolynomial σ R, aeval x q = 0 → aeval y q = 0

namespace SpecializesOver

variable {R K L M σ τ : Type*} [CommRing R] [CommRing K] [CommRing L] [CommRing M]
  [Algebra R K] [Algebra R L] [Algebra R M] {x : σ → K} {y : σ → L} {z : σ → M}

theorem refl (x : σ → K) : SpecializesOver R x x := fun _ hq => hq

theorem trans (hxy : SpecializesOver R x y) (hyz : SpecializesOver R y z) :
    SpecializesOver R x z := fun q hq => hyz q (hxy q hq)

/-- Specialization is preserved when coordinates are selected, repeated or reordered. -/
theorem comp (hxy : SpecializesOver R x y) (e : τ → σ) : SpecializesOver R (x ∘ e) (y ∘ e) := by
  intro q
  simpa only [aeval_rename] using hxy (rename e q)

/-- If `x` specializes to `y`, then `p(x)` specializes to `p(y)` for every tuple `p` of polynomials
over `R`. -/
theorem aeval (hxy : SpecializesOver R x y) (p : τ → MvPolynomial σ R) :
    SpecializesOver R (fun t => aeval x (p t)) fun t => aeval y (p t) := by
  intro q
  simpa only [aeval_bind₁] using hxy (bind₁ p q)

/-- A coordinate that is a constant keeps its value under specialization. -/
theorem apply_eq_algebraMap (hxy : SpecializesOver R x y) {i : σ} {c : R}
    (hx : x i = algebraMap R K c) : y i = algebraMap R L c := by
  have root : MvPolynomial.aeval y (X i - C c) = 0 := hxy _ (by simp [hx])
  simpa [sub_eq_zero] using root

/-- A tuple specializes to its image under a homomorphism of `R`-algebras. -/
theorem algHom_comp (x : σ → K) (f : K →ₐ[R] L) : SpecializesOver R x (f ∘ x) := by
  intro q hq
  rw [Function.comp_def, ← comp_aeval_apply, hq, map_zero]

/-- The image of a tuple under an injective homomorphism of `R`-algebras specializes to the
tuple. -/
theorem of_injective (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) :
    SpecializesOver R (f ∘ x) x := by
  intro q hq
  rwa [Function.comp_def, ← comp_aeval_apply, map_eq_zero_iff f hf] at hq

/-- A tuple and its image under an injective homomorphism have the same ideal of relations. -/
theorem _root_.MvPolynomial.ker_aeval_comp (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) :
    RingHom.ker (MvPolynomial.aeval (R := R) (f ∘ x)) = RingHom.ker (MvPolynomial.aeval x) :=
  le_antisymm (of_injective x f hf) (algHom_comp x f)

/-- A generic point specializes to every point: the image of a tuple under an injective
homomorphism of `R`-algebras specializes to its image under any homomorphism. -/
theorem comp_of_injective (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) (g : K →ₐ[R] M) :
    SpecializesOver R (f ∘ x) (g ∘ x) :=
  (of_injective x f hf).trans (algHom_comp x g)

/-- A specialization over `R` is a specialization over any ring `S` that maps to `R`. -/
theorem restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S K] [Algebra S L]
    [IsScalarTower S R K] [IsScalarTower S R L] (hxy : SpecializesOver R x y) :
    SpecializesOver S x y := by
  intro q
  simpa only [aeval_map_algebraMap] using hxy (map (algebraMap S R) q)

/-- If `x` specializes to `y`, there is a homomorphism of `R`-algebras `R[x] → L` that maps each
`x i` to `y i`. -/
theorem exists_algHom (hxy : SpecializesOver R x y) :
    ∃ φ : Algebra.adjoin R (Set.range x) →ₐ[R] L,
      ∀ i, φ ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ = y i := by
  -- Evaluation at `y` factors through the surjection `π : R[X] → R[x]`.
  let π := (MvPolynomial.aeval (R := R) x).rangeRestrict
  have hπ : Function.Surjective π := AlgHom.rangeRestrict_surjective _
  let φ := π.liftOfSurjective hπ (MvPolynomial.aeval y) fun q hq ↦ hxy q (congrArg Subtype.val hq)
  refine ⟨φ.comp (Subalgebra.inclusion (Algebra.adjoin_range_eq_range_aeval R x).le), fun i ↦ ?_⟩
  calc φ _ = φ (π (X i)) := congrArg φ (Subtype.ext (aeval_X x i).symm)
    _ = y i := (AlgHom.liftOfSurjective_apply ..).trans (aeval_X y i)

/-- A tuple that specializes to an algebraically independent one is algebraically independent. -/
theorem algebraicIndependent (hxy : SpecializesOver R x y) (hy : AlgebraicIndependent R y) :
    AlgebraicIndependent R x :=
  algebraicIndependent_iff.2 fun q hq => hy.eq_zero_of_aeval_eq_zero q (hxy q hq)

/-! ### Integer and rational polynomials -/

/-- A specialization over `ℤ` is a specialization over `ℚ`, by clearing denominators. -/
theorem of_int [Algebra ℚ K] [Algebra ℚ L] (hxy : SpecializesOver ℤ x y) :
    SpecializesOver ℚ x y := by
  intro q hq
  obtain ⟨n, hn, p, clear⟩ := q.exists_map_eq_smul (nonZeroDivisors ℤ)
  have at_y : MvPolynomial.aeval y p = 0 :=
    hxy p (by rw [← aeval_map_algebraMap ℚ, clear, map_zsmul, hq, smul_zero])
  rw [← aeval_map_algebraMap ℚ, clear, map_zsmul, ← algebraMap_smul ℚ] at at_y
  exact (IsLocalization.map_units ℚ ⟨n, hn⟩).smul_eq_zero.1 at_y

/-- Let `R` have at most one homomorphism to `B`, as `ℤ` and `ℚ` do. Then polynomials over `R`
commute with all ring homomorphisms to `B`. -/
theorem _root_.RingHom.map_aeval {A B : Type*} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Subsingleton (R →+* B)] (φ : A →+* B) (x : τ → A) (P : MvPolynomial τ R) :
    φ (MvPolynomial.aeval x P) = MvPolynomial.aeval (φ ∘ x) P :=
  have commutes : φ.comp (algebraMap R A) = algebraMap R B := Subsingleton.elim ..
  P.comp_aeval_apply x ⟨φ, fun r ↦ congr($commutes r)⟩

end SpecializesOver

end

/- Original module Lib.Valuation.Place.Specialization -/
@[expose] public section

/-!
# Specializations and places

This file defines two ways of evaluating the elements of a field `K`, thought of as functions, at a
point. A *specialization* (`Specialization K F`) is a ring homomorphism from a subring of `K`, its
domain, to a field `F`. It is written as a function on all of `K`, whose values outside the domain
are ignored. A *place* over a ring `k` with values in a field `S` (`PlaceOver k K S`) is a valuation
ring of `K` that contains the image of `k`, with a `k`-homomorphism to `S` whose kernel is the
maximal ideal. The place is *finite* on its valuation ring, and the other elements have a *pole*
there. An example is the evaluation of rational functions of one variable at a point.

Specializations can be composed (`Specialization.comp`). A place is a specialization, with the value
zero at a pole (`PlaceOver.toSpecialization`). If a place is finite at every member of a family `x`,
then `x` *specializes* to the family of its values in Weil's sense: every polynomial over `k` that
vanishes at `x` vanishes at the values (`PlaceOver.specializesOver`). The converse, for an
algebraically closed field of values, is in `Lib.Valuation.Place.SpecializationExtension`.
-/

namespace IsAlgHomOn

variable {R K F S ι : Type*} [CommRing R] [CommRing K] [CommRing F] [Algebra R K] [Algebra R F]
  [SetLike S K] [SubringClass S K] {A : S} {z : K → F} (h : IsAlgHomOn R z A) {x : ι → K}
include h

/-- If `z` is a homomorphism of `R`-algebras on a subring that contains all `x i`, then `x`
specializes to `z ∘ x` over `R`: every polynomial relation of `x` holds for `z ∘ x`. -/
theorem specializesOver (hx : ∀ i, x i ∈ A) : SpecializesOver R x (z ∘ x) :=
  fun q zero ↦ by rw [Function.comp_def, ← h.map_aeval hx, zero, h.map_zero]

/-- If `z` is a homomorphism of `R`-algebras on a subring that contains all `x i`, with the values
`y i`, then `x` specializes to `y` over `R`. -/
theorem specializesOver_of_apply_eq {y : ι → F} (value : ∀ i, x i ∈ A ∧ z (x i) = y i) :
    SpecializesOver R x y := by
  obtain rfl : z ∘ x = y := funext fun i ↦ (value i).2
  exact h.specializesOver fun i ↦ (value i).1

end IsAlgHomOn

namespace FunctionField

/-! ### Specializations -/

/-- A partial map on a field `K`: a function to `F` together with a subring of `K`, its domain. The
values outside the domain are ignored, except by equality of partial maps. -/
structure PartialMap (K F : Type*) [Field K] where
  /-- The subring on which the map is defined. -/
  domain : Subring K
  /-- The value of an element of `K`; it is arbitrary outside the domain. -/
  toFun : K → F

/-- A specialization of `K` with values in `F`: a ring homomorphism from a subring of `K` to `F`,
written as a function on all of `K`. The model is the evaluation of the functions regular at a
point. -/
structure Specialization (K F : Type*) [Field K] [Field F] extends PartialMap K F,
    IsRingHomOn toFun domain

namespace Specialization

variable {K L F : Type*} [Field K] [Field L] [Field F] {z : Specialization K F}

instance : CoeFun (Specialization K F) fun _ ↦ K → F := ⟨fun z ↦ z.toFun⟩

@[simp] theorem toFun_one : z 1 = 1 :=
  z.map_one

@[simp] theorem map_zero : z 0 = 0 :=
  z.toIsRingHomOn.map_zero

/-- The preimage of a subring `A` of the field of values: the elements of the domain of `z` whose
value lies in `A`. -/
def comap (z : Specialization K F) (A : Subring F) : Subring K :=
  A.comap z.toRingHom |>.map z.domain.subtype |>.copy {a ∈ z.domain | z a ∈ A}
    (Set.ext (by simp [and_comm]))

@[simp] theorem mem_comap {A : Subring F} {a : K} : a ∈ z.comap A ↔ a ∈ z.domain ∧ z a ∈ A := .rfl

/-- The composite specialization `a ↦ π (z a)`. Its domain consists of the elements of the domain of
`z` whose value lies in the domain of `π`. -/
def comp (π : Specialization L F) (z : Specialization K L) : Specialization K F where
  domain := z.comap π.domain
  toFun := π ∘ z
  map_one := by simp
  map_add ha hb := by simp [z.map_add ha.1 hb.1, π.map_add ha.2 hb.2]
  map_mul ha hb := by simp [z.map_mul ha.1 hb.1, π.map_mul ha.2 hb.2]

end Specialization

/-! ### Places -/

/-- A place of `K` over `k` with values in `S`: a valuation ring of `K` that contains the image of
`k`, with a local `k`-homomorphism to `S`, which need not be onto. The trivial places
(`ring = ⊤`) are included. -/
structure PlaceOver (k K S : Type*) [CommRing k] [Field K] [Field S] [Algebra k K]
    [Algebra k S] where
  /-- The valuation ring: the elements at which the place is finite. -/
  ring : ValuationSubring K
  /-- The value of an element of the valuation ring. -/
  hom : ring →+* S
  /-- The homomorphism is local: its kernel is the maximal ideal. -/
  [isLocalHom : IsLocalHom hom]
  /-- The place is finite on the constants. -/
  algebraMap_mem : ∀ c : k, algebraMap k K c ∈ ring
  /-- The value of a constant is that constant. -/
  hom_algebraMap : ∀ c : k, hom ⟨algebraMap k K c, algebraMap_mem c⟩ = algebraMap k S c

namespace PlaceOver

attribute [instance] isLocalHom

open MvPolynomial

variable {k K S : Type*} [CommRing k] [Field K] [Field S] [Algebra k K] [Algebra k S]
  (φ : PlaceOver k K S) {a : K}

open Classical in
/-- A place as a specialization: the domain is its valuation ring, and an element outside that ring
(a pole) is given the value `0`. -/
noncomputable def toSpecialization : Specialization K S where
  domain := φ.ring.toSubring
  toFun a := if ha : a ∈ φ.ring then φ.hom ⟨a, ha⟩ else 0
  toIsRingHomOn := .of_ringHom (A := φ.ring.toSubring) φ.hom fun a ↦ dite_eq_left a.2

@[simp] theorem mem_domain_toSpecialization : a ∈ φ.toSpecialization.domain ↔ a ∈ φ.ring := Iff.rfl

theorem toSpecialization_of_mem (ha : a ∈ φ.ring) :
    φ.toSpecialization a = φ.hom ⟨a, ha⟩ := dite_eq_left ha

theorem toSpecialization_coe (a : φ.ring) :
    φ.toSpecialization a = φ.hom a := φ.toSpecialization_of_mem a.2

@[simp] theorem toSpecialization_algebraMap (c : k) :
    φ.toSpecialization (algebraMap k K c) = algebraMap k S c := by
  rw [φ.toSpecialization_of_mem (φ.algebraMap_mem c), φ.hom_algebraMap]

/-- A place is a homomorphism of `k`-algebras on its domain, the valuation ring. -/
theorem isAlgHomOn : IsAlgHomOn k φ.toSpecialization φ.toSpecialization.domain :=
  ⟨φ.toSpecialization.toIsRingHomOn, φ.algebraMap_mem, φ.toSpecialization_algebraMap⟩

/-- An element of the valuation ring has the value zero at the place if and only if it lies in the
maximal ideal. -/
theorem toSpecialization_eq_zero_iff (ha : a ∈ φ.ring) :
    φ.toSpecialization a = 0 ↔ φ.ring.valuation a < 1 := by
  rw [φ.toSpecialization_of_mem ha, ← φ.ring.valuation_lt_one_iff ⟨a, ha⟩]
  simp [← isUnit_map_iff φ.hom]

variable {φ} in
/-- An element with a nonzero value at the place lies in its valuation ring, since poles are given
the value zero. -/
theorem mem_of_toSpecialization_ne_zero (ha : φ.toSpecialization a ≠ 0) : a ∈ φ.ring :=
  of_not_not fun pole ↦ ha (dite_eq_right pole)

/-- An element is a unit of the valuation ring if and only if its value at the place is not zero. -/
theorem valuation_eq_one_iff_toSpecialization_ne_zero :
    φ.ring.valuation a = 1 ↔ φ.toSpecialization a ≠ 0 := by
  by_cases ha : a ∈ φ.ring
  · rw [Ne, φ.toSpecialization_eq_zero_iff ha, not_lt]
    exact (φ.ring.valuation_le_one ⟨a, ha⟩).ge_iff_eq.symm
  · exact iff_of_false (ha <| φ.ring.mem_of_valuation_le_one a ·.le)
      (ha <| mem_of_toSpecialization_ne_zero ·)

variable {φ}

/-- The inverse of an element with a nonzero value at the place lies in its valuation ring. -/
theorem inv_mem (ha : φ.toSpecialization a ≠ 0) : a⁻¹ ∈ φ.ring := by
  simp [← φ.ring.valuation_le_one_iff, φ.valuation_eq_one_iff_toSpecialization_ne_zero.2 ha]

variable (φ a) in
/-- A place commutes with inversion: at a zero or a pole both sides are zero. -/
@[simp] theorem toSpecialization_inv : φ.toSpecialization a⁻¹ = (φ.toSpecialization a)⁻¹ := by
  by_cases unit : φ.toSpecialization a ≠ 0
  · exact φ.toSpecialization.map_inv (mem_of_toSpecialization_ne_zero unit) (inv_mem unit)
  · have inv_nonunit : ¬φ.toSpecialization a⁻¹ ≠ 0 := by
      simpa [← valuation_eq_one_iff_toSpecialization_ne_zero, -ne_eq] using unit
    simp_all

/-- The inverse of a pole lies in the valuation ring and has the value zero. -/
theorem inv_mem_and_eq_zero (pole : a ∉ φ.ring) : a⁻¹ ∈ φ.ring ∧ φ.toSpecialization a⁻¹ = 0 :=
  ⟨(φ.ring.mem_or_inv_mem a).resolve_left pole,
    of_not_not fun ne ↦ pole (by simpa using inv_mem ne)⟩

variable {R ι : Type*} [CommRing R] [Algebra R k] [Algebra R K] [IsScalarTower R k K] {x : ι → K}

/-- A place that is finite at all `x i` commutes with polynomials in them with constant
coefficients. -/
theorem toSpecialization_aeval [Algebra R S] [IsScalarTower R k S] (hx : ∀ i, x i ∈ φ.ring)
    (p : MvPolynomial ι R) : φ.toSpecialization (aeval x p) = aeval (φ.toSpecialization ∘ x) p :=
  (φ.isAlgHomOn.restrictScalars R).map_aeval hx p

/-- If a place is finite at all `x i`, every polynomial over `k` that vanishes at `x` vanishes at
the values of the `x i`. -/
theorem specializesOver (hx : ∀ i, x i ∈ φ.ring) : SpecializesOver k x (φ.toSpecialization ∘ x) :=
  φ.isAlgHomOn.specializesOver hx

end PlaceOver

end FunctionField

end

/- Original module Lib.Valuation.Place.Composite -/
@[expose] public section

/-!
# Composites of places

This file composes a place of a field `K` with a valuation of its field of values. A *place* `φ`
with values in a field `S` (`PlaceOver k K S`) is a valuation ring `φ.ring` of `K` with a
homomorphism to `S` whose kernel is the maximal ideal. Write `φ a` for the image of `a`, in Lean
`φ.toSpecialization a`.

For a valuation ring `w` of `S`, the elements `a ∈ φ.ring` with `φ a ∈ w` form a valuation ring of
`K`, the *composite* (`FunctionField.PlaceOver.composite`). Its maximal ideal consists of the
elements of `φ.ring` whose images lie in the maximal ideal of `w`
(`FunctionField.PlaceOver.valuation_composite_lt_one_iff`). The residue map of a valuation ring `V`
is a place (`ValuationSubring.place`), so `V` can be composed with a valuation ring of its residue
field (`V.place.composite`). If `V` contains a local ring, some such composite dominates it
(`ValuationSubring.exists_composite_valuation_lt_one`). Composites are used for Chevalley's
extension theorem and to lift valuations along a homomorphism (`Lib.Valuation.Place.Chevalley`).

Reference: Zariski, Samuel, *Commutative Algebra II*, 1960, ch. VI; Bourbaki, *Commutative Algebra*,
1972.
-/

open IsLocalRing

noncomputable section

/-! ### The composite of a place with a valuation ring -/

namespace FunctionField.PlaceOver

variable {k K S : Type*} [CommRing k] [Field K] [Field S] [Algebra k K] [Algebra k S]

/-- The composite of a place `φ` with a valuation ring `w` of its field of values: the valuation
ring of the elements of `φ.ring` whose image under `φ` lies in `w`. -/
def composite (φ : PlaceOver k K S) (w : ValuationSubring S) : ValuationSubring K where
  toSubring := φ.toSpecialization.comap w.toSubring
  mem_or_inv_mem' a := by
    obtain zero | ne := eq_or_ne (φ.toSpecialization a) 0
    · simpa [zero] using φ.ring.mem_or_inv_mem a
    · -- Here `a` is a unit, and the value or its inverse lies in `w`.
      simpa [mem_of_toSpecialization_ne_zero ne, φ.inv_mem ne] using w.mem_or_inv_mem _

variable {φ : PlaceOver k K S} {w : ValuationSubring S} {a : K}

theorem mem_composite : a ∈ φ.composite w ↔ a ∈ φ.ring ∧ φ.toSpecialization a ∈ w := Iff.rfl

variable (φ w) in
theorem composite_le : φ.composite w ≤ φ.ring := fun _ ↦ And.left

variable (φ w) in
theorem coe_mem_composite (a : φ.ring) : ↑a ∈ φ.composite w ↔ φ.hom a ∈ w := by
  simp [mem_composite, toSpecialization_coe]

/-- The maximal ideal of the composite is the preimage of the maximal ideal of `w`. -/
theorem valuation_composite_lt_one_iff :
    (φ.composite w).valuation a < 1 ↔ a ∈ φ.ring ∧ w.valuation (φ.toSpecialization a) < 1 := by
  -- An element lies in the maximal ideal if and only if it is zero or its inverse is not in the
  -- ring.
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    mem_composite, toSpecialization_inv]
  obtain zero | ne := eq_or_ne (φ.toSpecialization a) 0
  · -- If `φ a = 0`, then `a` is no unit of `φ.ring`. It lies in the ring or is a pole.
    have nonunit : a ∈ φ.ring.nonunits ↔ a ∈ φ.ring :=
      ⟨(φ.ring.nonunits_subset ·), fun ha ↦ (φ.toSpecialization_eq_zero_iff ha).1 zero⟩
    simpa [zero, φ.ring.mem_nonunits_iff_or] using nonunit
  · -- Otherwise `a` is a unit of `φ.ring`.
    have a_ne : a ≠ 0 := fun zero ↦ by simp [zero] at ne
    simp [a_ne, ne, mem_of_toSpecialization_ne_zero ne, φ.inv_mem ne]

end FunctionField.PlaceOver

/-! ### The place of a valuation ring -/

namespace ValuationSubring

open FunctionField

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- The residue map of a valuation ring, as a place over `ℤ` with values in its residue field. -/
def place : PlaceOver ℤ K (ResidueField V) where
  ring := V
  hom := residue V
  algebraMap_mem := by simp
  hom_algebraMap n := (map_intCast (residue V) n).trans (eq_intCast _ n).symm

/-- Let the valuation ring `U` contain the image of a local ring `R`. Then there is a valuation ring
`A` of the residue field of `U` such that the composite of `U` with `A` contains the image of `R`,
and its maximal ideal contains the image of the maximal ideal of `R`. -/
theorem exists_composite_valuation_lt_one {R : Type*} [CommRing R] [IsLocalRing R]
    {U : ValuationSubring K} (ι : R →+* K) (hU : ∀ a, ι a ∈ U) :
    ∃ A : ValuationSubring (ResidueField U), (∀ a, ι a ∈ U.place.composite A) ∧
      ∀ a ∈ maximalIdeal R, (U.place.composite A).valuation (ι a) < 1 := by
  -- Compose `U` with a valuation ring `A` of its residue field that dominates the image of `R`.
  obtain ⟨A, centre⟩ := (maximalIdeal R).exists_valuationSubring_lt_one_iff
    ((residue U).comp (ι.codRestrict U hU)) (le_maximalIdeal (RingHom.ker_ne_top _))
  refine ⟨A, fun a ↦ (U.place.coe_mem_composite A ⟨ι a, hU a⟩).2 (centre a).1, fun a ha ↦ ?_⟩
  rw [U.place.valuation_composite_lt_one_iff, U.place.toSpecialization_of_mem (hU a)]
  exact ⟨hU a, (centre a).2.mpr ha⟩

end ValuationSubring

/-- Every valuation ring of `K` that contains `k` is the ring of a place over `k`. The residue map
is such a place. -/
theorem FunctionField.exists_placeOver_ring_eq.{u} {k : Type*} {K : Type u} [Field k] [Field K]
    [Algebra k K] {O : ValuationSubring K} (hk : O.IsOver k) :
    ∃ (S : Type u) (_ : Field S) (_ : Algebra k S) (φ : PlaceOver k K S), φ.ring = O := by
  let algebra : Algebra k (ResidueField O) :=
    ((residue O).comp ((algebraMap k K).codRestrict O hk)).toAlgebra
  exact ⟨_, _, algebra, { O.place with algebraMap_mem := hk, hom_algebraMap _ := rfl }, rfl⟩

end
end

/- Original module Lib.Valuation.Place.Chevalley -/
@[expose] public section

/-!
# Chevalley's extension theorem

This file extends homomorphisms on a subring of a field `K` to places. A *place* `π` of `K` over a
ring `R` (`PlaceOver R K E`) is a valuation ring `π.ring` of `K` with a local `R`-homomorphism to a
field `E`; it is *finite* on that ring, and its value at `a` is `π.toSpecialization a`. Throughout,
`A` is a commutative ring mapped to `K`, and `E` is algebraically closed.

Chevalley's theorem (`RingHom.exists_valuationSubring_comp_eq`, `AlgHom.exists_placeOver`): every
homomorphism from the image of `A` in `K` to `E` extends to a place with values in `E`. For the
proof, localise at the kernel and take a minimal valuation ring above the local ring: its residue
field is integral over that ring, so the homomorphism extends to it. Composing with such a place
pulls valuation rings back along a homomorphism on a subring
(`Subring.exists_valuationSubring_mem_iff`). `Lib.Valuation.Place.SpecializationExtension` builds on
this file.

Reference: Atiyah, Macdonald, *Introduction to Commutative Algebra*, 1969, Thm 5.21; Zariski,
Samuel, *Commutative Algebra II*, 1960, ch. VI; Bourbaki, *Commutative Algebra*, 1972.
-/

open IsLocalRing FunctionField

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [IsAlgClosed E]

/-- Among the valuation rings that contain a subring there is a minimal one. -/
theorem Subring.exists_minimal_valuationSubring (S : Subring K) :
    ∃ O : ValuationSubring K, Minimal (S ≤ ·.toSubring) O := by
  refine zorn_le₀ (α := (ValuationSubring K)ᵒᵈ) {V : ValuationSubring K | S ≤ V.toSubring}
    fun (c : Set (ValuationSubring K)) subset chain ↦ ?_
  -- The intersection of a chain of valuation rings is a valuation ring.
  have mem_or_inv_mem (x : K) : (∀ V ∈ c, x ∈ V) ∨ ∀ V ∈ c, x⁻¹ ∈ V := by
    by_contra! ⟨⟨V, hV, notMem⟩, W, hW, inv_notMem⟩
    obtain le | le : W ≤ V ∨ V ≤ W := chain.total hV hW
    · exact (W.mem_or_inv_mem x).elim (notMem <| le ·) inv_notMem
    · exact (V.mem_or_inv_mem x).elim notMem (inv_notMem <| le ·)
  exact ⟨⟨⨅ V ∈ c, V.toSubring, by simpa using mem_or_inv_mem⟩, show S ≤ _ from le_iInf₂ subset,
    fun V ↦ biInf_le ValuationSubring.toSubring⟩

/-- A homomorphism `φ : A → K` factors through a valuation ring `O` whose residue field is integral
over `A`. -/
theorem RingHom.exists_valuationSubring_isIntegral_residue (φ : A →+* K) :
    ∃ (O : ValuationSubring K) (ψ : A →+* O),
      O.subtype.comp ψ = φ ∧ ((residue O).comp ψ).IsIntegral := by
  -- Take `O` minimal: its composite with a valuation ring of the residue field is not smaller.
  obtain ⟨O, minimal⟩ := φ.range.exists_minimal_valuationSubring
  let ψ : A →+* O := φ.codRestrict O fun a ↦ minimal.prop ⟨a, rfl⟩
  let := ((residue O).comp ψ).toAlgebra
  refine ⟨O, ψ, rfl, residue_surjective.forall.2 fun x ↦
    isIntegral_iff_forall_mem_valuationSubring.2 fun U hU ↦ ?_⟩
  have le : O ≤ O.place.composite U := minimal.le_of_le
    (Set.range_subset_iff.2 fun a ↦ (O.place.coe_mem_composite U (ψ a)).2 (hU a))
    (O.place.composite_le U)
  exact (O.place.coe_mem_composite U x).1 (le x.2)

/-- **Chevalley's extension theorem.** Let `j : A → K` and `f : A → E` be homomorphisms with
`ker j ⊆ ker f`, where `E` is algebraically closed. Then `f` extends to a local homomorphism `π` on
a valuation ring `V` of `K`: both `j` and `f` factor through one map `ψ : A → V`. -/
theorem RingHom.exists_valuationSubring_comp_eq (j : A →+* K) (f : A →+* E)
    (h : ∀ a, j a = 0 → f a = 0) :
    ∃ (V : ValuationSubring K) (ψ : A →+* V) (π : V →+* E),
      IsLocalHom π ∧ V.subtype.comp ψ = j ∧ π.comp ψ = f := by
  -- Localise at the kernel `p` of `f`, and extend `f` to a residue field that is integral.
  let p := RingHom.ker f
  have := RingHom.ker_isPrime f
  let S := Localization.AtPrime p
  let jₛ : S →+* K := IsLocalization.lift (M := p.primeCompl) (g := j)
    fun a ↦ Ne.isUnit fun zero ↦ a.2 (h a zero)
  let fₛ : S →+* E := IsLocalization.lift (M := p.primeCompl) (g := f) fun a ↦ Ne.isUnit a.2
  obtain ⟨V, ψ, restricts, integral⟩ := jₛ.exists_valuationSubring_isIntegral_residue
  algebraize [(residue V).comp ψ]
  have ker_le : RingHom.ker (algebraMap S (ResidueField V)) ≤ RingHom.ker fₛ := calc
    _ ≤ maximalIdeal S := le_maximalIdeal (RingHom.ker_ne_top _)
    _ = p.map (algebraMap A S) := Localization.AtPrime.map_eq_maximalIdeal.symm
    _ ≤ RingHom.ker fₛ := Ideal.map_le_iff_le_comap.2 fun a ha ↦ by simpa [fₛ]
  obtain ⟨z, value : (z.comp (residue V)).comp ψ = fₛ⟩ :=
    IsAlgClosed.exists_ringHom_extend_of_isIntegral fₛ ker_le
  -- The map `π` is the residue map of `V`, followed by the extension `z`.
  exact ⟨V, ψ.comp (algebraMap A S), z.comp (residue V), inferInstance,
    by simp [← comp_assoc, restricts, value, jₛ, fₛ]⟩

/-- **Chevalley's extension theorem for places.** If `j : A → K` and `f : A → E` are homomorphisms
of `R`-algebras with `ker j ⊆ ker f`, and `E` is algebraically closed, then some place of `K` over
`R` is finite at every `j a` and has the value `f a` there. -/
theorem AlgHom.exists_placeOver {R : Type*} [CommRing R] [Algebra R A] [Algebra R K] [Algebra R E]
    (j : A →ₐ[R] K) (f : A →ₐ[R] E) (h : ∀ a, j a = 0 → f a = 0) :
    ∃ π : PlaceOver R K E, ∀ a, j a ∈ π.ring ∧ π.toSpecialization (j a) = f a := by
  obtain ⟨V, ψ, hom, _, restricts, value⟩ :=
    j.toRingHom.exists_valuationSubring_comp_eq f.toRingHom h
  have coe (a : A) : ψ a = j a := congr($restricts a)
  let π : PlaceOver R K E :=
    { ring := V
      hom
      algebraMap_mem c := by simp [← j.commutes, ← coe]
      hom_algebraMap c := by simpa [← j.commutes, ← coe] using congr($value (algebraMap R A c)) }
  refine ⟨π, fun a ↦ ?_⟩
  rw [← coe, π.toSpecialization_coe (ψ a)]
  exact ⟨(ψ a).2, congr($value a)⟩

/-- Let `f` be a ring homomorphism from a subring `A` of `K` to `F`, and let `V` be a valuation ring
of `F`. There is a valuation ring `O` of `K` that meets `A` in the elements with values in `V`. -/
theorem Subring.exists_valuationSubring_mem_iff {F : Type*} [Field F] (A : Subring K) (f : A →+* F)
    (V : ValuationSubring F) : ∃ O : ValuationSubring K, ∀ a : A, ↑a ∈ O ↔ f a ∈ V := by
  -- Compose a place that extends `f` with an extension `W` of `V` to its field of values.
  let Ω := AlgebraicClosure F
  obtain ⟨W, rfl⟩ := V.exists_liesOver (L := Ω)
  obtain ⟨π, hπ : ∀ a : A, a.1 ∈ π.ring ∧ π.toSpecialization a = algebraMap F Ω (f a)⟩ :=
    A.subtype.toIntAlgHom.exists_placeOver ((algebraMap F Ω).comp f).toIntAlgHom
      (by simp +contextual)
  exact ⟨π.composite W, fun a ↦ by simp [PlaceOver.mem_composite, hπ a]⟩

end

/- Original module Lib.Field.Transcendence.Dimension -/
@[expose] public section

/-!
# The dimension of a point

This file sets up dimension theory in terms of points with coordinates in a field extension `L / K`.
The dimension `pointDim K x` of a finite tuple `x` in `L` is the transcendence degree of `K(x)`,
that is, the dimension of the variety with generic point `x`. It is the size of a transcendence
basis chosen among the coordinates (`exists_finset_algebraicIndependent_card_eq_pointDim`), and it
is additive in towers (`pointDim_sum_elim`). By Noether normalisation, the Krull dimension of a
finitely generated domain over a field is its transcendence degree (`ringKrullDim_eq_of_trdeg_eq`).
The file also defines the algebraic hull `algebraicHull K s` of a set `s`: the field of the elements
of the ambient field that are algebraic over `K(s)`.

It is used for specialisations of points (`Lib.Field.PointSpecialization`) and for the dimension of
function fields and of varieties (`Lib.Birational.Dimension`, `Lib.Scheme.Variety`).

Reference: Weil, Foundations of Algebraic Geometry, 1946.
-/

open Cardinal IntermediateField MvPolynomial Set

variable {K L σ τ : Type*} [Field K] [Field L] [Algebra K L]

/-! ### Algebraic hulls -/

section Hull

variable {s : Set L} {y : σ → L}

namespace IntermediateField

variable (K) in
/-- The algebraic hull of `s`: the field of the elements of `L` that are algebraic over `K(s)`,
regarded as an extension of `K`. -/
noncomputable def algebraicHull (s : Set L) : IntermediateField K L :=
  (algebraicClosure (adjoin K s) L).restrictScalars K

instance : IsIntegrallyClosedIn (algebraicHull K s) L :=
  inferInstanceAs (IsIntegrallyClosedIn (algebraicClosure (adjoin K s) L) L)

theorem mem_algebraicHull {z : L} : z ∈ algebraicHull K s ↔ IsAlgebraic (adjoin K s) z :=
  mem_algebraicClosure_iff

theorem subset_algebraicHull : s ⊆ algebraicHull K s :=
  fun _ mem ↦ mem_algebraicHull.2 (isAlgebraic_adjoin_of_mem K mem)

end IntermediateField

/-- An algebraically independent family is a transcendence basis of its algebraic hull. -/
theorem AlgebraicIndependent.isTranscendenceBasis_algebraicHull (hy : AlgebraicIndependent K y) :
    IsTranscendenceBasis K fun i =>
      (⟨y i, subset_algebraicHull (mem_range_self i)⟩ : algebraicHull K (range y)) :=
  isTranscendenceBasis_of_isAlgebraic hy fun _ => mem_algebraicHull.mp

end Hull

/-! ### Transcendence degree -/

/-- If a ring `S` is integral over a subring `R`, then `S` and `R` have the same Krull dimension. -/
theorem ringKrullDim_eq_of_isIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · -- Incomparability: a chain of primes of `S` contracts to a chain of the same length.
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      fun P Q lt => Ideal.IsIntegral.under_lt_under (I := P.asIdeal) (J := Q.asIdeal) lt
  · -- Lying over and going up: a chain of primes of `R` lifts to `S`.
    refine iSup_le fun chain => ?_
    obtain ⟨P, _, _⟩ := Ideal.nonempty_primesOver (S := S) chain.head.asIdeal
    obtain ⟨lift, length_eq, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp chain P
    exact length_eq ▸ Order.LTSeries.length_le_krullDim lift

/-- The Krull dimension of a finitely generated domain over a field is its transcendence degree. -/
theorem ringKrullDim_eq_of_trdeg_eq {B : Type*} [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] {n : ℕ} (trdeg_eq : Algebra.trdeg K B = n) : ringKrullDim B = n := by
  -- Noether normalisation: `B` is integral over a polynomial ring, and both invariants agree there.
  obtain ⟨s, φ, injective, integral⟩ := exists_integral_inj_algHom_of_fg K B
  algebraize [φ.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr injective
  obtain rfl : s = n := by
    simpa [trdeg_eq_zero, trdeg_eq] using lift_trdeg_add_eq K (MvPolynomial (Fin s) K) B
  rw [ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) K) B]
  simp

section Basis

variable {k ι : Type*} [Field k] [Algebra k K] {u : ι → K}

/-- A field of transcendence degree `n` has a transcendence basis indexed by `Fin n`. -/
theorem FunctionField.exists_isTranscendenceBasis_of_trdeg_eq {n : ℕ} (hn : Algebra.trdeg k K = n) :
    ∃ z : Fin n → K, IsTranscendenceBasis k z :=
  (Algebra.exists_algebraicIndependent_of_le_trdeg hn.ge).imp fun _ hz ↦
    hz.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [hn])

/-- If `K` is algebraic over `k(X)`, then `X` contains a transcendence basis, with the same index
set as a given basis `u`. -/
theorem IsTranscendenceBasis.exists_forall_mem (hu : IsTranscendenceBasis k u) (X : Set K)
    [Algebra.IsAlgebraic (adjoin k X) K] :
    ∃ z : ι → K, IsTranscendenceBasis k z ∧ ∀ i, z i ∈ X :=
  have ⟨T, basis⟩ := hu.exists_comp_of_isAlgebraic (x := ((↑) : X → K))
    (by rwa [Subtype.range_coe, ← isAlgebraic_adjoin_iff_top])
  ⟨_, basis, fun i ↦ (T i).2⟩

/-- In characteristic zero let the subspace `W` generate a function field with a transcendence basis
`u`. Then `W` contains generators, one more than `u` has members, all but one of which form a
transcendence basis. -/
theorem IsTranscendenceBasis.exists_adjoin_range_eq_top [CharZero k]
    (hu : IsTranscendenceBasis k u) (fg : Algebra.EssFiniteType k K) {W : Submodule k K}
    (top : adjoin k (W : Set K) = ⊤) :
    ∃ w : Option ι → K, range w ⊆ W ∧ adjoin k (range w) = ⊤ ∧
      IsTranscendenceBasis k (w ∘ some) := by
  -- Take coordinates `z` in `W`, and add a primitive element `θ ∈ W` of `K` over `Ω = k(z)`.
  have : Algebra.IsAlgebraic (adjoin k (W : Set K)) K := ⟨fun _ ↦ .of_mem (top.ge trivial)⟩
  obtain ⟨z, hz, mem⟩ := hu.exists_forall_mem W
  let Ω := adjoin k (range z)
  have := hz.finiteDimensional_adjoin
  -- The finitely many embeddings `φ` of `K / Ω` have distinct restrictions `g φ` to `W`.
  let g (φ : K →ₐ[Ω] AlgebraicClosure Ω) := (φ.restrictScalars k).toLinearMap.domRestrict W
  have differ : g.Injective := fun _ _ eq ↦ AlgHom.restrictScalars_injective k
    (algHom_ext_of_adjoin_eq_top top fun a ha ↦ congr($eq ⟨a, ha⟩))
  -- So they take distinct values at some `θ ∈ W`, which is therefore primitive.
  obtain ⟨θ, separates⟩ : ∃ θ : W, (g · θ).Injective := by
    simpa only [injOn_univ] using finite_univ.exists_injOn_apply differ.injOn
  have primitive : Ω⟮θ.1⟯ = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval' Ω _
    (fun _ ↦ IsAlgClosed.splits _) _).2 separates
  refine ⟨(·.elim θ z), by simpa [range_subset_iff, Option.forall] using mem, ?_, hz⟩
  rw [Option.range_elim, ← union_singleton, ← adjoin_adjoin_left, primitive,
    IntermediateField.restrictScalars_top]

end Basis

/-! ### The dimension of a point -/

variable (K) in
/-- The dimension of the point `x` over `K`: the transcendence degree of the field `K(x)` generated
by its coordinates (zero if this is infinite). It is the dimension of the locus of `x` over `K`. -/
noncomputable def pointDim (x : σ → L) : ℕ :=
  (Algebra.trdeg K (adjoin K (range x))).toNat

/-- For a point `x` with finitely many coordinates, the transcendence degree of `K(x)`, as a
cardinal, equals the dimension of `x`. -/
theorem trdeg_adjoin_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (adjoin K (range x)) = pointDim K x :=
  (cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 K _)).symm

open IntermediateField.algebraAdjoinAdjoin in
/-- The dimension of a finite tuple `x` is also the transcendence degree of the ring `K[x]`. -/
theorem trdeg_algebraAdjoin_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (Algebra.adjoin K (range x)) = pointDim K x :=
  (Algebra.trdeg_eq_of_isFractionRing K _ (adjoin K (range x))).trans (trdeg_adjoin_eq_pointDim x)

/-- The dimension of a finite tuple `x` is also the transcendence degree of its algebraic hull. -/
theorem trdeg_algebraicHull_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (algebraicHull K (range x)) = pointDim K x :=
  (Algebra.trdeg_eq_of_isAlgebraic K _ (algebraicClosure (adjoin K (range x)) L)).trans
    (trdeg_adjoin_eq_pointDim x)

/-- The dimension of a point with algebraically independent coordinates is their number. -/
theorem AlgebraicIndependent.pointDim_eq_card [Fintype σ] {x : σ → L}
    (hx : AlgebraicIndependent K x) : pointDim K x = Fintype.card σ := by
  simpa [trdeg_algebraicHull_eq_pointDim] using
    hx.isTranscendenceBasis_algebraicHull.lift_cardinalMk_eq_trdeg.symm

/-- The tower formula over the field of algebraically independent elements. -/
theorem AlgebraicIndependent.trdeg_adjoin_add_card [Fintype σ] {x : σ → L}
    (hx : AlgebraicIndependent K x) :
    Algebra.trdeg (adjoin K (range x)) L + Fintype.card σ = Algebra.trdeg K L := by
  rw [add_comm, ← hx.pointDim_eq_card, ← trdeg_adjoin_eq_pointDim, trdeg_add_eq]

/-- A finite tuple that is algebraic over `K(x)`, for a finite tuple `x`, has at most the dimension
of `x`. -/
theorem pointDim_le_of_isAlgebraic [Finite σ] [Finite τ] {x : σ → L} {y : τ → L}
    (algebraic : ∀ t, IsAlgebraic (adjoin K (range x)) (y t)) : pointDim K y ≤ pointDim K x := by
  have le : adjoin K (range y) ≤ algebraicHull K (range x) :=
    adjoin_le_iff.2 (range_subset_iff.2 fun t ↦ mem_algebraicHull.2 (algebraic t))
  simpa [trdeg_adjoin_eq_pointDim, trdeg_algebraicHull_eq_pointDim] using
    trdeg_le_of_injective _ (inclusion_injective le)

/-- A finite tuple with coordinates in `K(x)`, for a finite tuple `x`, has at most the dimension of
`x`. -/
theorem pointDim_le_of_mem_adjoin [Finite σ] [Finite τ] {x : σ → L} {y : τ → L}
    (mem : ∀ t, y t ∈ adjoin K (range x)) : pointDim K y ≤ pointDim K x :=
  pointDim_le_of_isAlgebraic fun t ↦ .of_mem (mem t)

/-- Let `c` and `x` be finite tuples. If every coordinate of `c` is a coordinate of `x`, the
dimension of `c` is at most that of `x`. -/
theorem pointDim_mono [Finite σ] [Finite τ] {c : σ → L} {x : τ → L} (h : range c ⊆ range x) :
    pointDim K c ≤ pointDim K x :=
  pointDim_le_of_isAlgebraic fun i ↦ isAlgebraic_adjoin_of_mem K (h (mem_range_self i))

/-- The dimension of a finite tuple `x` is at least the number of members of an algebraically
independent family of its coordinates. -/
theorem AlgebraicIndependent.card_le_pointDim [Finite σ] [Fintype τ] {x : σ → L} {e : τ → σ}
    (free : AlgebraicIndependent K (x ∘ e)) : Fintype.card τ ≤ pointDim K x :=
  free.pointDim_eq_card.ge.trans (pointDim_mono (range_comp_subset_range ..))

/-- Some `pointDim K x` coordinates of a finite tuple `x` are algebraically independent, and all
coordinates are algebraic over the field that these generate. -/
theorem exists_finset_algebraicIndependent_card_eq_pointDim [Finite σ] (x : σ → L) :
    ∃ T : Finset σ, T.card = pointDim K x ∧ AlgebraicIndependent K (fun t : T ↦ x t) ∧
      ∀ s, IsAlgebraic (adjoin K (range fun t : T ↦ x t)) (x s) := by
  obtain ⟨T, independent, algebraic⟩ := exists_algebraicIndependent_restrict K x
  lift T to Finset σ using T.toFinite
  simp only [← isAlgebraic_adjoin_iff] at algebraic
  have same : pointDim K (fun t : T ↦ x t) = pointDim K x :=
    (pointDim_mono (range_comp_subset_range _ x)).antisymm (pointDim_le_of_isAlgebraic algebraic)
  exact ⟨T, by simpa using independent.pointDim_eq_card.symm.trans same, independent, algebraic⟩

/-- In a finitely generated extension of `K`, every set `S` contains finitely many algebraically
independent elements `τ` such that all members of `S` are algebraic over `K(τ)`. -/
theorem Algebra.EssFiniteType.exists_algebraicIndependent_subset
    (fg : EssFiniteType K L) (S : Set L) :
    ∃ (p : ℕ) (τ : Fin p → L), AlgebraicIndependent K τ ∧ range τ ⊆ S ∧
      ∀ a ∈ S, IsAlgebraic (IntermediateField.adjoin K (range τ)) a := by
  -- Take a maximal independent subset `T` of `S`. It is finite; number its members.
  obtain ⟨T, free, algebraic⟩ := exists_algebraicIndependent_restrict K ((↑) : S → L)
  have : Finite T := finite_of_algebraicIndependent free
  let e := (Finite.equivFin T).symm
  refine ⟨_, _, free.comp e e.injective, by simp [range_subset_iff], fun a ha ↦ ?_⟩
  rw [e.surjective.range_comp, IntermediateField.isAlgebraic_adjoin_iff]
  exact algebraic ⟨a, ha⟩

/-- The dimension of a point is at most its number of coordinates. -/
theorem pointDim_le_fintypeCard [Fintype σ] (x : σ → L) : pointDim K x ≤ Fintype.card σ := by
  obtain ⟨T, card_eq, -⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
  exact card_eq ▸ T.card_le_univ

/-- The dimension of a finite tuple `x` is at most `a` exactly when any `a + 1` coordinates are
algebraically dependent. -/
theorem pointDim_le_iff_forall_not_algebraicIndependent [Finite σ] {x : σ → L} {a : ℕ} :
    pointDim K x ≤ a ↔ ∀ j : Fin (a + 1) → σ, ¬ AlgebraicIndependent K (x ∘ j) := by
  refine ⟨fun dim_le j independent => ?_, fun dependent => ?_⟩
  · simpa using independent.card_le_pointDim.trans dim_le
  · by_contra! lt_dim
    obtain ⟨T, card_eq, independent, -⟩ :=
      exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
    obtain ⟨j⟩ : Nonempty (Fin (a + 1) ↪ T) :=
      Function.Embedding.nonempty_of_card_le (by simpa [card_eq] using lt_dim)
    exact dependent (fun i => j i) (independent.comp j j.injective)

/-- **Additivity of the dimension.** For finite tuples `c` and `x`, the dimension of the point
`(c, x)` over `K` is the dimension of `c` over `K` plus the dimension of `x` over `K(c)`. -/
theorem pointDim_sum_elim [Finite σ] [Finite τ] (c : σ → L) (x : τ → L) :
    pointDim K (Sum.elim c x) = pointDim K c + pointDim (adjoin K (range c)) x := by
  rw [pointDim, pointDim, pointDim, ← toNat_add (trdeg_lt_aleph0 ..) (trdeg_lt_aleph0 ..),
    trdeg_add_eq, Sum.elim_range, ← adjoin_adjoin_left]
  rfl

end

/- Original module Lib.Field.PointSpecialization -/
@[expose] public section

/-!
# Specialization of points with coordinates in a field

This file proves the basic facts on specializations in the language of Weil. A point is a tuple `x`
in an extension of a field `K`; its *dimension* (`pointDim`) is the transcendence degree of
`K(x) / K`. It *specializes* to `y` over `K` (`SpecializesOver`) if every polynomial over `K` that
vanishes at `x` vanishes at `y`, so that `x ↦ y` defines a homomorphism on `K[x]`; the proofs use
this homomorphism.

If a finite tuple `x` specializes to `y` and the dimension does not drop, then `y` also specializes
to `x` (`SpecializesOver.symm_of_pointDim_le`). Two such points of an algebraically closed field are
conjugate over `K` (`SpecializesOver.exists_algEquiv_comp_eq`). Points in linearly disjoint rings
specialize independently (`SpecializesOver.sumElim_of_linearDisjoint`). The file has a
criterion in characteristic zero, by specialization to conjugates, for `K` to be algebraically
closed in `K(x)`. It is used wherever a variety is described by a generic point, for instance in
elimination theory and for fibre powers.

Reference: Weil, Foundations of Algebraic Geometry, 1946.
-/

open Cardinal IntermediateField MvPolynomial Set

/-! ### Rational functions of the coordinates -/

/-- An algebraically independent tuple specializes to every tuple. -/
theorem AlgebraicIndependent.specializesOver {R A B σ : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] {x : σ → A} (hx : AlgebraicIndependent R x)
    (y : σ → B) : SpecializesOver R x y := fun q hq => by
  rw [hx.eq_zero_of_aeval_eq_zero q hq, map_zero]

variable {K L M σ : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] {x : σ → L}
  {y : σ → M}

/-- If `x` generates `L / K`, and `x` and `y` specialize to each other over `K`, then an embedding
of `L` over `K` takes `x` to `y`. -/
theorem SpecializesOver.exists_algHom_comp_eq (hxy : SpecializesOver K x y)
    (hyx : SpecializesOver K y x) (top : adjoin K (range x) = ⊤) : ∃ f : L →ₐ[K] M, f ∘ x = y := by
  -- The rings `K[x]` and `K[y]` are isomorphic, and `L` is the field of fractions of the first.
  obtain ⟨e, he⟩ := AlgHom.exists_algEquiv_range_of_ker_eq (le_antisymm hxy hyx)
  have : IsFractionRing (MvPolynomial.aeval (R := K) x).range L :=
    Subalgebra.isFractionRing_of_adjoin_eq_top top (range_subset_iff.2 fun i ↦ ⟨X i, aeval_X x i⟩)
  have injective : Function.Injective ((Subalgebra.val _).comp e.toAlgHom) :=
    Subtype.val_injective.comp e.injective
  refine ⟨IsFractionRing.liftAlgHom injective, funext fun i ↦ ?_⟩
  simpa [he] using IsFractionRing.lift_algebraMap (K := L) injective (AlgHom.rangeRestrict _ (X i))

/-- If `x` specializes to `y` and no denominator `b t` vanishes at `y`, then the tuple of the
quotients `a t / b t` evaluated at `x` specializes to the tuple of their values at `y`. -/
theorem SpecializesOver.aeval_div {R τ : Type*} [CommRing R] [Algebra R L] [Algebra R M]
    (hxy : SpecializesOver R x y) (a b : τ → MvPolynomial σ R) (hb : ∀ t, (b t).aeval y ≠ 0) :
    SpecializesOver R (fun t ↦ (a t).aeval x / (b t).aeval x)
      fun t ↦ (a t).aeval y / (b t).aeval y := by
  -- Both evaluations extend to the ring of the quotients `A / B` with `B(y) ≠ 0`.
  let N : Submonoid (MvPolynomial σ R) := (IsUnit.submonoid M).comap (MvPolynomial.aeval y)
  have unit_y (B : N) : IsUnit (B.1.aeval y) := B.2
  have unit_x (B : N) : IsUnit (B.1.aeval x) := .mk0 _ (mt (hxy B) (unit_y B).ne_zero)
  let f : Localization N →ₐ[R] L := IsLocalization.liftAlgHom unit_x
  let g : Localization N →ₐ[R] M := IsLocalization.liftAlgHom unit_y
  -- If a quotient vanishes at `x`, so does its numerator. So both vanish at `y`.
  have ker_le (w) : f w = 0 → g w = 0 := by
    obtain ⟨⟨A, B⟩, rfl⟩ := IsLocalization.mk'_surjective N w
    simpa [f, g, IsLocalization.lift_mk'] using hxy A
  let z (t) := IsLocalization.mk' (M := N) (Localization N) (a t) ⟨b t, (hb t).isUnit⟩
  intro q
  simpa [comp_aeval_apply, f, g, z, IsLocalization.lift_mk', div_eq_mul_inv] using!
    ker_le (q.aeval z)

/-- Let `K` have characteristic zero, let `L = K(x)` be embedded in `M`, and let `C` be a field
between `K` and `M` that is algebraically closed in `M`. If `x` specializes over `C` to its image
under every `K`-embedding of `M` in the algebraic closure of `M`, then `K` is algebraically closed
in `L`. -/
theorem IsIntegrallyClosedIn.of_forall_specializesOver_conjugate (C : Type*) [CharZero K] [Field C]
    [Algebra K C] [Algebra C M] [IsScalarTower K C M] [IsIntegrallyClosedIn C M] (i : L →ₐ[K] M)
    (top : adjoin K (range x) = ⊤)
    (h : ∀ g : M →ₐ[K] AlgebraicClosure M, SpecializesOver C (i ∘ x) (g ∘ i ∘ x)) :
    IsIntegrallyClosedIn K L := by
  -- An element `a = p(x) / q(x)` specializes over `C` to its conjugates. If it is algebraic, it
  -- equals some `c ∈ C`, and so do the conjugates.
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap K L).injective, fun {a} ha ↦ ?_⟩
  obtain ⟨c, hc⟩ := algebraMap_eq_of_integral (R := C) (ha.map i).tower_top
  obtain ⟨p, q, ne, eq⟩ := exists_aeval_ne_zero_eq_div (top.ge (mem_top (x := a)))
  let j := IsScalarTower.toAlgHom K M (AlgebraicClosure M)
  have fixed (g : M →ₐ[K] AlgebraicClosure M) : g (i a) = j (algebraMap C M c) := by
    have conjugate : SpecializesOver C (fun _ : Unit ↦ i a) fun _ ↦ g (i a) := by
      simpa [eq, ne, aeval_map_algebraMap, Function.comp_def, ← comp_aeval_apply] using
        (h g).aeval_div (fun _ ↦ p.map (algebraMap K C)) fun _ : Unit ↦ q.map (algebraMap K C)
    exact conjugate.apply_eq_algebraMap (i := ()) hc.symm
  rw [hc] at fixed
  -- So all automorphisms fix it.
  have := Algebra.charZero_of_charZero K M
  obtain ⟨b, eq : j (algebraMap K M b) = j (i a)⟩ :=
    IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun g ↦ fixed (g.toAlgHom.comp j)
  exact ⟨b, i.injective ((i.commutes b).trans (j.injective eq))⟩

section LinearDisjoint

variable {F τ : Type*} [Field F] [Algebra K F] [Algebra F L] [Algebra F M] [IsScalarTower K F L]
  [IsScalarTower K F M]

open Algebra TensorProduct in
/-- **Joint specialization.** Let `K ⊆ F ⊆ L`, and let an `F`-subalgebra `A` and a `K`-subalgebra
`B` of `L` be linearly disjoint over `K`. If a tuple `u` in `A` specializes over `F` to `v`, and a
tuple `x` in `B` specializes over `K` to `y`, then `(u, x)` specializes over `F` to `(v, y)`. -/
theorem SpecializesOver.sumElim_of_linearDisjoint {u : τ → L} {v : τ → M}
    (huv : SpecializesOver F u v) (hxy : SpecializesOver K x y) (A : Subalgebra F L)
    {B : Subalgebra K L} (disjoint : B.LinearDisjoint (A.restrictScalars K)) (hu : range u ⊆ A)
    (hx : range x ⊆ B) : SpecializesOver F (Sum.elim u x) (Sum.elim v y) := by
  -- The ring `F[u] ⊗ K[x]` embeds in `L`, and the product of the two specializations maps it to
  -- `M`.
  let U := Algebra.adjoin F (range u)
  let X := Algebra.adjoin K (range x)
  have rings : (U.restrictScalars K).LinearDisjoint X :=
    disjoint.symm.of_le_of_flat_left (adjoin_le hu :) (adjoin_le hx)
  obtain ⟨φ : U →ₐ[F] M, hφ⟩ := huv.exists_algHom
  obtain ⟨ψ : X →ₐ[K] M, hψ⟩ := hxy.exists_algHom
  let f := productLeftAlgHom U.val X.val
  let g := productLeftAlgHom φ ψ
  -- These maps take `z = (u ⊗ 1, 1 ⊗ x)` to `(u, x)` and to `(v, y)`.
  let z : τ ⊕ σ → U ⊗[K] X :=
    Sum.elim (⟨u ·, subset_adjoin ⟨_, rfl⟩⟩ ⊗ₜ 1) (1 ⊗ₜ ⟨x ·, subset_adjoin ⟨_, rfl⟩⟩)
  have images : SpecializesOver F (f ∘ z) (g ∘ z) := comp_of_injective z f rings.injective g
  convert images <;> ext (_ | _) <;> simp [f, g, z, hφ, hψ]

/-- **Base change of a specialization.** If `K(x)` and `F` are linearly disjoint over `K`, then a
specialization of `x` over `K` is one over `F`. -/
theorem SpecializesOver.extendScalars_of_linearDisjoint (hxy : SpecializesOver K x y)
    (disjoint : (adjoin K (range x)).LinearDisjoint F) : SpecializesOver F x y :=
  -- This is the case of an empty tuple `u`, which lies in `A = F`.
  have empty : SpecializesOver F ![] ![] := algebraicIndependent_empty_type.specializesOver _
  (empty.sumElim_of_linearDisjoint hxy ⊥ disjoint (by simp) (subset_adjoin ..)).comp .inr

end LinearDisjoint

/-! ### Specialization and dimension -/

/-- The dimension of a finite tuple does not grow under specialization, since coordinates that are
algebraically independent at `y` are independent at `x`. -/
theorem SpecializesOver.pointDim_le [Finite σ] (hxy : SpecializesOver K x y) :
    pointDim K y ≤ pointDim K x := by
  obtain ⟨T, card_eq, free, -⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := K) y
  simpa [card_eq] using ((hxy.comp _).algebraicIndependent free).card_le_pointDim

/-- If two tuples `x` and `y` satisfy the same polynomial equations over `K`, then the field `K(x)`
embeds in the field of `y` by a map that takes `x` to `y`. -/
theorem SpecializesOver.exists_algHom_adjoin (hxy : SpecializesOver K x y)
    (hyx : SpecializesOver K y x) :
    ∃ φ : adjoin K (range x) →ₐ[K] M, ∀ i, φ ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = y i := by
  -- Read in `K(x)`, the tuple `x` satisfies the same equations and generates the field.
  let x' (i) : adjoin K (range x) := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have forth : SpecializesOver K x' x := algHom_comp x' (val _)
  have back : SpecializesOver K x x' := of_injective x' (val _) Subtype.val_injective
  obtain ⟨φ, hφ⟩ := (forth.trans hxy).exists_algHom_comp_eq (hyx.trans back)
    (adjoin_range_coord_eq_top K x)
  exact ⟨φ, congrFun hφ⟩

/-- If two finite tuples in an algebraically closed field `L` specialize to each other over `K`,
that is, satisfy the same polynomial equations over `K`, then an automorphism of `L` over `K` takes
the first to the second. -/
theorem SpecializesOver.exists_algEquiv_comp_eq [Finite σ] [IsAlgClosed L] {x y : σ → L}
    (hxy : SpecializesOver K x y) (hyx : SpecializesOver K y x) : ∃ τ : Gal(L/K), τ ∘ x = y := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq trdeg_lt_aleph0_of_finiteType
    (le_antisymm hxy hyx)
  exact ⟨τ, funext fun i ↦ by simpa using hτ (X i)⟩

/-- An automorphism of an algebraically closed field `L` over `K` carries one finite algebraically
independent tuple to any other of the same length. -/
theorem AlgebraicIndependent.exists_algEquiv_comp_eq [Finite σ] [IsAlgClosed L] {x y : σ → L}
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) : ∃ τ : Gal(L/K), τ ∘ x = y :=
  (hx.specializesOver y).exists_algEquiv_comp_eq (hy.specializesOver x)

/-- If a finite tuple `x` specializes to `y` over `K` and the transcendence degree of `K(x)` is at
most that of `K(y)`, then `y` specializes to `x`. In Weil's terms, the specialization is generic. -/
theorem SpecializesOver.symm_of_pointDim_le [Finite σ] (hxy : SpecializesOver K x y)
    (hdim : pointDim K x ≤ pointDim K y) : SpecializesOver K y x := by
  -- The image of the specialization `φ : K[x] → M` contains enough independent coordinates of `y`,
  -- so `φ` is injective.
  obtain ⟨φ, hφ⟩ := hxy.exists_algHom
  obtain ⟨T, card_eq, independent, -⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := K) y
  have injective : Function.Injective φ := φ.injective_of_algebraicIndependent independent
    (fun i ↦ ⟨_, hφ i⟩) (by simpa [trdeg_algebraAdjoin_eq_pointDim, card_eq])
  let x' (i : σ) : Algebra.adjoin K (range x) := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  obtain rfl : φ ∘ x' = y := funext hφ
  exact comp_of_injective x' φ injective (Subalgebra.val _)

variable (L) in
/-- **Nullstellensatz.** Let `x` be a finite tuple in a domain over `K`, and let `L / K` be
algebraically closed. The polynomials over `K` that vanish at every specialization of `x` with
coordinates in `L` are those that vanish at `x`. -/
theorem vanishingIdeal_setOf_specializesOver {R : Type*} [IsAlgClosed L] [CommRing R] [IsDomain R]
    [Algebra K R] [Finite σ] (x : σ → R) :
    vanishingIdeal K {a : σ → L | SpecializesOver K x a} = RingHom.ker (aeval x) :=
  have := RingHom.ker_isPrime (aeval (R := K) x)
  IsPrime.vanishingIdeal_zeroLocus (RingHom.ker (aeval x))

end

/- Original module Lib.Valuation.LocalAt -/
@[expose] public section

/-!
# Local rings at the centre of a valuation

This file describes the local rings of a subalgebra `A` of a field `K` by means of the valuation
rings `O` of `K`. Valuations are multiplicative: `O` consists of the elements of value at most one.
If `A ⊆ O`, the *centre* of `O` is the prime ideal of the elements of `A` of value less than one,
and `localAt A O` is the localisation of `A` at it, as a subalgebra of `K`. The ring `O` *dominates*
a subalgebra `R ⊆ O` if each `a ∈ R` of value one is a unit of `R` (`IsUnitIn R a`: `a ≠ 0` and
`a, a⁻¹ ∈ R`).

A valuation ring that contains `A` dominates `localAt A O` (`dominates_localAt`). Every prime ideal
of `A` is a centre (`exists_eq_centre`), by Chevalley's theorem; hence membership in `A`, or in a
module over it, can be tested over the rings `localAt A O` (`mem_of_forall_mem_span_localAt`). The
rings of fractions of a ring that is integrally closed in `K` are integrally closed in `K`
(`isIntegrallyClosedIn_of_eq_saturation`), in particular its local rings. These facts
serve the models of function fields: `Lib.Scheme.Model`, `Lib.Valuation.ZariskiRiemann.Chart`.
-/

theorem ValuationSubring.ne_zero_of_valuation_eq_one {K : Type*} [Field K] {O : ValuationSubring K}
    {a : K} (ha : O.valuation a = 1) : a ≠ 0 :=
  O.valuation.ne_zero_iff.1 (ne_zero_of_eq_one ha)

namespace FunctionField

open ValuationSubring (ne_zero_of_valuation_eq_one)

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
  {A B R : Subalgebra k K} {O : ValuationSubring K}

/-- A valuation ring that contains the constants `k` contains `k[w]` if and only if it contains
`w`. -/
theorem adjoin_subset_iff (hO : O.IsOver k) {w : Set K} :
    (Algebra.adjoin k w : Set K) ⊆ O ↔ w ⊆ O :=
  Algebra.adjoin_le_iff (S := hO.toSubalgebra)

/-- A valuation ring with a nonzero element of value less than one is not the whole field. -/
theorem ne_top_of_valuation_lt_one {q : K} (hq₀ : q ≠ 0) (hq : O.valuation q < 1) : O ≠ ⊤ := by
  rintro rfl
  exact hq.ne (ValuationSubring.valuation_top_eq_one_iff.2 hq₀)

/-! ### Domination -/

/-- If `O` dominates `R`, the units of `R` are exactly its elements of value one. -/
theorem Dominates.isUnitIn_iff_valuation_eq_one (h : Dominates O R) {a : K} (ha : a ∈ R) :
    IsUnitIn R a ↔ O.valuation a = 1 :=
  ⟨fun hR => hR.valuation_eq_one h.subset,
    fun hO => ⟨ne_zero_of_valuation_eq_one hO, ha, h.inv_mem a ha hO⟩⟩

theorem Dominates.isUnit_of_valuation_eq_one (h : Dominates O R) {a : R}
    (ha : O.valuation (a : K) = 1) : IsUnit a :=
  isUnitIn_iff_isUnit.1 ((h.isUnitIn_iff_valuation_eq_one a.2).2 ha)

/-- If `O` dominates `R`, an element of `O` whose inverse lies in `R` lies in `R`. -/
theorem Dominates.mem_of_inv_mem (h : Dominates O R) {a : K} (haO : a ∈ O) (ha : a⁻¹ ∈ R) :
    a ∈ R := by
  obtain rfl | ha₀ := eq_or_ne a 0
  · exact zero_mem R
  have unit : O.valuation a = 1 := O.valuation_eq_one_iff_isUnitIn.2 ⟨ha₀, haO, h.subset ha⟩
  simpa using h.inv_mem _ ha (by simp [unit])

/-- If `O` dominates `R`, the non-units of `R` are exactly its elements of value less than one. -/
theorem Dominates.valuation_lt_one_iff_not_isUnitIn (h : Dominates O R) {a : K} (ha : a ∈ R) :
    O.valuation a < 1 ↔ ¬IsUnitIn R a := by
  rw [h.isUnitIn_iff_valuation_eq_one ha, ((O.valuation_le_one_iff a).2 (h.subset ha)).lt_iff_ne]

/-- If `O` dominates `R`, an element of `R` that has value less than one at some valuation ring
containing `R` has value less than one at `O`. -/
theorem Dominates.valuation_lt_one_of_subset (h : Dominates O R) {O' : ValuationSubring K}
    (subset : (R : Set K) ⊆ O') {a : K} (ha : a ∈ R) (small : O'.valuation a < 1) :
    O.valuation a < 1 :=
  (h.valuation_lt_one_iff_not_isUnitIn ha).2 fun unit ↦ small.ne (unit.valuation_eq_one subset)

/-- Let `O` dominate `R`. A valuation ring `O'` that contains `R` dominates `R` if every element of
`R` of value less than one at `O` has value less than one at `O'`. -/
theorem Dominates.of_valuation_lt_one (h : Dominates O R) {O' : ValuationSubring K}
    (subset : (R : Set K) ⊆ O') (small : ∀ a ∈ R, O.valuation a < 1 → O'.valuation a < 1) :
    Dominates O' R :=
  ⟨subset, fun a ha unit ↦ h.inv_mem a ha <|
    ((O.valuation_le_one_iff a).2 (h.subset ha)).eq_of_not_lt fun lt ↦ (small a ha lt).ne unit⟩

/-- A subalgebra that is dominated by a valuation ring is a local ring. -/
theorem Dominates.isLocalRing (h : Dominates O R) : IsLocalRing R := by
  let f : R →+* O := R.val.toRingHom.codRestrict O fun a => h.subset a.2
  have : IsLocalHom f :=
    ⟨fun a ha => h.isUnit_of_valuation_eq_one ((O.valuation_eq_one_iff (f a)).mp ha)⟩
  exact f.domain_isLocalRing

/-- The maximal ideal of a dominated local ring is the centre of the valuation ring. -/
theorem Dominates.mem_maximalIdeal_iff [IsLocalRing R] (h : Dominates O R) {a : R} :
    a ∈ IsLocalRing.maximalIdeal R ↔ O.valuation (a : K) < 1 :=
  ((h.valuation_lt_one_iff_not_isUnitIn a.2).trans isUnitIn_iff_isUnit.not).symm

/-! ### Fractions with denominators in a monoid -/

section Fractions

variable {N : Submonoid K} (eq : R = A.saturation (A.toSubmonoid ⊓ N) inf_le_left) (ne : 0 ∉ N)
include eq ne

/-- Let `R` consist of the fractions of elements of `A` whose denominators lie in a monoid `N` of
nonzero elements. Then `R` is the localisation of `A` at its elements in `N`. -/
theorem isLocalization_of_eq_saturation (le : A ≤ R) :
    letI := (Subalgebra.inclusion le).toAlgebra
    IsLocalization (N.comap A.val) R := by
  let := (Subalgebra.inclusion le).toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨fun ⟨s, hs⟩ ↦ ?_, fun x ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have s_ne : (s : K) ≠ 0 := ne_of_mem_of_not_mem hs ne
    have inv_mem : (s : K)⁻¹ ∈ R := eq.ge ⟨s, ⟨s.2, hs⟩, by simp [s_ne]⟩
    exact isUnitIn_iff_isUnit.mp ⟨s_ne, le s.2, inv_mem⟩
  · obtain ⟨s, ⟨hsA, hs⟩, hsx⟩ := eq.le x.2
    exact ⟨(⟨s * x, hsx⟩, ⟨⟨s, hsA⟩, hs⟩), Subtype.ext (mul_comm (x : K) s)⟩
  · exact ⟨1, by rw [Subalgebra.inclusion_injective le hab]⟩

/-- If `A` is integrally closed in `K`, so is the ring `R` of its fractions with denominators in a
monoid `N` of nonzero elements. -/
theorem isIntegrallyClosedIn_of_eq_saturation [IsIntegrallyClosedIn A K] :
    IsIntegrallyClosedIn R K := by
  -- If `a` is integral over `R`, then some `s a` with `s ∈ N` is integral over `A`.
  have le : A ≤ R := A.le_saturation.trans eq.ge
  let := (Subalgebra.inclusion le).toAlgebra
  have : IsScalarTower A R K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization (N.comap A.val) R := isLocalization_of_eq_saturation eq ne le
  refine Subring.isIntegrallyClosedIn_iff.2 fun a ha ↦ ?_
  obtain ⟨⟨s, hs⟩, integral : IsIntegral A (s * a)⟩ :=
    ha.exists_multiple_integral_of_isLocalization (N.comap A.val)
  exact eq.ge ⟨s, ⟨s.2, hs⟩, Subring.isIntegrallyClosedIn_iff.1 ‹_› integral⟩

end Fractions

/-! ### The local ring at `O` -/

/-- The elements of `localAt A O` are the fractions of elements of `A` whose denominator has value
one. -/
theorem mem_localAt {a : K} : a ∈ localAt A O ↔ ∃ s ∈ A, O.valuation s = 1 ∧ s * a ∈ A :=
  Iff.rfl

theorem le_localAt (A : Subalgebra k K) (O : ValuationSubring K) : A ≤ localAt A O :=
  fun a ha => mem_localAt.2 ⟨1, one_mem A, map_one _, by rwa [one_mul]⟩

theorem subset_localAt_adjoin {s : Set K} : s ⊆ localAt (Algebra.adjoin k s) O :=
  Algebra.subset_adjoin.trans (le_localAt _ O)

/-- The ring `localAt A O` is generated by `A` and the inverses of the elements of value one: it
lies in each ring that contains these. -/
theorem localAt_subset {S : Type*} [SetLike S K] [MulMemClass S K] {D : S}
    (subset : (A : Set K) ⊆ D)
    (inverses : ∀ s ∈ A, O.valuation s = 1 → s⁻¹ ∈ D) : (localAt A O : Set K) ⊆ D := by
  rintro a ⟨s, hs, unit, cleared⟩
  simpa [ne_zero_of_valuation_eq_one unit] using mul_mem (inverses s hs unit) (subset cleared)

/-- An element of value one of the local ring of `A` at `O` is a unit of it. -/
theorem isUnitIn_localAt_of_valuation_eq_one {a : K} (ha : a ∈ localAt A O)
    (unit : O.valuation a = 1) : IsUnitIn (localAt A O) a := by
  -- If `s` is a denominator of `a`, then `a⁻¹ = s / (s * a)`.
  have ne := ne_zero_of_valuation_eq_one unit
  have ⟨s, hs, s_unit, cleared⟩ := ha
  exact ⟨ne, ha, s * a, cleared, by simp [s_unit, unit], by simpa [ne]⟩

/-- The inverse of an element of `A` of value one lies in the local ring of `A` at `O`. -/
theorem inv_mem_localAt {s : K} (hs : s ∈ A) (hO : O.valuation s = 1) : s⁻¹ ∈ localAt A O :=
  (isUnitIn_localAt_of_valuation_eq_one (le_localAt A O hs) hO).inv_mem

/-- If `A` lies in the local ring of `B` at `O`, so does the local ring of `A` at `O`. -/
theorem localAt_le_localAt (h : A ≤ localAt B O) : localAt A O ≤ localAt B O :=
  localAt_subset h fun _ hs unit ↦ (isUnitIn_localAt_of_valuation_eq_one (h hs) unit).inv_mem

theorem localAt_mono (hAB : A ≤ B) (O : ValuationSubring K) : localAt A O ≤ localAt B O :=
  localAt_le_localAt (hAB.trans (le_localAt B O))

/-- A valuation ring that contains `A` dominates the local ring of `A` at its centre. -/
theorem dominates_localAt (hA : (A : Set K) ⊆ O) : Dominates O (localAt A O) where
  subset := localAt_subset hA fun _ _ unit ↦ (O.valuation_eq_one_iff_isUnitIn.1 unit).inv_mem
  inv_mem _ ha unit := (isUnitIn_localAt_of_valuation_eq_one ha unit).inv_mem

/-- A ring that is dominated by `O` contains the local ring at `O` of each of its subrings. -/
theorem Dominates.localAt_le {k' : Type*} [CommRing k'] [Algebra k' K] {A : Subalgebra k' K}
    (h : Dominates O R) (le : (A : Set K) ⊆ R) : (localAt A O : Set K) ⊆ R :=
  localAt_subset le fun s hs ↦ h.inv_mem s (le hs)

noncomputable instance : Algebra A (localAt A O) :=
  (Subalgebra.inclusion (le_localAt A O)).toAlgebra

instance : IsScalarTower A (localAt A O) K := .of_algebraMap_eq fun _ => rfl

instance : IsScalarTower k A (localAt A O) := .of_algebraMap_eq fun _ => rfl

variable (A O) in
/-- The elements of `A` of value one. If `A ⊆ O`, this is the complement of the centre of `O`. -/
noncomputable abbrev valueOneSubmonoid : Submonoid A := (MonoidHom.mker O.valuation).comap A.val

/-- Even if `A` is not contained in `O`, the ring `localAt A O` is the localisation of `A` at its
elements of value one. -/
instance isLocalization_localAt_valuation_eq_one (A : Subalgebra k K) (O : ValuationSubring K) :
    IsLocalization (valueOneSubmonoid A O) (localAt A O) :=
  isLocalization_of_eq_saturation (Subalgebra.copy_eq ..) (by simp) _

/-- Finitely many elements of the local ring of `A` at `O` have a common denominator in `A` of value
one. -/
theorem exists_forall_mul_mem {S : Set K} (hS : S.Finite) (h : S ⊆ localAt A O) :
    ∃ s ∈ A, O.valuation s = 1 ∧ ∀ a ∈ S, s * a ∈ A := by
  -- This holds in every localisation.
  have := hS.to_subtype
  obtain ⟨⟨s, unit⟩, cleared⟩ := IsLocalization.exist_integer_multiples_of_finite
    (valueOneSubmonoid A O) fun a : S ↦ (⟨a, h a.2⟩ : localAt A O)
  refine ⟨s, s.2, unit, fun a ha ↦ ?_⟩
  obtain ⟨r, eq⟩ := cleared ⟨a, ha⟩
  have numerator : r.1 = s * a := congr($eq.1)
  exact numerator ▸ r.2

instance [Algebra.FormallySmooth k A] : Algebra.FormallySmooth k (localAt A O) :=
  have : Algebra.FormallySmooth A (localAt A O) := .of_isLocalization (valueOneSubmonoid A O)
  .comp k A _

instance [Algebra.EssFiniteType k A] : Algebra.EssFiniteType k (localAt A O) :=
  have : Algebra.EssFiniteType A (localAt A O) := .of_isLocalization _ (valueOneSubmonoid A O)
  .comp k A _

instance [IsFractionRing A K] : IsFractionRing (localAt A O) K :=
  .isFractionRing_of_isDomain_of_isLocalization (valueOneSubmonoid A O) _ _

/-! ### Comparing the local rings at two valuation rings -/

/-- If `O'` contains the local ring `R` of `A` at `O`, then `R` and `A` have the same local ring at
`O'`. -/
theorem localAt_localAt {O' : ValuationSubring K} (hO' : (localAt A O : Set K) ⊆ O') :
    localAt (localAt A O) O' = localAt A O' := by
  -- The elements of `A` that are units of `O` are units of `R`, so of `O'`.
  refine le_antisymm (localAt_le_localAt ?_) (localAt_mono (le_localAt A O) O')
  exact localAt_subset (le_localAt A O') fun s hs unit ↦ inv_mem_localAt hs
    ((isUnitIn_localAt_of_valuation_eq_one (le_localAt A O hs) unit).valuation_eq_one hO')

/-- The local ring of `A` at the trivial valuation is `K` if and only if `K` is the field of
fractions of `A`. -/
theorem localAt_top_eq_top_iff : localAt A ⊤ = ⊤ ↔ IsFractionRing A K := by
  simp only [Algebra.eq_top_iff, mem_localAt, ValuationSubring.valuation_top_eq_one_iff]
  refine ⟨fun h ↦ IsFractionRing.of_field A K fun z ↦ ?_, fun _ z ↦ ?_⟩
  · obtain ⟨s, hs, hs₀, hsz⟩ := h z
    exact ⟨⟨s * z, hsz⟩, ⟨s, hs⟩, by simp [hs₀]⟩
  · obtain ⟨⟨s, ne⟩, r, eq : r.1 = s * z⟩ :=
      IsLocalization.exists_integer_multiple (nonZeroDivisors A) z
    exact ⟨s, s.2, by simpa using ne, eq ▸ r.2⟩

/-! ### Every prime is a centre -/

/-- The centre of a valuation ring `O` on a subalgebra `A ⊆ O`: the prime ideal of the elements of
`A` of value less than one. -/
def centre (A : Subalgebra k K) (O : ValuationSubring K) (hA : (A : Set K) ⊆ O) : Ideal A :=
  (IsLocalRing.maximalIdeal O).comap (A.val.toRingHom.codRestrict O fun a => hA a.2)

instance (hA : (A : Set K) ⊆ O) : (centre A O hA).IsPrime := Ideal.comap_isPrime _ _

theorem mem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∈ centre A O hA ↔ O.valuation (a : K) < 1 :=
  O.valuation_lt_one_iff ⟨a, hA a.2⟩

theorem notMem_centre (hA : (A : Set K) ⊆ O) {a : A} :
    a ∉ centre A O hA ↔ O.valuation (a : K) = 1 := by
  rw [mem_centre, not_lt, ((O.valuation_le_one_iff a).mpr (hA a.2)).ge_iff_eq]

/-- The local ring of `A` at `O` is the localisation of `A` at the centre of `O`. -/
instance (hA : (A : Set K) ⊆ O) : IsLocalization.AtPrime (localAt A O) (centre A O hA) := by
  convert isLocalization_localAt_valuation_eq_one A O
  exact Submonoid.ext fun _ ↦ notMem_centre hA

/-- If the centre of `O'` lies in that of `O`, then the local ring of `A` at `O` lies in `O'`. -/
theorem localAt_subset_of_centre_le (hA : (A : Set K) ⊆ O) {O' : ValuationSubring K}
    (hA' : (A : Set K) ⊆ O') (le : centre A O' hA' ≤ centre A O hA) :
    (localAt A O : Set K) ⊆ O' := by
  -- An element of `A` of value one at `O` is outside both centres.
  refine localAt_subset hA' fun s hs unit ↦ ?_
  have notMem : ⟨s, hs⟩ ∉ centre A O' hA' := mt (@le _) ((notMem_centre hA).2 unit)
  exact (O'.valuation_eq_one_iff_isUnitIn.1 ((notMem_centre hA').1 notMem)).inv_mem

/-- Every prime ideal of `A` is the centre of a valuation ring that contains `A`. -/
theorem exists_eq_centre (p : Ideal A) [p.IsPrime] :
    ∃ (O : ValuationSubring K) (hA : (A : Set K) ⊆ O), p = centre A O hA := by
  obtain ⟨O, chevalley : ∀ a : A, a.1 ∈ O ∧ (O.valuation a < 1 ↔ a ∈ p)⟩ :=
    p.exists_valuationSubring_lt_one_iff A.val.toRingHom
      fun a zero ↦ by simp [show a = 0 from Subtype.ext zero]
  exact ⟨O, fun a ha ↦ (chevalley ⟨a, ha⟩).1,
    Ideal.ext fun a ↦ ((mem_centre _).trans (chevalley a).2).symm⟩

/-- **Membership in a module is local.** A module `M` over `A` in a vector space over `K` is the
intersection of the modules that it spans over the local rings of `A`. -/
theorem mem_of_forall_mem_span_localAt {W : Type*} [AddCommGroup W] [Module K W] {M : Submodule A W}
    {w : W} (h : ∀ O : ValuationSubring K, (A : Set K) ⊆ O →
      w ∈ Submodule.span (localAt A O) (M : Set W)) : w ∈ M := by
  -- Otherwise the denominators of `w` lie in a maximal ideal, which is a centre.
  by_contra notMem
  obtain ⟨p, _, le⟩ := Ideal.exists_le_maximal (M.colon {w}) (by simpa [Ideal.ne_top_iff_one])
  obtain ⟨O, hA, rfl⟩ := exists_eq_centre p
  have : IsScalarTower A (localAt A O) W := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨⟨s, unit⟩, cleared⟩ :=
    multiple_mem_span_of_mem_localization_span (valueOneSubmonoid A O) _ _ w (h O hA)
  exact (notMem_centre hA).2 unit (le (by simpa using cleared))

/-- An element of `K` that lies in the local ring of `A` at every valuation ring `O ⊇ A` lies in
`A`. -/
theorem mem_of_forall_mem_localAt {a : K}
    (h : ∀ O : ValuationSubring K, (A : Set K) ⊆ O → a ∈ localAt A O) : a ∈ A := by
  simpa using mem_of_forall_mem_span_localAt (A := A) (M := 1) (w := a) fun O hA ↦ by
    simpa [Submodule.one_eq_span, Submodule.mem_span_singleton, Algebra.smul_def] using h O hA

/-! ### Normal rings -/

/-- A local ring of a subalgebra that is integrally closed in `K` is integrally closed in `K`. -/
instance [IsIntegrallyClosedIn A K] : IsIntegrallyClosedIn (localAt A O) K :=
  isIntegrallyClosedIn_of_eq_saturation (Subalgebra.copy_eq ..) (by simp)

/-- Let `O` dominate a ring `R` that is integrally closed in `K` and contains a Bézout domain `G`.
Then `R` contains the elements of `O` that are algebraic over `G`. -/
theorem Dominates.mem_of_isAlgebraic [IsIntegrallyClosedIn R K] (h : Dominates O R) {G : Type*}
    [CommRing G] [IsDomain G] [IsBezout G] [Algebra G K] [FaithfulSMul G K]
    (mem : ∀ g, algebraMap G K g ∈ R) {a : K} (ha : a ∈ O) (algebraic : IsAlgebraic G a) :
    a ∈ R := by
  -- Such an element lies in the local ring at `O` of the integral closure of `G`.
  have closure : (integralClosure G K : Set K) ⊆ R :=
    have : IsIntegrallyClosedIn R.toSubring K := ‹_›
    (Subring.integralClosure_le_iff (T := R.toSubring)).2 mem
  exact h.localAt_le closure (algebraic.mem_localAt_integralClosure (fun g ↦ h.subset (mem g)) ha)

section Curve

variable {F : Type*} [Field F] [Algebra F K] {B : Subalgebra F K} [IsIntegrallyClosedIn B K]

/-- Let `K` have transcendence degree at most one over a field `F`, and let `O` dominate a ring
`B ⊇ F` that is integrally closed in `K`. If `B` contains a transcendental element, then `B = O`. -/
theorem Dominates.coe_eq_of_transcendental (h : Dominates O B) (dim : Algebra.trdeg F K ≤ 1) {z : K}
    (mem : z ∈ B) (free : Transcendental F z) : (B : Set K) = O := by
  -- The field `K` is algebraic over the principal ideal domain `G = F[z]`.
  let G := Algebra.adjoin F {z}
  have independent : AlgebraicIndependent F fun _ : Unit ↦ z :=
    algebraicIndependent_unique_type_iff.2 free
  have : Algebra.IsAlgebraic G K :=
    (independent.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa)).isAlgebraic_iff.2
      fun _ ↦ .of_mem (Algebra.self_mem_adjoin_singleton F _)
  exact h.subset.antisymm fun a ha ↦ h.mem_of_isAlgebraic
    (fun g : G ↦ Algebra.adjoin_singleton_le mem g.2) ha (Algebra.IsAlgebraic.isAlgebraic a)

/-- **The local rings of a normal curve are valuation rings.** Let `O` dominate a normal ring `B`
whose fraction field `K` has transcendence degree at most one over a field `F ⊆ B`. Then `B = O`. -/
theorem Dominates.coe_eq_of_trdeg_le_one [IsFractionRing B K] (h : Dominates O B)
    (dim : Algebra.trdeg F K ≤ 1) : (B : Set K) = O := by
  -- Let `c` be a denominator of `a ∈ O`. If it is algebraic, it is a unit.
  refine h.subset.antisymm fun a ha ↦ ?_
  obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective B a
  by_cases algebraic : IsAlgebraic F (c : K)
  · simpa [div_eq_mul_inv] using mul_mem b.2 (B.inv_mem_of_algebraic algebraic)
  · exact (h.coe_eq_of_transcendental dim c.2 algebraic).ge ha

end Curve

/-- Let `O` and `O'` dominate the same ring `R`. If `R` contains `O ∩ F`, then `O' ∩ F = O ∩ F`. -/
theorem Dominates.comap_eq {F : Type*} [Field F] [Algebra F K] (h : Dominates O R)
    {O' : ValuationSubring K} (h' : Dominates O' R)
    (constants : ∀ c : F, algebraMap F K c ∈ O → algebraMap F K c ∈ R) :
    O'.comap (algebraMap F K) = O.comap (algebraMap F K) := by
  refine le_antisymm (fun c hc ↦ ?_) fun c hc ↦ h'.subset (constants c hc)
  obtain mem | inv := (O.comap (algebraMap F K)).mem_or_inv_mem c
  · exact mem
  · exact h.subset (h'.mem_of_inv_mem hc (by simpa using constants _ inv))

end FunctionField


end

/- Original module Lib.Curve.Extension.Integral -/
@[expose] public section

/-!
# Places and integral closures

This file derives the basic facts on the places of a function field `K/k` from the theory of
Dedekind domains. Let `t` be a separating element, so that `K/k(t)` is finite and separable. The
integral closure of `k[t]` in `K` is a Dedekind domain, its nonzero primes are the places where `t`
is regular, and at every place `t` or `1 / t` is regular.

Hence every valuation ring of `K` that contains `k` and is not `K` is the ring of a place
(`eq_top_or_exists_ring_eq`). A function is integral over a `k`-algebra if and only if it is
regular wherever that algebra is (`isIntegral_iff_valuation_le_one`). A function has finitely many
poles (`finite_setOf_one_lt_valuation`), and at least one if it is transcendental
(`exists_one_lt_valuation_of_transcendental`). The theory of divisors in `Lib.Curve.Divisor.Basic`
rests on this.

Reference: Stichtenoth, Algebraic Function Fields and Codes, 1993 (holomorphy rings).
-/

open FunctionField IntermediateField IsDedekindDomain Module Polynomial ValuationSubring WithZero
open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Places, valuation rings and integrality -/

/-- At a place where `t` is regular, so is every function that is integral over `R[t]`, for a ring
of constants `R`. -/
theorem Place.integralOver_subset (P : Place k K) {R : Type*} [CommRing R] [Algebra R k]
    [Algebra R K] [IsScalarTower R k K] {t : K} (finite : P.1 t ≤ 1) :
    (integralOver R {t} : Set K) ⊆ P.ring :=
  P.ring.integralOver_subset (.of_tower P.algebraMap_mem_ring R) (by simpa)

section

variable {t : K} [FiniteDimensional k⟮t⟯ K]

instance : IsFractionRing (integralOver k {t}) K :=
  integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {t}) k⟮t⟯ K

variable [Algebra.IsSeparable k⟮t⟯ K]

/-- The integral closure of the principal ideal domain `k[t]` in a finite separable extension of its
fraction field is a Dedekind domain. -/
instance : IsDedekindDomain (integralOver k {t}) :=
  integralClosure.isDedekindDomain (Algebra.adjoin k {t}) k⟮t⟯ K

instance : Algebra.FiniteType k (integralOver k {t}) := Algebra.finiteType_integralClosure_adjoin k

/-- The place of a nonzero prime of the integral closure of `k[t]`, for `K` finite and separable
over `k(t)`. -/
def Place.ofPrime (p : HeightOneSpectrum (integralOver k {t})) : Place k K :=
  ⟨p.valuation K, p.valuation_surjective K, Valuation.IsTrivialOn.eq_one⟩

/-- Each place where `t` is regular comes from a prime of the integral closure of `k[t]`. -/
theorem Place.exists_ofPrime_eq (P : Place k K) (regular : P.1 t ≤ 1) :
    ∃ p : HeightOneSpectrum (integralOver k {t}), ofPrime p = P := by
  obtain ⟨p, eq⟩ := P.ring.exists_eq_valuationSubring_adic (A := integralOver k {t}) P.ring_ne_top
    fun a ↦ P.integralOver_subset regular a.2
  exact ⟨p, eq_of_ring_le eq.ge⟩

end

variable [IsFunctionField k K]

/-- A valuation ring of a function field `K` that contains `k` is all of `K` or the ring of a
place. -/
theorem eq_top_or_exists_ring_eq (V : ValuationSubring K) (hk : V.IsOver k) :
    V = ⊤ ∨ ∃ P : Place k K, P.ring = V := by
  -- `V` contains a separating element `t`, and so the integral closure of `k[t]`. This is a
  -- Dedekind domain with fraction field `K`, so `V ≠ K` comes from an adic valuation.
  refine or_iff_not_imp_left.2 fun hV ↦ ?_
  obtain ⟨t, htV, -, finite, separable⟩ := IsFunctionField.exists_isSeparating_mem k V
  obtain ⟨p, rfl⟩ := V.exists_eq_valuationSubring_adic (A := integralOver k {t}) hV
    fun f ↦ V.integralOver_subset hk (by simpa) f.2
  exact ⟨.ofPrime p, rfl⟩

/-- In a function field, a function is integral over a `k`-algebra `R` if and only if it is regular
at each place where all elements of `R` are regular. -/
theorem isIntegral_iff_valuation_le_one {R : Type*} [CommRing R] [Algebra k R] [Algebra R K]
    [IsScalarTower k R K] {f : K} : IsIntegral R f ↔
      ∀ P : Place k K, (∀ r, P.1 (algebraMap R K r) ≤ 1) → P.1 f ≤ 1 := by
  rw [isIntegral_iff_forall_mem_valuationSubring]
  refine ⟨fun hf P ↦ hf P.ring, fun hf V hRV ↦ ?_⟩
  -- A valuation ring that contains `R` contains `k`, so it is `K` or the ring of a place.
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq V (.of_tower hRV k)
  · exact ValuationSubring.mem_top f
  · exact hf P hRV

/-- In a function field, a function that is regular wherever `t` is regular is integral over
`k[t]`. -/
theorem mem_integralOver {t f : K} (regular : ∀ P : Place k K, P.1 t ≤ 1 → P.1 f ≤ 1) :
    f ∈ integralOver k {t} :=
  isIntegral_iff_valuation_le_one.2
    fun P finite ↦ regular P (finite ⟨t, Algebra.self_mem_adjoin_singleton k t⟩)

/-- In a function field, a function is algebraic over `k` if and only if it has no pole. -/
theorem isAlgebraic_iff_valuation_le_one {f : K} :
    IsAlgebraic k f ↔ ∀ P : Place k K, P.1 f ≤ 1 := by
  rw [isAlgebraic_iff_isIntegral, isIntegral_iff_valuation_le_one (k := k)]
  exact forall_congr' fun P ↦ imp_iff_right P.algebraMap_mem_ring

/-- In a function field, a transcendental function has a pole. -/
theorem exists_one_lt_valuation_of_transcendental {f : K} (hf : Transcendental k f) :
    ∃ P : Place k K, 1 < P.1 f := by
  simpa [Transcendental, isAlgebraic_iff_valuation_le_one] using hf

/-- A function field has infinitely many places. -/
instance : Infinite (Place k K) := by
  -- Otherwise some nonconstant `f` has a maximal set of poles. But `f + 1 / f` has more.
  refine ⟨fun _ ↦ ?_⟩
  obtain ⟨f, hf, largest⟩ := exists_maximalFor_of_wellFoundedGT (Transcendental k)
    (fun f : K ↦ {P : Place k K | 1 < P.1 f})
    (IsFunctionField.exists_isSeparating.imp fun _ ht ↦ ht.transcendental)
  have keeps (g : K) (P : Place k K) (pole : 1 < P.1 g) : 1 < P.1 (g + g⁻¹) := by
    rwa [P.1.map_add_eq_of_lt_left (by simpa using (inv_lt_one_of_one_lt₀ pole).trans pole)]
  obtain ⟨P, zero : 1 < P.1 f⁻¹⟩ :=
    exists_one_lt_valuation_of_transcendental (IsAlgebraic.inv_iff.not.2 hf)
  have new : 1 < P.1 (f + f⁻¹) := by simpa [add_comm] using keeps f⁻¹ P zero
  have nonconstant : Transcendental k (f + f⁻¹) :=
    fun algebraic ↦ new.not_ge (isAlgebraic_iff_valuation_le_one.1 algebraic P)
  have pole : 1 < P.1 f := largest nonconstant (keeps f) new
  exact zero.not_gt (by simpa using inv_lt_one_of_one_lt₀ pole)

/-- If `k` is algebraically closed in the function field `K`, a function without poles lies in
`k`. -/
theorem exists_algebraMap_eq_of_valuation_le_one [IsIntegrallyClosedIn k K] {f : K}
    (hf : ∀ P : Place k K, P.1 f ≤ 1) : ∃ a, algebraMap k K a = f :=
  IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (isAlgebraic_iff_valuation_le_one.mpr hf).isIntegral

/-! ### Local rings and poles -/

/-- In a function field `K` let the subalgebra `B` contain a normal subalgebra `A` with fraction
field `K`. Then each valuation ring `W ⊇ B` is the localisation of `B` at its centre. -/
theorem coe_localAt_eq {A B : Subalgebra k K} [IsFractionRing A K] [IsIntegrallyClosedIn A K]
    (le : A ≤ B) {W : ValuationSubring K} (hW : (B : Set K) ⊆ W) : (localAt B W : Set K) = W :=
  have eq : (localAt A W : Set K) = W :=
    (dominates_localAt (.trans le hW)).coe_eq_of_trdeg_le_one (IsFunctionField.trdeg_eq k K).le
  (dominates_localAt hW).subset.antisymm (eq.ge.trans (localAt_mono le W))

/-- The ring of a place of a function field is a localisation of a finitely generated
`k`-algebra. -/
instance Place.essFiniteType (P : Place k K) : Algebra.EssFiniteType k P.ring := by
  obtain ⟨t, hP, -, finite, separable⟩ := IsFunctionField.exists_isSeparating_mem k P.ring
  have eq : localAt (integralOver k {t}) P.ring = IsOver.toSubalgebra P.algebraMap_mem_ring :=
    SetLike.coe_injective (coe_localAt_eq le_rfl (P.integralOver_subset hP))
  exact congr(Algebra.EssFiniteType k $eq).mp inferInstance

/-- In a function field, a function has finitely many poles. -/
theorem finite_setOf_one_lt_valuation (f : K) : {P : Place k K | 1 < P.1 f}.Finite := by
  -- The places where a separating element `t` is regular are primes of a Dedekind domain, and
  -- at each place `t` or `1 / t` is regular.
  have chart {t : K} (ht : IsSeparating k t) : {P : Place k K | P.1 t ≤ 1 ∧ 1 < P.1 f}.Finite := by
    obtain ⟨-, finite, separable⟩ := ht
    refine ((HeightOneSpectrum.Support.finite (integralOver k {t}) f).image Place.ofPrime).subset ?_
    rintro P ⟨regular, pole⟩
    obtain ⟨p, rfl⟩ := P.exists_ofPrime_eq regular
    exact ⟨p, pole, rfl⟩
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  exact ((chart ht).union (chart ht.inv)).subset fun P pole ↦ (P.ring.mem_or_inv_mem t).imp
    (⟨·, pole⟩) (⟨·, pole⟩)

/-- Only finitely many valuation rings of a function field `K` contain `k` and do not contain a
given function. -/
theorem finite_setOf_valuationSubring_notMem (f : K) :
    {O : ValuationSubring K | O.IsOver k ∧ f ∉ O}.Finite := by
  refine ((finite_setOf_one_lt_valuation (k := k) f).image Place.ring).subset ?_
  rintro O ⟨constants, pole⟩
  obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq O constants
  · exact (pole trivial).elim
  · exact ⟨P, show 1 < P.1 f from lt_of_not_ge pole, rfl⟩

variable (k) in
/-- In a function field, a function is regular at all but finitely many places. -/
theorem eventually_valuation_le_one (f : K) : ∀ᶠ P : Place k K in .cofinite, P.1 f ≤ 1 := by
  simpa using finite_setOf_one_lt_valuation f

/-- Every valuation ring of a function field `K` that contains `k` contains the ring of a place. -/
theorem exists_place_ring_le_valuationSubring (O : ValuationSubring K) (constants : O.IsOver k) :
    ∃ Q : Place k K, Q.ring ≤ O := by
  obtain rfl | ⟨Q, rfl⟩ := eq_top_or_exists_ring_eq O constants
  · exact ⟨Classical.arbitrary _, le_top⟩
  · exact ⟨Q, le_rfl⟩

end Curve

end
end

/- Original module Lib.Valuation.Gauss.Family -/
@[expose] public section

/-!
# Gauss families

This file treats Gauss valuations in several variables. Let `v` be a valuation of a field `L`,
written multiplicatively, and `K` a subfield, whose elements are called constants. Integral means of
value at most one. A family `T` is a Gauss family over `K` (`IsGaussFamily`) if it is integral and
every polynomial in `T` over `K` is at least as large as its coefficients; equivalently, its value
is the largest value of a coefficient.

This is so if and only if `T` is integral and its residues are algebraically independent over the
residue field of `K` (`isGaussFamily_iff_algIndependent_residue`). If `T` is algebraically
independent over `K`, every valuation of `K` has an extension for which `T` is a Gauss family, by
Chevalley's theorem (`ValuationSubring.exists_isGaussFamily`); on `K(T)` it is unique and has the
same values as on `K`. All of this rests on one test: `T` is a Gauss family if and only if the
integral polynomials with nonzero reduction have value one at `T` (`isGaussFamily_iff_primitive`).
The residue criterion gives the residue part of Abhyankar's inequality (`trdeg_residueField_le`).
Gauss families are used for divisorial valuations and for the reduction of curves
(`Lib.StableReduction.Gauss`).

Reference: Bourbaki, Commutative Algebra, 1972, VI §10; Gabber, Ramero, Almost Ring Theory, 2003,
Example 6.1.4(iii), (iv); Kuhlmann, Elimination of ramification I, 2010, (1.2) and Lemma 2.5.
-/

open MvPolynomial IsLocalRing IntermediateField

namespace Valuation

variable {K E L Γ ι τ : Type*} [Field K] [Field E] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} {T : ι → L}

variable (K) in
/-- `T` is a Gauss family over `K`: its members are integral, and the value of a polynomial in `T`
is at least that of each coefficient. By the ultrametric inequality it is then the largest value of
a coefficient, the Gauss norm. The model is the family of variables in a field of rational functions
with its Gauss valuation. -/
@[mk_iff]
structure IsGaussFamily (v : Valuation L Γ) (T : ι → L) : Prop where
  le_one (i : ι) : v (T i) ≤ 1
  coeff_le (P : MvPolynomial ι K) (d : ι →₀ ℕ) : v (algebraMap K L (P.coeff d)) ≤ v (aeval T P)

namespace IsGaussFamily

variable (h : v.IsGaussFamily K T)
include h

/-- The members of a Gauss family have value one. -/
theorem valuation_eq_one (i : ι) : v (T i) = 1 :=
  (h.le_one i).antisymm (by simpa using h.coeff_le (X i) (.single i 1))

/-! ### Change of valuation, field and family -/

/-- A Gauss family for `v` is a Gauss family for every equivalent valuation. -/
theorem of_isEquiv {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ'] {v' : Valuation L Γ'}
    (equiv : v.IsEquiv v') : v'.IsGaussFamily K T where
  le_one i := equiv.le_one_iff_le_one.1 (h.le_one i)
  coeff_le P d := (equiv _ _).1 (h.coeff_le P d)

/-- A subfamily of a Gauss family is a Gauss family. -/
theorem comp {f : τ → ι} (hf : f.Injective) : v.IsGaussFamily K (T ∘ f) where
  le_one _ := h.le_one _
  coeff_le P d := by
    simpa [aeval_rename, coeff_rename_mapDomain f hf] using h.coeff_le (rename f P) (d.mapDomain f)

end IsGaussFamily

/-- Let `j` embed `E` in `L` over `K`. A family in `E` is a Gauss family for the restriction of `v`
along `j` if and only if its image is one for `v`. -/
theorem isGaussFamily_comap_algHom_iff [Algebra K E] (j : E →ₐ[K] L) {S : τ → E} :
    (v.comap j.toRingHom).IsGaussFamily K S ↔ v.IsGaussFamily K (j ∘ S) := by
  simp [isGaussFamily_iff, ← aeval_def, Function.comp_def]

/-- A family in an intermediate field `E` is a Gauss family for the restriction of `v` to `E` if and
only if it is one for `v`. -/
theorem isGaussFamily_comap_algebraMap_iff [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    {S : τ → E} :
    (v.comap (algebraMap E L)).IsGaussFamily K S ↔ v.IsGaussFamily K (algebraMap E L ∘ S) :=
  isGaussFamily_comap_algHom_iff (IsScalarTower.toAlgHom K E L)

/-- A family in an intermediate field `E` is a Gauss family at `U ∩ E` if and only if it is one at
the valuation ring `U`. -/
theorem _root_.ValuationSubring.isGaussFamily_comap_iff [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (U : ValuationSubring L) {S : τ → E} :
    (U.comap (algebraMap E L)).valuation.IsGaussFamily K S ↔
      U.valuation.IsGaussFamily K (algebraMap E L ∘ S) :=
  have equiv := U.isEquiv_valuation_comap (algebraMap E L)
  .trans ⟨(·.of_isEquiv equiv), (·.of_isEquiv equiv.symm)⟩ isGaussFamily_comap_algebraMap_iff

/-- Let `O` be the valuation ring of `v` in `K`. A family is a Gauss family if and only if every
polynomial over `O` with nonzero reduction has value one at it. -/
theorem isGaussFamily_iff_primitive {O : ValuationSubring K}
    (hO : (v.comap (algebraMap K L)).valuationSubring = O) :
    v.IsGaussFamily K T ↔ ∀ Q : MvPolynomial ι O, Q.map (residue O) ≠ 0 → v (aeval T Q) = 1 := by
  refine ⟨fun h Q primitive ↦ ?_, fun unit ↦ ⟨fun i ↦ ?_, fun P d ↦ ?_⟩⟩
  · -- The coefficients of `Q` are integral, and one of them has value one.
    subst hO
    obtain ⟨d, unit⟩ := MvPolynomial.ne_zero_iff.1 primitive
    rw [coeff_map, Ne, residue_eq_zero_iff_lt_one, not_lt] at unit
    refine le_antisymm (v.map_aeval_le (Q.coeff · |>.2) h.le_one) (unit.trans ?_)
    simpa [coeff_map, aeval_map_algebraMap] using h.coeff_le (Q.map (algebraMap _ K)) d
  · simpa using (unit (X i) (by simp)).le
  · -- Write `P = c Q` with `Q` primitive. A coefficient of `Q` is at most one, the value of `Q(T)`.
    obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
    have integral : v (algebraMap K L (Q.coeff d)) ≤ 1 := hO.ge (Q.coeff d).2
    simpa [coeff_map, aeval_map_algebraMap, unit Q primitive] using
      mul_le_mul_right integral (v (algebraMap K L c))

namespace IsGaussFamily

variable (h : v.IsGaussFamily K T)
include h

/-! ### The values on `K(T)` -/

/-- The value of a polynomial at a Gauss family is the value of one of its coefficients. -/
theorem exists_valuation_aeval_eq_valuation_coeff (P : MvPolynomial ι K) :
    ∃ d, v (aeval T P) = v (algebraMap K L (P.coeff d)) := by
  -- Take the largest coefficient. It bounds the value of `P` by the ultrametric inequality.
  obtain ⟨_, ⟨d, rfl⟩, largest⟩ :=
    Set.exists_max_image (.range P.coeff) (v <| algebraMap K L ·) P.coeff.finite_range ⟨_, 0, rfl⟩
  exact ⟨d, le_antisymm (v.map_aeval_le (largest _ ⟨·, rfl⟩) h.le_one) (h.coeff_le P d)⟩

/-- A Gauss family over `K` is algebraically independent over `K`. -/
theorem algebraicIndependent : AlgebraicIndependent K T :=
  algebraicIndependent_iff.2 fun P root ↦ MvPolynomial.ext _ _ fun d ↦ by
    simpa [root] using h.coeff_le P d

omit h in
/-- Every element of `K(T)` is a constant times a quotient of two polynomials in `T` that have
coefficients in the valuation ring `O` of `K` and nonzero reductions. -/
theorem _root_.ValuationSubring.exists_eq_mul_aeval_div_aeval (O : ValuationSubring K) {x : L}
    (hx : x ∈ adjoin K (Set.range T)) : ∃ (c : K) (P Q : MvPolynomial ι O), P.map (residue O) ≠ 0 ∧
      Q.map (residue O) ≠ 0 ∧ x = algebraMap K L c * (aeval T P / aeval T Q) := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K T x).1 hx
  obtain ⟨a, P, hP, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  obtain ⟨b, Q, hQ, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero Q
  exact ⟨a / b, P, Q, hP, hQ, by simp [aeval_map_algebraMap, mul_div_mul_comm]⟩

/-- **Uniqueness of the Gauss valuation.** Two valuations with the same valuation ring in `K`, for
both of which `T` is a Gauss family, have the same valuation ring in `K(T)`. -/
theorem le_one_iff_of_mem_adjoin {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    {v' : Valuation L Γ'} (h' : v'.IsGaussFamily K T)
    (same : ∀ c, v (algebraMap K L c) ≤ 1 ↔ v' (algebraMap K L c) ≤ 1) {x : L}
    (hx : x ∈ adjoin K (Set.range T)) : v x ≤ 1 ↔ v' x ≤ 1 := by
  -- Write `x = c P / Q`. The primitive polynomials `P` and `Q` have value one for both valuations.
  let O := (v.comap (algebraMap K L)).valuationSubring
  have eq : (v'.comap (algebraMap K L)).valuationSubring = O := SetLike.ext (same · |>.symm)
  obtain ⟨c, P, Q, hP, hQ, rfl⟩ := O.exists_eq_mul_aeval_div_aeval hx
  have unit := (isGaussFamily_iff_primitive (O := O) rfl).1 h
  have unit' := (isGaussFamily_iff_primitive eq).1 h'
  simpa [unit, unit', hP, hQ] using same c

section LocalRing

variable {B : Subring L} (mem : ∀ i, T i ∈ B)
  (constants : ∀ c, v (algebraMap K L c) ≤ 1 → algebraMap K L c ∈ B)
  (inverses : ∀ b ∈ B, v b = 1 → b⁻¹ ∈ B) {x : L} (hx : x ∈ adjoin K (Set.range T))
include mem constants inverses hx

/-- Let `T` be a Gauss family, so that a polynomial in `T` has the value of its largest coefficient.
Let a subring `B` contain `T` and the elements of `K` of value at most one, and let each element of
`B` of value one be a unit of `B`. Then every element of `K(T)` is an element of `K` times an
element of `B` of value one. -/
theorem exists_eq_mul_unit : ∃ c, ∃ u ∈ B, v u = 1 ∧ x = algebraMap K L c * u := by
  -- Write `x = c P / Q`, where `P` and `Q` have integral coefficients and value one.
  let O := (v.comap (algebraMap K L)).valuationSubring
  have polynomial (P : MvPolynomial ι O) : aeval T P ∈ B :=
    P.eval₂_mem (fun d _ ↦ constants _ (P.coeff d).2) mem
  obtain ⟨c, P, Q, hP, hQ, rfl⟩ := O.exists_eq_mul_aeval_div_aeval hx
  have unit := (isGaussFamily_iff_primitive rfl).1 h
  exact ⟨c, _, mul_mem (polynomial P) (inverses _ (polynomial Q) (unit Q hQ)),
    by simp [unit P hP, unit Q hQ], by rw [div_eq_mul_inv]⟩

/-- **The Gauss valuation ring is the local ring of the polynomial ring.** Let `T` be a Gauss
family, so that a polynomial in `T` has the value of its largest coefficient. Let a subring `B`
contain `T`, the elements of `K` of value at most one, and the inverses of its own elements of value
one. Then `B` contains all elements of `K(T)` of value at most one. -/
theorem mem_of_mem_adjoin (le_one : v x ≤ 1) : x ∈ B := by
  obtain ⟨c, u, hu, unit, rfl⟩ := h.exists_eq_mul_unit mem constants inverses hx
  exact mul_mem (constants c (by simpa [unit] using le_one)) hu

end LocalRing

variable {x : L}

/-- If `T` is a Gauss family, every element of `K(T)` has the value of an element of `K`. -/
theorem exists_valuation_eq_valuation_algebraMap (hx : x ∈ adjoin K (Set.range T)) :
    ∃ c : K, v x = v (algebraMap K L c) := by
  obtain ⟨c, u, -, unit, rfl⟩ := h.exists_eq_mul_unit (B := ⊤) (by simp) (by simp) (by simp) hx
  exact ⟨c, by simp [unit]⟩

/-! ### Derivations -/

/-- **Derivations do not increase values on `K(T)`.** Let `T` be a Gauss family over `K`, so that a
polynomial in `T` has the value of its largest coefficient, and let `x ∈ K(T)`. If a derivation `δ`
does not increase the values of the `T i`, nor those of the constants that have the value one or the
value of `x`, then `v (δ x) ≤ v x`. A derivation over `K` meets the condition on the constants. -/
theorem derivation_le {R : Type*} [CommRing R] [Algebra R L] {δ : Derivation R L L}
    (hT : ∀ i, v (δ (T i)) ≤ 1) (hx : x ∈ adjoin K (Set.range T))
    (constants : ∀ c, v (algebraMap K L c) = 1 ∨ v (algebraMap K L c) = v x →
      v (δ (algebraMap K L c)) ≤ v (algebraMap K L c) := by simp) : v (δ x) ≤ v x := by
  -- By the Leibniz rule the integral elements with integral derivative form a ring `B`. By the
  -- quotient rule it contains the inverses of its elements of value one.
  let B : Subring L :=
    { v.integer.toAddSubgroup ⊓ v.integer.toAddSubgroup.comap (δ : L →+ L) with
      one_mem' := by simp
      mul_mem' := by simp +contextual [mul_mem, add_mem] }
  have inverses : ∀ b ∈ B, v b = 1 → b⁻¹ ∈ B := by
    simp +contextual [B, mem_integer_iff, δ.leibniz_inv]
  -- It contains each integral constant `c`, since `c` or `1 + c` has value one.
  have integers (c) (le : v (algebraMap K L c) ≤ 1) : v (δ (algebraMap K L c)) ≤ 1 := by
    obtain unit | small := le.eq_or_lt
    · simpa [unit] using constants c
    · simpa [v.map_one_add_of_lt small] using constants (1 + c)
  -- So `x = c u` with a constant `c` and a unit `u` of `B`. Both terms of `δ x = c δ u + u δ c` are
  -- at most `v c = v x`.
  obtain ⟨c, u, ⟨-, on_u : v (δ u) ≤ 1⟩, unit, rfl⟩ := h.exists_eq_mul_unit (B := B)
    (fun i ↦ ⟨h.le_one i, hT i⟩) (fun c le ↦ ⟨le, integers c le⟩) inverses hx
  have on_c : v (δ (algebraMap K L c)) ≤ v (algebraMap K L c) := constants c (by simp [unit])
  simp [v.map_add_le, mul_le_of_le_one_right', on_u, on_c, unit]

end IsGaussFamily

/-! ### Existence -/

/-- **Existence of Gauss extensions.** If `T` is algebraically independent over `K`, every valuation
ring of `K` has an extension to `L` for which `T` is a Gauss family. -/
theorem _root_.ValuationSubring.exists_isGaussFamily (O : ValuationSubring K)
    (hT : AlgebraicIndependent K T) :
    ∃ U : ValuationSubring L, U.LiesOver O ∧ U.valuation.IsGaussFamily K T := by
  -- The polynomials over `O` with reduction zero form a prime ideal of `O[T]`. Take a valuation
  -- ring with this centre.
  have independent : AlgebraicIndependent O T := hT.restrictScalars O.subtype_injective
  obtain ⟨U, centre⟩ : ∃ U : ValuationSubring L, ∀ Q : MvPolynomial ι O,
      aeval T Q ∈ U ∧ (U.valuation (aeval T Q) < 1 ↔ Q.map (residue O) = 0) :=
    have := RingHom.ker_isPrime (MvPolynomial.map (σ := ι) (residue O))
    (RingHom.ker (MvPolynomial.map (residue O))).exists_valuationSubring_lt_one_iff
      (aeval T).toRingHom fun Q root ↦ by simp [independent.eq_zero_of_aeval_eq_zero Q root]
  have constants : U.IsOver O := fun c ↦ by simpa using (centre (C c)).1
  have above : U.LiesOver O := ValuationSubring.liesOver_of_valuation_lt_one constants fun c hc ↦ by
    simpa using (centre (C c)).2.mpr (by simpa)
  have ring : (U.valuation.comap (algebraMap K L)).valuationSubring = O :=
    SetLike.ext (by simp [← above])
  refine ⟨U, above, (isGaussFamily_iff_primitive ring).2 fun Q primitive ↦ ?_⟩
  exact (U.valuation_le_one ⟨_, (centre Q).1⟩).eq_of_not_lt (mt (centre Q).2.mp primitive)

/-! ### Residues -/

/-- A valuation extends its restriction to a subfield. -/
instance hasExtension_comap (v : Valuation L Γ) : (v.comap (algebraMap K L)).HasExtension v :=
  ⟨.refl⟩

variable (K v) in
/-- The residue field of the restriction of `v` to the subfield `K`. -/
abbrev constantResidueField := ResidueField (v.comap (algebraMap K L)).valuationSubring

/-- **The residue criterion.** Let `O` and `U` be the valuation rings of `v` in `K` and in `L`. A
family in `U` is a Gauss family over `K` if and only if its residues are algebraically independent
over the residue field of `O`. -/
theorem isGaussFamily_iff_algIndependent_residue {O : ValuationSubring K} {U : ValuationSubring L}
    (hO : (v.comap (algebraMap K L)).valuationSubring = O) (hU : v.valuationSubring = U)
    [Algebra O U] [IsLocalHom (algebraMap O U)] [IsScalarTower O U L] (T : ι → U) :
    v.IsGaussFamily K (fun i ↦ (T i : L)) ↔
      AlgebraicIndependent (ResidueField O) fun i ↦ residue U (T i) := by
  -- The relations between the residues are the reductions of the polynomials over `O` that have
  -- value less than one at `T`, that is, value other than one.
  subst hU
  have relation (Q : MvPolynomial ι O) : aeval (fun i ↦ residue _ (T i)) (Q.map (residue O)) = 0 ↔
      v (aeval (fun i ↦ (T i : L)) Q) ≠ 1 := by
    have reduction : aeval (fun i ↦ residue _ (T i)) (Q.map (residue O)) = residue _ (aeval T Q) :=
      (aeval_map_algebraMap _ _ Q).trans (aeval_algebraMap_apply _ T Q)
    have value : aeval (fun i ↦ (T i : L)) Q = ↑(aeval T Q) := aeval_algebraMap_apply L T Q
    rw [reduction, value, residue_eq_zero_iff_lt_one]
    exact LE.le.lt_iff_ne (aeval T Q).2
  simp only [algebraicIndependent_iff, (map_surjective _ residue_surjective).forall, relation]
  -- So the residues are independent if and only if every primitive `Q` has value one.
  exact (isGaussFamily_iff_primitive hO).trans (forall_congr' fun Q ↦ not_imp_comm)

variable (K v) in
/-- **Abhyankar's inequality, residue part.** The transcendence degree of the extension of residue
fields is at most that of `L / K`. The full inequality, not proved here, adds the rational rank of
the quotient of the value groups on the left. -/
theorem trdeg_residueField_le :
    Algebra.trdeg (v.constantResidueField K) (ResidueField v.valuationSubring) ≤
      Algebra.trdeg K L := by
  -- Lift a transcendence basis of the residue field to a Gauss family.
  obtain ⟨_, y, basis⟩ :=
    exists_isTranscendenceBasis' (v.constantResidueField K) (ResidueField v.valuationSubring)
  obtain ⟨U, rfl⟩ := residue_surjective.comp_left y
  have gauss : v.IsGaussFamily K (U ·) :=
    (isGaussFamily_iff_algIndependent_residue rfl rfl U).2 basis.1
  exact basis.cardinalMk_eq_trdeg ▸ gauss.algebraicIndependent.cardinalMk_le_trdeg

/-! ### Towers -/

variable [Algebra K E] [Algebra E L] [IsScalarTower K E L] {S : τ → E}

variable (K) in
/-- A Gauss family over `E` is a Gauss family over every subfield `K` of `E`. -/
theorem IsGaussFamily.restrictScalars (h : v.IsGaussFamily E T) : v.IsGaussFamily K T where
  le_one := h.le_one
  coeff_le P d := by
    simpa [coeff_map, aeval_map_algebraMap, ← IsScalarTower.algebraMap_apply] using
      h.coeff_le (P.map (algebraMap K E)) d

open Algebra in
/-- Let `j` embed `E` in `L` over `K`. Let `E` have transcendence degree at least `p`, and `L` at
most `n`. If the valuation `v` of `L` has a Gauss family over `K` with `N` members, that is, `N`
independent residues, then the restriction of `v` to `E` has one with `r` members for every
`r ≤ N + p - n`. So restriction to `E` loses at most `n - p` independent residues. -/
theorem IsGaussFamily.exists_comap.{u} {E L : Type u} [Field E] [Field L] [Algebra K E]
    [Algebra K L] {v : Valuation L Γ} {T : ι → L} [Fintype ι] (h : v.IsGaussFamily K T)
    (j : E →ₐ[K] L) {p n r : ℕ}
    (hE : p ≤ Algebra.trdeg K E) (hL : Algebra.trdeg K L ≤ n) (hr : r ≤ Fintype.card ι + p - n) :
    ∃ S : Fin r → E, (v.comap j.toRingHom).IsGaussFamily K S := by
  -- Degrees add in the towers `K ⊆ E ⊆ L` and `k ⊆ e ⊆ l` of fields and residue fields, and the
  -- degree of `l / e` is at most that of `L / E`.
  algebraize [j.toRingHom]
  let w := v.comap (algebraMap E L)
  have restricts : w.comap (algebraMap K E) = v.comap (algebraMap K L) :=
    congrArg v.comap (IsScalarTower.algebraMap_eq K E L).symm
  have : (v.comap (algebraMap K L)).HasExtension w := ⟨.of_eq restricts.symm⟩
  have : IsScalarTower (v.comap (algebraMap K L)).valuationSubring w.valuationSubring
      v.valuationSubring :=
    .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K E L c)
  lift T to ι → v.valuationSubring using h.le_one
  let k := v.constantResidueField K
  let e := v.constantResidueField E
  let l := ResidueField v.valuationSubring
  have residues : Fintype.card ι ≤ trdeg k l := by
    simpa using
      ((isGaussFamily_iff_algIndependent_residue rfl rfl T).1 h).lift_cardinalMk_le_trdeg
  have count := calc (Fintype.card ι + p : Cardinal)
    _ ≤ trdeg k e + trdeg e l + trdeg K E := by grw [trdeg_add_eq, residues, hE]
    _ ≤ trdeg k e + trdeg E L + trdeg K E := by grw [v.trdeg_residueField_le E]
    _ ≤ trdeg k e + n := by grw [add_right_comm, add_assoc, trdeg_add_eq, hL]
  have r_le : r ≤ trdeg k e := by
    obtain rfl | le : r = 0 ∨ r + n ≤ Fintype.card ι + p := by omega
    · simp
    · exact (Cardinal.add_nat_le_add_nat_iff n).1 (count.trans' (mod_cast le))
  -- Lift `r` independent elements of `e`.
  obtain ⟨y, independent⟩ := exists_algebraicIndependent_of_le_trdeg r_le
  obtain ⟨S, rfl⟩ := residue_surjective.comp_left y
  exact ⟨(S ·), (w.isGaussFamily_iff_algIndependent_residue (congrArg _ restricts) rfl S).2
    independent⟩

end Valuation

end

/- Original module Lib.Valuation.Inertia.Basic -/
@[expose] public section

/-!
# The inertia group of a valuation ring

This file defines inertia and Frobenius elements for an arbitrary valuation ring `O` of a field `Ω`,
on which a group `G` acts. Valuations are multiplicative, and congruences are modulo the maximal
ideal of `O`: `x ≡ y` means `O.valuation (x - y) < 1`.

If two embeddings `φ, ψ : K → Ω` satisfy `φ x ≡ (ψ x) ^ q` whenever `ψ x ∈ O`, with `q ≠ 0`, they
induce the same valuation ring on `K` (`map_mem_iff_of_valuation_sub_pow_lt_one`), because a
valuation ring is maximal for domination. So the `σ ∈ G` with `σ • x ≡ x ^ p` on `O` (`IsFrobenius`)
preserve `O`, and for `p = 1` they form a group, `inertia`. The Galois theory of valuation rings
in `Lib.Valuation.Inertia.Lift` and `Lib.Valuation.Inertia.Field` builds on this.

Reference: Zariski, Samuel, Commutative Algebra II, 1960, ch. VI; Gabber, Ramero, Almost Ring
Theory, 2003, 6.2.3.
-/

namespace ValuationSubring

variable {K Ω G : Type*} [Field K] [Field Ω] [Group G] [MulSemiringAction G Ω]
  (O : ValuationSubring Ω)

/-- A local map from a valuation ring to a field has the same value at two elements if and only if
their difference has valuation less than `1`. -/
theorem map_eq_iff_valuation_sub_lt_one (π : O →+* K) [IsLocalHom π] {a b : O} :
    π a = π b ↔ O.valuation (a - b : Ω) < 1 := by
  simpa [sub_eq_zero] using (map_mem_nonunits_iff π (a - b)).trans (O.valuation_lt_one_iff _)

/-- Two elements of a valuation ring have the same residue if and only if their difference has
valuation less than `1`. -/
theorem residue_eq_iff_valuation_sub_lt_one {a b : O} :
    IsLocalRing.residue O a = IsLocalRing.residue O b ↔ O.valuation (a - b : Ω) < 1 :=
  O.map_eq_iff_valuation_sub_lt_one _

/-- If the prime `p` lies in the maximal ideal of `O`, the residue field has characteristic `p`. -/
theorem charP_residueField {p : ℕ} (hp : p.Prime) (lt : O.valuation p < 1) :
    CharP (IsLocalRing.ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 <| by
    simpa using (O.residue_eq_zero_iff_valuation_lt_one p).2 lt

variable {O}

/-! ### Congruent embeddings -/

/-- If `φ x ≡ (ψ x) ^ q` whenever `ψ x ∈ O`, where `q ≠ 0`, then the embeddings `φ` and `ψ` induce
the same valuation ring on `K`. -/
theorem map_mem_iff_of_valuation_sub_pow_lt_one {φ ψ : K →+* Ω} {q : ℕ} (hq : q ≠ 0)
    (congruent : ∀ x, ψ x ∈ O → O.valuation (φ x - ψ x ^ q) < 1) (x : K) :
    φ x ∈ O ↔ ψ x ∈ O := by
  -- The ring with the larger maximal ideal is the smaller one.
  have le : O.comap φ ≤ O.comap ψ := nonunits_le_nonunits.1 fun y hy ↦ by
    rw [mem_nonunits_iff, valuation_comap_lt_one_iff] at hy ⊢
    have pow_lt : O.valuation (ψ y ^ q) < 1 := by simpa using pow_lt_one₀ zero_le hy hq
    simpa using O.valuation.map_add_lt (congruent y (O.mem_of_valuation_le_one _ hy.le)) pow_lt
  refine ⟨@le x, fun hx ↦ ?_⟩
  simpa using O.add_mem _ _ (O.mem_of_valuation_le_one _ (congruent x hx).le) (pow_mem hx q)

/-! ### Frobenius elements -/

variable (O) in
/-- The member `σ` of `G` is a Frobenius element at `O`: `σ • a ≡ a ^ p` modulo the maximal ideal
for all `a ∈ O`. Here `p` is any natural number, not only the size of a residue field. -/
def IsFrobenius (p : ℕ) (σ : G) : Prop := ∀ a ∈ O, O.valuation (σ • a - a ^ p) < 1

open MulAction Pointwise

variable {p q : ℕ} {σ ρ ψ : G}

namespace IsFrobenius

variable [NeZero p] (hσ : O.IsFrobenius p σ)
include hσ

/-- A Frobenius element at `O` preserves `O`. -/
theorem smul_mem_iff (a : Ω) : σ • a ∈ O ↔ a ∈ O :=
  map_mem_iff_of_valuation_sub_pow_lt_one (φ := MulSemiringAction.toRingHom G Ω σ) (ψ := .id Ω)
    (NeZero.ne p) hσ a

theorem mem_stabilizer : σ ∈ stabilizer G (O : Set Ω) := mem_stabilizer_set.2 hσ.smul_mem_iff

omit [NeZero p] in
/-- The exponents of Frobenius elements multiply under composition. -/
theorem mul [NeZero q] (hρ : O.IsFrobenius q ρ) : O.IsFrobenius (q * p) (σ * ρ) := fun a ha ↦ by
  have power : O.valuation ((ρ • a) ^ p - (a ^ q) ^ p) < 1 :=
    O.valuation.map_pow_sub_pow_lt (hρ a ha) (O.valuation_le_one ⟨_, pow_mem ha q⟩) p
  simpa [mul_smul, pow_mul] using O.valuation.map_add_lt (hσ _ ((hρ.smul_mem_iff a).2 ha)) power

theorem pow (m : ℕ) : O.IsFrobenius (p ^ m) (σ ^ m) := by
  induction m with
  | zero => simp [IsFrobenius]
  | succ m ih => simpa only [pow_succ' p, pow_succ σ] using ih.mul hσ

omit [NeZero p] in
/-- Frobenius elements pull back: if the embedding `f` carries the action of `τ` to that of the
Frobenius element `σ` at `O`, then `τ` is a Frobenius element at the preimage of `O`. -/
theorem comap {H : Type*} [Group H] [MulSemiringAction H K] {τ : H} {f : K →+* Ω}
    (equivariant : ∀ a, f (τ • a) = σ • f a) : (O.comap f).IsFrobenius p τ := fun a ha ↦
  (O.valuation_comap_lt_one_iff f).2 (by simpa [equivariant] using hσ (f a) ha)

end IsFrobenius

/-! ### Inertia -/

/-- The inertia group of `O` in `G`: the `σ` with `σ • x ≡ x` modulo the maximal ideal for all
`x ∈ O`. These are the elements that preserve `O` and act trivially on its residue field, the
Frobenius elements of exponent one. -/
def inertia (O : ValuationSubring Ω) (G : Type*) [Group G] [MulSemiringAction G Ω] :
    Subgroup G :=
  .ofDiv {σ | ∀ x ∈ O, O.valuation (σ • x - x) < 1} ⟨1, by simp⟩ fun σ hσ ρ hρ x hx ↦ by
    -- Both `σ ρ⁻¹ • x` and `x` are congruent to `ρ⁻¹ • x`, which lies in `O`.
    have frobenius : O.IsFrobenius 1 ρ := by simpa [IsFrobenius] using hρ
    have mem : ρ⁻¹ • x ∈ O := (frobenius.smul_mem_iff _).1 (by simpa)
    simpa [mul_smul] using O.valuation.map_sub_lt (hσ _ mem) (hρ _ mem)

theorem isFrobenius_one_iff : O.IsFrobenius 1 σ ↔ σ ∈ O.inertia G :=
  forall₂_congr fun a _ ↦ by rw [pow_one]

/-- An element of the inertia group of `O` preserves `O`. -/
theorem smul_mem_iff_of_mem_inertia (hσ : σ ∈ O.inertia G) {x : Ω} : σ • x ∈ O ↔ x ∈ O :=
  (isFrobenius_one_iff.2 hσ).smul_mem_iff x

/-- The inertia group lies in the decomposition group. -/
theorem inertia_le_stabilizer : O.inertia G ≤ stabilizer G (O : Set Ω) :=
  fun _ hσ ↦ (isFrobenius_one_iff.2 hσ).mem_stabilizer

/-- The inertia group is normal in the stabiliser of `O`. -/
theorem conj_mem_inertia (hσ : σ ∈ O.inertia G) (hψ : ψ ∈ stabilizer G (O : Set Ω)) :
    ψ⁻¹ * σ * ψ ∈ O.inertia G := by
  -- The automorphism `ψ` pulls `O` back to `O`, and carries the action of `ψ⁻¹ σ ψ` to that of `σ`.
  have same : O.comap (MulSemiringAction.toRingHom G Ω ψ) = O :=
    SetLike.ext (mem_stabilizer_set.1 hψ)
  rw [← isFrobenius_one_iff, ← same]
  exact (isFrobenius_one_iff.2 hσ).comap (by simp [mul_smul])

end ValuationSubring

end

/- Original module Lib.Valuation.Extension.Finite -/
@[expose] public section

/-!
# The extensions of a valuation ring to an algebraic extension

This file describes the extensions of a valuation ring by means of its integral closure. Let `O` be
a valuation ring of a field `F`, and `L` an algebraic extension of `F`. An extension of `O` is a
valuation ring `U` of `L` with `U ∩ F = O` (`ValuationSubring.LiesOver`). Its centre is the ideal
of the elements of value less than one in the integral closure of `O` in `L`.

The centre is maximal, and `U` is the localisation at it (`coe_localAt_integralClosure`). So
distinct extensions have distinct centres, and by the Chinese remainder theorem an integral element
can be given any residues at finitely many extensions (`exists_forall_valuation_sub_lt_one`). An
element that lies in all extensions is integral over `O` (`isIntegral_of_forall_liesOver`). For
algebraic numbers the residue fields are algebraic (`isAlgebraic_residueField`). These
results are used for the conjugacy of extensions (`Lib.Valuation.Place.Conjugate`) and for Gauss
points of curves (`Lib.StableReduction.Gauss`).

Reference: Bourbaki, Commutative Algebra, 1972, VI §8.6, Proposition 6; Gabber, Ramero, Almost Ring
Theory, 2003, Remark 6.1.12(iii), (iv); Kuhlmann, Elimination of ramification I, 2010, Lemma 2.1.
-/

open FunctionField IsLocalRing Module Polynomial

noncomputable section

/-! ### The extensions of a valuation ring -/

namespace ValuationSubring

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {O : ValuationSubring F}
  {U : ValuationSubring L} {x y : L}

/-- The valuation of an extension of `O` restricts to that of `O`, up to equivalence. -/
theorem LiesOver.isEquiv (hU : U.LiesOver O) :
    O.valuation.IsEquiv (U.valuation.comap (algebraMap F L)) :=
  hU ▸ U.isEquiv_valuation_comap _

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {a : F}
  (hU : U.LiesOver v.valuationSubring)
include hU

/-- The valuation of an extension of the valuation ring of `v` restricts to `v`, up to
equivalence. -/
theorem LiesOver.comap_isEquiv : (U.valuation.comap (algebraMap F L)).IsEquiv v :=
  (v.isEquiv_valuation_valuationSubring.trans hU.isEquiv).symm

/-- An element of `F` is a unit of an extension of the valuation ring of `v` if and only if it is
a unit for `v`. -/
theorem LiesOver.valuation_algebraMap_eq_one_iff : U.valuation (algebraMap F L a) = 1 ↔ v a = 1 :=
  hU.comap_isEquiv.eq_one_iff_eq_one

end Valuation

/-- The maximal ideal of an extension of `O` meets `F` in the maximal ideal of `O`. -/
theorem valuation_algebraMap_lt_one_iff (hU : U.LiesOver O) {a : F} :
    U.valuation (algebraMap F L a) < 1 ↔ O.valuation a < 1 :=
  hU.isEquiv.lt_one_iff_lt_one.symm

theorem LiesOver.algebraMap_mem (hU : U.LiesOver O) (a : O) : algebraMap O L a ∈ U :=
  mem_comap.1 (Eq.ge hU a.2)

/-- An element algebraic over `F` has a positive power with the value of an element of `F`. -/
theorem exists_valuation_pow_eq (U : ValuationSubring L) (hx : IsAlgebraic F x) :
    ∃ n > 0, ∃ a : F, U.valuation x ^ n = U.valuation (algebraMap F L a) :=
  let ⟨n, a, pos, _, eq⟩ := U.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  ⟨n, pos, a, eq⟩

/-- A valuation ring `V` of `L` that contains `O` contains an extension of `O`. -/
theorem exists_liesOver_le {V : ValuationSubring L} (hV : V.IsOver O) : ∃ U ≤ V, U.LiesOver O := by
  -- A composite of `V` dominates `O`.
  obtain ⟨A, subset, lt_one⟩ := exists_composite_valuation_lt_one (algebraMap O L) hV
  exact ⟨V.place.composite A, V.place.composite_le A, liesOver_of_valuation_lt_one subset lt_one⟩

/-! ### Extensions and the maximal ideals of the integral closure -/

section IntegralClosure

variable (hU : U.LiesOver O)
include hU

/-- Every extension of `O` contains the integral closure of `O`. -/
theorem integralClosure_subset : (integralClosure O L : Set L) ⊆ U :=
  fun _ ↦ IsOver.mem_of_isIntegral hU.algebraMap_mem

/-- The centre of an extension `U` of `O`: the prime ideal of the elements of value less than one in
the integral closure of `O`. -/
abbrev LiesOver.centre : Ideal (integralClosure O L) :=
  FunctionField.centre _ U (integralClosure_subset hU)

/-- The centre of an extension of `O` lies over the maximal ideal of `O`. -/
theorem under_centre : hU.centre.under O = maximalIdeal O := by
  ext a
  rw [O.valuation_lt_one_iff, ← valuation_algebraMap_lt_one_iff hU]
  exact mem_centre (integralClosure_subset hU)

/-- The centre of an extension of `O` is a maximal ideal of the integral closure. -/
theorem isMaximal_centre : hU.centre.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) _ (under_centre hU ▸ inferInstance)

variable [Algebra.IsAlgebraic F L]

/-- An extension of `O` to an algebraic extension is the local ring of the integral closure at its
centre. -/
theorem coe_localAt_integralClosure : (localAt (integralClosure O L) U : Set L) = U :=
  (dominates_localAt (integralClosure_subset hU)).subset.antisymm fun x ↦
    ((IsFractionRing.isAlgebraic_iff O F L).2
      (Algebra.IsAlgebraic.isAlgebraic x)).mem_localAt_integralClosure hU.algebraMap_mem

/-- Two extensions of `O` to an algebraic extension are equal if the centre of one is contained in
that of the other. -/
theorem eq_of_centre_le {V : ValuationSubring L} (hV : V.LiesOver O) (le : hU.centre ≤ hV.centre) :
    U = V := by
  -- The centre of `U` is maximal, so the centres are equal. Each ring is the local ring at its
  -- centre, so it lies in the other.
  have ge := ((isMaximal_centre hU).eq_of_le Ideal.IsPrime.ne_top' le).ge
  exact le_antisymm
    ((coe_localAt_integralClosure hU).ge.trans (localAt_subset_of_centre_le _ _ ge))
    ((coe_localAt_integralClosure hV).ge.trans (localAt_subset_of_centre_le _ _ le))

/-- Every element of an extension `U` of `O` to an algebraic extension is congruent, modulo the
maximal ideal of `U`, to an element that is integral over `O`. -/
theorem exists_valuation_sub_lt_one (y : U) :
    ∃ b : integralClosure O L, U.valuation (b - y) < 1 := by
  -- Write `y = (s y) / s` and invert `s` modulo the centre, which is maximal.
  obtain ⟨s, hs, unit, hsy⟩ := (coe_localAt_integralClosure hU).ge y.2
  obtain ⟨t, m, hm, inverse⟩ :=
    (isMaximal_centre hU).exists_inv ((notMem_centre _ (a := ⟨s, hs⟩)).2 unit)
  obtain rfl : m = 1 - t * ⟨s, hs⟩ := eq_sub_of_add_eq' inverse
  refine ⟨t * ⟨s * y, hsy⟩, ?_⟩
  calc U.valuation (t * (s * y) - y : L) = U.valuation (-y * (1 - t * s) : L) := by ring_nf
    _ < 1 := valuation_mul_lt_one (-y).2 ((mem_centre _).1 hm)

end IntegralClosure

/-- An element of `L` that lies in every extension of `O` is integral over `O`. -/
theorem isIntegral_of_forall_liesOver (hx : ∀ U : ValuationSubring L, U.LiesOver O → x ∈ U) :
    IsIntegral O x := by
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦ ?_
  obtain ⟨U, le, hU⟩ := exists_liesOver_le hV
  exact le (hx U hU)

variable (O) in
/-- The minimal polynomial of an element algebraic over `F` has its coefficients in `O` if and only
if the element lies in every extension of `O`. -/
theorem forall_coeff_minpoly_mem_iff (hx : IsIntegral F x) :
    (∀ i, (minpoly F x).coeff i ∈ O) ↔ ∀ U : ValuationSubring L, U.LiesOver O → x ∈ U := by
  constructor
  · rintro integral U rfl
    exact U.mem_of_root_of_valuation_leadingCoeff_eq_one integral
      (by simp [minpoly.monic hx]) (minpoly.aeval F x)
  · intro regular
    simp [minpoly.isIntegrallyClosed_eq_field_fractions' F
      (O.isIntegral_of_forall_liesOver regular)]

/-- Given finitely many distinct extensions of `O` to an algebraic extension and an element of each,
some element integral over `O` is congruent to all these elements. -/
theorem exists_forall_valuation_sub_lt_one [Algebra.IsAlgebraic F L] {σ : Type*} [Finite σ]
    {U : σ → ValuationSubring L} (injective : U.Injective) (hU : ∀ s, (U s).LiesOver O)
    (y : ∀ s, U s) : ∃ x : integralClosure O L, ∀ s, (U s).valuation (x - y s) < 1 := by
  -- Apply the Chinese remainder theorem to the centres, which are distinct maximal ideals.
  have maximal (s : σ) := isMaximal_centre (hU s)
  have coprime : Pairwise fun s t ↦ IsCoprime (hU s).centre (hU t).centre := fun s t ne ↦
    Ideal.isCoprime_of_isMaximal fun eq ↦ injective.ne ne (eq_of_centre_le (hU s) (hU t) eq.le)
  choose b close using fun s ↦ exists_valuation_sub_lt_one (hU s) (y s)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal coprime b
  exact ⟨x, fun s ↦ by simpa using (U s).valuation.map_add_lt ((mem_centre _).1 (hx s)) (close s)⟩

/-- The residue field of a valuation ring of a field of algebraic numbers is algebraic over each
field `κ` that maps to it. -/
theorem isAlgebraic_residueField [CharZero L] [Algebra.IsAlgebraic ℚ L] (U : ValuationSubring L)
    (κ : Type*) [Field κ] [Algebra κ (ResidueField U)] :
      Algebra.IsAlgebraic κ (ResidueField U) := by
  -- The residue of an algebraic integer is integral over `ℤ`, hence over `κ`.
  have integral {t : U} (ht : IsIntegral ℤ (t : L)) : IsAlgebraic κ (residue U t) :=
    ((isIntegral_algebraMap_iff.1 ht).map_of_comp_eq (Int.castRingHom κ) (residue U)
      (RingHom.ext_int ..)).isAlgebraic
  -- By Prüfer's theorem `s` and `s x` are algebraic integers for some unit `s`.
  refine ⟨residue_surjective.forall.2 fun x ↦ ?_⟩
  have algebraic : IsAlgebraic ℤ x.1 :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨s, hs, unit, hsx⟩ := algebraic.mem_localAt_integralClosure (intCast_mem U) x.2
  lift s to U using U.mem_of_valuation_le_one s unit.le
  have ne : residue U s ≠ 0 := (U.residue_eq_zero_iff_valuation_lt_one s).not.2 unit.not_lt
  exact .of_mul (mem_nonZeroDivisors_of_ne_zero ne) (integral hs) (integral (t := s * x) hsx)

end ValuationSubring

end
end

/- Original module Lib.Valuation.Place.Conjugate -/
@[expose] public section

/-!
# Valuation rings and conjugates

This file compares the extensions of a valuation ring to an algebraic extension. Let a compact group
act on a field `K` with locally constant orbit maps and the field of invariants `E`, as a Galois
group does. Two valuation rings of `K` over one valuation ring of `E` are conjugate
(`ValuationSubring.exists_comap_toRingHom_eq`), because their centres are conjugate primes of the
integral closure (`Ideal.exists_forall_smul_mem`) and the centre determines the ring. As a
consequence, let `L` be algebraic over a field `E` of characteristic zero, and let `O` be a
valuation ring of an algebraically closed extension `Ω` of `E`. Every valuation ring of `L` that
agrees with `O` on `E` is the preimage of `O` under an embedding of `L` in `Ω`
(`ValuationSubring.exists_algHom_comap_eq`). This is used for the places of number fields and for
Gauss valuations (`Lib.Valuation.Gauss.ValuationRing`). The conjugacy of primes is also used for
inertia fields (`Lib.Valuation.Inertia.Field`).

Reference: Bourbaki, Commutative Algebra, 1972, VI §8.6.
-/

/-- **Conjugacy of primes.** Let a compact group act on `B` with locally constant orbit maps. If the
invariants in the ideal `𝔞` lie in the prime `𝔭`, then a conjugate of `𝔞` lies in `𝔭`. -/
theorem Ideal.exists_forall_smul_mem {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
    [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b) {𝔞 𝔭 : Ideal B} [𝔭.IsPrime]
    (le : ∀ a ∈ 𝔞, (∀ g : G, g • a = a) → a ∈ 𝔭) : ∃ g : G, ∀ b ∈ 𝔞, g • b ∈ 𝔭 := by
  -- Let `f` be a geometric point with the kernel `𝔭`. As `B` is integral over the invariants `A`,
  -- some point `f'` of `B / 𝔞` agrees with `f` on `A`. It is a conjugate of `f`.
  let A := FixedPoints.subalgebra ℤ B G
  have : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral_of_finite_orbit G
    fun b ↦ (locallyConstant b).range_finite
  let f := algebraMap B (AlgebraicClosure 𝔭.ResidueField)
  have zero_iff {b} : f b = 0 ↔ b ∈ 𝔭 :=
    (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero
  obtain ⟨f', agree⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral (B := B ⧸ 𝔞)
    (f.comp (algebraMap A B)) fun a ha ↦ zero_iff.2 (le a (Ideal.Quotient.eq_zero_iff_mem.1 ha) a.2)
  obtain ⟨g, conjugate : ∀ b, f' (Ideal.Quotient.mk 𝔞 b) = f (g • b)⟩ :=
    RingHom.exists_eq_comp_smul_of_eqOn_invariants (f := f) (f' := f'.comp (Ideal.Quotient.mk 𝔞))
      locallyConstant fun a fixed ↦ congr($agree ⟨a, fixed⟩)
  refine ⟨g, fun b hb ↦ zero_iff.1 ?_⟩
  rw [← conjugate, Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]

namespace ValuationSubring

variable {E L Ω : Type*} [Field E] [Field L] [Field Ω] [Algebra E L] [Algebra E Ω] [IsAlgClosed Ω]
  {O : ValuationSubring Ω} {O' : ValuationSubring L}

section

open FunctionField MulSemiringAction

variable {K G : Type*} [Field K] [Algebra E K] [Group G] [MulSemiringAction G K]
  [SMulCommClass G E K] [Algebra.IsInvariant E K G] {A : ValuationSubring E}

/-- The invariants in the integral closure of `A` are the members of `A`. -/
instance : Algebra.IsInvariant A (integralClosure A K) G := .integralClosure E

/-- **Conjugacy of the extensions of a valuation ring.** Let a compact group act on `K` with locally
constant orbit maps and the field of invariants `E`. Two valuation rings of `K` over the same
valuation ring `A` of `E` are conjugate. -/
theorem exists_comap_toRingHom_eq [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : K, IsLocallyConstant fun g : G ↦ g • b) {V V' : ValuationSubring K}
    (hV : V.LiesOver A) (hV' : V'.LiesOver A) : ∃ g : G, V.comap (toRingHom G K g) = V' := by
  -- The centres of `V'` and `V` on the integral closure lie over the maximal ideal of `A`. So a
  -- conjugate of the first lies in the second.
  obtain ⟨g, conjugate⟩ : ∃ g : G, ∀ c ∈ hV'.centre, g • c ∈ hV.centre := by
    refine Ideal.exists_forall_smul_mem
      (integralClosure.isLocallyConstant_smul locallyConstant) fun c mem fixed ↦ ?_
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) c fixed
    exact ((under_centre hV').trans (under_centre hV).symm).le mem
  -- So the centre of `V'` lies in that of `g⁻¹ V`, and the two rings are equal, as `K` is
  -- algebraic over `E`: the orbits are finite.
  have : Algebra.IsIntegral E K := Algebra.IsInvariant.isIntegral_of_finite_orbit G
    fun b ↦ (locallyConstant b).range_finite
  have hg : (V.comap (toRingHom G K g)).LiesOver A := SetLike.ext (by simp [← hV])
  refine ⟨g, (eq_of_centre_le hV' hg fun c hc ↦ ?_).symm⟩
  rw [mem_centre, valuation_comap_lt_one_iff]
  exact (mem_centre _).1 (conjugate c hc)

end

/-- Let `L` be algebraic over a field `E` of characteristic zero. A valuation ring `O'` of `L` that
agrees with `O` on `E` is the preimage of `O` under some embedding of `L` in the algebraically
closed field `Ω`. -/
theorem exists_algHom_comap_eq [CharZero E] [Algebra.IsAlgebraic E L]
    (agree : ∀ a : E, algebraMap E L a ∈ O' ↔ algebraMap E Ω a ∈ O) :
    ∃ φ : L →ₐ[E] Ω, O.comap (φ : L →+* Ω) = O' := by
  -- Extend `O'` to an algebraic closure `N`, and correct any embedding `ι` by an automorphism.
  let N := AlgebraicClosure L
  let ι : N →ₐ[E] Ω := IsAlgClosed.lift
  obtain ⟨U', rfl⟩ := O'.exists_liesOver (L := N)
  -- The rings `ι⁻¹ O` and `U'` agree on `E`, so they are conjugate.
  obtain ⟨σ : Gal(N/E), conj : O.comap (ι.comp σ.toAlgHom : N →+* Ω) = U'⟩ :=
    exists_comap_toRingHom_eq (E := E) (V := O.comap (ι : N →+* Ω))
      (AlgEquiv.isLocallyConstant_smul E) rfl (SetLike.ext (by simpa using! agree))
  exact ⟨(ι.comp σ).comp (IsScalarTower.toAlgHom E L N), conj ▸ rfl⟩

end ValuationSubring


end

/- Original module Lib.Valuation.AbsoluteValue.Real -/
@[expose] public section

/-!
# Extensions of real valuations

This file proves that a *real valuation* (one with values in `ℝ≥0`) of a field `L` extends to a real
valuation of every field extension `K` (`FunctionField.exists_valuation_comap_eq`).

A valuation with archimedean value group is equivalent to a real one (Hölder's theorem,
`Valuation.exists_isEquiv_real`). This applies to a valuation ring above a real valuation if each of
its values has a power that is a value of the base. Such a ring is obtained by making a
transcendence basis a *Gauss family*: each polynomial in the basis has the value of its largest
coefficient (`IsTranscendenceBasis.exists_isGaussFamily`). The extensions are used for Gauss points
of curves and of abelian varieties, and for sections of b-divisors.

Reference: Bourbaki, Commutative Algebra, 1972, ch. VI; Engler, Prestel, Valued Fields, 2005,
chapter Extension of Valuations.
-/

open scoped NNReal

namespace FunctionField

universe u

variable {L K : Type*} [Field L] [Field K] [Algebra L K]

/-- Let `u` be a real valuation of `L`, and `O` a valuation ring of `K` that meets `L` in the
valuation ring of `u`. If every value of `O` has a positive power that is the value of an element of
`L`, then `O` is the valuation ring of a real valuation of `K` that extends `u`. -/
theorem exists_valuation_comap_eq_and_valuationSubring_eq (u : Valuation L ℝ≥0)
    (O : ValuationSubring K)
    (powers : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ c : L, O.valuation x ^ n = O.valuation (algebraMap L K c))
    (above : O.LiesOver u.valuationSubring) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.valuationSubring = O := by
  -- The ring `O` has rank at most one. For powers of `x` and `y` have the values of constants `c`
  -- and `d`, and a power of `d` exceeds `c`.
  have below := above.comap_isEquiv
  have : MulArchimedean O.ValueGroup := by
    refine ⟨O.valuation_surjective.forall₂.2 fun x y large ↦ ?_⟩
    obtain ⟨m, hm, c, hc⟩ := powers x
    obtain ⟨n, hn, d, hd⟩ := powers y
    have one_lt : 1 < u d := below.one_lt_iff_one_lt.1 ((one_lt_pow₀ large hn.ne').trans_eq hd)
    obtain ⟨e, le : u c ≤ u d ^ e⟩ := MulArchimedean.arch _ one_lt
    refine ⟨n * e, le_of_pow_le_pow_left₀ hm.ne' zero_le ?_⟩
    calc O.valuation x ^ m ≤ O.valuation (algebraMap L K (d ^ e)) :=
          hc.trans_le ((below ..).2 (by simpa))
      _ = O.valuation y ^ (n * e) := by simp [pow_mul, hd]
      _ ≤ _ := le_self_pow (one_le_pow₀ large.le) hm.ne'
  -- So `O` is the ring of a real valuation `w`, and a power of `w` extends `u`.
  obtain ⟨w, hw : w.IsEquiv O.valuation⟩ := O.valuation.exists_isEquiv_real
  obtain ⟨c, hc, power : (w.rpow hc).comap (algebraMap L K) = u⟩ :=
    ((hw.comap _).trans below).exists_rpow_eq
  have equiv : (w.rpow hc).IsEquiv O.valuation := (w.isEquiv_rpow hc).symm.trans hw
  exact ⟨w.rpow hc, power, by simpa using (Valuation.isEquiv_iff_valuationSubring ..).1 equiv⟩

/-! ### Real Gauss valuations -/

section Values

variable {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {T : ι → K}
  (h : v.IsGaussFamily L T) (basis : IsTranscendenceBasis L T) (z : K)
include h basis

/-- If the transcendence basis `T` of `K` over `L` is a Gauss family, then a positive power of each
value on `K` is the value of an element of `L`. -/
theorem _root_.Valuation.IsGaussFamily.exists_pow_eq :
    ∃ n : ℕ, 0 < n ∧ ∃ c : L, v z ^ n = v (algebraMap L K c) := by
  obtain ⟨n, a, pos, -, ha⟩ :=
    v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (basis.isAlgebraic_field.isAlgebraic z)
  obtain ⟨c, hc⟩ := h.exists_valuation_eq_valuation_algebraMap a.2
  exact ⟨n, pos, c, ha.trans hc⟩

/-- If the transcendence basis `T` of `K` over an algebraically closed field `L` is a Gauss family,
then each element of `K` has the value of an element of `L`. -/
theorem _root_.Valuation.IsGaussFamily.exists_map_eq_map_algebraMap [IsAlgClosed L] :
    ∃ c : L, v z = v (algebraMap L K c) := by
  obtain ⟨n, pos, c, hc⟩ := h.exists_pow_eq basis z
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c pos
  exact ⟨b, (pow_left_inj₀ zero_le zero_le pos.ne').1 (by simpa using hc)⟩

end Values

/-- For a transcendence basis `T` of `K` over `L`, every real valuation of `L` extends to a real
valuation of `K` for which `T` is a Gauss family: each polynomial in `T` over `L` has the value of
its largest coefficient. -/
theorem _root_.IsTranscendenceBasis.exists_isGaussFamily {ι : Type*} {T : ι → K}
    (hT : IsTranscendenceBasis L T) (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u ∧ v.IsGaussFamily L T := by
  -- Take a valuation ring `O` of `K` above that of `u`, with `T` as a Gauss family. It is real.
  obtain ⟨O, above, gauss⟩ := u.valuationSubring.exists_isGaussFamily hT.1
  obtain ⟨v, extension, rfl⟩ :=
    exists_valuation_comap_eq_and_valuationSubring_eq u O (gauss.exists_pow_eq hT) above
  exact ⟨v, extension, gauss.of_isEquiv v.isEquiv_valuation_valuationSubring.symm⟩

variable (K) in
/-- **A real valuation extends to a real valuation of every field extension.** -/
theorem exists_valuation_comap_eq (u : Valuation L ℝ≥0) :
    ∃ v : Valuation K ℝ≥0, v.comap (algebraMap L K) = u :=
  let ⟨_, basis⟩ := exists_isTranscendenceBasis L K
  (basis.exists_isGaussFamily u).imp fun _ ↦ And.left

/-- For every index type `ι`, a real valuation of `L` extends to an algebraically closed field `Ω`
with a transcendence basis `X : ι → Ω` over `L`. Moreover `X` is a Gauss family: each polynomial in
`X` over `L` has the value of its largest coefficient. -/
theorem exists_isAlgClosed_isGaussFamily {L : Type u} [Field L] (u : Valuation L ℝ≥0) (ι : Type) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L Ω) (W : Valuation Ω ℝ≥0)
      (X : ι → Ω),
      W.comap (algebraMap L Ω) = u ∧ W.IsGaussFamily L X ∧ IsTranscendenceBasis L X := by
  let N := FractionRing (MvPolynomial ι L)
  have : Algebra.IsAlgebraic (MvPolynomial ι L) N :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have basis := ((IsTranscendenceBasis.mvPolynomial ι L).algebraMap_comp (A := N)).algebraMap_comp
    (A := AlgebraicClosure N)
  obtain ⟨W, comap_eq, gauss⟩ := basis.exists_isGaussFamily u
  exact ⟨_, _, inferInstance, _, W, _, comap_eq, gauss, basis⟩

end FunctionField

end

/- Original module Lib.Analysis.Normed.MarkovKakutani -/
@[expose] public section

/-!
# The Markov–Kakutani fixed point theorem

This file proves that continuous linear maps that send a nonempty compact convex set `C` into itself
and commute on `C` have a common fixed point in `C` (`IsCompact.exists_forall_apply_eq_of_commute`).
A single map fixes a point that it moves least, in a suitable sense, and compactness then gives a
point fixed by all the maps. The proof does not subtract, so the ambient space `E` may be any
Hausdorff commutative topological monoid with a continuous action of `ℝ` by additive maps such that
`0 • x = 0`: a topological vector space, or a space of nonempty compact sets under Minkowski
addition. So a nonempty compact
convex set of functions that composition with commuting maps keeps contains an invariant function
(`IsCompact.exists_forall_comp_eq`). For a locally finite group of maps, means over finite subgroups
give the same for real functions (`IsCompact.exists_forall_comp_smul_eq`).

A second application is a theorem of Hahn–Banach type. On a set `X` with an addition we look for
additive functions `η : X → ℝ` that satisfy given inequalities `η b ≤ η a + x`; call `x` a *price*
of `b` from `a`. If the inequalities are closed under chaining and under adding the same element to
`a` and `b`, ignore the order of summands and the addition of zero, give each pair a price and are
consistent (`IsPriceList`), the solutions form a nonempty compact convex set
(`IsPriceList.additiveValues_nonempty`). The file is used in `Lib.Analysis.RealVariable.FilterMean`,
for generalised limits, in `New.Model.Gaussian.Spreading.Main` and in
`New.Model.Adelic.Degree.Existence`.

Reference: Kakutani, Two fixed-point theorems concerning bicompact convex sets, 1938; for additive
functions on semigroups, Kaufman 1966, Kranz 1972, Székelyhidi 1986.
-/

open Set Filter Topology Finset

variable {E : Type*} [AddCommMonoid E] [DistribMulAction ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

/-- Continuous maps have a common fixed point in a compact set if any finitely many of them do. -/
theorem IsCompact.exists_forall_apply_eq_of_finset {X A : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (compact : IsCompact C) {T : A → X → X} (continuous : ∀ a, Continuous (T a))
    (finite : ∀ s : Finset A, ∃ x ∈ C, ∀ a ∈ s, T a x = x) : ∃ x ∈ C, ∀ a, T a x = x := by
  simpa [Set.Nonempty] using compact.inter_iInter_nonempty (fun a => {x | T a x = x})
    (fun a => isClosed_eq (continuous a) continuous_id) (by simpa [Set.Nonempty])

namespace IsCompact

variable {M : Type*} [FunLike M E E] [DistribMulActionHomClass M ℝ E E] {C : Set E}
  (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty)
include compact convex nonempty

/-- A continuous linear map that sends a nonempty compact convex set into itself has a fixed point
in that set. The hypothesis `zero_smul` is automatic in a vector space. -/
theorem exists_apply_eq (T : M) (maps : MapsTo T C C) (continuous : Continuous T)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0) : ∃ x ∈ C, T x = x := by
  -- Fix `x` in `C`. The triples `(ε, y, w)` with `T y + ε x = y + ε w` form a compact set `K`; for
  -- small `ε` the point `y` is nearly fixed. Take a triple with the least `ε`.
  obtain ⟨x, hx⟩ := nonempty
  let K := Icc (0 : ℝ) 1 ×ˢ C ×ˢ C ∩ {(ε, y, w) | T y + ε • x = y + ε • w}
  have hK : IsCompact K := (isCompact_Icc.prod (compact.prod compact)).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨⟨ε, y, w⟩, ⟨⟨⟨nonneg, -⟩, hy, hw⟩, eq : T y + ε • x = y + ε • w⟩, least⟩ :=
    hK.exists_isMinOn ⟨(1, x, T x), by simp [K, hx, maps hx, add_comm]⟩ continuousOn_fst
  -- Apply `a T` to the equation, where `a + a ε = 1`. This gives a triple with `a ε` in place of
  -- `ε`.
  let a := (1 + ε)⁻¹
  have sum : a + a * ε = 1 := by simp [a, field]
  have pos : 0 < a := by positivity
  have next : (a * ε, a • T y + (a * ε) • x, T w) ∈ K :=
    ⟨⟨⟨by positivity, by linarith⟩, convex (maps hy) hx pos.le (by positivity) sum, maps hw⟩, by
      simpa [smul_smul, add_right_comm] using congr(a • T $eq + (a * ε) • x)⟩
  -- So `ε ≤ ε / (1 + ε)`, which forces `ε = 0`.
  obtain rfl : ε = 0 := by
    have le : ε ≤ a * ε := least next
    nlinarith [mul_nonneg pos.le nonneg]
  exact ⟨y, hy, by simpa [zero_smul] using eq⟩

/-- **The Markov–Kakutani theorem.** Continuous linear maps that send a nonempty compact convex set
into itself and commute on it have a common fixed point in that set. -/
theorem exists_forall_apply_eq_of_commute {A : Type*} (T : A → M)
    (maps : ∀ a, MapsTo (T a) C C) (comm : ∀ a b, ∀ x ∈ C, T a (T b x) = T b (T a x))
    (continuous : ∀ a, Continuous (T a) := by fun_prop)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0 := by simp) : ∃ x ∈ C, ∀ a, T a x = x := by
  -- By compactness it is enough to treat finitely many maps. The fixed points in `C` of one map
  -- form a nonempty compact convex set `D` that the others send into itself, so induction applies.
  classical
  refine compact.exists_forall_apply_eq_of_finset continuous fun s => ?_
  induction s using Finset.induction generalizing C with
  | empty => simpa
  | insert b s _ ih =>
    let D := C ∩ {x | T b x = x}
    have fixed : D.Nonempty :=
      compact.exists_apply_eq convex nonempty (T b) (maps b) (continuous b) zero_smul
    have fixes : Convex ℝ {x | T b x = x} :=
      fun x (hx : _ = _) y (hy : _ = _) _ _ _ _ _ => by simp [hx, hy]
    have keeps (a) : MapsTo (T a) D D := fun x hx =>
      ⟨maps a hx.1, (comm b a x hx.1).trans (congrArg _ hx.2)⟩
    simpa [D, and_assoc] using ih (compact.inter_right (isClosed_eq (continuous b) continuous_id))
      (convex.inter fixes) fixed keeps fun a a' x hx => comm a a' x hx.1

end IsCompact

/-- Let `σ a` be commuting maps of a set `X`. A nonempty compact convex set of functions on `X` that
composition with each `σ a` keeps contains a function invariant under all `σ a`. The hypothesis
`zero_smul` is automatic in a vector space. -/
theorem IsCompact.exists_forall_comp_eq {X A : Type*} {C : Set (X → E)}
    (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty) {σ : A → X → X}
    (comm : ∀ a b, (σ a).Commute (σ b)) (invariant : ∀ a, ∀ k ∈ C, k ∘ σ a ∈ C)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0 := by simp) : ∃ k ∈ C, ∀ a, k ∘ σ a = k :=
  let T (a) : (X → E) →+[ℝ] X → E :=
    { toFun k := k ∘ σ a, map_smul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl }
  compact.exists_forall_apply_eq_of_commute convex nonempty T invariant
    (comm := fun a b k _ => congrArg (k ∘ ·) (comm b a).comp_eq)
    (continuous := fun a => continuous_pi fun q => continuous_apply (σ a q))
    (zero_smul := fun k => funext fun q => zero_smul (k q))

/-- Let a group `G` act on a set `X`, and let `G` be locally finite: each finite subset lies in a
finite subgroup. A nonempty compact convex set of real functions on `X` that translation by `G`
keeps contains an invariant function. -/
theorem IsCompact.exists_forall_comp_smul_eq {G X : Type*} [Group G] [MulAction G X]
    {C : Set (X → ℝ)} (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty)
    (invariant : ∀ g : G, ∀ k ∈ C, k ∘ (g • ·) ∈ C)
    (locallyFinite : ∀ s : Finset G, ∃ H : Subgroup G, Finite H ∧ ∀ g ∈ s, g ∈ H) :
    ∃ k ∈ C, ∀ g : G, k ∘ (g • ·) = k := by
  -- By compactness it is enough to treat finitely many elements of `G`. They lie in a finite
  -- subgroup `H`, and the mean over `H` of the translates of one function `φ` lies in `C`.
  obtain ⟨φ, hφ⟩ := nonempty
  refine compact.exists_forall_apply_eq_of_finset (by fun_prop) fun s => ?_
  obtain ⟨H, _, subset⟩ := locallyFinite s
  have := Fintype.ofFinite H
  let mean := ∑ h : H, (Fintype.card H : ℝ)⁻¹ • φ ∘ (h.1 • ·)
  have mem : mean ∈ C :=
    convex.sum_mem (fun _ _ => by positivity) (by simp) fun h _ => invariant h φ hφ
  -- An element `g` of `H` only permutes the terms of the mean.
  refine ⟨mean, mem, fun g hg => funext fun x => ?_⟩
  simp only [mean, Function.comp_apply, Finset.sum_apply]
  exact Fintype.sum_equiv (.mulRight ⟨g, subset g hg⟩) _ _ (by simp [mul_smul])

/-! ### Additive functions that respect prices -/

variable {X : Type*} [Add X] [Zero X] {R : X → X → ℝ → Prop}

variable (R) in
/-- A system of inequalities for an unknown additive function `η : X → ℝ`. The relation `R a b x`
demands `η b ≤ η a + x`, and we call `x` a *price* of `b` from `a`. The rules below guarantee a
solution (`IsPriceList.additiveValues_nonempty`). The addition on `X` need not obey the laws of a
commutative monoid; it is enough that `η` is forced to agree on the two sides. Example: for bounded
real functions let `R a b x` mean `b ≤ a + x`; evaluation at a point is a solution. -/
structure IsPriceList : Prop where
  /-- Two inequalities can be chained, and the prices add up. -/
  trans {a b c x y} : R a b x → R b c y → R a c (y + x)
  /-- The same element may be added to both sides. -/
  add_right {a b x} : R a b x → ∀ e, R (a + e) (b + e) x
  /-- The order of two summands does not matter. -/
  add_right_comm a d e : R (a + d + e) (a + e + d) 0
  /-- Adding zero does not matter. -/
  zero_add a : R a (0 + a) 0 ∧ R (0 + a) a 0
  /-- Each element has a price from each other one. -/
  exists_price a b : ∃ x, R a b x
  /-- Consistency: the demands `η 0 ≤ η 0 + x` do not occur with arbitrarily negative `x`. -/
  bddBelow : BddBelow {x | R 0 0 x}

variable (R) in
/-- The functions `η`, not necessarily additive, with `η 0 = 0` and `η b ≤ η a + x` whenever
`R a b x`. The additive solutions are found as fixed points in this set. -/
def respectingPrices : Set (X → ℝ) := {η | η 0 = 0 ∧ ∀ a b x, R a b x → η b ≤ η a + x}

variable (R) in
/-- The additive functions `η` with `η 0 = 0` and `η b ≤ η a + x` whenever `R a b x`. -/
def additiveValues : Set (X → ℝ) := respectingPrices R ∩ {η | ∀ a b, η (a + b) = η a + η b}

omit [Add X] in
theorem convex_respectingPrices : Convex ℝ (respectingPrices R) := by
  intro η hη η' hη' s t hs ht sum
  refine ⟨by simp [hη.1, hη'.1], fun a b x price => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination s * hη.2 a b x price + t * hη'.2 a b x price + x * sum

theorem convex_additiveValues : Convex ℝ (additiveValues R) :=
  convex_respectingPrices.inter fun η hη η' hη' _ _ _ _ _ a b => by
    simp [hη a b, hη' a b, mul_add, add_add_add_comm]

/-- Composition with an additive map that keeps zero and all prices keeps the additive solutions. -/
theorem comp_mem_additiveValues {η} (hη : η ∈ additiveValues R) {σ : X → X} (zero : σ 0 = 0)
    (add : ∀ a b, σ (a + b) = σ a + σ b) (keeps : ∀ a b x, R a b x → R (σ a) (σ b) x) :
    η ∘ σ ∈ additiveValues R := by
  obtain ⟨⟨at_zero, respects⟩, additive⟩ := hη
  exact ⟨⟨by simpa [zero], fun a b x price => respects _ _ x (keeps a b x price)⟩,
    fun a b => by simpa [add] using additive ..⟩

namespace IsPriceList

variable (h : IsPriceList R)
include h

/-- The solutions of the inequalities `η b ≤ η a + x` with `η 0 = 0` form a compact set for
pointwise convergence, since each value `η a` is confined to a bounded interval. -/
theorem isCompact_respectingPrices : IsCompact (respectingPrices R) := by
  choose x price using h.exists_price
  have bounded : respectingPrices R ⊆ Icc (-x · 0) (x 0) := fun η hη =>
    ⟨fun a => by simpa [hη.1, neg_le_iff_add_nonneg] using hη.2 a 0 _ (price a 0),
      fun a => by simpa [hη.1] using hη.2 0 a _ (price 0 a)⟩
  refine isCompact_Icc.of_isClosed_subset ?_ bounded
  simp only [respectingPrices, ofPred_and, ofPred_forall]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter <| isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)

theorem isCompact_additiveValues : IsCompact (additiveValues R) :=
  h.isCompact_respectingPrices.inter_right (isClosed_setOfPred_map_add X ℝ)

/-- The inequalities `η b ≤ η a + x` have a solution with `η 0 = 0`, not necessarily additive. -/
theorem respectingPrices_nonempty : (respectingPrices R).Nonempty := by
  -- Take the infimum `γ a` of the prices of `a` from zero, less `γ 0`.
  let γ (a) := sInf {x | R 0 a x}
  refine ⟨(γ · - γ 0), sub_self _, fun a b x price => ?_⟩
  -- The prices of `b` are bounded below, as one can go on from `b` to zero. If `y` is a price of
  -- `a`, then `x + y` is one of `b`.
  obtain ⟨m, hm⟩ := h.bddBelow
  obtain ⟨z, back⟩ := h.exists_price b 0
  have bounded : m - z ∈ lowerBounds {y | R 0 b y} :=
    fun y hy => sub_le_iff_le_add'.2 (hm (h.trans hy back))
  have least : γ b - x ≤ γ a := le_csInf (h.exists_price 0 a) fun y hy =>
    sub_le_iff_le_add'.2 (csInf_le ⟨_, bounded⟩ (h.trans hy price))
  linarith

/-- **A theorem of Hahn–Banach type.** If the relation `R` obeys the rules of `IsPriceList`, some
additive function `η` satisfies `η b ≤ η a + x` whenever `R a b x`. -/
theorem additiveValues_nonempty : (additiveValues R).Nonempty := by
  -- If `η` respects prices, so do its increments `T e η` beside a summand `e`.
  let T (e : X) : (X → ℝ) →L[ℝ] X → ℝ := .pi fun a => .proj (a + e) - .proj (0 + e)
  have maps (e) : MapsTo (T e) (respectingPrices R) (respectingPrices R) := fun η hη =>
    ⟨sub_self _, fun a b x price => by
      simpa [T, sub_add_eq_add_sub] using hη.2 _ _ x (h.add_right price e)⟩
  -- These maps commute, as `η` does not see the order of two summands.
  have comm (d e) : ∀ η ∈ respectingPrices R, T d (T e η) = T e (T d η) := fun η hη => by
    have le (a d e) : η (a + e + d) ≤ η (a + d + e) := by
      simpa using hη.2 _ _ 0 (h.add_right_comm a d e)
    simp [T, (le _ d e).antisymm (le _ e d)]
  obtain ⟨η, hη, fixed⟩ := h.isCompact_respectingPrices.exists_forall_apply_eq_of_commute
    convex_respectingPrices h.respectingPrices_nonempty T maps comm
  -- A common fixed point is additive.
  refine ⟨η, hη, fun a b => ?_⟩
  have increment : η (a + b) - η (0 + b) = η a := congrFun (fixed b) a
  linarith [hη.2 _ _ _ (h.zero_add b).1, hη.2 _ _ _ (h.zero_add b).2]

end IsPriceList

end

/- Original module Lib.Analysis.Normed.Auerbach -/
@[expose] public section

/-!
# Auerbach's lemma

A finite-dimensional real or complex normed space has a basis in the unit ball in which all points
of the ball have coordinates of modulus at most one (`Module.exists_basis_norm_repr_le`). Any family
in the ball whose determinant has the largest modulus will do, by Cramer's rule. This compares a
norm with the largest coordinate (`Seminorm.exists_linearEquiv_mem_Icc`), for instance in
`Lib.Hermitian.BoundedDomain.Holomorphic`. The same argument gives interpolation nodes for a space
of bounded functions (`LinearMap.exists_lagrange_basis`). The file ends with a bound of a norm by a
quadratic form (`exists_sq_norm_le_mul_apply`).

Reference: Auerbach, thesis, Lwów, 1930; Banach, Théorie des opérations linéaires, 1932, Remarks to
ch. VII.
-/

open Module Set

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Auerbach's lemma.** A real or complex normed space of dimension `n` has a basis of vectors of
norm at most one in which every coordinate of every vector `x` has modulus at most `‖x‖`. -/
theorem Module.exists_basis_norm_repr_le {n : ℕ} (finrank_eq : finrank 𝕜 E = n) :
    ∃ b : Basis (Fin n) 𝕜 E, (∀ i, ‖b i‖ ≤ 1) ∧ ∀ x i, ‖b.repr x i‖ ≤ ‖x‖ := by
  -- Take a family `b` in the unit ball whose determinant in some basis `e` is largest.
  have := FiniteDimensional.proper_rclike 𝕜 E
  let e := finBasisOfFinrankEq 𝕜 E finrank_eq
  have continuous : Continuous (‖e.det ·‖) := e.continuous_toMatrix.matrix_det.norm
  obtain ⟨x, hx, largest⟩ := (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).exists_isMaxOn
    ⟨0, by simp⟩ continuous.continuousOn
  -- It is not zero, as the unit vectors along `e` have a nonzero determinant.
  have pos : 0 < ‖e.det x‖ := (largest fun i _ ↦ mem_closedBall_zero_iff.2
    (norm_smul_inv_norm (𝕜 := 𝕜) (e.ne_zero i)).le).trans_lt' <| by
      simp [e.det.map_smul_univ, e.det_self, Finset.prod_pos, e.ne_zero]
  obtain ⟨b, rfl⟩ := e.exists_coe_eq (norm_pos_iff.1 pos).isUnit
  -- Putting a vector of the ball in the place of `b i` multiplies the determinant by its
  -- coordinate.
  have small (i) (y) (hy : y ∈ Metric.closedBall 0 1) : ‖b.coord i y‖ ≤ 1 := by
    simpa [e.det_update, pos] using largest ((update_mem_pi_iff_of_mem hx).2 fun _ ↦ hy)
  exact ⟨b, by simpa using hx, fun y i ↦ by
    simpa using (b.coord i).bound_of_ball_bound' one_pos 1 (small i) y⟩

/-- A function that is bounded above on `s`, and positive at some point of `s`, exceeds half of its
supremum somewhere on `s`. -/
theorem Real.exists_forall_lt_two_mul {X : Type*} {f : X → ℝ} {s : Set X}
    (bounded : ∃ C, ∀ x ∈ s, f x ≤ C) {a} (ha : a ∈ s) (pos : 0 < f a) :
    ∃ x ∈ s, ∀ y ∈ s, f y < 2 * f x := by
  -- The supremum `M` is positive, so some value exceeds `M / 2`.
  obtain ⟨M, sup⟩ := Real.exists_isLUB (.image f ⟨a, ha⟩) (bounded.imp fun _ ↦ forall_mem_image.2)
  have half_lt : M / 2 < M := half_lt_self (pos.trans_le (sup.1 ⟨a, ha, rfl⟩))
  obtain ⟨_, ⟨x, hx, rfl⟩, large : M / 2 < f x, -⟩ := sup.exists_between half_lt
  exact ⟨x, hx, fun y hy ↦ by linarith [sup.1 ⟨y, hy, rfl⟩]⟩

/-- **Lagrange interpolation at approximate Fekete points.** Let `S` embed the finite-dimensional
space `V` into the bounded functions on `X`. Then `V` has a basis `ℓ j` of modulus less than two,
and there are points `p j` such that `ℓ j` is `1` at `p j` and `0` at the other points. -/
theorem LinearMap.exists_lagrange_basis {X V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] {S : V →ₗ[𝕜] X → 𝕜} (injective : Function.Injective S)
    (bounded : ∀ f, ∃ C, ∀ x, ‖S f x‖ ≤ C) :
    ∃ (p : Fin (finrank 𝕜 V) → X) (ℓ : Basis (Fin (finrank 𝕜 V)) 𝕜 V),
      (∀ i j, S (ℓ j) (p i) = if i = j then 1 else 0) ∧ ∀ j x, ‖S (ℓ j) x‖ < 2 := by
  -- Let the rows of `A` be the functions of a basis `e`. Its maximal minors are bounded and not all
  -- zero. Take points `p` whose minor exceeds half of the supremum.
  let e := finBasis 𝕜 V
  let A := Matrix.of (S ∘ e)
  obtain ⟨p₀, ne : A.maximalMinor p₀ ≠ 0⟩ := linearIndependent_iff_exists_det_ne_zero.1
    (e.linearIndependent.map' S (ker_eq_bot.2 injective))
  choose C le_C using fun j ↦ bounded (e j)
  obtain ⟨M, le_M⟩ := Finite.exists_le C
  have minor_le : ∃ B, ∀ p ∈ univ, ‖A.maximalMinor p‖ ≤ B := ⟨_, fun p _ ↦ Matrix.det_le
    (abv := NormedField.toAbsoluteValue 𝕜) fun i j ↦ (le_C i (p j)).trans (le_M i)⟩
  obtain ⟨p, -, half : ∀ q ∈ univ, ‖A.maximalMinor q‖ < 2 * ‖A.maximalMinor p‖⟩ :=
    Real.exists_forall_lt_two_mul minor_le (mem_univ p₀) (norm_pos_iff.2 ne)
  have pos : 0 < ‖A.maximalMinor p‖ := by linarith [half p trivial]
  -- Take the echelon basis at these points.
  obtain ⟨ℓ, dual, value⟩ :=
    e.exists_echelon_of_maximalMinor_ne_zero S (norm_pos_iff.1 pos) fun _ ↦ rfl
  refine ⟨p, ℓ, fun i j ↦ ?_, fun j x ↦ ?_⟩
  · simpa only [eq_comm (a := i)] using dual j i
  · -- By Cramer's rule the values are ratios of minors.
    rw [value, A.inv_submatrix_mul_apply, norm_div, div_lt_iff₀ pos]
    exact half _ trivial

/-- Let `p` be a norm on a space of dimension `n`, given as a seminorm that vanishes only at zero.
In suitable coordinates `v` it lies between `max |v i|` and `n max |v i|`. -/
theorem Seminorm.exists_linearEquiv_mem_Icc {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] (p : Seminorm 𝕜 E) (definite : ∀ x, p x = 0 → x = 0) {n : ℕ}
    (finrank_eq : finrank 𝕜 E = n) :
    ∃ e : (Fin n → 𝕜) ≃ₗ[𝕜] E, ∀ v, p (e v) ∈ Icc ‖v‖ (n * ‖v‖) := by
  -- Take an Auerbach basis `b` for the norm `p`.
  let : NormedAddCommGroup E := AddGroupNorm.toNormedAddCommGroup ⟨p.toAddGroupSeminorm, definite⟩
  let : NormedSpace 𝕜 E := ⟨fun c x ↦ (map_smul_eq_mul p c x).le⟩
  obtain ⟨b, norm_le, repr_le⟩ := Module.exists_basis_norm_repr_le finrank_eq
  have lower (x) : ‖b.equivFun x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (repr_le x)
  have upper (x) : ‖x‖ ≤ n * ‖b.equivFun x‖ := by
    simpa using norm_sum_le_of_le .univ fun i _ ↦ show ‖b.equivFun x i • b i‖ ≤ ‖b.equivFun x‖ by
      grw [norm_smul, norm_le_pi_norm _ i, norm_le, mul_one]
  exact ⟨b.equivFun.symm, b.equivFun.surjective.forall.2 fun x ↦ by simpa using! ⟨lower x, upper x⟩⟩

open scoped NNReal in
/-- A real space of finite dimension has a linear isomorphism `J` onto its dual with
`‖d‖² ≤ c * J d d` for a constant `c` and all `d`. Any inner product gives one. -/
theorem exists_sq_norm_le_mul_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (J : E ≃L[ℝ] (E →L[ℝ] ℝ)) (c : ℝ≥0), ∀ d, ‖d‖ ^ 2 ≤ c * J d d := by
  -- In euclidean coordinates `e` put `J d d' = ⟪e d, e d'⟫`, and square `‖d‖ ≤ ‖e⁻¹‖ ‖e d‖`.
  let e := toEuclidean (E := E)
  refine ⟨e.trans ((InnerProductSpace.toDual ℝ _).toContinuousLinearEquiv.trans
    (e.symm.arrowCongr (.refl ..))), ‖e.symm.toContinuousLinearMap‖₊ ^ 2, fun d ↦ ?_⟩
  simpa [← mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (e.symm.toContinuousLinearMap.le_opNorm (e d)) 2

end

/- Original module Lib.Analysis.RealVariable.Supergradient -/
@[expose] public section

/-!
# A function is the integral of its supergradients

This file proves a form of the fundamental theorem of calculus that assumes no derivative. A number
`g s` is a *supergradient* on `[a, ∞)` of a real function `φ` at `s` if `φ t - φ s ≤ (t - s) g s`
for all `t ≥ a`, on both sides of `s`. If this holds at all points `s ≥ a`, then `φ b - φ a` is the
integral of `g` over `[a, b]` (`integral_supergradient`). Indeed `φ` is Lipschitz on `[a, b]`, so
the integral of its derivative, and this is `g` wherever it exists. `New.ModP.Family.Steps` derives
a layer cake formula from the theorem, and `Lib.Convex.Alexandrov` integrates subgradients along
segments.

Reference: Rockafellar, Convex Analysis, 1970.
-/

open Set

/-- Let `g s` be a supergradient of `φ` on `[a, ∞)` at each point `s ≥ a`. Then `g` is integrable on
`[a, b]`, and its integral is `φ b - φ a`. -/
theorem integral_supergradient {φ g : ℝ → ℝ} {a b : ℝ} (le : a ≤ b)
    (support : ∀ s ≥ a, ∀ t ≥ a, φ t - φ s ≤ (t - s) * g s) :
    IntervalIntegrable g MeasureTheory.volume a b ∧ ∫ t in a..b, g t = φ b - φ a := by
  -- Add the inequalities at two points: `g` is weakly decreasing.
  have anti : AntitoneOn g (Icc a b) := antitoneOn_iff_forall_lt.2 fun s hs t ht lt =>
    le_of_mul_le_mul_left (by linarith [support s hs.1 t ht.1, support t ht.1 s hs.1])
      (sub_pos.2 lt)
  refine ⟨(anti.mono (uIcc_of_le le).le).intervalIntegrable, ?_⟩
  -- The function `φ` is Lipschitz on `[a, b]`, where `g` is bounded. So it is the integral of its
  -- derivative, which exists almost everywhere.
  have lipschitz : LipschitzOnWith _ φ (Icc a b) :=
    .of_le_add_mul' (max |g b| |g a|) fun t ht s hs => by
      grw [← sub_le_iff_le_add', support s hs.1 t ht.1, le_abs_self (_ * _), abs_mul,
        abs_le_max_abs_abs (anti hs ⟨le, le_rfl⟩ hs.2) (anti ⟨le_rfl, le⟩ hs hs.1), mul_comm,
        Real.dist_eq]
  have continuous : AbsolutelyContinuousOnInterval φ a b :=
    (lipschitz.mono (uIcc_of_le le).le).absolutelyContinuousOnInterval
  rw [← continuous.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [continuous.ae_differentiableAt] with s differentiable hs
  -- The derivative at `s` is `g s`, since `φ t - t g s` has a local maximum there.
  have lt : a < s := ((uIoc_of_le le).le hs).1
  have max : IsLocalMax (fun t => φ t - t * g s) s := by
    filter_upwards [Ici_mem_nhds lt] with t ht
    linarith [support s lt.le t ht]
  have slope : HasDerivAt (fun t => φ t - t * g s) (deriv φ s - g s) s :=
    (differentiable (uIoc_subset_uIcc hs)).hasDerivAt.sub (hasDerivAt_mul_const _)
  exact (sub_eq_zero.1 (max.hasDerivAt_eq_zero slope)).symm

end

/- Original module Lib.Convex.Alexandrov -/
@[expose] public section

/-!
# Alexandrov's theorem

This file proves that a convex function is twice differentiable almost everywhere. Let `E` be a real
normed space of finite dimension with a Haar measure, and `f : E → ℝ` a convex function. A
*subgradient* of `f` at `z` is a linear form `g` with `f z + g (x - z) ≤ f x` for all `x`. At almost
every `z` there are a subgradient `g` and a bilinear form `A` with
`f (z + d) = f z + g d + A d d / 2 + o(‖d‖²)` (`ConvexOn.ae_exists_isLittleO`).

For the proof choose a subgradient `p x` at each point `x`. The map `p` from `E` to its dual is
monotone: `(p x - p y) (x - y) ≥ 0`. So `J + p`, with `J` an inner product, has a Lipschitz left
inverse. Sard's theorem for Lipschitz maps, applied to this inverse, shows that `p` is
differentiable at almost every point where it is continuous; and `p` is continuous wherever `f` is
differentiable. The expansion of `f` follows by integrating that of `p` along segments. The theorem
is applied in `Lib.Complex.Plurisubharmonic.Semiconvex`, and to norms on the plane in
`Lib.Convex.SecondOrder`.
-/

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {p : E → E →L[ℝ] ℝ}
  {z : E}

/-! ### Subgradients -/

section Subgradient

variable (hp : ∀ x y, f x + p x (y - x) ≤ f y)
include hp

/-- Let `f` be a continuous function on a space of finite dimension, and `p x` a subgradient of `f`
at each point `x`. Then `p` is continuous at every point where `f` is differentiable. -/
theorem DifferentiableAt.continuousAt_subgradient [FiniteDimensional ℝ E] (hf : Continuous f)
    (hz : DifferentiableAt ℝ f z) : ContinuousAt p z := by
  -- If `b` exceeds the derivative `D v`, it exceeds a difference quotient at `z`, hence at the
  -- points `x` near `z`, and this quotient is at least `p x v`.
  let D := fderiv ℝ f z
  have upper (v b) (lt : D v < b) : ∀ᶠ x in 𝓝 z, p x v < b := by
    obtain ⟨t, quotient : t⁻¹ * (f (z + t • v) - f z) < b, ht : 0 < t⟩ :=
      (((hz.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.eventually_lt_const lt).and
        self_mem_nhdsWithin).exists
    filter_upwards [ContinuousAt.eventually_lt (f := fun x ↦ t⁻¹ * (f (x + t • v) - f x))
      (by fun_prop) continuousAt_const quotient] with x quotient
    have le : p x v ≤ t⁻¹ * (f (x + t • v) - f x) := by
      simpa [le_inv_mul_iff₀ ht, le_sub_iff_add_le'] using hp x (x + t • v)
    exact le.trans_lt quotient
  -- Apply this to `v` and `-v`.
  have tendsto (v) : Tendsto (p · v) (𝓝 z) (𝓝 (D v)) :=
    tendsto_order.2 ⟨fun b lt ↦ by simpa using upper (-v) (-b) (by simpa), upper v⟩
  exact continuousAt_clm_apply.2 fun v ↦ continuousAt_of_tendsto_nhds (tendsto v)

/-- Let `p x` be a subgradient of `f` at each point `x`. Then `t ↦ p (z + t • d) d` is integrable on
`[0, 1]`, and its integral is the increment `f (z + d) - f z`. -/
theorem integral_subgradient (z d : E) :
    IntervalIntegrable (fun t : ℝ ↦ p (z + t • d) d) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, p (z + t • d) d = f (z + d) - f z := by
  -- Along the line, `S` is a supergradient of the concave function `g`.
  let g (t : ℝ) := -f (z + t • d)
  let S (t : ℝ) := -p (z + t • d) d
  have support (s t) : g t - g s ≤ (t - s) * S s := by
    simpa [g, S, ← sub_smul, add_comm] using hp (z + s • d) (z + t • d)
  simpa [g, S, intervalIntegrable_iff, neg_add_eq_sub, neg_eq_iff_eq_neg] using
    integral_supergradient zero_le_one fun s _ t _ ↦ support s t

/-- Let `p x` be a subgradient of `f` at each point `x`. If `p` has the derivative `A` at `z`, then
`f (z + d) = f z + p z d + A d d / 2 + o(‖d‖²)` as `d → 0`. -/
theorem HasFDerivAt.isLittleO_of_subgradient {A : E →L[ℝ] E →L[ℝ] ℝ} (hA : HasFDerivAt p A z) :
    (fun d ↦ f (z + d) - (f z + p z d + A d d / 2)) =o[𝓝 0] (‖·‖ ^ 2) := by
  -- Integrate the expansion of `p` along the segment from `z` to `z + d`.
  refine .of_bound fun ε hε ↦ ?_
  obtain ⟨r, hr, near : ∀ d ∈ ball 0 r, ‖p (z + d) - p z - A d‖ ≤ ε * ‖d‖⟩ :=
    eventually_nhds_iff_ball.1 ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hA).def hε)
  filter_upwards [ball_mem_nhds 0 hr] with d hd
  obtain ⟨integrable, increment⟩ := integral_subgradient hp z d
  have polynomial : ∫ t in (0 : ℝ)..1, p z d + t * A d d = p z d + A d d / 2 := by
    simp [div_eq_inv_mul]
  calc _ = ‖∫ t in (0 : ℝ)..1, p (z + t • d) d - (p z d + t * A d d)‖ := by
        rw [intervalIntegral.integral_sub integrable (by simp), increment, polynomial, sub_sub,
          add_assoc]
    _ = ‖∫ t in (0 : ℝ)..1, (p (z + t • d) - p z - A (t • d)) d‖ := by simp [sub_sub]
    _ ≤ ε * ‖d‖ * ‖d‖ * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        replace ht : t ∈ Icc (0 : ℝ) 1 := by simpa using uIoc_subset_uIcc ht
        grw [ContinuousLinearMap.le_opNorm,
          near _ ((convex_ball ..).smul_mem_of_zero_mem (mem_ball_self hr) hd ht),
          norm_smul_of_nonneg ht.1, ht.2, one_mul]
    _ = _ := by simp [sq, mul_assoc]

end Subgradient

variable [FiniteDimensional ℝ E]

/-- A convex function `f` on a space of finite dimension has a subgradient at each point `z`: a
linear form `g` with `f z + g (x - z) ≤ f x` for all `x`. -/
theorem ConvexOn.exists_subgradient (hf : ConvexOn ℝ univ f) (z : E) :
    ∃ g : E →L[ℝ] ℝ, ∀ x, f z + g (x - z) ≤ f x := by
  -- Separate the point of the graph from the open epigraph by a functional `g x + c t`.
  have isOpen : IsOpen {a : E × ℝ | a.1 ∈ univ ∧ f a.1 < a.2} := by
    simpa using isOpen_lt hf.locallyLipschitz.continuous.fst' continuous_snd
  obtain ⟨ℓ, lt⟩ :=
    geometric_hahn_banach_point_open hf.convex_strict_epigraph isOpen (x := (z, f z)) (by simp)
  obtain ⟨⟨g, c⟩, rfl⟩ := (ContinuousLinearMap.coprodEquiv (S := ℝ)).surjective ℓ
  have linear (t) : c t = t * c 1 := by simpa using c.map_smul t 1
  have above (x t) (ht : f x < t) : g z + f z * c 1 < g x + t * c 1 := by
    simpa [← linear] using lt (x, t) ⟨trivial, ht⟩
  have pos : 0 < c 1 := by simpa [add_mul] using above z _ (lt_add_one _)
  -- Divide by the slope `c 1` and let `t` decrease to `f x`.
  refine ⟨-(c 1)⁻¹ • g, fun x ↦ le_of_forall_gt fun t ht ↦ ?_⟩
  simp [field]
  linarith [above x t ht]

/-! ### Differentiability almost everywhere -/

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Rademacher's theorem.** A locally Lipschitz real function on a space of finite dimension is
differentiable almost everywhere. -/
theorem LocallyLipschitz.ae_differentiableAt (hf : LocallyLipschitz f) :
    ∀ᵐ z ∂μ, DifferentiableAt ℝ f z := by
  -- On each ball of radius `k` the function is Lipschitz.
  choose K lipschitz using fun k : ℕ ↦
    hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 k)
  filter_upwards [ae_all_iff.2 fun k ↦ (lipschitz k).ae_differentiableWithinAt_of_mem] with z within
  obtain ⟨k, lt⟩ := exists_nat_gt (dist z 0)
  exact (within k lt.le).differentiableAt (closedBall_mem_nhds_of_mem lt)

/-- **Sard's theorem for Lipschitz maps.** Let `G : E → E` be Lipschitz. For almost every `z` the
map `G` has an invertible derivative at each preimage of `z`. -/
theorem LipschitzWith.ae_forall_exists_hasFDerivAt {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) :
    ∀ᵐ z ∂μ, ∀ y, G y = z → ∃ B : E ≃L[ℝ] E, HasFDerivAt G (B : E →L[ℝ] E) y := by
  -- We may take the Hausdorff measure `ν` for `μ`.
  let ν : Measure E := μH[Module.finrank ℝ E]
  refine (μ.absolutelyContinuous_isAddHaarMeasure ν).ae_le ?_
  -- The complement of the set `D` where `G` has a derivative is null by Rademacher's theorem, and
  -- so is its image. The critical values of `G` form a null set by Sard's theorem.
  let D := {y | DifferentiableAt ℝ G y}
  have rademacher : ν (G '' Dᶜ) = 0 := by
    grw [← nonpos_iff_eq_zero, hG.hausdorffMeasure_image_le (by positivity),
      mem_ae_iff.1 hG.ae_differentiableAt, mul_zero]
  have sard : ν (G '' {y ∈ D | (fderiv ℝ G y).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero ν
      (fun y hy ↦ hy.1.hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ hy.2
  filter_upwards [compl_mem_ae_iff.2 rademacher, compl_mem_ae_iff.2 sard] with z smooth regular y eq
  obtain ⟨mem, ne⟩ : y ∈ D ∧ (fderiv ℝ G y).det ≠ 0 := by grind
  exact ⟨(fderiv ℝ G y).toContinuousLinearEquivOfDetNeZero ne, mem.hasFDerivAt⟩

/-- A map `Y : E → E` with `‖x - y‖ ≤ L * ‖Y x - Y y‖` for all `x`, `y` is differentiable at almost
every point where it is continuous. -/
theorem AntilipschitzWith.ae_differentiableAt {Y : E → E} {L : ℝ≥0} (hY : AntilipschitzWith L Y) :
    ∀ᵐ z ∂μ, ContinuousAt Y z → DifferentiableAt ℝ Y z := by
  -- A left inverse is Lipschitz on the range of `Y`. Extend it from there to a Lipschitz map `G`.
  obtain ⟨G₀, inverse⟩ := hY.injective.hasLeftInverse
  have lipschitz : LipschitzOnWith L G₀ (range Y) := by simpa [LipschitzOnWith, inverse _]
  obtain ⟨G, hG, eq⟩ := lipschitz.extend_finite_dimension
  replace inverse (z) : G (Y z) = z := (eq (mem_range_self z)).symm.trans (inverse z)
  -- For almost every `z` the map `G` has an invertible derivative at `Y z`.
  filter_upwards [hG.ae_forall_exists_hasFDerivAt μ] with z sard hz
  obtain ⟨B, hB⟩ := sard (Y z) (inverse z)
  exact (hB.of_local_left_inverse hz (.of_forall inverse)).differentiableAt

/-- **A form of Mignot's theorem.** A map `p` from `E` to its dual that is monotone,
`(p x - p y) (x - y) ≥ 0` for all `x`, `y`, is differentiable at almost every point where it is
continuous. Classically, `p` is also continuous almost everywhere. -/
theorem ae_differentiableAt_of_monotone (monotone : ∀ x y, 0 ≤ (p x - p y) (x - y)) :
    ∀ᵐ z ∂μ, ContinuousAt p z → DifferentiableAt ℝ p z := by
  -- Minty's map `Y = J + p` is antilipschitz.
  obtain ⟨J, c, coercive : ∀ d, ‖d‖ ^ 2 ≤ c * J d d⟩ := exists_sq_norm_le_mul_apply E
  let Y (x) := J x + p x
  have expands : AntilipschitzWith c Y := .of_le_mul_dist fun x y ↦ by
    have le := calc ‖x - y‖ * ‖x - y‖
      _ ≤ c * (J (x - y) (x - y) + (p x - p y) (x - y)) := by
        grw [← sq, coercive, ← monotone, add_zero]
      _ = c * (Y x - Y y) (x - y) := by simp [Y, add_sub_add_comm]
      _ ≤ c * ‖Y x - Y y‖ * ‖x - y‖ := by
        grw [mul_assoc, ← ContinuousLinearMap.le_opNorm, ← Real.le_norm_self]
    obtain rfl | ne := eq_or_ne x y
    · simp
    · simpa [dist_eq_norm, sub_eq_zero, ne] using le
  filter_upwards [(J.symm.antilipschitzWith.comp expands).ae_differentiableAt μ] with z hY hz
  simpa [Y] using (J.symm.comp_differentiableAt_iff.1 (hY (by fun_prop))).fun_sub J.differentiableAt

/-- **Alexandrov's theorem.** Let `f` be convex on a space of finite dimension. At almost every `z`
there are a subgradient `g` and a bilinear form `A` such that
`f (z + d) = f z + g d + A d d / 2 + o(‖d‖²)` as `d → 0`. -/
theorem ConvexOn.ae_exists_isLittleO (hf : ConvexOn ℝ univ f) :
    ∀ᵐ z ∂μ, ∃ (g : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ), (∀ x, f z + g (x - z) ≤ f x) ∧
      (fun d ↦ f (z + d) - (f z + g d + A d d / 2)) =o[𝓝 0] (‖·‖ ^ 2) := by
  -- The subgradients `p` are monotone, and continuous where `f` is differentiable.
  choose p hp using hf.exists_subgradient
  have monotone (x y) : 0 ≤ (p x - p y) (x - y) := by
    simp only [sub_apply, map_sub] at hp ⊢
    linarith [hp x y, hp y x]
  have continuous := hf.locallyLipschitz.continuous
  filter_upwards [ae_differentiableAt_of_monotone μ monotone,
    hf.locallyLipschitz.ae_differentiableAt μ] with z slope differentiable
  have hz : DifferentiableAt ℝ p z := slope (differentiable.continuousAt_subgradient hp continuous)
  exact ⟨p z, _, hp z, hz.hasFDerivAt.isLittleO_of_subgradient hp⟩


end

/- Original module Lib.Convex.SecondOrder -/
@[expose] public section

/-!
# Expansions of plane norms

This file describes a norm `ν` on the plane as seen from far away in a suitable direction.

By Alexandrov's theorem a norm on `ℝ × ℝ` has an expansion of the second order at almost every
point `z`. By homogeneity it follows that `ν (w + y z) = g (w + y z) + B w w / (2 y) + o(1 / y)` as
`y → ∞`, with a linear form `g ≤ ν` that agrees with `ν` at `z`
(`Seminorm.ae_exists_tendsto_mul_sub`). For one such point `u`, scaled to norm `1`, and a vector `e`
tangent to the unit circle at `u`, the norm of `x e + y u` is `y + κ x ^ 2 / y + o(1 / y)`
(`Seminorm.exists_tendsto_mul_sub`). To the first order, from far away in such a direction a finite
set looks like a part of one line (`Seminorm.exists_nearly_straight_paths`). These are used in
`New.Model.Geodesic.NormedPlane.Minimal` and `New.Model.Geodesic.ValuedPoints.Segments`.
-/

open Filter Topology Set MeasureTheory

variable (ν : Seminorm ℝ (ℝ × ℝ))

/-- For a seminorm `ν` on the plane and almost every `z` there are a linear form `g ≤ ν` with
`g z = ν z` and a bilinear form `B` such that, for each `w`, the norm of `w + y z` is
`g (w + y z) + B w w / (2 y) + o(1 / y)` as `y → ∞`. -/
theorem Seminorm.ae_exists_tendsto_mul_sub :
    ∀ᵐ z, ∃ (g : ℝ × ℝ →L[ℝ] ℝ) (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ), g z = ν z ∧ (∀ x, g x ≤ ν x) ∧
      ∀ w, Tendsto (fun y : ℝ => y * (ν (w + y • z) - g (w + y • z))) atTop (𝓝 (B w w / 2)) := by
  -- By Alexandrov's theorem `ν (z + d) = ν z + g d + B d d / 2 + o(‖d‖ ^ 2)`, where `g` is a
  -- subgradient. Put `d = y⁻¹ w` and multiply by `y ^ 2`.
  filter_upwards [ν.convexOn.ae_exists_isLittleO volume] with z ⟨g, B, support, expansion⟩
  have norming : g z = ν z := le_antisymm
    (by simpa using (support (z + z)).trans (map_add_le_add ..)) (by simpa using support 0)
  refine ⟨g, B, norming, by simpa [norming] using support, fun w => ?_⟩
  let d (y : ℝ) := y⁻¹ • w
  have small : Tendsto d atTop (𝓝 0) := tendsto_inv_atTop_zero.zero_smul_const w
  have error : (fun y => ν (z + d y) - (ν z + g (d y) + B (d y) (d y) / 2)) =o[atTop] (·⁻¹ ^ 2) :=
    (expansion.comp_tendsto small).trans_isBigO
      (.of_bound (‖w‖ ^ 2) (by simp [d, norm_smul, mul_pow, mul_comm]))
  refine tendsto_sub_nhds_zero_iff.1 (error.tendsto_div_nhds_zero.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with y hy
  have scaled : ν (w + y • z) = y * ν (z + d y) := by
    simpa [d, hy.ne', abs_of_pos hy, add_comm] using map_smul_eq_mul ν y (z + d y)
  simp [scaled, d, norming, field]
  ring

/-- For a norm `ν` on the plane there are independent vectors `e`, `u` and a constant `κ` such that
`u` is a unit vector and, for each `x`, the norm of `x e + y u` is `y + κ x ^ 2 / y + o(1 / y)` as
`y → ∞`. So `κ` measures the curvature of the unit circle at `u`, where `e` is tangent to it. For
the Euclidean norm and an orthonormal basis, `κ = 1 / 2`. -/
theorem Seminorm.exists_tendsto_mul_sub (pos : ∀ p ≠ 0, 0 < ν p) :
    ∃ (e u : ℝ × ℝ) (κ : ℝ), LinearIndependent ℝ ![e, u] ∧ ν u = 1 ∧
      ∀ x, Tendsto (fun y => y * (ν (x • e + y • u) - y)) atTop (𝓝 (κ * x ^ 2)) := by
  -- Take a point `z ≠ 0` with `ν (w + y z) = g (w + y z) + B w w / (2 y) + o(1 / y)`.
  obtain ⟨z, ⟨g, B, norming, -, limit⟩, ne⟩ :=
    (ν.ae_exists_tendsto_mul_sub.and (volume.ae_ne 0)).exists
  set m := ν z
  have hm : 0 < m := pos z ne
  -- The two vectors are some `e` in the kernel of `g` and `z / m`.
  obtain ⟨e, he : g e = 0, e_ne⟩ := (Submodule.ne_bot_iff _).1
    (g.toLinearMap.ker_ne_bot_of_finrank_lt (by simp))
  have independent : LinearIndependent ℝ ![e, m⁻¹ • z] :=
    (LinearIndependent.pair_iff' e_ne).2 fun a eq => by
      simpa [he, norming, hm.ne'] using congrArg g eq
  refine ⟨_, _, m * (B e e / 2), independent, by simp [map_smul_eq_mul, m, hm.ne'], fun x => ?_⟩
  -- Read the expansion for `w = x e` at `y / m`.
  convert ((limit (x • e)).comp (tendsto_id.atTop_div_const hm)).const_mul m using 2 with y
  · simp [he, norming, smul_smul, div_eq_mul_inv]
    field
  · simp
    ring

/-- Seen from far away in a suitable direction near `v`, finitely many points `x` of the plane lie
on one line in the direction `v`: there are points `e` and `e'` such that each broken path through
`e`, `x`, `x + v`, `e'` is at most `η` longer than the segment from `e` to `e'`. -/
theorem Seminorm.exists_nearly_straight_paths (v : ℝ × ℝ) {X : Set (ℝ × ℝ)} (hX : X.Finite)
    {η : ℝ} (pos : 0 < η) :
    ∃ e e', ∀ x ∈ X, ν (x - e) + ν v + ν (e' - (x + v)) ≤ ν (e' - e) + η := by
  -- Take `u` near `v` and `g ≤ ν` with `g u = ν u` and `ν (w + M u) = g (w + M u) + o(1)`.
  have isOpen : IsOpen {u | ν (u - v) < η / 2} :=
    isOpen_lt (ν.convexOn.locallyLipschitz.continuous.comp (by fun_prop)) continuous_const
  obtain ⟨u, ⟨g, B, norming, le, limit⟩, near : ν (u - v) < η / 2⟩ :=
    (volume.dense_of_ae ν.ae_exists_tendsto_mul_sub).exists_mem_open isOpen ⟨v, by simpa⟩
  have linear (w) : Tendsto (fun M : ℝ => ν (w + M • u) - g (w + M • u)) atTop (𝓝 0) :=
    ((limit w).div_atTop tendsto_id).congr'
      ((eventually_ne_atTop 0).mono fun _ => mul_div_cancel_left₀ _)
  -- Since `u` is near `v`, the form `g` nearly gives the length of `v`.
  have gap : ν v - g v < η := by linarith [le_map_add_map_sub' ν v u, le (u - v), g.map_sub u v]
  -- The ends are `- M u` and `M u` for large `M`. The first and last steps of a path have nearly
  -- the lengths that `g` gives, and the values of `g` on the three steps add up to `g (2 M u)`.
  have straight (x) (_ : x ∈ X) : ∀ᶠ M : ℝ in atTop,
      ν (x + M • u) + ν v + ν (-(x + v) + M • u) ≤ ν (M • u + M • u) + η := by
    filter_upwards [((linear x).add (linear (-(x + v)))).eventually_lt_const
      (show _ < η - (ν v - g v) by linarith)] with M far
    have segment : g (M • u + M • u) ≤ ν (M • u + M • u) := le _
    simp only [map_add, map_neg] at far segment
    linarith
  obtain ⟨M, far⟩ := (hX.eventually_all.2 straight).exists
  exact ⟨-(M • u), M • u, by simpa only [sub_neg_eq_add, neg_add_eq_sub] using far⟩

end

/- Original module New.Model.Geodesic.ValuedPoints.AdelicLogBounds -/
@[expose] public section

/-!
# Adelic log bounds of tensors

This file is Liouville's argument for tensors, for step 2: bounds at finitely many places give a
global bound. `𝓞 K` is the ring of integers of a number field, with the house `‖·‖` and the
trivial absolute value. The mass of a tensor or linear form is the sum of the houses of its
coefficients (`mass`). A pair `(a, x)` proposes the bound `F a ≤ exp x` for a functional
`F`; `+` is the Kronecker product. `ImagesInHull δ e (a, x) B` says that each image `S` of `a` under
0-1 matrices is dominated by at most `exp e` images `R j` of members `(b j, y j)` of `B`:
`|φ S| exp (-x) ≤ exp e * ‖φ‖ ^ δ * max |φ (R j)| exp (-y j)` for all linear forms `φ`, where
`‖φ‖ = exp c ≥ 1` bounds the mass. Over `𝓞 K` this means that `φ S = 0` if `φ (R j) = 0` for all `j`
with `y j ≤ x + e + δ c`. The relation `IsAsympRestriction δ` asks this of the `k`-th powers, with
any exponent above `δ` and a loss `o(k)`, and `(a, x) ≼ B` is the case `δ = 0`.

Take valued points `i`, weights `w i` of sum one and `λ` with `0 ≤ ∑ w i log |z|_i + λ log ‖z‖`
for `z ≠ 0` (`WeightedValuedPoints`). If `(a, u i) ≼ B` at each `i` and `a` has mass at most
`exp h`, call `∑ w i u i + λ h` an adelic log bound. Main result
(`isAsympRestriction_massCoeff_of_adelicLogBounds`): over `𝓞 K` these follow from `B` as in `≼`, but
with the exponent `λ`. Let `φ` vanish on the `R j` with `y j ≤ t`, and put `z = φ S ∈ 𝓞 K`. Then
`|z|_i ≤ exp (u i + e - t)` and `‖z‖ ≤ exp (c + h)`, so `z = 0` as soon as
`t > ∑ w i u i + λ h + e + λ c` (`imagesInHull_of_forall_valuedPoint`). `Segments` makes the
exponent small by scaling all log bounds down.
-/

open Finset Filter Real NumberField
open scoped Pointwise

namespace Tensor

open TensorClass ValuedPoint

variable {K P W : Type} [Field K] [NumberField K]

variable (K) in
/-- Finitely many valued points of an `𝓞 K`-algebra with weights `w i` of sum one and a number `λ`
such that `∑ w i log |z|_i + λ log ‖z‖ ≥ 0` for `z ≠ 0`: the half of the product formula that
Liouville's inequality uses, with `λ log ‖z‖` in place of the archimedean terms. For `K = ℚ` and one
prime `ℓ` take `|z| = exp (-t ord_ℓ z)` with `t > 0`, the weight one and `λ = t / log ℓ`. For
primes `𝔭` of `K` put `v 𝔭 = log N𝔭 / [K : ℚ]` and `v = ∑ v 𝔭`, and take
`|z| = exp (-t ord_𝔭 z)`, the weights `v 𝔭 / v` and `λ = t / v` (`ofPrimes` in
`Gaussian.ProductFormula.LocalFunctional`). One trivial valued point with `λ = 0` also serves. The
weights add up to one so that a bound valid at all `i` is reproduced up to `λ h`
(`add_massCoeff_mul_mem_adelicLogBounds`); they are nonnegative by the inequality for `z = 1`. -/
structure WeightedValuedPoints where
  /-- The index set of the valued points. -/
  {ι : Type}
  [fintype : Fintype ι]
  /-- The ring on which the absolute values are defined. `Gaussian.ProductFormula.Rank` takes the
  ring of all algebraic integers. -/
  {O' : Type}
  [commRing : CommRing O']
  [algebra : Algebra (𝓞 K) O']
  /-- The valued points. -/
  valuedPoint : ι → ValuedPoint O'
  /-- The weights `w i` of the valued points. -/
  weight : ι → ℝ
  sum_weight : ∑ i, weight i = 1
  /-- The coefficient `λ` of the logarithm of the house or mass, the weight of the archimedean
  places. -/
  massCoeff : ℝ
  /-- The product formula as an inequality, stated for upper bounds `y i` of `log |z|_i` and `h` of
  `log ‖z‖`. -/
  product_formula {z : 𝓞 K} {y : ι → ℝ} {h : ℝ} :
      z ≠ 0 → (∀ i, (valuedPoint i).val (algebraMap (𝓞 K) O' z) ≤ exp (y i)) →
    ‖z‖ ≤ exp h →
    0 ≤ ∑ i, weight i * y i + massCoeff * h

attribute [instance] WeightedValuedPoints.fintype WeightedValuedPoints.commRing
  WeightedValuedPoints.algebra
attribute [simp] WeightedValuedPoints.sum_weight

namespace WeightedValuedPoints

variable {𝒱 : WeightedValuedPoints K} {B : Set (TensorClass (𝓞 K) P × ℝ)} {a : TensorClass (𝓞 K) P}
    {h p : ℝ} {q : TensorClass (𝓞 K) P × ℝ}

variable (𝒱 B) in
/-- Global upper bounds for the log value of a tensor class `a`, put together from local ones as in
the product formula. Let the given bounds `B` imply the bound `u i` for `a` at the valued point `i`,
that is `(a, u i) ≼ B` there, and let `a` have mass at most `exp h`. The set consists of the pairs
`(a, ∑ w i u i + λ h)`. For a scalar `z ≠ 0` and `B = {0}` (the scalar `1` with the bound `0`) one
such number is `∑ w i log |z|_i + λ log ‖z‖ ≥ 0`, if no `|z|_i` is zero. `Geodesic.Main` shows that
these numbers bound the log value of `a` under a suitable functional; see `ObeysLiouville` there for
a matrix of low rank modulo a prime power. -/
def adelicLogBounds : Set (TensorClass (𝓞 K) P × ℝ) := {q | ∃ h, q.1.mass ≤ exp h ∧ ∃ u : _ → ℝ,
  (∀ i, (q.1, u i) ∈ (𝒱.valuedPoint i).localLogBounds B) ∧
    ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h = q.2}

/-- If `(a, p)` is in `B` and `a` has mass at most `exp h`, then `p + λ h` is an adelic log bound of
`a`: take `u i = p` for all `i`, and the weights add up to one. -/
theorem add_massCoeff_mul_mem_adelicLogBounds (ha : (a, p) ∈ B)
    (mass_le : a.mass ≤ exp h) : (a, p + 𝒱.massCoeff * h) ∈ 𝒱.adelicLogBounds B :=
  ⟨h, mass_le, fun _ => p, fun _ => subset_localLogBounds ha, by simp [← sum_mul]⟩

/-- If the scalar `1` with the bound `0` is in `B`, it is an adelic log bound too. -/
theorem zero_mem_adelicLogBounds (zero : 0 ∈ B) : 0 ∈ 𝒱.adelicLogBounds B := by
  simpa using! 𝒱.add_massCoeff_mul_mem_adelicLogBounds (h := 0) zero mass_zero_le

/-- Adelic log bounds add up under the Kronecker product, if the given bounds are multiplied too. -/
theorem add_mem_adelicLogBounds {q' B' C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (hq' : q' ∈ 𝒱.adelicLogBounds B') (subset : B + B' ⊆ C) : q + q' ∈ 𝒱.adelicLogBounds C := by
  obtain ⟨⟨h, mass_le, u, rel, eq⟩, h', mass_le', u', rel', eq'⟩ := And.intro hq hq'
  exact ⟨_, mass_add_le_exp mass_le mass_le', u + u',
    fun i => add_mem_localLogBounds (rel i) (rel' i) subset,
    by simp [← eq, ← eq', mul_add, sum_add_distrib, add_add_add_comm]⟩

/-- If moving the legs along `ρ` maps `B` into `C`, it maps the adelic log bounds under `B` into
those under `C`. -/
theorem push_mem_adelicLogBounds {ρ : P → W} {C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : (.push ρ q.1, q.2) ∈ 𝒱.adelicLogBounds C := by
  obtain ⟨h, mass_le, u, rel, eq⟩ := hq
  refine ⟨h, by rwa [mass_push], u, fun i => ?_, eq⟩
  -- Extension of scalars commutes with moving the legs.
  let v := 𝒱.valuedPoint i
  have lifted (q) (hq : q ∈ B) :
      (.push ρ (q.1.map (algebraMap (𝓞 K) v.Ω)), q.2) ∈ v.boundBaseChange '' C :=
    ⟨_, maps q hq, by simp⟩
  simpa [localLogBounds] using isAsympRestriction_push (rel i) (Set.forall_mem_image.2 lifted)

/-- If `q` follows by asymptotic restriction (`≼`) from the adelic log bounds made from `B`
(`adelicLogBounds`), it follows from those made from a finite part of `B`. -/
theorem exists_finite_of_isAsympRestriction (hq : q ≼ 𝒱.adelicLogBounds B) :
    ∃ Z ⊆ B, Z.Finite ∧ q ≼ 𝒱.adelicLogBounds Z := by
  -- Finitely many bounds `y ∈ Y` are used. Each is made from a log mass `h y` and local bounds
  -- `u y i`, and for each of these a finite part `Z y i` of `B` suffices.
  obtain ⟨Y, adelic, hY, below⟩ := hq.exists_finite
  have := hY.to_subtype
  choose h mass_le u rel eq using fun y : Y => adelic y.2
  choose Z subset finite enough using
    fun y i => Set.exists_subset_image_finite_and.1 (rel y i).exists_finite
  have part (y : Y) : y.1 ∈ 𝒱.adelicLogBounds (⋃ y, ⋃ i, Z y i) := ⟨h y, mass_le y, u y,
    fun i => (enough y i).mono (Set.image_mono (Set.subset_iUnion₂ (s := Z) y i)), eq y⟩
  exact ⟨_, Set.iUnion₂_subset subset, Set.finite_iUnion fun y => Set.finite_iUnion (finite y),
    below.mono fun y hy => part ⟨y, hy⟩⟩

/-- **Liouville's argument for one tensor.** Let the tensor `a` have mass at most `exp h`; the mass
is the sum of the houses of its coefficients, the weights of its samples (`TensorClass.mass`). At
each of the valued points (finite places) `i`, after extension of scalars (`boundBaseChange`), let
the images of `(a, u i)` be dominated by at most `exp e` images of members of `B`, up to the factor
`exp e` and with any exponent `δ` (`ImagesInHull`). Then over `𝓞 K` the same holds with the
log bound `∑ w i u i + λ h`, the exponent `λ` and any loss `e' > e + log #ι`, where `#ι` is the
number of valued points. The exponent and the term `λ h` pay for the house of the value of a form on
an image. For example, over `ℤ` at a prime `ℓ`, with `λ = 1`, let `S = R₀ + ℓ ^ k R₁`, where `R₀`,
`R₁` have the log bounds `0` and `k log ℓ`, so that `u = 0` serves. If a form `φ` vanishes on `R₀`,
then `ℓ ^ k` divides `φ S`, so `φ S = 0` if `φ` and `S` are small. -/
theorem imagesInHull_of_forall_valuedPoint {u : 𝒱.ι → ℝ} {δ e e' : ℝ}
    (mass_le : a.mass ≤ exp h)
    (local_hull : ∀ i, ImagesInHull δ e ((𝒱.valuedPoint i).boundBaseChange (a, u i))
      ((𝒱.valuedPoint i).boundBaseChange '' B)) (lt : log (Fintype.card 𝒱.ι) + e < e') :
    ImagesInHull 𝒱.massCoeff e' (a, ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h) B := by
  -- Take the terms `R i j`, images of members `q i j` of `B`, of all valued points `i` together.
  intro W A _ g τ S hS
  choose J _ q R few mem image bound using
    fun i => exists_images_val_le (local_hull i) hS
  have total : Fintype.card (Σ i, J i) ≤ exp e' := by
    grw [card_sigma_le_exp (le_exp_log _) few, lt]
  refine ⟨Σ i, J i, _, Sigma.uncurry q, Sigma.uncurry R, total, Sigma.forall.2 mem,
    Sigma.forall.2 image, fun φ c hφ => forall_abv_lt_exp_iff.2 fun vanishes => ?_⟩
  -- Let the form `φ` vanish on the terms with log bounds at most `t`. Then `φ S` is small at each
  -- valued point, and so it is zero by the product formula.
  set t := ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h + e' + 𝒱.massCoeff * c
  have local_le (i) : (𝒱.valuedPoint i).val (algebraMap (𝓞 K) _ (φ ⬝ᵥ S)) ≤ exp (u i + e - t) :=
    bound i φ t fun j => vanishes ⟨i, j⟩
  have norm_le : ‖φ ⬝ᵥ S‖ ≤ exp (c + h) := norm_dotProduct_le_exp hφ (by rwa [mass_push]) hS
  by_contra ne
  have nonneg := calc 0
    _ ≤ ∑ i, 𝒱.weight i * (u i + e - t) + 𝒱.massCoeff * (c + h) :=
      𝒱.product_formula ne local_le norm_le
    _ = e - e' := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_weight]
      ring
  linarith [log_natCast_nonneg (Fintype.card 𝒱.ι)]

/-- **Liouville's argument for products.** Let `q` follow (`≼`) from the adelic log bounds made from
`B` (`adelicLogBounds`). Then over `𝓞 K` it is an asymptotic restriction of `B` itself, with the
exponent `λ` (`massCoeff`) in place of zero (`IsAsympRestriction`): a linear form `φ` is allowed a
further factor `‖φ‖ ^ λ`, which is its share in the archimedean term of the product formula. -/
theorem isAsympRestriction_massCoeff_of_adelicLogBounds (hq : q ≼ 𝒱.adelicLogBounds B) :
    IsAsympRestriction 𝒱.massCoeff {q} B := by
  -- It suffices to treat finite sets `Z` of given bounds and `Y` of adelic log bounds.
  obtain ⟨Z, subset, hZ, enough⟩ := exists_finite_of_isAsympRestriction hq
  obtain ⟨Y, adelic, hY, below : q ≼ Y⟩ := enough.exists_finite
  suffices IsAsympRestriction 𝒱.massCoeff Y Z by simpa using (below.trans_add this).mono subset
  -- Each `y ∈ Y` has a log mass `h y` and local bounds `u y i`, with `∑ w i u y i + λ h y = y.2`
  -- (`eq`). At each valued point the products of members of `Y` are asymptotic restrictions of
  -- those of members of `Z`.
  choose! h mass_le u rel eq using fun y (hy : y ∈ Y) => adelic hy
  let lift (i) (y : TensorClass (𝓞 K) P × ℝ) := (𝒱.valuedPoint i).boundBaseChange (y.1, u y i)
  have approx (i) : IsAsympRestriction 0 (lift i '' Y) ((𝒱.valuedPoint i).boundBaseChange '' Z) :=
    .of_forall (hY.image _) (Set.forall_mem_image.2 (rel · · i))
  -- Given `ε`, let `D'` bound the constants of the losses at all valued points. Take a product of
  -- `k` members `y l` of `Y`.
  refine ⟨Z, le_rfl, hZ, fun ε hε => ?_⟩
  choose D hull using fun i => (approx i).exists_forall_imagesInHull hε
  obtain ⟨D', le : ∀ i, D i ≤ D'⟩ := Finite.exists_le D
  refine ⟨log (Fintype.card 𝒱.ι) + D' + 1, fun k _ product => ?_⟩
  obtain ⟨y, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 product
  -- Local bounds and log masses add up, and so the log bound of the product is made from them.
  have local_hull (i) : ImagesInHull (0 + ε) (ε * k + D') ((𝒱.valuedPoint i).boundBaseChange
      (∑ l, (y l).1, ∑ l, u (y l) i)) ((𝒱.valuedPoint i).boundBaseChange '' (k • Z)) := by
    rw [prod_mk_sum, map_sum, Set.image_nsmul]
    refine (hull i k _ ?_).mono le_rfl (by grw [le i]) le_rfl
    exact Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨y l, mem l, rfl⟩, rfl⟩
  have total : (∑ l, (y l).1).mass ≤ exp (∑ l, h (y l)) :=
    mass_sum_le_exp fun l => mass_le _ (mem l)
  have sum_eq : ∑ l, y l =
      (∑ l, (y l).1, ∑ i, 𝒱.weight i * ∑ l, u (y l) i + 𝒱.massCoeff * ∑ l, h (y l)) := by
    simp [mul_sum, sum_comm (γ := 𝒱.ι), ← sum_add_distrib, eq, mem, prod_mk_sum]
  -- So Liouville's argument applies to the product. It gives the exponent `λ ≤ λ + ε`.
  rw [sum_eq]
  exact (imagesInHull_of_forall_valuedPoint total local_hull (by linarith)).mono
    (le_add_of_nonneg_right hε.le) le_rfl le_rfl

end WeightedValuedPoints

/-- The adelic log bounds made from the values of the functional `F`: the pairs
`(a, ∑ w i u i + λ h)`, where `a` has mass at most `exp h` and the true bounds `F b ≤ exp x` imply
the bound `u i` for `a` at each valued point `i` of `𝒱` (`WeightedValuedPoints.adelicLogBounds`).
They contain the scalar `1` with the bound `0` and add up under Kronecker products, so they form a
monoid. -/
noncomputable def Functional.adelicLogBounds (F : Functional (𝓞 K) P) (𝒱 : WeightedValuedPoints K) :
    AddSubmonoid (TensorClass (𝓞 K) P × ℝ) where
  carrier := 𝒱.adelicLogBounds F.logBounds
  zero_mem' := 𝒱.zero_mem_adelicLogBounds (zero_mem _)
  add_mem' hy hy' := 𝒱.add_mem_adelicLogBounds hy hy' (by simp)

end Tensor


end

/- Original module New.Model.Geodesic.ValuedPoints.ExactMetric -/
@[expose] public section

/-!
# From bounded errors to an exact metric

This file removes bounded errors from the distances of a functional, for the arithmetic half of step
2 (geodesic functional). `O` is any `ValuedSeminormedRing`, in use a ring of integers. A functional
`f` gives a real value to each tensor over `O` with legs at points of `ℝ²`, and a wire (`2 × 2`
identity matrix) from `p` to `q` has the value
`2 ^ f.dist p q`. Fix a seminorm `ν` on the plane and a set `U` of log bounds, pairs `(T, x)` that
ask for `f T ≤ exp x`. We look at the `f` all of whose translates obey `U`. In `Geodesic.Main`, `ν`
is the norm and `U` holds the adelic log bounds of a minimal geodesic functional; `Segments` gives
the hypotheses.

Main result (`IsLong.exists_dist_eq`). Let `U` bound the length of each vector `v` by `ν v + e`, and
for each finite family of segments, from `p_b` to `p_b + v_b`, let one `f` have total length at
least `∑ (ν v_b - c)` (`IsLong`). Then some functional that itself obeys `U` has the distances
`ν (q - p)`. By compactness it suffices to come close on finitely many segments at a time; one `f`
for each segment would not do. In an extension of `f` to random points (`RandomPoint`), the
midpoints of `p`, `p + v` and of `p + v`, `p + 2 v` are at most half as far apart as `p` and
`p + 2 v`, by Busemann convexity for two geodesics from `p + v` (`dist_le_of_isBetween`). Moving to
midpoints makes a bounded loss only. So half a bound for `2 v` may be added as a bound for `v`, and
the *excess* `e` can be halved again and again. The *loss* `c` grows, but it can be made small
again, as long segments are made of many translates of short ones. With a small loss and excess each
segment has nearly the right length.
-/

open Filter Topology Finset Function Real

namespace Tensor.Functional

open RandomPoint
open Fintype (card)

variable {O : Type} [ValuedSeminormedRing O] {ν : Seminorm ℝ Plane} {c d e x ε : ℝ} {v : Plane}
  {U : Set (TensorClass O Plane × ℝ)}

variable (U) in
/-- The functionals all of whose translates obey the log bounds `U`. -/
def translatesObey : Set (Functional O Plane) := {f | ∀ a, U ⊆ (f.comap (· + a)).logBounds}

theorem isClosed_translatesObey : IsClosed (translatesObey U) := by
  simp only [translatesObey, Set.subset_def, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (Functional.continuous_apply _) continuous_const

variable (O x v) in
/-- The log bound which says that the vector `v` has length at most `x`: the wire (`2 × 2` identity
matrix) from `0` to `v` has a value of at most `2 ^ x`. -/
noncomputable abbrev lengthBound : TensorClass O Plane × ℝ := (.wire O 0 v, x * log 2)

/-- The translate of `f` by `p` obeys the bound for the length of `v` if and only if the segment
from `p` to `p + v` has length at most `x`. -/
theorem lengthBound_mem_logBounds {f : Functional O Plane} {p} :
    lengthBound O x v ∈ (f.comap (· + p)).logBounds ↔ f.dist p (p + v) ≤ x := by
  simp [add_comm v, log_pos]

variable (ν U) in
/-- The bounds `U` shorten segments by at most `c` (the *loss*), on average: for each finite family
of segments, from `p b` to `p b + v b`, some functional whose translates obey `U` gives them a total
length of at least `∑ (ν (v b) - c)`. The name refers to the segments, which stay long under `U`. -/
def IsLong (c : ℝ) : Prop := ∀ (B : Type) [Fintype B] (p v : B → Plane),
  ∃ f ∈ translatesObey U, ∑ b, (ν (v b) - c) ≤ ∑ b, f.dist (p b) (p b + v b)

/-- **A bounded loss is a small loss.** If the bounds `U` have some loss `c` (`IsLong`), then they
have the loss `ε` for every `ε > 0`. -/
theorem IsLong.of_pos (h : IsLong ν U c) (hε : 0 < ε) : IsLong ν U ε := by
  -- Translate the family by the points `a k = ∑ k b • v b`, `0 ≤ k b < N`, of a grid. The
  -- translates of `p b` lie on lines of `N` points in the direction `v b`.
  intro B _ p v
  classical
  obtain ⟨N, large⟩ := exists_lt_nsmul hε |c|
  have : NeZero N := ⟨by rintro rfl; simpa using large.not_ge⟩
  let a (k : B → Fin N) := ∑ b, (k b).val • v b
  let Line (b : B) := {b' // b' ≠ b} → Fin N
  let start (b) (r : Line b) := p b + ∑ b', (r b').val • v b'.1
  have lines (b) (g : Plane → ℝ) :
      ∑ k, g (p b + a k) = ∑ r, ∑ j ∈ range N, g (start b r + j • v b) := by
    rw [sum_comm, sum_range, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (.funSplitAt b _) _ _ fun k => ?_
    simp [a, start, Fintype.sum_eq_add_sum_subtype_ne _ b, add_comm, add_left_comm]
  -- The translates of the segment `b` along a line form a segment `N` times as long, which still
  -- loses only `c`.
  obtain ⟨f, hf, long⟩ := h (Σ b, Line b) (Sigma.uncurry start) (N • v ·.1)
  have chain (x w n) :
      f.dist x (x + n • w) ≤ ∑ j ∈ range n, f.dist (x + j • w) (x + j • w + w) := by
    induction n with
    | zero => simp
    | succ n ih => grw [sum_range_succ, ← ih, ← f.dist_triangle, succ_nsmul, add_assoc]
  -- So on average a translate of the family loses at most `c / N` for each segment.
  let slack (b x) := f.dist x (x + v b) - (ν (v b) - ε)
  have mean := calc ∑ _k : B → Fin N, 0
    _ ≤ ∑ b, ∑ r, (f.dist (start b r) (start b r + N • v b) - N * (ν (v b) - ε)) := by
        -- A long segment has the seminorm `N ν (v b)`, and `c ≤ N ε`.
        grw [le_abs_self c, large.le] at long
        simpa [Fintype.sum_sigma, ← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, ← mul_sub]
          using! long
    _ ≤ ∑ b, ∑ r, ∑ j ∈ range N, slack b (start b r + j • v b) := by
        -- Cut each long segment into its `N` pieces.
        grw [chain]
        simp [slack, mul_sub]
    _ = ∑ k, ∑ b, slack b (p b + a k) := by simp only [← lines, sum_comm (γ := B)]
  -- For some `k` the total slack is not negative. Translate `f` by `a k`.
  obtain ⟨k, -, le⟩ := exists_le_of_sum_le univ_nonempty mean
  exact ⟨f.comap (· + a k), fun a' => by simpa [comp_def, add_assoc] using hf (a' + a k),
    by simpa [slack, add_right_comm] using le⟩

/-- **Midpoints.** Let `U` contain the bound `d` for the length of the vector `v` (`lengthBound`).
If `U` with the bound `2 x` for the length of `2 v` shortens segments by at most `c` on average
(`IsLong`), then `U` with the bound `x` for the length of `v` shortens them by at most `c + d`. -/
theorem IsLong.insert_half (h : IsLong ν (insert (lengthBound O (2 * x) (v + v)) U) c)
    (near : lengthBound O d v ∈ U) : IsLong ν (insert (lengthBound O x v) U) (c + d) := by
  -- Move each leg from `p` to the random point `m p` that is `p` or `p + v` with probability
  -- `1 / 2`, a metric midpoint for an extension `E` of `f`.
  intro B _ p w
  obtain ⟨f, hf, long⟩ := h B p w
  obtain ⟨E, hE⟩ := f.exists_isMeanExtension
  have half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let m (p : Plane) := along p (p + v) (1 / 2)
  have middle (p) : E.IsBetween (1 / 2) (of p) (m p) (of (p + v)) := hE.isBetween_along half ..
  refine ⟨E.comap m, fun a => Set.insert_subset ?new fun y hy => ?old, ?long⟩
  case new =>
    -- The two segments have the end `a + v` in common. Run through the first one backwards.
    have backwards : E.IsBetween (1 / 2) (of (a + v)) (m a) (of a) := by
      constructor <;> rw [E.dist_comm, E.dist_comm (of (a + v))] <;>
        linarith [(middle a).left, (middle a).right]
    have halved : (E.comap m).dist a (a + v) ≤ x := by
      grw [dist_comap, E.dist_le_of_isBetween half backwards (middle _), dist_self, hE.dist_of,
        add_assoc, lengthBound_mem_logBounds.1 (hf a (.inl rfl))]
      linarith
    exact lengthBound_mem_logBounds.2 halved
  case old =>
    -- The value is at most the geometric mean of those for two translates of `f`.
    simpa [m, comp_def, add_assoc, ← add_mul] using
      hE.comap_along_le half (hf a (.inr hy)) (hf (a + v) (.inr hy))
  case long =>
    -- Each point moves by at most `d / 2`, so the loss grows by `d`.
    have moved (p) : E.dist (of p) (m p) ≤ 1 / 2 * d := by
      grw [(middle p).left, hE.dist_of, lengthBound_mem_logBounds.1 (hf p (.inr near))]
    have shorter (p q) : f.dist p q ≤ E.dist (m p) (m q) + d := by
      grw [← hE.dist_of, E.dist_triangle _ (m q), E.dist_triangle _ (m p), moved,
        E.dist_comm _ (of q), moved]
      linarith
    grw [shorter] at long
    simpa [sum_add_distrib, mul_add, ← sub_sub] using long

variable (long : IsLong ν U c) (short : ∀ v, lengthBound O (ν v + e) v ∈ U)
include long short

/-- **Halving the excess.** Let `U` make the loss `c > 0` and bound the length of each vector `v` by
`ν v + e`. Then the bound `ν v + e / 2 ^ n` for one vector may be added at the same
loss. -/
theorem IsLong.insert_div_pow (pos : 0 < c) (n : ℕ) (v) :
    IsLong ν (insert (lengthBound O (ν v + e / 2 ^ n) v) U) c := by
  induction n generalizing v with
  | zero => simpa [short]
  | succ n ih =>
    have double : ν (v + v) + e / 2 ^ n = 2 * (ν v + e / 2 ^ (n + 1)) := by
      simp [← two_smul ℝ v, map_smul_eq_mul, pow_succ, field]
    -- Halve the bound for `2 v`, and bring the loss back to `c`.
    exact (insert_half (double ▸ ih (v + v)) (short v)).of_pos pos

/-- Let `U` make a bounded loss and bound the length of each vector `v` by `ν v + e`. For a
finite family of segments, from `p b` to `p b + v b`, and `ε > 0`, some functional whose translates
obey `U` gives each segment the length `ν (v b)` up to `ε`. -/
theorem IsLong.exists_forall_abs_sub_le (hε : 0 < ε) {B : Type} [Fintype B] (p v : B → Plane) :
    ∃ f ∈ translatesObey U, ∀ b, |f.dist (p b) (p b + v b) - ν (v b)| ≤ ε := by
  -- Make the excess and the loss at most `δ`. No segment is too long by more than `δ` and the total
  -- is nearly right, so no segment is too short by more than `2 #B δ`.
  classical
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (2 * card B + 1)
  obtain ⟨n, excess⟩ : ∃ n : ℕ, e / 2 ^ n ≤ δ :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop e).eventually_le_const hδ
      |>.exists
  let bound (b) := lengthBound O (ν (v b) + e / 2 ^ n) (v b)
  have sharp (J : Finset B) : IsLong ν (bound '' J ∪ U) δ := by
    induction J using Finset.induction_on with
    | empty => simpa using long.of_pos hδ
    | insert b J _ ih =>
      simpa [Set.image_insert_eq, Set.insert_union] using
        ih.insert_div_pow (.inr <| short ·) hδ n (v b)
  obtain ⟨f, hf, total⟩ := sharp univ B p v
  let slack (b) := ν (v b) + δ - f.dist (p b) (p b + v b)
  have nonneg (b) : 0 ≤ slack b := by
    grw [sub_nonneg, ← excess]
    exact lengthBound_mem_logBounds.1 (hf (p b) (.inl ⟨b, by simp, rfl⟩))
  have sum_le : ∑ b, slack b ≤ 2 * card B * δ := by
    simp [slack, sum_add_distrib] at total ⊢
    linarith
  refine ⟨f, fun a => Set.subset_union_right.trans (hf a), fun b => ?_⟩
  have le : slack b ≤ ∑ b, slack b := single_le_sum (fun b _ => nonneg b) (mem_univ b)
  exact abs_le.2 ⟨by linarith, by linarith [nonneg b]⟩

/-- **Removal of bounded errors.** Let `c` and `e` be real constants. For each finite family of
segments, from `p b` to `p b + v b`, let one functional whose translates obey the log bounds `U`
give them a total length of at least `∑ (ν (v b) - c)` (`long`, see `IsLong`). Let `U` bound the
length of each vector `v` by `ν v + e` (`short`, see `lengthBound`). Then some functional that obeys
`U` has exactly the distances `ν (q - p)`. -/
theorem IsLong.exists_dist_eq :
    ∃ H : Functional O Plane, U ⊆ H.logBounds ∧ ∀ p q, H.dist p q = ν (q - p) := by
  -- The errors `f.dist p (p + v) - ν v` form a compact set of functions, with zero in its
  -- closure.
  have compact : IsCompact (translatesObey U) :=
    isCompact_of_dist_le isClosed_translatesObey 0 fun p =>
      ⟨_, fun f hf => by simpa using lengthBound_mem_logBounds.1 (hf 0 (short p))⟩
  let error (f : Functional O Plane) (s : Plane × Plane) := f.dist s.1 (s.1 + s.2) - ν s.2
  have limit : 0 ∈ closure (error '' translatesObey U) := by
    -- It suffices to come within `ε` on a finite set `J` of segments.
    have basis := (Metric.nhds_basis_closedBall (x := (0 : ℝ))).pi_self (ι := Plane × Plane)
    rw [← nhds_pi] at basis
    refine (mem_closure_iff_nhds_basis basis).2 fun (J, ε) ⟨finite, hε⟩ => ?_
    have := finite.fintype
    obtain ⟨f, hf, close⟩ := long.exists_forall_abs_sub_le short hε (B := J) (·.1.1) (·.1.2)
    exact ⟨_, ⟨f, hf, rfl⟩, fun t ht => mem_closedBall_zero_iff.2 (close ⟨t, ht⟩)⟩
  obtain ⟨H, hH, zero⟩ := (compact.image (by fun_prop)).isClosed.closure_subset limit
  refine ⟨H, by simpa using hH 0, fun p q => ?_⟩
  simpa [error, sub_eq_zero] using congrFun zero (p, q - p)

end Tensor.Functional

end

/- Original module New.Model.Geodesic.ValuedPoints.Weave -/
@[expose] public section

/-!
# Weaving paths through words

This file proves a counting inequality on tuples of points, the combinatorial part of the proof of
Liouville's inequality for geodesic functionals (step 2); no tensor or functional occurs in it.
`B` is a finite set of segments, each a pair of ends `p b`, `q b` in a set `P`. A *word* is a tuple
`A → P` with `A` finite; its entries are *letters*. A *move* along `b` changes one letter from `p b`
to `q b`. `ρ` is a function of two words with the triangle inequality, in an ordered monoid `M`.

Main result (`card_nsmul_sum_le_sum_jumps_add_moves`, *weaving*): there is a finite family of paths
of moves, one for each arrangement `ω` (below) and segment `b`, whose moves, each counted `#B`
times, group into full sets: one move along every segment, at one position of one word. So `#B`
times the total `ρ`-length of the paths is at most the total of these full sets, up to the *jumps*
that join given words to the ends of the paths.

Idea: colour the positions by `B` and order them together with one *mark* for each colour
(`Arrangement`, with a worked case). The path for `b` takes the mark `b` through the order and moves
each position of the colour `b` it passes. Exchanging a position with each mark in turn
(`Arrangement.exchange`) regroups the moves. `Segments` takes for `ρ` the wire (`2 × 2` identity
matrix) between two words.
-/

open Finset Equiv
open Function hiding swap
open Sum (inl inr)
open Fintype (card)

namespace Weave

variable {A B P : Type} {M : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [AddCommMonoid M]

variable (A B) in
/-- A colouring of the positions `A` of a word by the segments `B`, with a linear order of the
positions and of one extra symbol, the mark, for each segment. It fixes a word (`word`) and a path
of moves for each segment `b`: take the mark `b` from the start of the order to its end. For
segments from `x` to `x'` and from `y` to `y'`, marks `X`, `Y` and positions `1`, `2`, `3`:

    order 1 X 2 3 Y, colours x y x, path of X:   x  y' x  →  x' y' x  →  x' y' x'
    order 1 Y 2 X 3, colours x y y, path of Y:   x' y  y  →  x' y' y  →  x' y' y'

The two last moves are at the position `3`, beside the same letters `x' y'`, one along each
segment. Both orders come from `1 3 2 X Y` by exchanging `3` with a mark (`exchange`). -/
structure Arrangement where
  /-- The segment assigned to a position; in `word` the letter there is one of its two ends. -/
  colour : A → B
  /-- The place in the order of the position `inl a` or the mark `inr b`. -/
  rank : A ⊕ B ≃ Fin (card (A ⊕ B))

namespace Arrangement

instance : Fintype (Arrangement A B) := .ofEquiv _ (proxy_equiv% Arrangement A B)

instance [Nonempty B] : Nonempty (Arrangement A B) := ⟨Classical.arbitrary _, Fintype.equivFin _⟩

variable (ω : Arrangement A B) (p q : B → P)

/-- The arrangement got from `ω` by giving the position `a` the colour `b` and swapping the places
of `a` and the mark `b` in the order. On its path for `b` the move at `a` is made beside the letters
of the word of `ω`, whatever `b` is. -/
def exchange (a : A) (b : B) : Arrangement A B :=
  ⟨update ω.colour a b, (swap (inl a) (inr b)).trans ω.rank⟩

/-- The word of an arrangement, for segments from `p b` to `q b`: the letter at a position of the
colour `b` is `q b` if the position comes before the mark `b`, and else `p b`. -/
def word (a : A) : P :=
  if ω.rank (inl a) < ω.rank (inr (ω.colour a)) then q (ω.colour a) else p (ω.colour a)

/-- The word of `ω` with the letter `x` put at all positions of the colour `b`. For `x = p b` it is
the first word of the path for the segment `b`, and for `x = q b` the last. -/
def pathEnd (b : B) (x : P) (a : A) : P := if ω.colour a = b then x else ω.word p q a

/-- The sum of `f (ω.exchange a b) a` over all arrangements `ω`, positions `a` and colours `b` is
`#B` times the sum of `f ω a` over all `ω` and `a`: for each `a`, every arrangement is
`ω.exchange a b` for exactly `#B` pairs `(ω, b)`. -/
theorem card_nsmul_sum_eq_sum_exchange (f : Arrangement A B → A → M) :
    card B • ∑ ω, ∑ a, f ω a = ∑ ω : Arrangement A B, ∑ a, ∑ b, f (ω.exchange a b) a := by
  -- Record the old colour of the position. Then the exchange can be undone: the new colour names
  -- the mark, which changes places again, and the old colour is restored.
  let Φ : Arrangement A B × A × B → Arrangement A B × A × B :=
    fun (ω, a, b) => (ω.exchange a b, a, ω.colour a)
  have undo : LeftInverse (fun (ω, a, old) =>
      (⟨update ω.colour a old, (ω.exchange a (ω.colour a)).rank⟩, a, ω.colour a)) Φ :=
    fun _ => by simp [Φ, exchange, ← Equiv.trans_assoc]
  simpa [Fintype.sum_prod_type, smul_sum] using
    (undo.injective.bijective_of_finite.sum_comp fun z => f z.1 z.2.1).symm

/-- All colours occur equally often: over all arrangements and positions, the mean of `f` at the
colour of the position is the mean of `f` on `B` (with denominators cleared). -/
theorem card_nsmul_sum_colour (f : B → M) :
    card B • ∑ ω : Arrangement A B, ∑ a, f (ω.colour a) =
      ∑ _ω : Arrangement A B, ∑ _a : A, ∑ b, f b := by
  simp [card_nsmul_sum_eq_sum_exchange, exchange]

/-- **Weaving.** Let `ρ` obey the triangle inequality on words. For each arrangement `ω` and segment
`b` take two *jumps*, from a word `β b` to the first word of the path for `b` and from its last word
to a word `γ b` (`pathEnd`). Then `#B` times the sum of the `ρ (β b) (γ b)` over all `ω`, `b`
is at most `#B` times the sum of `ρ` over the jumps, plus the sum of `ρ` over
the following *moves*, each taken once: for each `ω`, position `a` and segment `b`, from the word
of `ω` with `p b` at `a` to the word of `ω` with `q b` at `a`. -/
theorem card_nsmul_sum_le_sum_jumps_add_moves [Preorder M] [IsOrderedAddMonoid M]
    {ρ : (A → P) → (A → P) → M} (triangle : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (β γ : B → A → P) :
    card B • ∑ _ω : Arrangement A B, ∑ b, ρ (β b) (γ b) ≤
      card B • ∑ ω : Arrangement A B, ∑ b,
          (ρ (β b) (ω.pathEnd p q b (p b)) + ρ (ω.pathEnd p q b (q b)) (γ b)) +
        ∑ ω : Arrangement A B, ∑ a, ∑ b,
          ρ (update (ω.word p q) a (p b)) (update (ω.word p q) a (q b)) := by
  -- Let `line ω b t` be the word when the mark `b` has passed the first `t` places, and `move ω a`
  -- the step in which the mark of the colour of `a` passes `a`.
  let line (ω : Arrangement A B) (b) (t : ℕ) (a) :=
    ω.pathEnd p q b (if ω.rank (inl a) < t then q b else p b) a
  let move (ω a) :=
    ρ (line ω (ω.colour a) (ω.rank (inl a))) (line ω (ω.colour a) (ω.rank (inl a) + 1))
  have step (ω b) (t : ℕ) : ρ (β b) (line ω b (t + 1)) ≤
      ρ (β b) (line ω b t) + ∑ a with ω.colour a = b ∧ ω.rank (inl a) = t, move ω a := by
    by_cases! passed : ∃ a, ω.colour a = b ∧ ω.rank (inl a) = t
    · -- The mark passes a position of its colour.
      obtain ⟨a, rfl, rfl⟩ := passed
      grw [sum_eq_single_of_mem a (by simp) (by simp +contextual [Fin.val_inj]), ← triangle]
    · -- The word does not change.
      have fixed : line ω b (t + 1) = line ω b t :=
        funext fun a => by simp +contextual [line, pathEnd, le_iff_lt_or_eq, passed]
      rw [fixed, sum_eq_zero (by grind), add_zero]
  have path (ω b) (t : ℕ) : ρ (β b) (line ω b t) ≤ ρ (β b) (ω.pathEnd p q b (p b)) +
      ∑ a with ω.colour a = b ∧ ω.rank (inl a) < t, move ω a := by
    induction t with
    | zero => simp [line]
    | succ t ih =>
      grw [step, ih, add_assoc, ← sum_union (by grind [disjoint_filter]), ← filter_or]
      simp [← and_or_left, ← le_iff_lt_or_eq]
  -- So the paths of one arrangement move each position once.
  have paths (ω) : ∑ b, ρ (β b) (γ b) ≤ ∑ b,
      (ρ (β b) (ω.pathEnd p q b (p b)) + ρ (ω.pathEnd p q b (q b)) (γ b)) + ∑ a, move ω a := by
    rw [← sum_fiberwise univ ω.colour, ← sum_add_distrib]
    gcongr with b
    grw [triangle _ (line ω b (card (A ⊕ B))), path, add_right_comm]
    simp [line, -Fintype.card_sum]
  -- After an exchange of `a` and `b`, the mark `b` passes `a` at its own old place, so the other
  -- positions show the old word.
  have exchanged (ω : Arrangement A B) (a b) : move (ω.exchange a b) a =
      ρ (update (ω.word p q) a (p b)) (update (ω.word p q) a (q b)) := by
    refine congrArg₂ ρ ?before ?after
    all_goals
      refine eq_update_iff.2 ⟨by simp [line, pathEnd, exchange], fun a' ne => ?_⟩
      by_cases ω.colour a' = b <;>
        simp [line, pathEnd, exchange, word, swap_apply_def, le_iff_lt_or_eq, Fin.val_inj, *]
  grw [sum_le_sum fun ω _ => paths ω, sum_add_distrib, nsmul_add,
    card_nsmul_sum_eq_sum_exchange move]
  simp only [exchanged, le_rfl]

end Arrangement

end Weave

end

/- Original module New.Model.Geodesic.ValuedPoints.Segments -/
@[expose] public section

/-!
# Adelic log bounds do not shorten finitely many segments

This file is the main step towards Liouville's inequality (step 2). `F` is a functional over a ring
of integers `𝓞 K`. `U` is the set of adelic log bounds `(S, ∑ w i u i + λ h)` made from its values
(`AdelicLogBounds`). The inclusion `U ⊆ f.logBounds` says that `f S ≤ exp x` for all `(S, x) ∈ U`.
Main result (`isLong_adelicLogBounds`): let the distances of `F` come from a norm `ν` on the plane.
For finitely many segments, from `p b` to `q b = p b + v b` for `b : B`, one such `f` gives a total
length of at least `∑ (ν (v b) - c)`, with the loss `c = 2`. `ExactMetric` turns this into exact
distances; its compactness argument needs one `f` for each finite family. It defines `IsLong`, so it
is imported here.

Suppose not. A wire (`2 × 2` identity matrix) from `p` to `q` has the value `2 ^ f.dist p q`, so a
length `x` is the log bound `x log 2`. By duality (`rel_of_forall_lt`: a bound that is strict for
all `f` under `U` is implied by `U`), `U` implies the length `∑ (ν (v b) - c)` for the
product `d` of the wires along the segments. This is no contradiction yet. In passing from `U` to
the true bounds for `F`, a linear form `φ` is allowed a factor `‖φ‖ ^ λ`, its share in the product
formula (`isAsympRestriction_massCoeff_of_adelicLogBounds`), while `F` obeys only relations that
hold with every positive exponent (`≼`). A tensor power trick on `N`-tuples of points lowers `λ` to
`λ / N`. The first section has the argument and a worked case.
-/

open Finset Filter Function Real BigOperators NumberField
open Fintype (card)
open scoped Pointwise

namespace Tensor

open TensorClass AddSubmonoid

variable {K P A : Type} [Field K] [NumberField K] [Fintype A] {𝒱 : WeightedValuedPoints K}
  {C : Set (TensorClass (𝓞 K) P × ℝ)} {s : TensorClass (𝓞 K) P} {x δ : ℝ}

/-! ### The argument

A *word* is an `N`-tuple of points of the plane `P`, its *letters*. Give a tensor on `P ^ N` the sum
of the bounds for its `N` projections (`positionwiseLogBounds`), like the `ℓ¹` metric, and form
adelic log bounds from these (`wordBounds`). These are only proposed bounds; no functional on
`P ^ N` is claimed, so it does not matter that `Convexity` excludes `ℓ¹` metrics.

*One segment*, from `x` to `x'`, of length `L`. A *move* changes one letter `x` of a word to `x'`.
It has the bound `L - c`, as in the other projections both legs lie at one point, which costs
nothing (`sum_push_update_mem_wordBounds`). So `N` moves give the bound `N (L - c)` for the wire
from `x ⋯ x` to `x' ⋯ x'`. Pass to the values of `F` now, at the price of the exponent `λ`, once and
not `N` times. Over `𝓞 K` only the order of log bounds counts, so we may divide them all by `N`, and
the exponent becomes `λ / N` (`IsAsympRestriction.scale`). Project each product to a position where
its bound is at most the mean; the wire projects to that from `x` to `x'`
(`isAsympRestriction_of_mem_wordBounds`). As `N → ∞`, the values of `F` imply the length `L - c` for
a wire of length `L` (`Functional.le_exp_of_forall_mem_wordBounds`), which is absurd.

*Two segments*, from `x` to `x'` and from `y` to `y'`. Only the total length was assumed short, so
duality gives one bound, for the product `d` of both wires, and none for a single wire. On words `d`
is a move along each segment at the same position, with the same letters elsewhere. So the path for
each segment must run through words with ends of the other, at little cost. Take points
`s`, `t` such that the way from `s` to `t` along the first segment, or through any of the four ends,
is longer than `D = dist s t` by at most `η`; likewise `s'`, `t'`, `D'`. They exist: the norm is
differentiable at some `u` near `x' - x`, so it is nearly affine around `± M u` for large `M`, and
all ends lie nearly between these points (`Seminorm.exists_nearly_straight_paths`). A *jump* `⇒` is
one wire between two words. For `N = 3`:

    s  s  s   ⇒  x  y' x  →  x' y' x  →  x' y' x'  ⇒  t  t  t
    s' s' s'  ⇒  x' y  y  →  x' y' y  →  x' y' y'  ⇒  t' t' t'

The last moves of both paths are at the third position, beside `x' y'`: one copy of `d`. `Weave`
gives equally many paths for both segments, with `N / 2` moves on average, such that all moves pair
up to copies of `d` (*weaving*). At each position a path has the length `D + η` at most, less `c`
for a move, and each jump adds `λ`. So a pair of paths has on average the bound
`N (D + D' + 2 η) - N c + 4 λ`, which is at most `N (D + D' + 2 η - 1)` for `c = 2` and
`N ≥ 4 λ`. Divide by `N` and project as before: `D + D' ≤ D + D' + 2 η - 1`, which is absurd for
small `η` (`Functional.sum_dist_le_sum_sub_one`).

### Log bounds on words

A word is a point of `P ^ A`, so `N = #A`. For sets of given bounds for tensors on `P`, `C + C'` is
the set of products of a member of `C` and one of `C'`, and `0` is the set that holds only the
scalar `1` with the bound `0`. `IsAsympRestriction δ` is the relation `≼` with the exponent `δ` in
place of zero. -/

/-- Upper bounds for the log values of tensors on a power `P ^ A`, in analogy with the `ℓ¹` product
of metrics. Project the tensor to `P` by each coordinate `a` (`TensorClass.push`), take a bound `x
a` for the projection that follows (`≼`) from the set `D a` of given bounds, and add the `x a`. A
wire from `(p, q)` to `(p', q')` gets the sum of the bounds for the wires from `p` to `p'` and from
`q` to `q'`. -/
def positionwiseLogBounds (D : A → Set (TensorClass (𝓞 K) P × ℝ)) :
    Set (TensorClass (𝓞 K) (A → P) × ℝ) :=
  {q | ∃ x : A → ℝ, (∀ a, (.push (· a) q.1, x a) ≼ D a) ∧ ∑ a, x a = q.2}

/-- Coordinatewise bounds add up under the Kronecker product. -/
theorem positionwiseLogBounds_add_subset {D D' : A → Set (TensorClass (𝓞 K) P × ℝ)} :
    positionwiseLogBounds D + positionwiseLogBounds D' ⊆ positionwiseLogBounds (D + D') := by
  rintro _ ⟨_, ⟨x, costs, eq⟩, _, ⟨x', costs', eq'⟩, rfl⟩
  exact ⟨x + x', fun a => by simpa using (costs a).add (costs' a),
    by simp [sum_add_distrib, eq, eq']⟩

variable (𝒱 P A) in
/-- The triples `(S, x, D)` of a tensor `S` on `P ^ A`, a log bound `x` and sets `D a` of given
bounds on `P`, such that the bound `x` for `S` follows from adelic log bounds made from
coordinatewise bounds under `D` (`positionwiseLogBounds`). In a product the sets are multiplied too.
For words of two letters, take a wire from `p` to `p'` whose bound comes from `C`. The wire from
`(p, q)` to `(p', q)` has `D = (C, 0)`, and its product with the wire from `(q, p)` to `(q, p')` has
`D = (C, C)`. The sets are recorded because the relation `≼` asks for one finite set of alternatives
at all exponents, while a smaller exponent needs longer words. So the set that serves a coordinate
must not grow with `A`. -/
noncomputable def wordBounds :
    AddSubmonoid (TensorClass (𝓞 K) (A → P) × ℝ × (A → Set (TensorClass (𝓞 K) P × ℝ))) where
  carrier := {(S, x, D) | (S, x) ≼ 𝒱.adelicLogBounds (positionwiseLogBounds D)}
  zero_mem' := isAsympRestriction_of_mem
    (𝒱.zero_mem_adelicLogBounds ⟨0, fun _ => isAsympRestriction_of_mem (by simp), by simp⟩)
  add_mem' := fun {_ _} hp hq => (IsAsympRestriction.add hp hq).mono <| Set.add_subset_iff.2
    fun _ hu _ hv => 𝒱.add_mem_adelicLogBounds hu hv positionwiseLogBounds_add_subset

open MeasureTheory ProbabilityTheory in
/-- **The tensor power trick** divides the error term `λ` of the product formula (`massCoeff`) by
the length `#A` of the words. Let the diagonal copy of `s` in `P ^ A` have the log bound `#A x`,
with the set `C` of given bounds in each coordinate (`wordBounds`). Then `C` approximates `(s, x)`
with any exponent `δ ≥ λ / #A`: each product is projected to a coordinate where its bound is at most
the mean. -/
theorem isAsympRestriction_of_mem_wordBounds [Nonempty A]
    (h : (.push (const A) s, card A * x, const A C) ∈ wordBounds P A 𝒱)
    (small : 𝒱.massCoeff ≤ card A * δ) : IsAsympRestriction δ {(s, x)} C := by
  -- It suffices to approximate by pairs that lie below `C`.
  suffices below : IsAsympRestriction δ {(s, x)} {r | r ≼ C} from below.trans fun _ => id
  -- Pass from the valued points to `𝓞 K`. Divide all log bounds by `#A`, and so the exponent. Sums
  -- over the positions become means.
  let t := (card A : ℝ)⁻¹
  have exponent : t * 𝒱.massCoeff ≤ δ := (inv_mul_le_iff₀ (by positivity)).2 small
  have scaled : IsAsympRestriction δ {(.push (const A) s, x)}
      (scaleLogBound (𝓞 K) _ t '' positionwiseLogBounds (const A C)) := by
    simpa [t] using (𝒱.isAsympRestriction_massCoeff_of_adelicLogBounds h).scale
      (by positivity) exponent
  -- Draw the position uniformly. The outcomes are the projections with their bounds `y a`.
  let : MeasurableSpace A := ⊤
  refine scaled.of_outcomes (uniformOn .univ) (ev := fun a => (· a)) (fun _ => rfl) ?_
  rintro _ ⟨q, ⟨y, costs, eq⟩, rfl⟩
  have mean : ∫ a, y a ∂uniformOn .univ = t * q.2 := by
    simp [integral_fintype, measureReal_def, uniformOn_univ, ← eq, mul_sum, t]
  exact ⟨y, .of_finite, mean, costs, Set.toFinite _⟩

/-- **Bounds on all long words are true bounds.** Let `C` be a finite set of bounds that `F` obeys.
For all words of `#A ≥ c` letters let the diagonal copy in `P ^ A` of some power `T • s`, `T > 0`,
have the log bound `#A T x`, with the set `T • C` in each coordinate. Then `F s ≤ exp x`. -/
theorem Functional.le_exp_of_forall_mem_wordBounds (F : Functional (𝓞 K) P) (hC : C.Finite)
    (valued : C ⊆ F.logBounds) (c : ℝ)
    (h : ∀ (A : Type) [Fintype A], c ≤ card A → ∃ T > (0 : ℕ),
      (.push (const A) (T • s), card A * (T • x), const A (T • C)) ∈ wordBounds P A 𝒱) :
    F s ≤ exp x := by
  suffices rel : (s, x) ≼ insert 0 C from
    (F.isAsympMonotone.le_exp rel (Set.insert_subset (zero_mem _) valued) :)
  -- Fix an exponent `δ`, and take words of at least `λ / δ` letters.
  refine .of_forall_pos (hC.insert 0) fun δ hδ => ?_
  obtain ⟨n, large⟩ := exists_nat_ge (max (𝒱.massCoeff / δ) c)
  let A := Fin (n + 1)
  obtain ⟨small, long⟩ : 𝒱.massCoeff ≤ card A * δ ∧ c ≤ card A := by
    simpa only [max_le_iff, div_le_iff₀ hδ] using large.trans (by simp [A])
  -- The number `T` depends on `δ`, so take the root to get back to `C`.
  obtain ⟨T, pos, power⟩ := h A long
  exact .of_nsmul_of_finite (isAsympRestriction_of_mem_wordBounds power small) pos hC

/-- Let the bound `x` for a tensor `s` on `P` follow from the adelic log bounds under `C`. For each
position `a` copy `s` to `P ^ A`, sending `p` to the word `u` with the letter `p` at `a`. The
Kronecker product (`∑`) of the copies has the bound `#A x`, with the set `C` in each coordinate. -/
theorem sum_push_update_mem_wordBounds [DecidableEq A] (cheap : (s, x) ≼ 𝒱.adelicLogBounds C) (u) :
    (∑ a, .push (update u a) s, card A * x, const A C) ∈ wordBounds P A 𝒱 := by
  -- The copy at `a` needs `C` at this position only.
  have moved (a q) (hq : q ∈ C) :
      (.push (update u a) q.1, q.2) ∈ positionwiseLogBounds (Pi.single a C) := by
    refine ⟨Pi.single a q.2, fun a' => ?_, by simp⟩
    obtain rfl | ne := eq_or_ne a' a
    · -- Here the projection is `q` itself.
      simpa [push_push, comp_def, ← Function.id_def] using isAsympRestriction_of_mem hq
    · -- Elsewhere all legs lie at one point.
      simpa [push_push, comp_def, ne] using! push_const_isAsympRestriction_scalar_one ..
  have copy (a) : (.push (update u a) s, x, Pi.single a C) ∈ wordBounds P A 𝒱 :=
    isAsympRestriction_push cheap fun _ priced => 𝒱.push_mem_adelicLogBounds priced (moved a)
  simpa [← prod_mk_sum, univ_sum_single fun _ => C] using! sum_mem fun a (_ : a ∈ univ) => copy a

/-- Let a tensor `S` on `P ^ A` have mass at most `exp h`, and let `C` give the bound `y a` to its
projection by the coordinate `a`. Then `S` has the bound `∑ y a + λ h`, where `λ` is the error term
of the product formula (`massCoeff`). -/
theorem mem_wordBounds_of_forall_mem {S : TensorClass (𝓞 K) (A → P)} {h} {y : A → ℝ}
    (mass_le : S.mass ≤ exp h) (shown : ∀ a, (.push (· a) S, y a) ∈ C) :
    (S, ∑ a, y a + 𝒱.massCoeff * h, const A C) ∈ wordBounds P A 𝒱 :=
  isAsympRestriction_of_mem (𝒱.add_massCoeff_mul_mem_adelicLogBounds
    ⟨y, (isAsympRestriction_of_mem <| shown ·), rfl⟩ mass_le)

/-! ### Weaving

Take segments from `p b` to `q b` and far points `start b`, `stop b`, for `b : B`. The way from
`start b` to `stop b` has a length of at most `ℓ b` if it passes through an end of any segment
(`through`) or along the segment `b` (`along`). -/

section Weaving

variable (F : Functional (𝓞 K) P) {B : Type} [Fintype B] {p q start stop : B → P}
  {ℓ : B → ℝ}
  (through : ∀ b, ∀ x ∈ Set.range p ∪ .range q, F.dist (start b) x + F.dist x (stop b) ≤ ℓ b)
  (along : ∀ b, F.dist (start b) (p b) + F.dist (p b) (q b) + F.dist (q b) (stop b) ≤ ℓ b)
include through along

/-- **Pairs of wires from the far points.** A wire is the `2 × 2` identity matrix with its two
factors at two points; `F` gives it the value `2 ^ d` for their distance `d`. Let `ℓ b` bound the
length of the polygonal paths from the point `start b` to `stop b` through one end of any segment,
or through both ends `p b`, `q b` of the segment `b`. Fix a segment `c` and an end `x` of some
segment. For `b ≠ c` take the wires from `start b` to `x` and from `x` to `stop b`, and for `b = c`
those from `start c` to `p c` and from `q c` to `stop c`. Their product has a value of at most
`2 ^ y`, where `y` is `∑ ℓ b` less the length of `c`. So these log bounds (product, `y log 2`), for
all `c` and `x`, lie in one finite set `C` of bounds that `F` obeys. -/
theorem Functional.exists_finite_logBounds_wires [DecidableEq B] :
    let bound (c x) := (∑ b, (wire (𝓞 K) (start b) (if c = b then p b else x) +
      wire (𝓞 K) (if c = b then q b else x) (stop b)), (∑ b, ℓ b - F.dist (p c) (q c)) * log 2)
    ∃ C ⊆ ↑F.logBounds, Set.Finite C ∧ ∀ c, ∀ x ∈ Set.range p ∪ .range q, bound c x ∈ C := by
  -- Take for `C` the set of these pairs.
  intro bound
  suffices valid : ∀ c ∈ Set.univ, ∀ x ∈ Set.range p ∪ .range q, bound c x ∈ F.logBounds from
    ⟨_, Set.image2_subset_iff.2 valid, .image2 bound Set.finite_univ (Set.toFinite _),
      fun _ _ => Set.mem_image2_of_mem trivial⟩
  intro c _ x hx
  have pair (b) : F.dist (start b) (if c = b then p b else x) +
      F.dist (if c = b then q b else x) (stop b) ≤
        ℓ b - if c = b then F.dist (p b) (q b) else 0 := by
    split_ifs
    · linarith [along b]
    · linarith [through b x hx]
  -- The value of a product of wires is `exp (log 2 * total length)`. Add up the bounds for the
  -- pairs.
  simpa [bound, ← exp_add, ← exp_sum, ← add_mul, ← sum_mul, log_pos] using
    sum_le_sum fun b (_ : b ∈ univ) => pair b

open Weave Arrangement

variable
  (cheap : (∑ b, wire (𝓞 K) (p b) (q b),
    (∑ b, F.dist (p b) (q b) - 2 * card B) * log 2) ≼ F.adelicLogBounds 𝒱)
include cheap

/-- **The bound for one arrangement.** Take segments from `p b` to `q b`, of total length `Λ`, and
let `ℓ b` bound the paths from `start b` to `stop b` through an end of any segment or along the
segment `b`. Words are points of `P ^ A`, with `N = #A` positions, and a length `d` is the log bound
`d log 2`. An `Arrangement` `ω` assigns a segment (colour) to each position, and gives a word of
ends of segments and, for each `b`, a path of words. `jumps` is the product over `b` of the wires
from the constant word `start b` to the first word of this path, and from its last word to `stop b`.
`moves` is the product of copies of the wires along all segments, one at each position of the word.
Let adelic log bounds give the wires along the segments the length `Λ - 2 #B` (`cheap`), and let
`N ≥ 2 #B λ` for the error term `λ = 𝒱.massCoeff` of the product formula. Then the product of
`moves` and the `#B`-th power of `jumps` has the length `N #B (∑ ℓ b - 1) + surplus`, by adelic log
bounds made from coordinatewise bounds (`wordBounds`). Here `surplus` is `N Λ` less `#B` times the
sum over the positions of the lengths of their colours; it cancels in the product over all `ω`
(`sum_dist_le_sum_sub_one`). One finite set `D` of bounds that `F` obeys serves all positions, `A`
and `ω`. -/
theorem Functional.exists_finite_jumps_add_moves_mem [DecidableEq B] :
    ∃ D ⊆ ↑F.logBounds, Set.Finite D ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A], 2 * card B * 𝒱.massCoeff ≤ card A →
      ∀ ω : Arrangement A B,
      let jumps := ∑ b, (wire (𝓞 K) (const A (start b)) (ω.pathEnd p q b (p b)) +
        wire (𝓞 K) (ω.pathEnd p q b (q b)) (const A (stop b)))
      let moves := ∑ a, .push (update (ω.word p q) a) (∑ b, wire (𝓞 K) (p b) (q b))
      let len (b) := F.dist (p b) (q b)
      let surplus := card A * ∑ b, len b - card B * ∑ a, len (ω.colour a)
      (card B • jumps + moves, (card A * (card B * (∑ b, ℓ b - 1)) + surplus) * log 2, const A D) ∈
        wordBounds P A 𝒱 := by
  -- A position shows `#B` members of a finite set `C` for the jumps, and one of `goods` for the
  -- moves.
  obtain ⟨goods, valued, finite, enough⟩ := 𝒱.exists_finite_of_isAsympRestriction cheap
  obtain ⟨C, short, hC, shown⟩ := F.exists_finite_logBounds_wires through along
  refine ⟨card B • C + goods, add_subset (nsmul_subset short) valued, (hC.nsmul _).add finite, ?_⟩
  intro A _ _ large ω jumps moves len surplus
  set L := ∑ b, ℓ b
  -- The bound `x` for the jumps is the sum of the bounds in `C` over the positions, plus `λ` times
  -- the log mass of `2 #B` wires.
  let x := ∑ a, (L - len (ω.colour a)) * log 2 + 𝒱.massCoeff * ∑ _ : B, (log 2 + log 2)
  have jumped : (jumps, x, const A C) ∈ wordBounds P A 𝒱 := by
    refine mem_wordBounds_of_forall_mem ?mass fun a => ?projection
    case mass => exact mass_sum_le_exp fun _ => mass_add_le_exp (mass_wire_le ..) (mass_wire_le ..)
    -- The position `a` shows the pairs of wires for its colour and its letter, an end of a segment.
    have ends : ω.word p q a ∈ Set.range p ∪ .range q := by
      unfold word
      split_ifs <;> simp
    simpa [jumps, pathEnd] using shown (ω.colour a) _ ends
  -- Each of the `N` moves has the bound of `cheap`.
  let y := card A * ((∑ b, len b - 2 * card B) * log 2)
  have moved : (moves, y, const A goods) ∈ wordBounds P A 𝒱 :=
    sum_push_update_mem_wordBounds enough _
  -- In the product the bounds add up. Of the saving `2 #B N` one half pays for the mass of the
  -- jumps.
  have both : (card B • jumps + moves, card B • x + y, const A (card B • C + goods)) ∈
      wordBounds P A 𝒱 := (add_mem (nsmul_mem jumped (card B)) moved :)
  refine isAsympRestriction_mono both le_rfl ?_
  calc card B • x + y
    _ = (card B * (card A * (L - 2) + 2 * card B * 𝒱.massCoeff) + surplus) * log 2 := by
        -- Expand the sum over the positions.
        simp [x, y, surplus, ← sum_mul]
        ring
    _ ≤ (card B * (card A * (L - 2) + card A) + surplus) * log 2 := by gcongr
    _ = _ := by ring

/-- **Cheap segments force detours.** Let the segments from `p b` to `q b`, at least one, have the
total length `Λ`, so that `F` gives the product of their wires (`2 × 2` identity matrices) the value
`2 ^ Λ`.
Suppose that the right sides of Liouville's inequality for `F` (`adelicLogBounds`) imply the smaller
bound `2 ^ (Λ - 2 #B)` for it (`cheap`). Let `ℓ b` bound the length of the polygonal paths from
`start b` to `stop b` through one end of any segment, or through `p b` and `q b`. Then the distances
from `start b` to `stop b` add up to at most `∑ ℓ b - 1`, so these paths are not all nearly
straight. The first section has a worked case. -/
theorem Functional.sum_dist_le_sum_sub_one [Nonempty B] :
    ∑ b, F.dist (start b) (stop b) ≤ ∑ b, ℓ b - 1 := by
  -- We show this length for the wires between the far points, whose value is `2` to the sum of the
  -- distances.
  classical
  suffices woven : F (card B • ∑ b, wire (𝓞 K) (start b) (stop b)) ≤
      exp (card B * (∑ b, ℓ b - 1) * log 2) by
    simpa [← exp_sum, ← exp_nat_mul, ← sum_mul, log_pos, mul_assoc, Fintype.card_pos] using woven
  -- On long words we need this bound for the diagonal copy of a power. Multiply the jumps and moves
  -- of all arrangements.
  obtain ⟨D, bounds, hD, each⟩ := F.exists_finite_jumps_add_moves_mem through along cheap
  refine F.le_exp_of_forall_mem_wordBounds (𝒱 := 𝒱) hD bounds (2 * card B * 𝒱.massCoeff)
    fun A _ large => ?_
  let Ω := Arrangement A B
  have product := sum_mem fun (ω : Ω) (_ : ω ∈ univ) => each A large ω
  -- The product has the sum of the bounds, and the set `#Ω • D` at each position. Compare its wires
  -- and its bound with those required.
  simp only [← prod_mk_sum, sum_const] at product
  refine ⟨card Ω, Fintype.card_pos, isAsympRestriction_mono product ?joined (le_of_eq ?balanced)⟩
  case joined =>
    -- The paths join the constant words, by weaving for the triangle inequality of wires.
    rw [sum_add_distrib, ← smul_sum]
    simpa [smul_comm (card Ω)] using card_nsmul_sum_le_sum_jumps_add_moves p q
      (wire_le_add_wire (𝓞 K)) (fun b => const A (start b)) fun b => const A (stop b)
  case balanced =>
    -- All colours occur equally often, so the surplus has the mean zero.
    let len (b) := F.dist (p b) (q b)
    have colours : card B * ∑ ω : Ω, ∑ a, len (ω.colour a) = card Ω * (card A * ∑ b, len b) := by
      simpa using card_nsmul_sum_colour (A := A) len
    simp [← sum_mul, sum_add_distrib, ← mul_sum, len, colours]
    ring

end Weaving

/-! ### Segments in the plane -/

namespace GeodesicFunctional

variable {F : GeodesicFunctional (𝓞 K)}

/-- Translation keeps the adelic log bounds made from the values of `F`, as `F` is invariant under
translation. -/
theorem push_add_mem_adelicLogBounds (q) (hq : q ∈ F.adelicLogBounds 𝒱) (a) :
    (.push (· + a) q.1, q.2) ∈ F.adelicLogBounds 𝒱 :=
  𝒱.push_mem_adelicLogBounds hq fun z hz => by simpa [F.comap_add_const] using hz

/-- The adelic log bounds made from the values of `F` bound lengths up to the excess `λ`, as a wire
has mass two and distances are binary logarithms. -/
theorem wire_mem_adelicLogBounds (v) :
    Functional.lengthBound (𝓞 K) (F.norm v + 𝒱.massCoeff) v ∈ F.adelicLogBounds 𝒱 := by
  rw [Functional.lengthBound, add_mul]
  exact 𝒱.add_massCoeff_mul_mem_adelicLogBounds (by simp [F.dist_eq_norm_sub]) (mass_wire_le ..)

/-- **Finitely many segments stay long.** For finitely many segments, from `p b` to `p b + v b`,
some functional obeys the right sides of Liouville's inequality for `F` at the weighted valued
points `𝒱` (`adelicLogBounds`), and gives the segments a total length of at least
`∑ (F.norm (v b) - 2)`: the loss is `2` (`IsLong`). -/
theorem isLong_adelicLogBounds :
    Functional.IsLong (O := 𝓞 K) F.norm (F.adelicLogBounds 𝒱) 2 := by
  intro B _ p v
  wlog nonempty : Nonempty B generalizing B p v
  · -- Without segments both sums are empty. Take the functional for a family of one segment.
    obtain ⟨f, hf, -⟩ := this Unit 0 0 inferInstance
    have : IsEmpty B := not_nonempty_iff.1 nonempty
    exact ⟨f, hf, by simp⟩
  -- The adelic log bounds form a monoid `U`, invariant under translation. Suppose that all
  -- functionals under `U` give a smaller length.
  by_contra! contra
  let q := p + v
  let U := F.adelicLogBounds 𝒱
  let L := ∑ b, F.dist (p b) (q b) - 2 * card B
  have short (f : Functional (𝓞 K) Plane) (below : U ≤ f.logBounds) :
      ∑ b, f.dist (p b) (q b) < L := by
    simpa [L, q, F.dist_eq_norm_sub, mul_comm] using
      contra f fun c y hy => below (push_add_mem_adelicLogBounds y hy c)
  -- Each tensor `a` has a bound in `U`, namely `log (F a) + λ log (mass a)`. So duality applies,
  -- and `U` implies this length for the product of the wires.
  have bounded (a) : ∃ x, (a, x) ≼ U := ⟨_, isAsympRestriction_of_mem
    (𝒱.add_massCoeff_mul_mem_adelicLogBounds (le_exp_log (F a) :) (le_exp_log a.mass))⟩
  have cheap : (∑ b, wire (𝓞 K) (p b) (q b), L * log 2) ≼ U := by
    refine rel_of_forall_lt bounded fun f below => ?_
    show f (∑ b, wire (𝓞 K) (p b) (q b)) < exp (L * log 2)
    simpa [← exp_sum, ← sum_mul, log_pos] using short f below
  -- Far out in the directions of the segment `b` lie `start b` and `stop b`. The segment and the
  -- ends of all segments are on the way between them, up to `η`.
  obtain ⟨η, pos, small⟩ : ∃ η > (0 : ℝ), card B * η < 1 :=
    exists_pos_mul_lt one_pos _
  have far (b) : ∃ s t, ∀ x ∈ Set.range p ∪ .range q,
      F.dist s x + F.dist x (x + v b) + F.dist (x + v b) t ≤ F.dist s t + η := by
    simpa only [F.dist_eq_norm_sub, add_sub_cancel_left] using
      F.norm.exists_nearly_straight_paths (v b) (Set.toFinite _) pos
  choose start stop straight using far
  -- So `ℓ b` bounds the lengths of the paths through an end `x`, and along the segment `b`.
  let ℓ (b) := F.dist (start b) (stop b) + η
  have woven : ∑ b, F.dist (start b) (stop b) ≤ ∑ b, ℓ b - 1 := by
    refine F.sum_dist_le_sum_sub_one (fun b x hx => ?through) (fun b => ?along) cheap
    case through =>
      -- Go on from `x` by way of `x + v b`.
      grw [F.dist_triangle x (x + v b) (stop b), ← add_assoc, straight b x hx]
    case along => exact straight b (p b) (.inl ⟨b, rfl⟩)
  -- The distances cancel.
  have large : 1 ≤ card B * η := by simpa [ℓ, sum_add_distrib, add_sub_assoc] using woven
  exact small.not_ge large

end GeodesicFunctional

end Tensor

end

/- Original module New.Model.Geodesic.NormedPlane.Existence -/
@[expose] public section

/-!
# From a non-tree metric to a normed plane

The folder `NormedPlane` is the geometric half of step 2. This file turns the non-tree functional of
step 1 into a geodesic functional, one on a normed plane; `Minimal` (main theorem
`HasNonTreeFunctional.exists_isCurved_isMinimal`) then chooses the axes and a minimal one. `𝓞 K`
is the ring of integers of a number field, and the value of a functional on the
`2 × 2` identity matrix with legs at `p`, `q` is `2 ^ dist p q` for a pseudometric. A geodesic
functional is one on `ℝ²` with `dist p q = ν (q - p)` for a norm `ν` (`Basic`); "a normed plane"
below means such a functional.

Main result (`HasNonTreeFunctional.nonempty_geodesicFunctional`): if the metric of some functional
violates the four-point condition of trees, there is a normed plane. Two points `a`, `b` are joined
by a geodesic, made of the random points that are `b` with probability `r` and else `a`
(`RandomPoint`). The three steps are the sections of the file, read from the end. All have the same
conclusion, and each proves the hypotheses of the next.

1. *A strip* (`nonempty_geodesicFunctional_of_gromovProduct_lt`). In a tree the geodesics from `q`
   to `a` and to `b` run together as far as the Gromov product
   `(dist q a + dist q b - dist a b) / 2`; the four points give a triangle in which they are apart
   at a smaller distance `ρ` from `q`. Join `q` to the points of the side `a b` by geodesics (rays,
   `exists_polarCoordinates`). Their points at a distance near `ρ` from `q` form a Lipschitz path,
   whose ends at `ρ` are apart. With the rays as verticals and these paths as horizontals this is a
   strip (`ruledStrips`).
2. *A straight middle line* (`nonempty_geodesicFunctional_of_strip`). By compactness some such
   strip is widest: the ends of its middle line are at the greatest distance `σ`. A part of length
   `w`, magnified, is a strip too, so its ends are at most `w σ` apart. Three parts add up to at
   most `σ`, so the triangle inequality forces equality, and the middle line is a geodesic. Magnify
   it without end and pass to a limit.
3. *A norm* (`nonempty_geodesicFunctional_of_axis`). Along the verticals the values are log-convex
   and bounded, so constant. Hence all horizontals are geodesics, the same holds along them, and
   `dist p q = N (q - p)`. Busemann convexity gives `N (r w) ≤ r N w` for `0 ≤ r ≤ 1`, and with the
   triangle inequality `N` is homogeneous.
-/

open Filter Topology Set NumberField

namespace Tensor

open RandomPoint

variable {K P : Type} [Field K] [NumberField K]

namespace Functional

/-! ### Normed planes

`f.HasSpeedAlong v σ` says that all lines in the direction `v` are geodesics of the speed `σ`. If
the distance from `p` to `p + w` also has a bound that does not depend on `p`, translations along
them keep the values of `f` (*sliding*, `HasSpeedAlong.comap_add_smul`). -/

variable {f : Functional (𝓞 K) Plane} {L σ : ℝ}

/-- **Two families of parallel geodesics**, the verticals and the horizontals. Let the wire
distances `f.dist p q` lie between `|q₂ - p₂|` and `L |q₁ - p₁| + |q₂ - p₂|`, and let the first axis
be a geodesic of a speed `σ > 0`. Then there is a geodesic functional, that is, a functional on the
plane whose distances come from a norm. The proof shows that `f` itself is one. -/
theorem nonempty_geodesicFunctional_of_axis (hσ : 0 < σ)
    (bounds : ∀ p q, f.dist p q ∈ Icc |q.2 - p.2| (L * |q.1 - p.1| + |q.2 - p.2|))
    (axis : ∀ x x', f.dist (x, 0) (x', 0) = |x' - x| * σ) :
    Nonempty (GeodesicFunctional (𝓞 K)) := by
  -- The verticals are geodesics. Sliding along them to the axis shows that the horizontals are too.
  have up : f.HasSpeedAlong (0, 1) 1 := fun (x, y) s => by simpa using bounds (x, y) (x, y + s)
  have bounded (p w) : f.dist p (p + w) ≤ L * |w.1| + |w.2| := by simpa using (bounds p (p + w)).2
  have across : f.HasSpeedAlong (1, 0) σ := fun (x, y) s => by
    rw [← up.comap_add_smul bounded (-y)]
    simp [axis]
  -- Slide in both directions: `f` is invariant, so all translates of `w` have the same length
  -- `N w`.
  have invariant (p : Plane) : f.comap (· + p) = f :=
    calc _ = (f.comap (· + p.2 • (0, 1))).comap (· + p.1 • (1, 0)) := by
          simp [Function.comp_def, add_assoc]
      _ = f := by rw [up.comap_add_smul bounded, across.comap_add_smul bounded]
  obtain ⟨N, eq⟩ : ∃ N : Plane → ℝ, ∀ p q, f.dist p q = N (q - p) :=
    ⟨f.dist 0, fun p q => by simpa using congrArg (dist · 0 (q - p)) (invariant p)⟩
  have zero : N 0 = 0 := by simpa using (eq 0 0).symm
  have add_le (v w) : N (v + w) ≤ N v + N w := by simpa [eq] using f.dist_triangle 0 v (v + w)
  -- By convexity along the two families, shrinking a vector shrinks its length in proportion.
  have shrink (w : Plane) {r : ℝ} (hr : r ∈ Icc 0 1) : N (r • w) ≤ r * N w := by
    simpa [eq, zero, Prod.smul_def, Prod.sub_def] using f.dist_le_of_isBetween hr
      (across.isBetween (w.1, 0) 0 (-w.1) hr) (up.isBetween (w.1, 0) 0 w.2 hr)
  -- Any multiple of `w` is made of `n` equal short pieces.
  have smul_le (t : ℝ) (w) : N (t • w) ≤ |t| * N w := by
    wlog ht : 0 ≤ t generalizing t
    · have symm : N (t • w) = N (-t • w) := by simpa [eq] using f.dist_comm 0 (t • w)
      simpa [symm] using this (-t) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have pos := ht.trans_lt hn
    calc N (t • w) = N (∑ _ : Fin n, (t / n) • w) := by
          simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ pos.ne']
      _ ≤ ∑ _ : Fin n, t / n * N w := by
          grw [Finset.le_sum_of_subadditive N zero.le add_le,
            shrink w (unitInterval.div_mem ht pos.le hn.le)]
      _ = _ := by simp [abs_of_nonneg ht, field]
  -- The seminorm `N` is positive on the axis and off it.
  refine ⟨f, .ofSMulLE N zero add_le smul_le, fun (x, y) ne => show 0 < N (x, y) from ?_, eq⟩
  obtain rfl | slanted := eq_or_ne y 0
  · calc 0 < |x| * σ := by simpa [hσ] using ne
      _ = N (x, 0) := by simpa [eq] using (axis 0 x).symm
  · calc 0 < |y| := abs_pos.2 slanted
      _ ≤ N (x, y) := by simpa [eq] using (bounds 0 (x, y)).1

/-! ### Magnifying a strip -/

variable {η η' r : ℝ}

variable (K L η) in
/-- The functionals on the plane whose distances are at most `L |Δx| + |Δy|`, and at least `|Δy|` in
the strip `|y| ≤ η`. So in the strip the verticals are geodesics of unit speed, and the horizontals
are `L`-Lipschitz paths. Magnification divides lengths and distances alike, so it keeps `L` and
widens the strip. -/
def ruledStrips : Set (Functional (𝓞 K) Plane) :=
  {f | ∀ p q, f.dist p q ≤ L * |q.1 - p.1| + |q.2 - p.2|} ∩
    {f | ∀ p q, |p.2| ≤ η → |q.2| ≤ η → |q.2 - p.2| ≤ f.dist p q}

theorem isClosed_ruledStrips : IsClosed (ruledStrips K L η) := by
  simp only [ruledStrips, Set.ofPred_forall]
  apply IsClosed.inter <;> repeat refine isClosed_iInter fun _ => ?_
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

variable (f) in
/-- The magnification at the point `c` by the factor `1 / r`: the new distance of `p` and `q` is the
old distance of `r p + c` and `r q + c`, divided by `r` (`Functional.scale`). -/
noncomputable abbrev magnify (c : Plane) (hr : 0 < r) : Functional (𝓞 K) Plane :=
  (f.comap (r • · + c)).scale (inv_pos.2 hr)

/-- Let `f` obey the bounds of `ruledStrips` for the strip `|y| ≤ η`. Its magnification (`magnify`)
by the factor `1 / r` at a point of the first axis obeys them for the strip `|y| ≤ η'`, if
`r η' ≤ η`. -/
theorem magnify_mem_ruledStrips (hf : f ∈ ruledStrips K L η) (u) (hr : 0 < r) (le : r * η' ≤ η) :
    f.magnify (u, 0) hr ∈ ruledStrips K L η' := by
  -- Widths, heights and distances are all divided by `r`.
  let A (p : Plane) := r • p + (u, 0)
  have inside {p : Plane} (hp : |p.2| ≤ η') : |(A p).2| ≤ η := by
    grw [← le, ← hp]
    simp [A, abs_of_pos hr]
  refine ⟨fun p q => ?_, fun p q hp hq => ?_⟩
  · simpa [A, inv_mul_le_iff₀ hr, ← mul_sub, abs_of_pos hr, mul_add, mul_left_comm]
      using hf.1 (A p) (A q)
  · simpa [A, le_inv_mul_iff₀ hr, ← mul_sub, abs_of_pos hr]
      using hf.2 (A p) (A q) (inside hp) (inside hq)

/-- **From a strip to a plane.** Let the distances of `f` be at most `L |Δx| + |Δy|`, and at least
`|Δy|` in the strip `|y| ≤ η`, where `η > 0` (`ruledStrips`). If `(0, 0)` and `(1, 0)` have positive
distance, there is a geodesic functional, one whose distances come from a norm on the plane. -/
theorem nonempty_geodesicFunctional_of_strip (hf : f ∈ ruledStrips K L η) (hη : 0 < η)
    (apart : 0 < f.dist (0, 0) (1, 0)) : Nonempty (GeodesicFunctional (𝓞 K)) := by
  -- Take the strip `g` in which the distance `σ` of the two points is greatest.
  have compact : IsCompact (ruledStrips K L η) :=
    isCompact_of_dist_le isClosed_ruledStrips 0 fun p => ⟨_, fun g hg => hg.1 0 p⟩
  obtain ⟨g, hg, widest⟩ :=
    compact.exists_isMaxOn ⟨f, hf⟩ (continuous_dist (0, 0) (1, 0)).continuousOn
  set σ := g.dist (0, 0) (1, 0)
  have hσ : 0 < σ := apart.trans_le (widest hf)
  -- A magnified part of the segment between them is no longer. By the triangle inequality it is no
  -- shorter either, so the segment is a geodesic.
  have part {u w} (hu : 0 ≤ u) (le : u ≤ w) (hw : w ≤ 1) : g.dist (u, 0) (w, 0) ≤ (w - u) * σ := by
    obtain rfl | lt := le.eq_or_lt
    · simp
    have mem : g.magnify (u, 0) (sub_pos.2 lt) ∈ ruledStrips K L η :=
      magnify_mem_ruledStrips hg _ _ (mul_le_of_le_one_left hη.le (by linarith))
    simpa [inv_mul_le_iff₀, lt] using widest mem
  have segment {u w} (hu : u ∈ Icc 0 1) (hw : w ∈ Icc 0 1) :
      g.dist (u, 0) (w, 0) = |w - u| * σ := by
    wlog le : u ≤ w generalizing u w
    · rw [g.dist_comm, abs_sub_comm, this hw hu (le_of_not_ge le)]
    rw [abs_of_nonneg (sub_nonneg.2 le)]
    linarith [part le_rfl hu.1 hu.2, part hu.1 le hw.2, part hw.1 hw.2 le_rfl,
      g.dist_triangle (0, 0) (u, 0) (1, 0), g.dist_triangle (u, 0) (w, 0) (1, 0)]
  -- Magnify `g` at the middle of the segment, with units that tend to zero, and take a limit `h`.
  let Z (s : ℝ) := g.magnify (2⁻¹, 0) (Real.exp_pos s)
  have small (x) : Tendsto (Real.exp · * x) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.mul_const x
  have wide (η') : ∀ᶠ s in atBot, Z s ∈ ruledStrips K L η' :=
    ((small η').eventually_le_const hη).mono fun s => magnify_mem_ruledStrips hg _ _
  obtain ⟨h, -, limit⟩ := compact.exists_mapClusterPt (le_principal_iff.2 (wide η))
  -- The bounds hold in the whole plane, and the first axis is a geodesic of the speed `σ`.
  have bounds (p q : Plane) : h.dist p q ∈ Icc |q.2 - p.2| (L * |q.1 - p.1| + |q.2 - p.2|) :=
    have ⟨upper, lower⟩ := isClosed_ruledStrips.mem_of_mapClusterPt limit (wide (max |p.2| |q.2|))
    ⟨lower p q (le_max_left ..) (le_max_right ..), upper p q⟩
  have axis (x x') : h.dist (x, 0) (x', 0) = |x' - x| * σ := by
    have inside (x) : ∀ᶠ s in atBot, Real.exp s * x + 2⁻¹ ∈ Icc 0 1 :=
      ((small x).add_const _).eventually_mem (Icc_mem_nhds (by norm_num) (by norm_num))
    refine (isClosed_eq (continuous_dist ..) continuous_const).mem_of_mapClusterPt limit ?_
    filter_upwards [inside x, inside x'] with s hx hx'
    simp [Z, segment hx hx', ← mul_sub, σ, mul_assoc]
  exact nonempty_geodesicFunctional_of_axis hσ bounds axis

/-! ### Polar coordinates -/

variable {G : Functional (𝓞 K) P}

/-- The distance from a fixed point `q` is `1`-Lipschitz. -/
theorem abs_dist_sub_dist_le (G : Functional (𝓞 K) P) (q p p' : P) :
    |G.dist q p' - G.dist q p| ≤ G.dist p p' := by
  grind [G.dist_triangle q p p', G.dist_triangle q p' p, G.dist_comm p p']

/-- A geodesic from `a` to `b` stays at the distance at least `(a | b)_q` from `q`. -/
theorem IsBetween.gromovProduct_le {a c b : P} (h : G.IsBetween r a c b) (q : P) :
    G.gromovProduct q a b ≤ G.dist q c := by
  rw [gromovProduct]
  linarith [G.dist_triangle q c a, G.dist_triangle q c b, G.dist_comm c a, h.left, h.right]

/-- **Polar coordinates.** Join `q` to each point `p` by a geodesic (a ray), and let `(p, y)` stand
for its point at the distance `y` from `q`, or for the nearer end if there is none. Distances are
Lipschitz in these coordinates. They are at least what they are in a tree, where the rays to `p` and
`p'` run together as far as the Gromov product `(p | p')_q` (`gromovProduct`) and then part. -/
theorem exists_polarCoordinates (G : Functional (𝓞 K) P) (q : P) : ∃ E : Functional (𝓞 K) (P × ℝ),
    (∀ p p' y z, E.dist (p, y) (p', z) ≤ 3 * G.dist p p' + |z - y|) ∧
    ∀ ⦃p p' y z⦄, y ∈ Icc 0 (G.dist q p) → z ∈ Icc 0 (G.dist q p') →
      max |z - y| (y + z - 2 * G.gromovProduct q p p') ≤ E.dist (p, y) (p', z) := by
  -- The rays consist of random points. Let `R p y` be at the fraction `r p y` of the way to `p`.
  obtain ⟨E, hE⟩ := G.exists_isMeanExtension
  have fraction (p y) : ∃ r ∈ Icc 0 1, r * G.dist q p = max 0 (min y (G.dist q p)) :=
    intermediate_value_Icc zero_le_one (f := (· * G.dist q p)) (by fun_prop)
      (by simp [G.dist_nonneg])
  choose r hr radius using fraction
  let R (p y) := along q p (r p y)
  refine ⟨E.comap fun x => R x.1 x.2, fun p p' y z => ?upper, fun p p' y z hy hz => ?lower⟩
  case upper =>
    grw [dist_comap, hE.dist_along_le (hr ..) (hr ..), radius, radius]
    grind [G.abs_dist_sub_dist_le q p p']
  case lower =>
    have ray {p y} (hy : y ∈ Icc 0 (G.dist q p)) :
        E.dist (of q) (R p y) = y ∧ E.dist (R p y) (of p) = G.dist q p - y := by
      simpa [isBetween_iff, hE.dist_of, sub_mul, radius, hy.1, hy.2] using
        hE.isBetween_along (hr p y) q p
    -- Compare the distances from `q`, and go from `p` to `p'` by way of the two points.
    have radii : |z - y| ≤ E.dist (R p y) (R p' z) := by
      simpa [ray hy, ray hz] using E.abs_dist_sub_dist_le (of q) (R p y) (R p' z)
    have detour : G.dist p p' ≤ G.dist q p - y + E.dist (R p y) (R p' z) + (G.dist q p' - z) := by
      grw [← (ray hy).2, ← (ray hz).2, E.dist_comm _ (of p), ← E.dist_triangle, ← E.dist_triangle,
        hE.dist_of]
    rw [dist_comap, gromovProduct]
    exact max_le radii (by linarith)

/-- **From a non-tree to a plane.** In a tree `(a | a')_q ≥ min (a | b)_q (a' | b)_q` for the Gromov
products at `q`. If this fails for the distances of `F`, there is a geodesic functional, that is, a
functional on the plane whose distances come from a norm.
```
        q                    q
       /|\                   |
     · - - ·   radius ρ      ·
     /  |  \                 |
    a - - - b            a - - - b
      plane                tree
```
Take `ρ` between the two sides of the inequality. Then the geodesics from `q` to `b` and to one of
`a`, `a'`, say `a`, are apart at the distance `ρ` from `q`. Join `q` to all points of a geodesic
from `a` to `b`; near the distance `ρ` these rays are the verticals of a strip (`ruledStrips`). The
point `(x, y)` of the plane lies at the distance `ρ + y` on the ray to the fraction `x` of the side,
with both numbers clamped to their ranges. -/
theorem nonempty_geodesicFunctional_of_gromovProduct_lt {F : Functional (𝓞 K) P} {q a a' b : P}
    (gap : F.gromovProduct q a a' < min (F.gromovProduct q a b) (F.gromovProduct q a' b)) :
    Nonempty (GeodesicFunctional (𝓞 K)) := by
  -- Take polar coordinates on the random points. The rays to `a` and `a'` are apart at the radius
  -- `ρ`, so for one of these corners `c` the rays to `c` and `b` are apart.
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  obtain ⟨E, upper, lower⟩ := G.exists_polarCoordinates (of q)
  obtain ⟨ρ, above, below⟩ := exists_between gap
  rw [lt_min_iff] at below
  have pos : 0 < ρ := (F.gromovProduct_nonneg ..).trans_lt above
  obtain ⟨c, lt, apart⟩ : ∃ c, ρ < F.gromovProduct q c b ∧ 0 < E.dist (of c, ρ) (of b, ρ) := by
    -- Both rays reach the radius `ρ`, as `(x | b)_q ≤ dist q x`. So `lower` applies.
    have reach {x} (lt : ρ < F.gromovProduct q x b) : ρ ∈ Icc 0 (G.dist (of q) (of x)) := by
      grind [gromovProduct, hG.dist_of, F.dist_triangle q x b]
    have parted : ρ + ρ - 2 * F.gromovProduct q a a' ≤ E.dist (of a, ρ) (of a', ρ) := by
      simpa [gromovProduct, hG.dist_of] using
        le_of_max_le_right (lower (reach below.1) (reach below.2))
    by_contra! together
    linarith [together a below.1, together a' below.2,
      E.dist_triangle (of a, ρ) (of b, ρ) (of a', ρ), E.dist_comm (of a', ρ) (of b, ρ)]
  -- The side `γ` from `c` to `b` stays `(c | b)_q` away from `q`.
  let γ (u : ℝ) := along c b (projIcc 0 1 zero_le_one u)
  have lipschitz (u v) : G.dist (γ u) (γ v) ≤ F.dist c b * |v - u| := by
    grw [hG.dist_along_le (Subtype.prop _) (Subtype.prop _), ← sub_mul, abs_mul,
      abs_projIcc_sub_projIcc]
    simp [mul_comm, abs_of_nonneg (F.dist_nonneg c b)]
  have long (u) : F.gromovProduct q c b ≤ G.dist (of q) (γ u) := by
    simpa [gromovProduct, hG.dist_of] using
      (hG.isBetween_along (Subtype.prop _) c b).gromovProduct_le (of q)
  -- The rays to its points are the verticals of a strip `f` about the radius `ρ`. They are so long
  -- that the radii within `η` of `ρ` lie on them.
  let η := min ρ (F.gromovProduct q c b - ρ)
  have inside {p : Plane} (hp : |p.2| ≤ η) : ρ + p.2 ∈ Icc 0 (G.dist (of q) (γ p.1)) := by
    grind [long p.1]
  let f := E.comap fun p : Plane => (γ p.1, ρ + p.2)
  have strip : f ∈ ruledStrips K (3 * F.dist c b) η := by
    refine ⟨fun p p' => ?_, fun p p' hp hp' => ?_⟩
    · grw [dist_comap, upper, lipschitz, add_sub_add_left_eq_sub, mul_assoc]
    · simpa [f] using le_of_max_le_left (lower (inside hp) (inside hp'))
  exact nonempty_geodesicFunctional_of_strip strip (lt_min pos (sub_pos.2 lt))
    (by simpa [f, γ] using apart)

end Functional

/-- **A normed plane.** If the wire metric of some functional on the four points `0`, `1`, `2`, `3`
breaks the four-point condition of tree metrics, there is a geodesic functional, one whose wire
metric is that of a normed plane. -/
theorem HasNonTreeFunctional.nonempty_geodesicFunctional (h : HasNonTreeFunctional K) :
    Nonempty (GeodesicFunctional (𝓞 K)) := by
  obtain ⟨F, not_tree⟩ := h
  -- The hypothesis, in Gromov products at `3`.
  have gap : F.gromovProduct 3 0 2 < min (F.gromovProduct 3 0 1) (F.gromovProduct 3 2 1) := by
    grind [F.dist_comm, Functional.gromovProduct]
  exact F.nonempty_geodesicFunctional_of_gromovProduct_lt gap

end Tensor

end
