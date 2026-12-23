module
public import ArithmeticBlocks.Foundations
public import Mathlib

/- Derived from abc-lean 6b1a33c. Imports grouped and file scopes isolated.
   See LICENSE, NOTICE and the provenance manifest. -/

/- Original module Lib.ValuedLattice.RealFiltration.Rescale -/
@[expose] public section

/-!
# Dividing the dimension function of a metric lattice

A map that multiplies dimensions by `n`, such as `S ↦ S ⊕ ⋯ ⊕ S ⊆ Vⁿ` for subspaces `S` of `V`,
preserves them once the dimension of the target is divided by `n`; it then acts on filtrations
(`RealFiltration.map`). The proof uses this to compare lattices modulo `π ^ n` with `n` copies of
those modulo `π` (`New.Foundations.Place.Reduction`), and subbundles on `ℙ¹` with spaces of
polynomials of degree less than `n` (step 5 of the overview, Digits).

Let `L` be a complete metric lattice, with the dimension `val`. The lattice `Rescaled L n` is `L`
with the dimension `val / n`. A filtration `x` of `L` is also a filtration `x.rescale n` of
`Rescaled L n`. Unlike in the multiple `t • x`, the jumps stay fixed; only their multiplicities are
divided by `n`. Sums are unchanged (`rescale_coneAdd`), and inner products are divided by `n`
(`inner_rescale`), so norms and distances are divided by `√n`.
-/

open MeasureTheory MetricLattice CompleteMetricLattice
open scoped RealInnerProductSpace CatZeroCone

/-- The metric lattice `L` with its dimension function `val` divided by `n`. For example, the
subspaces of `Vⁿ` are rescaled so that `Sⁿ` has the same dimension as the subspace `S` of `V`. -/
def MetricLattice.Rescaled (L : Type*) (_n : ℕ+) := L

variable {L : Type*} [CompleteMetricLattice L] (n : ℕ+)

/-- The distance of the rescaled lattice is that of `L` divided by `n`. -/
noncomputable instance : MetricSpace (Rescaled L n) where
  dist (a b : L) := dist a b / n
  dist_self (a : L) := by simp
  dist_comm (a b : L) := by rw [dist_comm]
  dist_triangle (a b c : L) := by grw [dist_triangle a b c, add_div]
  eq_of_dist_eq_zero {a b : L} zero := by simpa using! zero

/-- The rescaled lattice has the order of `L` and the dimension function `val / n`. -/
noncomputable instance : CompleteMetricLattice (Rescaled L n) where
  toLattice := inferInstanceAs (Lattice L)
  toBoundedOrder := inferInstanceAs (BoundedOrder L)
  val (a : L) := val a / n
  val_sup_add_val_inf (a b : L) := by
    simpa only [add_div] using! congrArg (· / (n : ℝ)) (val_sup_add_val_inf a b)
  dist_eq (a b : L) := by simpa only [sub_div] using! congrArg (· / (n : ℝ)) (dist_eq a b)
  val_bot := by simpa only [zero_div] using! congrArg (· / (n : ℝ)) (val_bot (L := L))
  toCompleteSpace := by
    -- The identity multiplies distances by `n`.
    let f : Rescaled L n →ᵈ L :=
      .mkOfDistEq id ⟨n, by simp, fun a b => (mul_div_cancel₀ _ (by simp)).symm⟩
    exact ((Dilation.isUniformInducing f).completeSpace_congr Function.surjective_id).2
      inferInstance

namespace RealFiltration

variable (x y : RealFiltration L)

/-- A filtration `x` of `L` as a filtration of the rescaled lattice, with the same element `x_a` at
every real number `a`. -/
noncomputable def rescale : RealFiltration (Rescaled L n) :=
  x.mapLipschitz (L' := Rescaled L n) (.id L)
    (.mk_one fun _ _ => div_le_self dist_nonneg (mod_cast n.pos))

/-- Rescaling commutes with the sum of filtrations. -/
theorem rescale_coneAdd : (x ∔ y).rescale n = x.rescale n ∔ y.rescale n :=
  eq_coneAdd_of_step_mem_uIcc (step_coneAdd_mem_uIcc x y)

/-- Rescaling divides inner products by `n`. -/
theorem inner_rescale : ⟪x.rescale n, y.rescale n⟫ = (n : ℝ)⁻¹ * ⟪x, y⟫ := by
  simp only [inner_eq_lovasz_lovasz, ← lovasz_const_mul]
  simp only [← div_eq_inv_mul]
  rfl

end RealFiltration

end

/- Original module Lib.LinearAlgebra.MatrixOnTuples -/
@[expose] public section

/-!
# Matrices acting on tuples of elements of a module

This file lets a matrix of scalars act on tuples of vectors. For a commutative ring `R` and an
`R`-module `W`, a `κ × ι` matrix `t` over `R` defines the linear map `W ^ ι → W ^ κ` that sends `x`
to the tuple of the sums `∑ i, t k i • x i` (`Matrix.onTuples`), linearly in `t`. Products of
matrices act by composition (`Matrix.onTuples_mul`), the action commutes with linear maps of `W`
(`Matrix.onTuples_comp`), and block matrices act block by block. The *selection matrix* of a map `f`
of index sets is the matrix of zeros and ones that acts by `x ↦ x ∘ f` (`Matrix.selectionMatrix`).

The action is used in `New.Foundations.RankModule`, to state linear equations with
coefficients in `R` and unknowns in `W`.
-/

universe u

namespace Sum

variable {α β γ : Type*} {p : (α ⊕ β → γ) → Prop}

theorem exists_fun_iff_exists_elim : (∃ z, p z) ↔ ∃ x y, p (Sum.elim x y) := exists_sum p

theorem forall_fun_iff_forall_elim : (∀ z, p z) ↔ ∀ x y, p (Sum.elim x y) := forall_sum

theorem elim_eq_zero_iff [Zero γ] {x : α → γ} {y : β → γ} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← elim_zero_zero, elim_eq_iff]

end Sum

namespace Matrix

variable {R : Type} [CommRing R] {ι κ μ ν : Type}

/-- The linear map `W ^ ι → W ^ κ` defined by a matrix `t` of scalars, for any module `W`: the entry
`k` of the image of `x` is `∑ i, t k i • x i`. It is linear in `t` too. For `W = R` it is the
product of a matrix and a vector. -/
def onTuples {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] :
    Matrix κ ι R →ₗ[R] (ι → W) →ₗ[R] (κ → W) :=
  .mk₂ R (fun t x k => ∑ i, t k i • x i)
    (by simp [funext_iff, add_smul, Finset.sum_add_distrib])
    (by simp [funext_iff, mul_smul, Finset.smul_sum])
    (by simp [funext_iff, Finset.sum_add_distrib])
    (fun c => by simp [funext_iff, Finset.smul_sum, smul_comm c])

open Classical in
/-- The matrix that picks out the coordinates `f k`, so that it maps `x` to `x ∘ f`. Its row `k` has
a one in the column `f k` and zeros elsewhere. -/
noncomputable def selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R :=
  of fun k i => if i = f k then 1 else 0

variable {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] [Fintype κ]

theorem onTuples_apply (t : Matrix μ ι R) (x : ι → W) (k : μ) :
    t.onTuples x k = ∑ i, t k i • x i := rfl

attribute [local simp] onTuples_apply Matrix.one_apply

/-- A product of matrices acts on tuples by composition. -/
theorem onTuples_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    (s * t).onTuples x = s.onTuples (t.onTuples x) := by
  ext m
  simpa [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm

@[simp] theorem onTuples_one [DecidableEq ι] (x : ι → W) :
    (1 : Matrix ι ι R).onTuples x = x := by
  simp [funext_iff]

/-- The action of a matrix on tuples commutes with linear maps of the module. -/
theorem onTuples_comp {W' : Type u} [AddCommGroup W'] [Module R W'] (f : W →ₗ[R] W')
    (t : Matrix μ ι R) (x : ι → W) : t.onTuples (f ∘ x) = f ∘ t.onTuples x := by
  simp [funext_iff]

/-! ### Block matrices -/

theorem onTuples_fromCols (s : Matrix μ ι R) (t : Matrix μ κ R) (x : ι ⊕ κ → W) :
    (fromCols s t).onTuples x = s.onTuples (x ∘ Sum.inl) + t.onTuples (x ∘ Sum.inr) := by
  simp [funext_iff]

theorem onTuples_fromRows (s : Matrix μ ι R) (t : Matrix ν ι R) (x : ι → W) :
    (fromRows s t).onTuples x = Sum.elim (s.onTuples x) (t.onTuples x) := by
  simp [funext_iff]

/-- If the columns are partitioned into blocks by `e`, the action of `t` is the sum of the actions
of its blocks of columns on the corresponding parts of the tuple. -/
theorem onTuples_eq_sum_onTuples_submatrix {τ : κ → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι)
    (t : Matrix μ ι R) (x : ι → W) :
    t.onTuples x = ∑ j, (t.submatrix id (e ∘ .mk j)).onTuples (x ∘ e ∘ .mk j) := by
  simp [funext_iff, ← e.sum_comp, Fintype.sum_sigma]

/-! ### Selection matrices -/

open scoped Classical

@[simp] theorem onTuples_selectionMatrix (f : μ → ι) (x : ι → W) :
    (selectionMatrix R f).onTuples x = x ∘ f := by
  simp [funext_iff, selectionMatrix]

/-- Multiplying on the left by the selection matrix of `f` picks out the rows `f k`. -/
theorem selectionMatrix_mul (f : μ → ι) (t : Matrix ι ν R) :
    selectionMatrix R f * t = t.submatrix f id := by
  simp [← ext_iff, selectionMatrix, Matrix.mul_apply]

theorem selectionMatrix_map {S : Type} [CommRing S] (φ : R →+* S) (f : μ → ν) :
    (selectionMatrix R f).map φ = selectionMatrix S f := by
  simp [← ext_iff, selectionMatrix]

end Matrix

end

/- Original module New.Foundations.RankModule.Premodule -/
@[expose] public section

/-!
# Premodules and valued modules

This file opens the part `Foundations` (the *Basics* of the overview). Its central notion is in
`RankModule.Defs`, whose short head may be read first; the present file is its technical base.

**The part** is read in the order `RankModule`, `Place`, `Filtration` (its `BusemannPairing` and
`FiltrationPairing` before `Place.Pairing`), `Sections`. It rests on `Lib` alone. `RankModule` is
linear algebra in which subspaces have a real dimension. `Place` describes lattices at a place by
axioms, recovers subspaces as compatible sequences of lattices modulo `π ^ n`, and proves the local
term of the slope inequality (`pair_indicator_add_index_le`). `Filtration` treats flags with real
jumps as random variables and gives the rules of the local pairing `b (y, x)` of two flags
(`FiltrationPairing`). `Sections` interpolates flags along `ℙ¹` by the Harder–Narasimhan filtration
(`harderNarasimhanFiltration_eq`).

One function `val` occurs throughout. On subspaces it is the *dimension* (`dim`), on lattices the
*log volume*, a length relative to the base lattice, and on subbundles and rays the *rank*. In the
comments *degree* is kept for polynomials, gradings, bundles on `ℙ¹` and the Arakelov degree of
step 4.

**The folder.** Steps 3 to 8 of the overview compute with subspaces and filtrations in a rank
module. The Gaussian model (step 3) starts from numbers alone, real functions of matrices that
behave like log volumes of sums of lattices, and the folder builds a module that has such lattices
(main file `RankModule.LogVolume`). Its submodules begin as formulas, pairs of matrices with a
number attached. Formulas have no elements, and this is why the first notion below has none. There
are four layers:

* `Premodule` (this file): objects without elements, two operations and a real value.
* `ValuedModule` (this file): the value is strictly increasing; then the objects are submodules of
  the powers `W ^ ι` of a module `W` (`RankModule.Points`).
* `RankModule` (`RankModule.Defs`): complete, with `0` and `W ^ ι` among the objects, and the value
  a dimension. Think of the subspaces of `(K ^ N) ^ ι`, dimensions divided by `N`.
* `PlaceModule` (next folder): complete, with objects like lattices over a valuation ring.

Read `Premodule`, `Points` (its proofs can be skipped), `Defs`, `Operations`, `Products`, `Hom`,
`Definable`, `Continuity`, `Dimension`, `Filtration`, `Subquotient`, `Completion`, `GeneratedHom`
and `LogVolume`; `Levels` is first read in step 5.

**This file.** Let `R` be a commutative ring, `ι`, `κ` finite types and `t` a matrix over `R`. An
*object* of *arity* `ι` (`Premodule.Obj`) stands for a submodule of `W ^ ι`. The set `hom A B`
stands for the `t` with `t A ⊆ B`, and `A ≤ B` means `1 ∈ hom A B`. The *two operations* are the
*relative image* `t A + B` (`mapSup`) and the *relative preimage* `A ∩ t⁻¹ B` (`infComap`). The
*value* `val` is a monotone real function of objects, not a valuation of a field, with the *modular
law* `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`. One model is subspaces with their dimension.
The other is `O`-lattices in `K ^ ι`, for a discrete valuation ring `O`, with their log volume,
`val (π ^ a O) = -a`; here `0` is no object. For `A = O`, `t = (π)`, `B = π ^ 2 O` both operations
give `π O`, and the law reads `-1 - 1 = 0 - 2`. Main result
(`Premodule.dist_mapSup_add_dist_infComap_le`): the two operations contract the pseudometric
`2 val (A + A') - val A - val A'`, so they pass to the completion.

## Glossary

These words of the later files of the folder are not needed in this one.

* *points* (`ValuedModule.points`): the submodule of `W ^ ι` that an object stands for.
* *subspace* (`ValuedModule.Sub`): an object of a valued module, read as its points; not every
  submodule is one.
* *box*, *power* (`Sub.box`, `Sub.pow`): `∏ i, U i` and `U ^ ι`, for subspaces `U i`, `U` of `W`.
  The image of a box under a matrix with columns `v i` is the *span* `∑ i, v i • U i`.
* *lax* (`IsLax`): said of a function `f` on subspaces if `t A ≤ B` implies `t (f A) ≤ f B`.
* *reduction* (`ValuedModule.Reduction`): a lax function along a change of scalars that preserves
  differences of values, like `A ↦ A ∩ Oⁿ` modulo a prime.
* *map of valued modules* (`ValuedModule.Hom`): a reduction without change of scalars that commutes
  with the two operations.
* *definable subspace* (`IsDefinableFrom`): one built from given subspaces, `0` and `W` by the two
  operations. The given subspaces *generate* if their definable subspaces are dense.
* *formula* (`PPFormula`): a positive primitive formula `∃ x, x j ∈ U (a j) ∧ k x = 0 ∧ p x = y`,
  given by matrices `k`, `p` with labelled columns, `k` stacked on `p` surjective.
* *filtration* (`RankModule.Filtration`): a decreasing left-continuous family of subspaces of `W`
  with real index and finite second moment; its members are its *steps*.
* *subquotient* (`Subquotient`): a topologically closed family of subspaces, stable under the two
  operations, with least and greatest members `b`, `a`; it imitates the submodules of `a / b`.
* *log volume* (`LogVolume`): a function of matrices with labelled columns that on surjective ones
  imitates the log volume of `∑ i, v i • U i`.
-/

/-- Linear algebra without elements: objects that stand for submodules of the finite powers `W ^ ι`
of an `R`-module, the matrices that map one object into another, the operations `t A + B` and
`A ∩ t⁻¹ B` given by their universal properties, and a monotone modular real function `val`. The
simplest example is the family of all subspaces of the powers of a finite-dimensional vector space,
with the dimension. For the lattices in the powers of the fraction field of a discrete valuation
ring, with `val B - val A` the length of `B / A` when `A ≤ B`, the modular law comes from
`A / (A ∩ t⁻¹ B) ≃ (t A + B) / B`. The notion needs no module, so it passes to formulas and to
completions. -/
structure Premodule (R : Type) [CommRing R] where
  /-- The objects of arity `ι`, which stand for submodules of `W ^ ι`. -/
  Obj : ∀ (ι : Type) [Fintype ι], Type 1
  /-- The `R`-module of the matrices `t` that map the object `A` into the object `B`, that is
  `t A ≤ B`. -/
  hom : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Obj κ → Submodule R (Matrix κ ι R)
  /-- The relative image `t A + B`. -/
  mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj κ
  /-- The relative preimage `A ∩ t⁻¹ B`. -/
  infComap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj ι
  /-- The value, a real number for each object; it imitates the dimension of a subspace or the log
  volume (minus the logarithm of the covolume) of an `O`-lattice. -/
  val : ∀ {ι : Type} [Fintype ι], Obj ι → ℝ
  /-- There is an object of every arity. -/
  nonempty : ∀ ι [Fintype ι], Nonempty (Obj ι)
  /-- The identity maps each object into itself. -/
  one_mem : ∀ {ι} [Fintype ι] [DecidableEq ι] (A : Obj ι), 1 ∈ hom A A
  /-- If `t` maps `A` into `B` and `s` maps `B` into `C`, then `s * t` maps `A` into `C`. -/
  mul_mem : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {C : Obj μ} {s t},
    s ∈ hom B C → t ∈ hom A B → s * t ∈ hom A C
  /-- The universal property of `t A + B`: a matrix `s` maps it into `Y` if and only if `s * t` maps
  `A` into `Y` and `s` maps `B` into `Y`. -/
  mem_mapSup : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {Y : Obj μ}
    {s t}, s ∈ hom (mapSup A t B) Y ↔ s * t ∈ hom A Y ∧ s ∈ hom B Y
  /-- The universal property of `A ∩ t⁻¹ B`: a matrix `s` maps `X` into it if and only if `s` maps
  `X` into `A` and `t * s` maps `X` into `B`. -/
  mem_infComap : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {X : Obj μ}
    {s t}, s ∈ hom X (infComap A t B) ↔ s ∈ hom X A ∧ t * s ∈ hom X B
  /-- The value is monotone for the preorder in which `A ≤ B` means that `1` maps `A` into `B`. -/
  val_mono : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B → val A ≤ val B
  /-- The modular law `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`, a form of rank–nullity. -/
  modular : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : Obj ι) (t) (B : Obj κ),
    val (mapSup A t B) + val (infComap A t B) = val A + val B

/-- A premodule whose value `val` is strictly increasing: a module with a dimension or log volume
function on chosen submodules. Its objects are submodules of the powers of a module `W` (see
`ValuedModule.points`); those of one arity are closed under sum and intersection and form a
`MetricLattice`. The value is a function of these submodules, not of vectors, and has nothing to do
with Mathlib's `Valued`. The field `val_mono` is filled in by default: if `A ≤ B` had
`val B < val A`, the two objects would be equal. -/
structure ValuedModule (R : Type) [CommRing R] extends Premodule R where
  /-- An object contained in another of no greater value is equal to it. -/
  eq_of_val_le : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B →
    val B ≤ val A → A = B
  val_mono := fun le => not_lt.1 fun lt => lt.ne' (congrArg val (eq_of_val_le le lt.le))

noncomputable section

namespace Premodule

variable {R : Type} [CommRing R] {C : Premodule R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {A A' : C.Obj ι} {B B' : C.Obj κ} {t : Matrix κ ι R}

/-- The matrix `t` maps `A` into `t A + B`, and `B` is contained in `t A + B`. -/
theorem mem_mapSup_self [DecidableEq κ] (A : C.Obj ι) (t) (B : C.Obj κ) :
    t ∈ C.hom A (C.mapSup A t B) ∧ 1 ∈ C.hom B (C.mapSup A t B) := by
  simpa using C.mem_mapSup.1 (C.one_mem (C.mapSup A t B))

/-- The object `A ∩ t⁻¹ B` is contained in `A`, and `t` maps it into `B`. -/
theorem mem_infComap_self [DecidableEq ι] (A : C.Obj ι) (t) (B : C.Obj κ) :
    1 ∈ C.hom (C.infComap A t B) A ∧ t ∈ C.hom (C.infComap A t B) B := by
  simpa using C.mem_infComap.1 (C.one_mem (C.infComap A t B))

open Matrix in
/-- **Products exist**, like `A × B` in `W ^ 3` for `A` in `W ^ 2` and `B` in `W`. Let `e` split the
coordinates `ι` into blocks `μ j`, so that `e ∘ .mk j` lists the coordinates of the block `j`, and
let `A j` be an object of arity `μ j`. The first matrix below is the inclusion of the block `j`, and
the second (`selectionMatrix`) is the projection to it. For some object `S` of arity `ι` each
inclusion maps `A j` into `S` and each projection maps `S` into `A j`. -/
theorem exists_pi [DecidableEq ι] {μ : κ → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, C.Obj (μ j)) :
    ∃ S, ∀ j, (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ C.hom (A j) S ∧
      selectionMatrix R (e ∘ .mk j) ∈ C.hom S (A j) := by
  -- A projection after an inclusion is a block of the identity, so it is the identity or zero.
  classical
  let i j := (1 : Matrix ι ι R).submatrix id (e ∘ .mk j)
  let p j := selectionMatrix R (e ∘ .mk j)
  have blocks j k : p k * i j ∈ C.hom (A j) (A k) := by
    rw [selectionMatrix_mul, submatrix_submatrix]
    obtain rfl | ne := eq_or_ne k j
    · simpa [submatrix_one _ (e.injective.comp sigma_mk_injective)] using C.one_mem _
    · have zero : (1 : Matrix ι ι R).submatrix (e ∘ .mk k) (e ∘ .mk j) = 0 := by
        simp [← Matrix.ext_iff, ne]
      simp [zero]
  -- Add the images of the `A j` one by one. This gives an object that contains them all.
  have large (s : Finset κ) : ∃ S, ∀ j ∈ s, i j ∈ C.hom (A j) S := by
    induction s using Finset.cons_induction with
    | empty => simpa using C.nonempty ι
    | cons j s _ ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨includes, add⟩ := mem_mapSup_self (A j) (i j) S
      exact ⟨_, (Finset.forall_mem_cons ..).2
        ⟨includes, fun k hk => by simpa using C.mul_mem add (hS k hk)⟩⟩
  -- Cut it down to the preimages of the `A j` one by one. All images lie in each preimage.
  have small (s : Finset κ) : ∃ S, (∀ j, i j ∈ C.hom (A j) S) ∧ ∀ j ∈ s, p j ∈ C.hom S (A j) := by
    induction s using Finset.cons_induction with
    | empty => simpa using large .univ
    | cons j s _ ih =>
      obtain ⟨S, includes, hS⟩ := ih
      obtain ⟨cut, projects⟩ := mem_infComap_self S (p j) (A j)
      exact ⟨_, fun k => C.mem_infComap.2 ⟨includes k, blocks k j⟩, (Finset.forall_mem_cons ..).2
        ⟨projects, fun k hk => by simpa using C.mul_mem (hS k hk) cut⟩⟩
  simpa only [Finset.mem_univ, forall_const, forall_and] using small .univ

/-- Two finite types as a family indexed by `Bool`, so that a direct sum of two objects is a case of
a finite product. -/
instance (b : Bool) : Fintype (bif b then κ else ι) := b.rec ‹Fintype ι› ‹Fintype κ›

/-! ### The distance of objects -/

open Classical

/-- The preorder on objects in which `A ≤ A'` means that the identity matrix maps `A` into `A'`. -/
@[reducible] def preorder : Preorder (C.Obj ι) where
  le A A' := 1 ∈ C.hom A A'
  le_refl := C.one_mem
  le_trans _ _ _ h h' := by simpa using C.mul_mem h' h

attribute [local instance] preorder

theorem mapSup_mono (hA : A ≤ A') (hB : B ≤ B') : C.mapSup A t B ≤ C.mapSup A' t B' :=
  C.mem_mapSup.2
    ⟨by simpa using C.mul_mem (mem_mapSup_self ..).1 hA, hB.trans (mem_mapSup_self ..).2⟩

theorem infComap_mono (hA : A ≤ A') (hB : B ≤ B') : C.infComap A t B ≤ C.infComap A' t B' :=
  C.mem_infComap.2 ⟨le_trans (mem_infComap_self ..).1 hA,
    by simpa using C.mul_mem hB (mem_infComap_self ..).2⟩

/-- If `A` and `A'` are contained in `D`, the value of `A + A'` is at most that of `D`. -/
theorem val_mapSup_le {D : C.Obj ι} (h : A ≤ D) (h' : A' ≤ D) : C.val (C.mapSup A 1 A') ≤ C.val D :=
  C.val_mono (C.mem_mapSup.2 ⟨by simpa, h'⟩)

/-- The pseudometric `2 val (A + A') - val A - val A'` on the objects of one arity. By the modular
law it equals `val (A + A') - val (A ∩ A')`. -/
@[reducible] def pseudoMetricSpace : PseudoMetricSpace (C.Obj ι) where
  dist A A' := 2 * C.val (C.mapSup A 1 A') - C.val A - C.val A'
  dist_self A := by
    linarith [val_mapSup_le (le_refl A) le_rfl, C.val_mono (mem_mapSup_self A 1 A).1]
  dist_comm A A' := by
    have le (A A' : C.Obj ι) : C.val (C.mapSup A' 1 A) ≤ C.val (C.mapSup A 1 A') :=
      val_mapSup_le (mem_mapSup_self ..).2 (mem_mapSup_self ..).1
    linarith [le A A', le A' A]
  dist_triangle A B D := by
    -- The sums `A + B` and `B + D` meet at least in `B`, and their sum contains `A + D`.
    obtain ⟨hA, hB⟩ := mem_mapSup_self A 1 B
    obtain ⟨hB', hD⟩ := mem_mapSup_self B 1 D
    have meet : B ≤ C.infComap (C.mapSup A 1 B) 1 (C.mapSup B 1 D) :=
      C.mem_infComap.2 ⟨hB, by simpa⟩
    have sum : C.mapSup A 1 D ≤ C.mapSup (C.mapSup A 1 B) 1 (C.mapSup B 1 D) := mapSup_mono hA hD
    linarith [C.val_mono meet, C.val_mono sum, C.modular (C.mapSup A 1 B) 1 (C.mapSup B 1 D)]

attribute [local instance] pseudoMetricSpace

/-- The distance of `A` and `A'` is `2 val (A + A') - val A - val A'`. -/
theorem dist_def (A A' : C.Obj ι) : dist A A' =
    2 * C.val (C.mapSup A 1 A') - C.val A - C.val A' := rfl

/-- **The operations contract.** The distance from `t A + B` to `t A' + B'` plus the distance from
`A ∩ t⁻¹ B` to `A' ∩ t⁻¹ B'` is at most `d(A, A') + d(B, B')`. -/
theorem dist_mapSup_add_dist_infComap_le : dist (C.mapSup A t B) (C.mapSup A' t B') +
    dist (C.infComap A t B) (C.infComap A' t B') ≤ dist A A' + dist B B' := by
  -- Compare the sums on the left with the operations on `A + A'` and `B + B'`.
  obtain ⟨hA, hA'⟩ := mem_mapSup_self A 1 A'
  obtain ⟨hB, hB'⟩ := mem_mapSup_self B 1 B'
  have image := val_mapSup_le (mapSup_mono (t := t) hA hB) (mapSup_mono hA' hB')
  have preimage := val_mapSup_le (infComap_mono (t := t) hA hB) (infComap_mono hA' hB')
  simp only [dist_def]
  linarith [C.modular A t B, C.modular A' t B', C.modular (C.mapSup A 1 A') t (C.mapSup B 1 B')]

/-- The map `(A, B) ↦ t A + B` is uniformly continuous. -/
theorem uniformContinuous_mapSup : UniformContinuous₂ (C.mapSup · t ·) :=
  uniformContinuous_uncurry_of_dist_le fun _ _ _ _ =>
    le_of_add_le_of_nonneg_left dist_mapSup_add_dist_infComap_le dist_nonneg

/-- The map `(A, B) ↦ A ∩ t⁻¹ B` is uniformly continuous. -/
theorem uniformContinuous_infComap : UniformContinuous₂ (C.infComap · t ·) :=
  uniformContinuous_uncurry_of_dist_le fun _ _ _ _ =>
    le_of_add_le_of_nonneg_right dist_mapSup_add_dist_infComap_le dist_nonneg

/-- The value is uniformly continuous, being 1-Lipschitz. -/
theorem uniformContinuous_val : UniformContinuous (C.val (ι := ι)) :=
  (LipschitzWith.of_le_add fun A A' => by
    linarith [C.val_mono (mem_mapSup_self A 1 A').1, dist_def A A']).uniformContinuous

end Premodule

end
end

/- Original module New.Foundations.RankModule.Points -/
@[expose] public section

/-!
# The points of a valued module

This file represents the abstract objects of a valued module as submodules, in the manner of the
Freyd–Mitchell embedding, so that later files can argue with elements. Its proofs can be skipped;
later files read the last two sections. For a `ValuedModule` `M` over a commutative ring
`R` we build an `R`-module `W` (`Carrier`) and for each object `A` of arity `ι` a submodule
`points A` of `W ^ ι`; objects read in this way are the *subspaces* `M.Sub ι`. A matrix maps `A`
into `B` if and only if it maps vectors to vectors (`Sub.mem_hom`), and `t A + B`, `A ∩ t⁻¹ B` are
the usual operations (`Sub.mem_mapSup`, `Sub.mem_infComap`). This `W` is only a device: for the
subspaces of the `K ^ ι` it is much larger than `K`, but has the same inclusions and operations.

Think of a matrix from an object `X` into `A` as a point of `A` with parameters in `X`; the identity
of `A` is its general point. A point of `t A + B` need not be of the form `t x + z`, but it is after
pulling back to a *cover* of `X`, an object that maps onto `X` (`exists_cover_sub_mem`). So we take
all finite chains of covers. They form a forest, not a directed set, so "eventually" is replaced by
"from some extension of each chain on". A vector of `W` is a row vector for each chain, a linear
form on its last object, that is pulled back along further covers (`CompatibleRows`).
-/

open Matrix Filter

noncomputable section

/-- The filter of the sets `S` such that above every element there is one from which on all elements
lie in `S`. On a directed order this is `atTop`. -/
def Filter.generic (α : Type*) [Preorder α] : Filter α where
  sets := {S | ∀ a, ∃ b ≥ a, Set.Ici b ⊆ S}
  univ_sets a := ⟨a, by simp⟩
  sets_of_superset hS le a := (hS a).imp fun _ => .imp_right (·.trans le)
  inter_sets hS hT a := by
    -- Go up first for `S`, and from there for `T`.
    obtain ⟨b, _, _⟩ := hS a
    obtain ⟨c, _, _⟩ := hT b
    exact ⟨c, by grind⟩

/-- Such a set is nonempty, so what holds generically holds somewhere. -/
instance {α : Type*} [Preorder α] [Nonempty α] : (generic α).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun _ h => (h (Classical.arbitrary α)).imp fun _ h => h.2 le_rfl

namespace ValuedModule

open Premodule

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] {A : M.Obj ι} {B : M.Obj κ} {X : M.Obj μ} {t : Matrix κ ι R}

/-! ### Covers -/

variable (X) in
/-- A cover of `X`: an object `Y` with a matrix `p` that maps it onto `X`, that is `p Y = X` said
without elements. The projection from `X ⊕ A` to `X` is an example. -/
structure Cover where
  /-- The arity of `Y`. -/
  {ν : Type}
  [fintype : Fintype ν]
  /-- The object `Y`. -/
  obj : M.Obj ν
  /-- The matrix `p`. -/
  map : Matrix μ ν R
  /-- The matrix `u * p` maps `Y` into `D` if and only if `u` maps `X` into `D`. For `u = 1` this
  says that `p Y` lies in `X` and in no smaller object, which is surjectivity without elements. -/
  onto : ∀ {ι} [Fintype ι] {u : Matrix ι μ R} {D}, u * map ∈ M.hom obj D ↔ u ∈ M.hom X D

attribute [instance] Cover.fintype

variable (X A) in
/-- Some cover `p : S → X` has matrices `a : S → A` and `j : A → S` with `a j = 1` and `p j = 0`.
The proof takes the direct sum `S = X ⊕ A`, its two projections and the inclusion of `A`. -/
theorem exists_cover_directSum [DecidableEq ι] :
    ∃ S : Cover X, ∃ a ∈ M.hom S.obj A, ∃ j ∈ M.hom A S.obj, a * j = 1 ∧ S.map * j = 0 := by
  -- Take the product `S` of the two blocks, with its inclusions and projections.
  classical
  obtain ⟨S, hS⟩ := M.exists_pi (Equiv.sumEquivSigmaBool μ ι).symm (Bool.rec X A)
  obtain ⟨hi, hp⟩ : submatrix 1 id Sum.inl ∈ M.hom X S ∧ selectionMatrix R .inl ∈ M.hom S X :=
    hS false
  obtain ⟨hj, ha⟩ : submatrix 1 id Sum.inr ∈ M.hom A S ∧ selectionMatrix R .inr ∈ M.hom S A :=
    hS true
  -- The first projection is onto, as the inclusion of `X` is a right inverse.
  refine ⟨⟨S, _, fun hu => ?_, (M.mul_mem · hp)⟩, _, ha, _, hj, ?_⟩
  · simpa [Matrix.mul_assoc, selectionMatrix_mul, submatrix_one _ Sum.inl_injective] using
      M.mul_mem hu hi
  · simp [selectionMatrix_mul, ← Matrix.ext_iff, Matrix.one_apply]

/-- **Sums split on a cover.** If `s` maps `X` into `t A + B`, then on some cover `p : Y → X` the
matrix `s * p` splits as `t a + b`, where `a` maps `Y` into `A` and `b` maps `Y` into `B`. Here `Y`
consists of the pairs `(x, a)` in `X ⊕ A` with `s x - t a ∈ B`; three modular laws and strict
monotonicity give `Y + (0 ⊕ A) = X ⊕ A`, so `Y` maps onto `X`. -/
theorem exists_cover_sub_mem {s : Matrix κ μ R} (hs : s ∈ M.hom X (M.mapSup A t B)) :
    ∃ Y : Cover X, ∃ a ∈ M.hom Y.obj A, s * Y.map - t * a ∈ M.hom Y.obj B := by
  -- Let `S` be the sum of `X` and `A`, with projections `p`, `a` and the inclusion `j` of `A`.
  classical
  obtain ⟨⟨S, p, onto⟩, a, ha, j, hj, aj, pj⟩ := exists_cover_directSum A X
  -- Let `Y` be the pairs `(x, a)` in `S` with `d (x, a) = s x - t a ∈ B`.
  let d := s * p - t * a
  let Y := M.infComap S d B
  obtain ⟨le, maps⟩ : 1 ∈ M.hom Y S ∧ d ∈ M.hom Y B := mem_infComap_self ..
  -- We have `d S + B ≤ t A + B` and `A ∩ j⁻¹ Y ≤ A ∩ t⁻¹ B`. So `Y` lacks in `S` at most the gain
  -- from `B` to `t A + B`, and adding `j A` to `Y` gains at least that: `j A + Y = S`.
  have image : 1 ∈ M.hom (M.mapSup S d B) (M.mapSup A t B) := by
    simpa [M.mem_mapSup, mem_mapSup_self] using
      sub_mem (onto.2 hs) (M.mul_mem (mem_mapSup_self ..).1 ha)
  have kernel : 1 ∈ M.hom (M.infComap A j Y) (M.infComap A t B) := by
    simpa [M.mem_infComap, mem_infComap_self, d, Matrix.sub_mul, Matrix.mul_assoc, aj, pj] using
      M.mul_mem maps (mem_infComap_self A j Y).2
  have all : M.mapSup A j Y = S := M.eq_of_val_le (by simp [M.mem_mapSup, hj, le]) <| by
    linarith [M.modular A j Y, M.modular S d B, M.modular A t B, M.val_mono image,
      M.val_mono kernel]
  -- As `p` vanishes on `j A`, it maps `Y` onto `X`.
  refine ⟨⟨Y, p, ?_⟩, a, by simpa using M.mul_mem ha le, maps⟩
  intros
  rw [← onto, ← all, M.mem_mapSup, Matrix.mul_assoc, pj]
  simp

/-! ### The forest of chains of covers -/

/-- The finite chains `Y₀ ← Y₁ ← ⋯ ← Yₙ`, each object a cover of the one before, with a given last
object. The first object `Y₀` is arbitrary, so that every object occurs. -/
inductive ChainTo : ∀ {ν : Type} [Fintype ν], M.Obj ν → Type 1
  | nil {ν : Type} [Fintype ν] (Y : M.Obj ν) : ChainTo Y
  | cons {ν : Type} [Fintype ν] {Y : M.Obj ν} : ChainTo Y → (c : Cover Y) → ChainTo c.obj

variable (M) in
/-- A finite chain `Y₀ ← Y₁ ← ⋯ ← Yₙ` of objects, each a cover of the one before. -/
structure Chain where
  /-- The arity of the last object. -/
  {ν : Type}
  [fintype : Fintype ν]
  /-- The last object. -/
  {obj : M.Obj ν}
  /-- The covers that lead to the last object. -/
  links : ChainTo obj

attribute [instance] Chain.fintype

/-- The chain extended by a cover of its last object. -/
abbrev Chain.extend (σ : M.Chain) (c : Cover σ.obj) : M.Chain := ⟨σ.links.cons c⟩

/-- A chain lies below its extensions by finitely many covers. -/
instance : Preorder M.Chain where
  le := Relation.ReflTransGen fun σ τ => ∃ c, σ.extend c = τ
  le_refl _ := .refl
  le_trans _ _ _ := .trans

instance : Nonempty M.Chain := ⟨⟨.nil (M.nonempty Unit).some⟩⟩

/- A property holds for *almost all* chains (`∀ᶠ σ in generic`) if every chain has an extension from
which on it holds. No measure is involved. -/
local notation "generic" => generic (Chain M)

/-- Suppose that at almost every chain (in the sense of `generic`) the property `P` passes to all
extensions by a cover and holds for one of them. Then `P` holds for almost all chains. -/
theorem eventually_of_extend {P : M.Chain → Prop}
    (h : ∀ᶠ σ in generic, (P σ → ∀ c, P (σ.extend c)) ∧ ∃ c, P (σ.extend c)) :
    ∀ᶠ σ in generic, P σ := by
  -- Extend a given `σ` to `τ` from which on the hypothesis holds, then by a cover `c` that gives
  -- `P`.
  show ∀ σ, ∃ τ ≥ σ, ∀ υ ≥ τ, P υ
  intro σ
  obtain ⟨τ, above, beyond⟩ := h σ
  obtain ⟨c, holds⟩ := (beyond Set.self_mem_Ici).2
  refine ⟨τ.extend c, above.tail ⟨c, rfl⟩, fun υ later => ?_⟩
  -- From there `P` passes along the further covers, one at a time.
  induction later with
  | refl => exact holds
  | tail earlier extend ih =>
    obtain ⟨c', rfl⟩ := extend
    exact (beyond (earlier.head ⟨c, rfl⟩)).1 ih c'

attribute [irreducible] Filter.generic

/-! ### Compatible families of rows -/

variable (M) in
/-- The compatible families of rows, from which the vectors of `W` are made. A family assigns to
each chain `σ` a row vector `w σ`, read as a linear form on the last object of `σ`. It is compatible
if, from some extension of each chain on, the extension of `σ` by a cover `p` has the row `w σ * p`,
the pull-back of the form. -/
def CompatibleRows : Submodule R (∀ σ : M.Chain, σ.ν → R) where
  carrier := {w | ∀ᶠ σ in generic, ∀ c, w (σ.extend c) = w σ ᵥ* c.map}
  zero_mem' := by simp
  add_mem' h h' := (h.and h').mono fun _ h => by simp [h, add_vecMul]
  smul_mem' _ _ h := h.mono fun _ h => by simp [h, smul_vecMul]

/-- The matrix of a tuple `x` of compatible families at the chain `σ`: its `i`-th row is the value
of `x i` at `σ`. -/
def Chain.eval (σ : M.Chain) : (ι → M.CompatibleRows) →ₗ[R] Matrix ι σ.ν R :=
  (ofLinearEquiv R).toLinearMap ∘ₗ (LinearMap.proj σ ∘ₗ M.CompatibleRows.subtype).compLeft ι

omit [Fintype κ] in
/-- The action `t.onTuples` of a matrix on tuples of families, `x ↦ (∑ i, t k i • x i)ₖ`, is
multiplication by `t` at each chain. -/
theorem Chain.eval_onTuples (σ : M.Chain) (t : Matrix κ ι R) (x) :
    σ.eval (t.onTuples x) = t * σ.eval x := by
  ext
  simp [eval, onTuples_apply, Matrix.mul_apply]

omit [Fintype ι] in
/-- **Compatible choice.** Let `Q σ` be a property of matrices out of the last object of `σ`.
Suppose that at almost every `σ` a solution `a` gives the solution `a * p` at the extension by any
cover `p`, and that some extension has a solution. Then the matrices of some tuple of compatible
families are solutions at almost all chains. -/
theorem exists_eventually_eval {Q : ∀ σ : M.Chain, Matrix ι σ.ν R → Prop}
    (h : ∀ᶠ σ in generic,
      (∀ a c, Q σ a → Q (σ.extend c) (a * c.map)) ∧ ∃ c a, Q (σ.extend c) a) :
    ∃ x, ∀ᶠ σ in generic, Q σ (σ.eval x) := by
  -- Define `a σ` by recursion along the chain: keep a solution once it is found, and until then
  -- choose one if there is one.
  classical
  obtain ⟨a, a_extend⟩ : ∃ a : ∀ σ : M.Chain, Matrix ι σ.ν R, ∀ (σ : M.Chain) c, a (σ.extend c) =
      if Q σ (a σ) then a σ * c.map else Classical.epsilon (Q (σ.extend c)) :=
    ⟨fun σ => σ.links.rec (motive := fun {ν} _ _ _ => Matrix ι ν R) 0 fun σ c a =>
      if Q ⟨σ⟩ a then a * c.map else Classical.epsilon (Q ⟨σ.cons c⟩), fun _ _ => rfl⟩
  have solved : ∀ᶠ σ in generic, Q σ (a σ) := by
    refine eventually_of_extend (h.mono fun σ ⟨persists, c, solvable⟩ => ⟨?kept, c, ?found⟩)
    case kept => simp +contextual [a_extend, persists]
    case found =>
      rw [a_extend]
      exact iteInduction (persists _ c) fun _ => Classical.epsilon_spec solvable
  have compatible (i) : (a · i) ∈ M.CompatibleRows :=
    solved.mono fun σ h c => by simp [a_extend, h, mul_apply_eq_vecMul]
  exact ⟨fun i => ⟨_, compatible i⟩, solved⟩

variable (A) in
/-- The tuples of compatible families whose matrix at `σ` maps the last object of `σ` into `A`, for
almost all chains `σ`. Their classes in `W ^ ι` are the points of `A` (`points`). -/
def tuplesInto : Submodule R (ι → M.CompatibleRows) where
  carrier := {x | ∀ᶠ σ in generic, σ.eval x ∈ M.hom σ.obj A}
  zero_mem' := by simp
  add_mem' h h' := (h.and h').mono fun _ h => by simp [h, add_mem]
  smul_mem' _ _ h := h.mono fun _ h => by simp [h, Submodule.smul_mem]

/-- **Matrices act on tuples of families.** A matrix `t` maps the object `A` into `B` if and only if
`x ↦ t x` takes `tuplesInto A` into `tuplesInto B`. -/
theorem mem_hom_iff_mapsTo : t ∈ M.hom A B ↔ ∀ x ∈ tuplesInto A, t.onTuples x ∈ tuplesInto B := by
  refine ⟨fun ht x hx => hx.mono fun σ mem => ?_, fun maps => by_contra fun fails => ?_⟩
  · simpa only [Chain.eval_onTuples] using M.mul_mem ht mem
  -- Let `t` fail to map `A` into `B`. A witness is a matrix `a` into `A` such that `t a` does not
  -- map into `B`. Some tuple `x` is a witness at almost all chains.
  classical
  let Witness (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ t * a ∉ M.hom σ.obj B
  obtain ⟨x, witness⟩ : ∃ x, ∀ᶠ σ in generic, Witness σ (σ.eval x) := by
    refine exists_eventually_eval (.of_forall fun σ => ⟨?persists, ?solvable⟩)
    -- As `p` is onto, `t * (a * p) = (t * a) * p` maps into `B` if and only if `t * a` does.
    case persists => simp [Witness, ← Matrix.mul_assoc, Cover.onto]
    -- The projection `a : Y ⊕ A → A` is a witness, since `t = t * a * j`.
    obtain ⟨S, a, ha, j, hj, aj, -⟩ := exists_cover_directSum A σ.obj
    exact ⟨S, a, ha, fun mem => fails (by simpa [Matrix.mul_assoc, aj] using M.mul_mem mem hj)⟩
  -- But at some of these chains `t x` maps into `B`.
  obtain ⟨σ, ⟨-, notMem⟩, mem⟩ := (witness.and (maps x (witness.mono fun _ => And.left))).exists
  exact notMem (by rwa [← σ.eval_onTuples])

/-! ### Points -/

variable (M) in
/-- The `R`-module `W` that represents `M`: each object of arity `ι` becomes a submodule of `W ^ ι`
(`points`). A vector is given by a family of rows, one for each chain of covers `Y₀ ← ⋯ ← Yₙ`
(`Chain`): a linear form on `Yₙ`, compatible with pull-back (`CompatibleRows`). A family is *null*
if it maps into each object of arity one (`tuplesInto`). Null families are set to zero, so that a
least object stands for `0`. For the subspaces of the `K ^ ι`, null means that at almost all chains
the form vanishes on `Yₙ`, which a nonzero row can do. For the lattices in the `K ^ ι` over a
discrete valuation ring, it means that the row is zero at almost all chains. In both cases `W` is
much larger than `K`, but inclusions and the two operations are the same. -/
def Carrier := M.CompatibleRows ⧸ ⨅ U : M.Obj Unit, (tuplesInto U).comap (.pi fun _ => .id)
deriving AddCommGroup, Module R

/-- The quotient map to `W = Carrier`: the vector of `W` that a compatible family of rows
represents. -/
def toCarrier : M.CompatibleRows →ₗ[R] M.Carrier := Submodule.mkQ _

omit [Fintype ι] in
theorem surjective_toCarrier :
    Function.Surjective fun x : ι → M.CompatibleRows => toCarrier ∘ x :=
  (Submodule.mkQ_surjective _).comp_left

/-- A family has the class zero if and only if it is null. -/
theorem toCarrier_eq_zero_iff {w} :
    toCarrier w = 0 ↔ ∀ U : M.Obj Unit, (fun _ => w) ∈ tuplesInto U :=
  (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_iInf _)

/-- The submodule of `W ^ ι` that represents the object `A` of arity `ι`: the image of
`tuplesInto A` under the quotient map `toCarrier` by the null families. So a vector of `W ^ ι` is
given by one matrix for each chain `Y₀ ← ⋯ ← Yₙ` (`Chain`), with rows indexed by `ι`, and it lies in
`points A` if this matrix maps `Yₙ` into `A` for almost all chains (`Filter.generic`). For example,
if `Y₀ = A` take the composite `Yₙ → A`, and otherwise `0`. This is a general point of `A`: a matrix
`t` takes it to a point of `B` only if `t` maps `A` into `B`. -/
@[irreducible] def points (A : M.Obj ι) : Submodule R (ι → M.Carrier) :=
  (tuplesInto A).map (toCarrier.compLeft ι)

/-- The preimage of `points A` under the quotient map to `W ^ ι` is `tuplesInto A`: membership does
not depend on the representative. -/
theorem comap_points : (points A).comap (toCarrier.compLeft ι) = tuplesInto A := by
  -- It is enough that a tuple `z` of null families lies in `tuplesInto A`. It is the sum of the
  -- unit columns `e i` times its entries, and `e i` maps `U i = U ∩ (e i)⁻¹ A` into `A`, for any
  -- `U`.
  classical
  rw [points]
  refine Submodule.comap_map_eq_self fun z zero => ?_
  let e (i) := (1 : Matrix ι ι R).submatrix id fun _ : Unit => i
  let U (i) := M.infComap (M.nonempty Unit).some (e i) A
  have term (i) : (e i).onTuples (fun _ => z i) ∈ tuplesInto A :=
    mem_hom_iff_mapsTo.1 (mem_infComap_self ..).2 _
      (toCarrier_eq_zero_iff.1 (congrFun zero i) (U i))
  rw [← onTuples_one (R := R) z, onTuples_eq_sum_onTuples_submatrix (.sigmaPUnit ι)]
  exact sum_mem fun i _ => term i

/-! ### The embedding theorem -/

variable (M) in
/-- The subspaces of `W ^ ι`: the objects of `M` of arity `ι`, each read as the submodule `points A`
that it stands for. Not every submodule of `W ^ ι` is a subspace. -/
@[implicit_reducible] def Sub (ι : Type) [Fintype ι] : Type 1 := M.Obj ι

/-- An object is determined by the submodule of `W ^ ι` that it stands for: if `A` and `B` have the
same points, then the identity maps `A` into `B`. -/
theorem points_injective : Function.Injective (α := M.Sub ι) points := fun A B eq => by
  classical
  have le {A B : M.Sub ι} (eq : points A = points B) : 1 ∈ M.hom A B :=
    mem_hom_iff_mapsTo.2 (by simp [← comap_points, eq])
  exact M.eq_of_val_le (le eq) (M.val_mono (le eq.symm))

instance : SetLike (M.Sub ι) (ι → M.Carrier) where
  coe A := points A
  coe_injective := SetLike.coe_injective.comp points_injective

instance : AddSubgroupClass (M.Sub ι) (ι → M.Carrier) where
  add_mem {A} := (points A).add_mem
  zero_mem A := (points A).zero_mem
  neg_mem {A} := (points A).neg_mem

namespace Sub

/-- The relative image: the subspace `t A + B` of `W ^ κ`, for a matrix `t`. It replaces the image
`t A`, which need not be a subspace if `0` is not. -/
abbrev mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub κ := M.mapSup A t B

/-- The relative preimage: the subspace `A ∩ t⁻¹ B` of `W ^ ι`, for a matrix `t` (`mem_infComap`).
It replaces the preimage `t⁻¹ B`, which need not be a member of `M.Sub ι`: for `t = 0` it is all of
`W ^ ι`, and a family of lattices, say, has no largest member. -/
abbrev infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := M.infComap A t B

/-- The `R`-module of the matrices that map every vector of `A` into `B` (`mem_hom`). -/
abbrev hom (A : M.Sub ι) (B : M.Sub κ) : Submodule R (Matrix κ ι R) := M.hom A B

variable {A : M.Sub ι} {B : M.Sub κ}

/-- The class of a tuple `x` of compatible families lies in `A` if and only if, for almost all
chains `σ`, the matrix of `x` at `σ` maps the last object `σ.obj` into `A`. So the test does not
depend on the representative. -/
theorem toCarrier_comp_mem {x} :
    toCarrier ∘ x ∈ A ↔ ∀ᶠ σ in generic, σ.eval x ∈ M.hom σ.obj A :=
  SetLike.ext_iff.1 comap_points x

/-- **Matrices act on points.** A matrix lies in `A.hom B` if and only if it maps every vector of
`A` into `B`. It acts on tuples by `t.onTuples`, that is `x ↦ (∑ i, t k i • x i)ₖ`. -/
theorem mem_hom : t ∈ A.hom B ↔ ∀ x ∈ A, t.onTuples x ∈ B := by
  simpa only [surjective_toCarrier.forall, onTuples_comp, toCarrier_comp_mem]
    using! mem_hom_iff_mapsTo

/-- The vectors of `A ∩ t⁻¹ B` are the vectors of `A` that `t` maps into `B`. -/
@[simp] theorem mem_infComap {x} : x ∈ A.infComap t B ↔ x ∈ A ∧ t.onTuples x ∈ B := by
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  simp only [onTuples_comp, toCarrier_comp_mem, Chain.eval_onTuples, M.mem_infComap, eventually_and]

/-- The vectors of `t A + B` are the `t x + z` with `x ∈ A` and `z ∈ B`. -/
theorem mem_mapSup {y} : y ∈ A.mapSup t B ↔ ∃ x ∈ A, ∃ z ∈ B, t.onTuples x + z = y := by
  classical
  refine ⟨fun hy => ?_, ?sums⟩
  case sums =>
    -- The matrices `t` and `1` map `A` and `B` into `t A + B`.
    rintro ⟨x, hx, z, hz, rfl⟩
    obtain ⟨left, right⟩ := mem_mapSup_self A t B
    exact add_mem (mem_hom.1 left x hx) (by simpa using mem_hom.1 right z hz)
  -- Conversely, the matrix of a point `y` splits as `t a + b` on a cover, and the first terms `a`
  -- can be chosen compatibly.
  obtain ⟨y, rfl⟩ := surjective_toCarrier y
  let Splits (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ σ.eval y - t * a ∈ M.hom σ.obj B
  obtain ⟨x, splits⟩ : ∃ x, ∀ᶠ σ in generic, Splits σ (σ.eval x) := by
    apply exists_eventually_eval
    filter_upwards [eventually_all.2 fun k => (y k).2, toCarrier_comp_mem.1 hy] with σ rows mem
    have compatible (c) : (σ.extend c).eval y = σ.eval y * c.map := funext (rows · c)
    -- A splitting `a` pulls back along a cover `p`, as `y p - t (a p) = (y - t a) p`.
    have persists (a c) : Splits σ a → Splits (σ.extend c) (a * c.map) := by
      simp [Splits, compatible, ← Matrix.mul_assoc, ← Matrix.sub_mul, Cover.onto]
    have solvable : ∃ c a, Splits (σ.extend c) a := by
      simpa only [Splits, compatible] using exists_cover_sub_mem mem
    exact ⟨persists, solvable⟩
  -- So `x` is a point of `A` and `y - t x` is a point of `B`.
  obtain ⟨hx, hz⟩ : toCarrier ∘ x ∈ A ∧ toCarrier ∘ (y - t.onTuples x) ∈ B := by
    simpa only [toCarrier_comp_mem, map_sub, Chain.eval_onTuples, ← eventually_and] using splits
  exact ⟨_, hx, _, hz, by simp [onTuples_comp]⟩

end Sub

end ValuedModule

end
end

/- Original module New.Foundations.RankModule.Defs -/
@[expose] public section

/-!
# Subspaces of a valued module and rank modules

This file defines `RankModule`, in which steps 3 to 8 of the overview compute. A rank module over a
commutative ring `R` is an `R`-module `W` with chosen submodules of the powers `W ^ ι`, its
*subspaces*, each with a real dimension `val` (written `dim` from `RankModule.Dimension` on). They
include `0` and `W ^ ι`, of dimensions `0` and `|ι|`, are stable under `t A + B` and `A ∩ t⁻¹ B` for
matrices `t`, obey rank–nullity, and are complete for the distance `val (A + B) - val (A ∩ B)`. The
first example is the family of all `K`-subspaces of the `(K ^ N) ^ ι`, with the dimension divided by
`N`. An example fixes the subspaces and their values; the code then takes for `W` the larger module
`M.Carrier` of `RankModule.Points`, with the same inclusions and operations. So for `N = 1` this `W`
has many submodules, but only the subspaces `0` and `W`. A reader may keep `W = K ^ N` in mind.

The first two sections hold in any `ValuedModule` `M`, also for the lattices in `K ^ ι` over a
valuation ring, where `0` and `K ^ ι` are no subspaces. On the subspaces `M.Sub ι` of
`RankModule.Points`, with the operations `Sub.mapSup` and `Sub.infComap`, they define the lattice
structure, products (`Sub.pi`, `Sub.box`, `Sub.pow`) and the metric. Then come `RankModule`, images
and kernels.
-/

open Matrix

noncomputable section

namespace ValuedModule

variable {R : Type} [CommRing R] {M : ValuedModule R}
  {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

/-! ### The lattice of subspaces and products -/

instance : Nonempty (M.Sub ι) := M.nonempty ι

namespace Sub

open Classical in
/-- Subspaces are ordered by inclusion; join and meet are the two operations at `t = 1`, sum and
intersection. -/
instance : Lattice (M.Sub ι) :=
  let _ := PartialOrder.lift _ (points_injective (M := M) (ι := ι))
  let _ : Max (M.Sub ι) := ⟨(mapSup · 1 ·)⟩
  let _ : Min (M.Sub ι) := ⟨(infComap · 1 ·)⟩
  points_injective.lattice _ .rfl .rfl
    (fun _ _ => Submodule.ext fun _ => mem_mapSup.trans (by simpa using! Submodule.mem_sup.symm))
    fun _ _ => Submodule.ext fun _ => mem_infComap.trans <| by
      rw [onTuples_one]
      rfl

variable {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι) (A : ∀ j, M.Sub (μ j))

open Classical in
/-- The product `∏ j, A j` as a subspace of `W ^ ι`: the tuples whose `j`-th block of coordinates
lies in `A j` for all `j` (`mem_pi` in `RankModule.Operations`). The bijection `e` says which
coordinates form the block `μ j`, and in which order. -/
def pi : M.Sub ι := (M.exists_pi e A).choose

/-- The direct sum `A ⊕ B`, a subspace of `W ^ (ι ⊕ κ)`. -/
def directSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  pi (Equiv.sumEquivSigmaBool ι κ).symm (Bool.rec A B)

/-- The box `∏ i, U i` in `W ^ ι` whose sides `U i` are subspaces of `W`. -/
def box (U : ι → M.Sub Unit) : M.Sub ι := pi (.sigmaPUnit ι) U

/-- The power `U ^ ι` in `W ^ ι`: the box with all sides equal to the subspace `U` of `W`. -/
abbrev pow (U : M.Sub Unit) (ι : Type) [Fintype ι] : M.Sub ι := box fun _ => U

/-- A subspace `U` of the first power `W ^ Unit`, read as a submodule of `W`: the `w` such that the
tuple with the single entry `w` lies in `U`. -/
def toSubmodule (U : M.Sub Unit) : Submodule R M.Carrier :=
  (points U).comap (LinearMap.pi fun _ => LinearMap.id)

end Sub

/-! ### The metric -/

open Classical in
/-- The subspaces of `W ^ ι` form a metric lattice: `val` is strictly increasing and modular, and
the distance is `val (A + B) - val (A ∩ B)`. -/
instance : MetricLattice (M.Sub ι) where
  __ := M.pseudoMetricSpace
  val := M.val
  val_sup_add_val_inf A B := M.modular A 1 B
  dist_eq A B := by linarith! [M.dist_def A B, M.modular A 1 B]
  eq_of_dist_eq_zero {A B} zero := by
    -- Both have the value of their sum.
    obtain ⟨le, le'⟩ := M.mem_mapSup_self A 1 B
    refine (M.eq_of_val_le le ?_).trans (M.eq_of_val_le le' ?_).symm
    all_goals linarith! [M.dist_def A B, M.val_mono le, M.val_mono le']

open MetricLattice in
/-- **The modular law** for subspaces: `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`. -/
theorem val_mapSup_add_val_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    val (A.mapSup t B) + val (A.infComap t B) = val A + val B := M.modular A t B

/-! ### Rank modules -/

/-- A rank module is a complete valued module with least subspaces, of value zero, and greatest
subspaces; these are `0` and `W ^ ι`. So it is a module whose subspaces have a real-valued dimension
(`RankModule.dim`) that obeys rank–nullity, normalised by `dim (W ^ ι) = |ι|`. Examples: all
`K`-subspaces of the `(K ^ N) ^ ι` with the dimension divided by `N`, matrices over `K` acting on
the index `ι` only; and all subgroups of the `(ℤ / p ^ n) ^ ι` with the length divided by `n`. We
write `W = K ^ N` and `W = ℤ / p ^ n` for these, although `Carrier` is larger. As `N` doubles again
and again, the completed limit has subspaces of every dimension in `[0, 1]`, as in von Neumann's
continuous geometry: subspaces of `W` play events, and `dim` their probability. -/
structure _root_.RankModule (R : Type) [CommRing R] extends ValuedModule R where
  /-- Each power has a least and a greatest subspace. -/
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (toValuedModule.Sub ι)]
  /-- Cauchy sequences of subspaces converge, for the distance `val (A + B) - val (A ∩ B)`. -/
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  /-- The least subspace has the value `val` zero (no valuation of a ring is meant). -/
  valuation_bot : ∀ ι [Fintype ι], MetricLattice.val (⊥ : toValuedModule.Sub ι) = 0
  /-- The power `W ^ ι` has the value `|ι|`. So `W` has the value one, like the total mass of a
  probability measure. -/
  val_top : ∀ ι [Fintype ι], MetricLattice.val (⊤ : toValuedModule.Sub ι) = Fintype.card ι

attribute [instance] RankModule.boundedOrder RankModule.completeSpace

instance : CoeOut (RankModule R) (ValuedModule R) := ⟨RankModule.toValuedModule⟩

/-- In a rank module arbitrary joins and meets of subspaces exist, as limits of finite ones. -/
instance (M : RankModule R) : CompleteMetricLattice (M.Sub ι) where
  val_bot := M.valuation_bot ι

namespace Sub

variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]

/-- The image `t A` of a subspace under a matrix, that is, `t A + 0`. -/
def map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := A.mapSup t ⊥

/-- The relative kernel `A ∩ ker t`, that is, `A ∩ t⁻¹ 0`. -/
def infKer (A : M.Sub ι) (t : Matrix κ ι R) : M.Sub ι := A.infComap t ⊥

/-- The preimage `t⁻¹ B` of a subspace under a matrix, that is, `W ^ ι ∩ t⁻¹ B`. -/
def comap (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := infComap ⊤ t B

end Sub

end ValuedModule

end
end

/- Original module New.Foundations.RankModule.Operations -/
@[expose] public section

/-!
# Rules for images and preimages of subspaces

This file collects the elementary rules of calculation with subspaces, used without comment in steps
3 to 8. Let `M` be a `ValuedModule` over a commutative ring `R`. Its subspaces `M.Sub ι` are chosen
submodules of `W ^ ι`, where `W = M.Carrier`; those of `W` itself are `M.Sub Unit`, read as
submodules of `W` by `toSubmodule`. A matrix `t` acts by `t.onTuples`, that is
`x ↦ (∑ i, t k i • x i)ₖ`.

* `A.mapSup t B` is the *relative image* `t A + B`, `A.infComap t B` the *relative preimage*
  `A ∩ t⁻¹ B`, and `A.hom B` the module of the `t` with `t A ≤ B`.
* `pi e A`, `A.directSum B`, `box U` and `U.pow ι` are `∏ j, A j`, `A ⊕ B`, `∏ i, U i` and `U ^ ι`.
* `A.map t`, `B.comap t` and `A.infKer t` are `t A`, `t⁻¹ B` and `A ∩ ker t`.

The last three need least and greatest subspaces, which are then `0` and `W ^ ι` (`mem_bot`,
`mem_top`). Among the lattices in `K ^ ι` over a valuation ring there are none, which is why the
relative operations are the basic ones. After the membership lemmas come the known identities
between submodules, such as `mapSup_le_iff`, `gc_map_comap` and `infComap_map`.
-/

namespace ValuedModule.Sub

open Matrix

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
  {A A' : M.Sub ι} {B B' : M.Sub κ} {U V : M.Sub Unit} {t : Matrix κ ι R}

/-! ### Membership -/

section Membership

@[ext] theorem ext (h : ∀ x, x ∈ A ↔ x ∈ A') : A = A' := SetLike.ext h

theorem le_def : A ≤ A' ↔ ∀ x ∈ A, x ∈ A' := Iff.rfl

/-- The meet of two subspaces is their intersection. -/
@[simp] theorem mem_inf {x} : x ∈ A ⊓ A' ↔ x ∈ A ∧ x ∈ A' := mem_infComap.trans (by simp)

/-- The join of two subspaces is their sum as submodules. -/
theorem mem_sup {x} : x ∈ A ⊔ A' ↔ ∃ y ∈ A, ∃ z ∈ A', y + z = x := mem_mapSup.trans (by simp)

/-- A tuple lies in a product of subspaces if and only if each block of coordinates lies in its
factor. Here `e` cuts the coordinates into blocks, and `x ∘ e ∘ .mk j` is the block `j` of `x`. For
blocks of sizes two and one: `(x₀, x₁, x₂) ∈ A × B` if and only if `(x₀, x₁) ∈ A` and `x₂ ∈ B`. -/
@[simp] theorem mem_pi {μ : J → Type} [∀ j, Fintype (μ j)] {e : (Σ j, μ j) ≃ ι}
    {A : ∀ j, M.Sub (μ j)} {x} :
    x ∈ pi e A ↔ ∀ j, x ∘ e ∘ .mk j ∈ A j := by
  classical
  have maps := (M.exists_pi e A).choose_spec
  refine ⟨fun hx j => ?_, fun hx => ?_⟩
  · -- The projection to the block `j` maps the product into `A j`.
    simpa using! mem_hom.1 (maps j).2 x hx
  · -- The tuple is the sum of its blocks, and their inclusions map the `A j` into the product.
    rw [← onTuples_one (R := R) x, onTuples_eq_sum_onTuples_submatrix e]
    exact sum_mem fun j _ => mem_hom.1 (maps j).1 _ (hx j)

@[simp] theorem mem_directSum {x} :
    x ∈ A.directSum B ↔ x ∘ Sum.inl ∈ A ∧ x ∘ Sum.inr ∈ B := mem_pi.trans Bool.forall_bool

@[simp] theorem mem_toSubmodule {w} : w ∈ U.toSubmodule ↔ (fun _ => w) ∈ U := Iff.rfl

theorem mem_iff_toSubmodule {x : Unit → M.Carrier} : x ∈ U ↔ x () ∈ U.toSubmodule := Iff.rfl

/-- A tuple lies in the box `∏ i, U i` if and only if `x i ∈ U i` for all `i`. -/
@[simp] theorem mem_box {U : ι → M.Sub Unit} {x} : x ∈ box U ↔ ∀ i, x i ∈ (U i).toSubmodule :=
  mem_pi

theorem toSubmodule_le_toSubmodule : U.toSubmodule ≤ V.toSubmodule ↔ U ≤ V :=
  ⟨fun hUV x hx => hUV (x := x ()) hx, fun hUV _ hw => hUV hw⟩

theorem toSubmodule_sup (U V : M.Sub Unit) :
    (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := by
  ext
  simp [mem_sup, Submodule.mem_sup, (Equiv.funUnique Unit M.Carrier).symm.surjective.exists,
    funext_iff]
  rfl

theorem toSubmodule_inf (U V : M.Sub Unit) :
    (U ⊓ V).toSubmodule = U.toSubmodule ⊓ V.toSubmodule := Submodule.ext fun _ => mem_inf

instance [IsEmpty ι] : Subsingleton (M.Sub ι) :=
  ⟨fun _ _ => ext fun x => by simp [Subsingleton.elim x 0]⟩

end Membership

attribute [local simp] mem_hom mem_mapSup mem_sup onTuples_mul

/-! ### Relative images and preimages -/

section Relative

/-- The identity matrix maps `A` into `A'` if and only if `A ≤ A'`. -/
theorem one_mem_hom_iff_le [DecidableEq ι] : 1 ∈ A.hom A' ↔ A ≤ A' := by simp [le_def]

/-- The module `A.hom B` grows when `A` shrinks and `B` grows. -/
@[gcongr] theorem hom_mono (hA : A' ≤ A) (hB : B ≤ B') : A.hom B ≤ A'.hom B' :=
  fun _ ht => mem_hom.2 fun x hx => hB (mem_hom.1 ht x (hA hx))

/-- We have `t A + B ≤ B'` if and only if `t A ≤ B'` and `B ≤ B'`. -/
theorem mapSup_le_iff : A.mapSup t B ≤ B' ↔ t ∈ A.hom B' ∧ B ≤ B' := by
  classical simp only [← one_mem_hom_iff_le, M.mem_mapSup, Matrix.one_mul]

/-- We have `A' ≤ A ∩ t⁻¹ B` if and only if `A' ≤ A` and `t A' ≤ B`. -/
theorem le_infComap_iff : A' ≤ A.infComap t B ↔ A' ≤ A ∧ t ∈ A'.hom B := by
    simp [le_def, forall_and]

/-- The matrix `t` maps `A` into `t A + B`. -/
theorem mem_hom_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : t ∈ A.hom (A.mapSup t B) :=
  (mapSup_le_iff.1 le_rfl).1

/-- We have `B ≤ t A + B`. -/
theorem right_le_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : B ≤ A.mapSup t B :=
  (mapSup_le_iff.1 le_rfl).2

/-- We have `A ∩ t⁻¹ B ≤ A`. -/
theorem infComap_le_left (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.infComap t B ≤ A :=
  (le_infComap_iff.1 le_rfl).1

/-- The matrix `t` maps `A ∩ t⁻¹ B` into `B`. -/
theorem mem_hom_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    t ∈ (A.infComap t B).hom B :=
  (le_infComap_iff.1 le_rfl).2

/-- If `t` maps `A` into `B`, then `A ∩ t⁻¹ B = A`. -/
theorem infComap_eq_left (h : t ∈ A.hom B) : A.infComap t B = A :=
  (infComap_le_left ..).antisymm (le_infComap_iff.2 ⟨le_rfl, h⟩)

/-- If `t - t'` maps `A` into `B`, then `t A + B = t' A + B`. -/
theorem mapSup_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.mapSup t B = A.mapSup t' B :=
  eq_of_forall_ge_iff fun C => by
    simpa only [mapSup_le_iff, sub_add_cancel] using
      and_congr_left fun le => (A.hom C).add_mem_iff_right (y := t') (hom_mono le_rfl le h)

/-- Multiplying `t` by a unit does not change `t A + B`. -/
theorem mapSup_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.mapSup (c • t) B = A.mapSup t B :=
  eq_of_forall_ge_iff fun _ => by simp only [mapSup_le_iff, Submodule.smul_mem_iff_of_isUnit _ hc]

/-- Multiplying `t` by a unit does not change `A ∩ t⁻¹ B`. -/
theorem infComap_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.infComap (c • t) B = A.infComap t B :=
  eq_of_forall_le_iff fun _ => by simp only [le_infComap_iff, Submodule.smul_mem_iff_of_isUnit _ hc]

/-- If `t - t'` maps `A` into `B`, then `A ∩ t⁻¹ B = A ∩ t'⁻¹ B`. -/
theorem infComap_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.infComap t B = A.infComap t' B :=
  eq_of_forall_le_iff fun C => by
    simpa only [le_infComap_iff, sub_add_cancel] using
      and_congr_right fun le => (C.hom B).add_mem_iff_right (y := t') (hom_mono le le_rfl h)

@[gcongr] theorem mapSup_mono (hA : A ≤ A') (hB : B ≤ B') : A.mapSup t B ≤ A'.mapSup t B' :=
  mapSup_le_iff.2 ⟨hom_mono hA le_rfl (mem_hom_mapSup A' t B'), hB.trans (right_le_mapSup A' t B')⟩

@[gcongr] theorem infComap_mono (hA : A ≤ A') (hB : B ≤ B') :
    A.infComap t B ≤ A'.infComap t B' :=
  le_infComap_iff.2 ⟨(infComap_le_left ..).trans hA, hom_mono le_rfl hB (mem_hom_infComap A t B)⟩

/-- For the identity matrix the relative image is the sum. -/
@[simp] theorem mapSup_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.mapSup (1 : Matrix ι ι R) A' = A ⊔ A' := by
  simp [Sub.ext_iff]

/-- For the identity matrix the relative preimage is the intersection. -/
@[simp] theorem infComap_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.infComap (1 : Matrix ι ι R) A' = A ⊓ A' := by
  simp [Sub.ext_iff]

/-- For the zero matrix the relative preimage is `A`. -/
@[simp] theorem infComap_zero (A : M.Sub ι) (B : M.Sub κ) :
    A.infComap (0 : Matrix κ ι R) B = A := infComap_eq_left (zero_mem _)

end Relative

/-! ### Least and greatest subspaces -/

variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]

/-- The least subspace is the zero submodule: it lies in `U ^ ι` for every subspace `U` of `W`, and
`W` is built so that only `0` lies in all `U` (`toCarrier_eq_zero_iff`). -/
@[simp] theorem mem_bot {x} : x ∈ (⊥ : M.Sub ι) ↔ x = 0 := by
  refine ⟨fun hx => funext fun i => ?_, fun zero => by simp [zero]⟩
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  exact toCarrier_eq_zero_iff.2 fun U =>
    toCarrier_comp_mem.1 (mem_box.1 (bot_le (a := pow U ι) hx) i)

/-- The greatest subspace is all of `W ^ ι`: it contains `s X + ⊤`, so every matrix `s` maps every
subspace `X` into it. -/
@[simp] theorem mem_top (x) : x ∈ (⊤ : M.Sub ι) := by
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  exact toCarrier_comp_mem.2 (.of_forall fun σ => hom_mono le_rfl le_top (mem_hom_mapSup σ.obj _ ⊤))

/-- The subspace `A.map t` is the image of `A` under `t`. -/
theorem mem_map {y} : y ∈ A.map t ↔ ∃ x ∈ A, t.onTuples x = y :=
  mem_mapSup.trans (by simp)

/-- The subspace `A.infKer t` is `A ∩ ker t`. -/
@[simp] theorem mem_infKer {x} : x ∈ A.infKer t ↔ x ∈ A ∧ t.onTuples x = 0 :=
  mem_infComap.trans (by simp)

/-- The subspace `B.comap t` is the preimage of `B` under `t`. -/
@[simp] theorem mem_comap {x} : x ∈ B.comap t ↔ t.onTuples x ∈ B :=
  mem_infComap.trans (by simp)

/-- The image of `A` under the matrix that selects the coordinates `f k` consists of the `x ∘ f`
with `x ∈ A`. -/
theorem mem_map_selectionMatrix {f : κ → ι} {y} :
    y ∈ A.map (selectionMatrix R f) ↔ ∃ x ∈ A, x ∘ f = y := by
  simp [mem_map]

/-- A finite meet of subspaces is their intersection. -/
theorem mem_finset_inf {I : Type*} {s : Finset I} {A : I → M.Sub ι} {x} :
    x ∈ s.inf A ↔ ∀ j ∈ s, x ∈ A j := by
  induction s using Finset.cons_induction <;> simp [*]

/-- The infimum of finitely many subspaces is their intersection as sets of vectors. -/
theorem _root_.RankModule.mem_iInf {M : RankModule R} {I : Type*} [Finite I] {A : I → M.Sub ι}
    {x} : x ∈ ⨅ j, A j ↔ ∀ j, x ∈ A j := by
  have := Fintype.ofFinite I
  simpa [Finset.inf_univ_eq_iInf] using mem_finset_inf (s := .univ) (A := A) (x := x)

@[simp] theorem toSubmodule_bot : (⊥ : M.Sub Unit).toSubmodule = ⊥ := by
  simp [SetLike.ext_iff, funext_iff]

attribute [local simp] mem_map

/-! ### Images -/

section Map

/-- The relative image is the sum of the image `t A` and `B`. -/
theorem mapSup_eq (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.mapSup t B = A.map t ⊔ B := by
  simp [Sub.ext_iff]

@[gcongr] theorem map_mono (t : Matrix κ ι R) (h : A ≤ A') : A.map t ≤ A'.map t :=
  mapSup_mono h le_rfl

/-- We have `t A ≤ B` if and only if `t` lies in `A.hom B`. -/
theorem map_le_iff_mem_hom : A.map t ≤ B ↔ t ∈ A.hom B := mapSup_le_iff.trans (and_iff_left bot_le)

/-- We have `t A ≤ B` if and only if `t x ∈ B` for all `x ∈ A`. -/
theorem map_le_iff_forall_onTuples_mem : A.map t ≤ B ↔ ∀ x ∈ A, t.onTuples x ∈ B :=
  map_le_iff_mem_hom.trans mem_hom

/-- We have `t A ≤ B` if and only if `A ≤ t⁻¹ B`. -/
theorem map_le_iff_le_comap : A.map t ≤ B ↔ A ≤ B.comap t := by
  simp [le_def]

/-- Image and preimage under a matrix form a Galois connection. -/
theorem gc_map_comap (t : Matrix κ ι R) : GaloisConnection (map (M := M) t) (comap t) :=
  fun _ _ => map_le_iff_le_comap

@[simp] theorem map_bot (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (gc_map_comap t).l_bot

/-- We have `t (A ∩ A') ≤ t A ∩ t A'`. -/
theorem map_inf_le (t : Matrix κ ι R) (A A' : M.Sub ι) : (A ⊓ A').map t ≤ A.map t ⊓ A'.map t :=
  (gc_map_comap t).monotone_l.map_inf_le A A'

/-- We have `s (t A) = (s t) A`. -/
theorem map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).map s = A.map (s * t) := by
  simp [Sub.ext_iff]

/-- We have `t A ∩ s⁻¹ C = t (A ∩ (s t)⁻¹ C)`. -/
theorem infComap_map (A : M.Sub ι) (t : Matrix κ ι R) (s : Matrix μ κ R) (C : M.Sub μ) :
    (A.map t).infComap s C = (A.infComap (s * t) C).map t := by
  -- Both sides consist of the `t x` with `x ∈ A` and `s t x ∈ C`.
  ext y
  simp
  grind

@[simp] theorem map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  simp [Sub.ext_iff]

@[simp] theorem map_zero (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ :=
  bot_unique (map_le_iff_mem_hom.2 (zero_mem _))

/-- Multiplying `t` by a unit does not change `t A`. -/
theorem map_smul_of_isUnit {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := mapSup_smul_of_isUnit hc ..

/-- A matrix with a right inverse maps `W ^ ι` onto `W ^ κ`. -/
theorem map_top_of_mul_eq_one [DecidableEq κ] {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_unique fun y _ => mem_map.2
    ⟨s.onTuples y, mem_top _, by rw [← onTuples_mul, h, onTuples_one]⟩

end Map

/-! ### Kernels and preimages -/

section Preimage

/-- The kernel of `k` stacked on `p` is the intersection of the kernels. -/
theorem infKer_fromRows (A : M.Sub ι) (k : Matrix μ ι R) (p : Matrix κ ι R) :
    A.infKer (k.fromRows p) = (A.infKer k).infKer p := by
  simp [Sub.ext_iff, onTuples_fromRows, Sum.elim_eq_zero_iff, and_assoc]

@[gcongr] theorem comap_mono (t : Matrix κ ι R) (h : B ≤ B') : B.comap t ≤ B'.comap t :=
  infComap_mono le_rfl h

/-- We have `t⁻¹ (B ∩ B') = t⁻¹ B ∩ t⁻¹ B'`. -/
theorem comap_inf (t : Matrix κ ι R) (B B' : M.Sub κ) :
    (B ⊓ B').comap t = B.comap t ⊓ B'.comap t := (gc_map_comap t).u_inf

@[simp] theorem comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := (gc_map_comap t).u_top

@[simp] theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A := by
  simp [Sub.ext_iff]

end Preimage

end ValuedModule.Sub

end

/- Original module New.Foundations.RankModule.Products -/
@[expose] public section

/-!
# Direct sums, products, boxes and powers of subspaces

This file gives the rules for products of subspaces. They matter because a sum `∑ i, v i • U i`, for
the columns `v i` of a matrix `v`, is the image `v (∏ i, U i)` of a product, and the Gaussian model
(step 3) is built from the dimensions and log volumes of such sums. Let `M` be a `ValuedModule` over
a commutative ring `R`, whose subspaces `M.Sub ι` are chosen submodules of the powers `W ^ ι`. When
`e` splits the coordinates `ι` into blocks, `pi e S` is the product of subspaces `S j` of the
blocks, and `directSum` is the case of two blocks. A *box* is a product `∏ i, U i` of subspaces of
`W` itself, and a *power* `U ^ ι` is a box with equal sides. Statements that mention `0`, `W ^ ι` or
an image declare `M` anew as a `RankModule`, where these are subspaces.

The main fact is that a matrix maps a product into `B` if and only if each block of its columns maps
the corresponding factor into `B` (`mem_pi_hom`). So a product is characterised by its inclusions
and projections (`eq_pi_iff`), which `RankModule.Hom` uses. The first section, three lemmas on
direct sums, is independent of the rest.
-/

namespace ValuedModule.Sub

open Matrix

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ ν J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype J]
  {B : M.Sub κ}

/- With these lemmas `simp` turns an identity of subspaces into a statement about the blocks of a
tuple. -/
attribute [local simp] mem_hom mem_mapSup mem_map onTuples_fromCols Sum.exists_fun_iff_exists_elim

/-! ### Direct sums -/

section Sum

/- The first two lemmas write the two operations on images `p X` and `q Y` again as images, of
`X ⊕ Y` and of the kernel of the block row `(t p, q)` on it. They are used for formulas
(`RankModule.Definable`) and for the degree of a subspace in step 4
(`Model.Adelic.Degree.SlopeInequality`, `Place.Pairing`). -/
variable {M : RankModule R} (X : M.Sub μ) (p : Matrix ι μ R) (t : Matrix κ ι R) (Y : M.Sub ν)
  (q : Matrix κ ν R)

/-- We have `(t p, q) (X ⊕ Y) = t (p X) + q Y`. -/
theorem map_directSum_mul_fromCols :
    (X.directSum Y).map ((t * p).fromCols q) = (X.map p).mapSup t (Y.map q) := by
  simp [Sub.ext_iff, onTuples_mul, and_assoc]

/-- The subspace `p X ∩ t⁻¹ (q Y)` is the set of the `p x` for the pairs `(x, y)` in `X ⊕ Y` with
`t p x + q y = 0`. -/
theorem map_infKer_directSum :
    ((X.directSum Y).infKer ((t * p).fromCols q)).map (p.fromCols 0) =
      (X.map p).infComap t (Y.map q) := by
  -- As `q Y = (-q) Y`, both sides consist of the `p x` with `x ∈ X`, `y ∈ Y`, `-(q y) = t p x`.
  rw [← map_smul_of_isUnit isUnit_one.neg q Y]
  simp [Sub.ext_iff, onTuples_mul, add_eq_zero_iff_neg_eq']
  grind

/-- The solutions of `p x = 0`, `q y = 0` in `X ⊕ Y` are the pairs of a solution in `X` and a
solution in `Y`. -/
theorem infKer_directSum_fromBlocks :
    (X.directSum Y).infKer (fromBlocks p 0 0 q) = (X.infKer p).directSum (Y.infKer q) := by
  simp [Sub.ext_iff, ← fromRows_fromCols_eq_fromBlocks, onTuples_fromRows, Sum.elim_eq_zero_iff,
    and_and_and_comm]

end Sum

/-! ### Products -/

section Pi

variable {τ : J → Type} [∀ j, Fintype (τ j)] {e : (Σ j, τ j) ≃ ι} {S S' : ∀ j, M.Sub (τ j)}

@[gcongr] theorem pi_mono (h : ∀ j, S j ≤ S' j) : pi e S ≤ pi e S' := by
  simp_all [le_def]

/-- Products are intersected factor by factor. -/
theorem pi_inf_pi : pi e S ⊓ pi e S' = pi e fun j => S j ⊓ S' j := by
  simp [Sub.ext_iff, forall_and]

@[simp] theorem pi_bot {M : RankModule R} : pi e (fun _ => ⊥) = (⊥ : M.Sub ι) := by
  simp [Sub.ext_iff, funext_iff, e.surjective.forall, Sigma.forall]

@[simp] theorem pi_top {M : RankModule R} : pi e (fun _ => ⊤) = (⊤ : M.Sub ι) := by
  simp [Sub.ext_iff]

/-- A matrix maps a product into `B` if and only if each block of its columns,
`t.submatrix id (e ∘ .mk j)`, maps the corresponding factor `S j` into `B`. For two blocks:
`(t₁ t₂)` maps `A × A'` into `B` if and only if `t₁ A ≤ B` and `t₂ A' ≤ B`. -/
theorem mem_pi_hom {t : Matrix κ ι R} :
    t ∈ (pi e S).hom B ↔ ∀ j, t.submatrix id (e ∘ .mk j) ∈ (S j).hom B := by
  classical
  refine ⟨fun h j => ?_, fun h => mem_hom.2 fun x hx => ?_⟩
  · -- A block of `t` is `t` after the inclusion of a factor.
    let inclusion := (1 : Matrix ι ι R).submatrix id (e ∘ .mk j)
    have includes : inclusion ∈ (S j).hom (pi e S) := ((M.exists_pi e S).choose_spec j).1
    have block : t * inclusion = t.submatrix id (e ∘ .mk j) := mul_submatrix_one (.refl _) ..
    exact block ▸ M.mul_mem h includes
  · rw [onTuples_eq_sum_onTuples_submatrix e]
    exact sum_mem fun j _ => mem_hom.1 (h j) _ (mem_pi.1 hx j)

/-- A subspace `P` is the product of the `S j` if and only if the inclusion of each block of
coordinates maps `S j` into `P` and the projection to it maps `P` into `S j`. The inclusion is the
first matrix below, the columns of the identity that belong to the block; the projection is the
second. -/
theorem eq_pi_iff [DecidableEq ι] {P : M.Sub ι} : P = pi e S ↔ ∀ j,
    (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ (S j).hom P ∧
      selectionMatrix R (e ∘ .mk j) ∈ P.hom (S j) := by
  rw [forall_and, ← mem_pi_hom, one_mem_hom_iff_le, le_antisymm_iff, and_comm]
  simp [le_def, forall_comm (α := J)]

end Pi

/-! ### Boxes and powers -/

section Box

variable {S S' : ι → M.Sub Unit}

@[gcongr] theorem box_mono (h : ∀ i, S i ≤ S' i) : box S ≤ box S' := pi_mono h

/-- A box over two sets of coordinates is the direct sum of two boxes. -/
theorem box_sum (S : ι ⊕ κ → M.Sub Unit) : box S = (box (S ∘ .inl)).directSum (box (S ∘ .inr)) := by
  simp [Sub.ext_iff]

@[simp] theorem box_unit (S : Unit → M.Sub Unit) : box S = S () :=
  ext fun _ => mem_box.trans Unique.forall_iff

/-- A matrix maps a box into `B` if and only if its `i`-th column maps the side `S i` into `B` for
all `i`. -/
theorem mem_box_hom {t : Matrix κ ι R} :
    t ∈ (box S).hom B ↔ ∀ i, replicateCol Unit (t · i) ∈ (S i).hom B := mem_pi_hom

@[simp] theorem pow_unit (U : M.Sub Unit) : U.pow Unit = U := box_unit _

/-- Every matrix maps `U ^ ι` into `U ^ κ`. -/
theorem mem_pow_hom_pow (t : Matrix κ ι R) (U : M.Sub Unit) : t ∈ (U.pow ι).hom (U.pow κ) :=
  mem_hom.2 fun _ hx => mem_box.2 fun _ => Submodule.sum_smul_mem _ _ fun i _ => mem_box.1 hx i

variable {M : RankModule R}

@[simp] theorem bot_pow : (⊥ : M.Sub Unit).pow ι = ⊥ := pi_bot

@[simp] theorem top_pow : (⊤ : M.Sub Unit).pow ι = ⊤ := pi_top

/-- We have `t (U ^ ι) ≤ U ^ κ` for every matrix `t`. -/
theorem map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow κ :=
  map_le_iff_mem_hom.2 (mem_pow_hom_pow t U)

end Box

end ValuedModule.Sub

end

/- Original module Lib.LinearAlgebra.Denominator.FractionField -/
@[expose] public section

/-!
# Clearing denominators over a field of fractions

This file relates matrices over a commutative ring `O` to matrices over a field `K` that is an
`O`-algebra. The matrix `t.mapAlgebraMap K` is `t` with its entries mapped to `K`. If `K` is
the field of fractions of `O`, every matrix over `K` comes from a matrix over `O` after
multiplication by a nonzero scalar (`Matrix.exists_mapAlgebraMap_eq_smul`). The proof takes a
common denominator of the entries.

Users include `New.Foundations.Place.IntegralStructure` and `New.Foundations.RankModule.Hom`.
-/

open Matrix

noncomputable section

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {ι κ : Type}

/-- A matrix over `O` with its entries mapped to the `O`-algebra `K`, typically the field of
fractions. -/
abbrev Matrix.mapAlgebraMap (K : Type) [CommRing K] [Algebra O K] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι K :=
  t.map (algebraMap O K)

variable [Fintype ι] [Fintype κ]

/-- For a matrix `A` over the field of fractions `K` of `O` there is a unit `c` of `K` such that
`c A` has its entries in `O`. -/
theorem Matrix.exists_mapAlgebraMap_eq_smul [IsFractionRing O K] (A : Matrix κ ι K) :
    ∃ (c : K) (t : Matrix κ ι O), IsUnit c ∧ t.mapAlgebraMap K = c • A := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    fun x : κ × ι => A x.1 x.2
  choose t ht using hc
  exact ⟨algebraMap O K c, of fun k i => t (k, i), IsLocalization.map_units K c,
    Matrix.ext fun k i => (ht (k, i)).trans (Algebra.smul_def _ _)⟩

end
end

/- Original module New.Foundations.RankModule.Hom -/
@[expose] public section

/-!
# Lax functions, reductions and maps of valued modules

This file defines the morphisms of the folder; they are functions on subspaces and need not come
from linear maps. Reductions model reduction modulo a prime (step 4); maps of valued modules carry
the symmetries of the Gaussian model (step 3). Let `M`, `N` be valued modules over rings `R`, `S`,
with ring maps `R ← O → S`. Their subspaces are chosen submodules of the powers `W ^ ι`, stable
under the two operations `t A + B` and `A ∩ t⁻¹ B`, each with a real value `val`.

A function `f` on subspaces is *lax* (`IsLax`) if `t A ≤ B` implies `t (f A) ≤ f B` for all matrices
`t` over `O`. It then commutes with finite products (`IsLax.map_pi`), and with the two operations up
to an inclusion. A `Reduction` is a lax function that preserves differences of values. The example
is `A ↦ (A ∩ Oⁿ) mod π` on the subspaces of `Kⁿ`, for a discrete valuation ring `O` with fraction
field `K`. It does not keep the operations: `t = (π)` maps `K` onto `K` but is zero modulo `π`. A
*map of valued modules* (`Hom`) is a reduction without change of scalars that commutes with
`A ∩ t⁻¹ B`, hence with `t A + B` (`Hom.app_mapSup`); it is not the image `A.map t`, nor the set of
matrices `A.hom B`. A monoid `G` acts by a homomorphism `G →* M.Hom M`.
-/

namespace ValuedModule

variable {R : Type} [CommRing R] {M N : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J] {O S : Type} [CommRing O] [CommRing S] [Algebra O R]

/-! ### Lax functions -/

section Lax

variable {N : ValuedModule S} (σ : O →+* S) (f : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι)

/-- A function `f` on subspaces of all powers is lax if `t A ≤ B` implies `t (f A) ≤ f B` for every
matrix `t` over `O`, which acts on the source as `R` is an `O`-algebra and through `σ : O → S` on
the target. Such a function commutes with `t A + B` and `A ∩ t⁻¹ B` up to an inclusion. An example
is `A ↦ A ∩ Oⁿ` modulo a prime of `O`, for subspaces `A` of `Kⁿ` over the field of fractions
`R = K`. -/
structure IsLax : Prop where
  /-- A matrix over `O` that maps `A` into `B` maps `f A` into `f B`. -/
  mem_hom : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι O) {A : M.Sub ι} {B : M.Sub κ},
    t.mapAlgebraMap R ∈ A.hom B → t.map σ ∈ (f A).hom (f B)

variable {σ f}

/-- A function with `f (A ∩ t⁻¹ B) ≤ f A ∩ t⁻¹ (f B)` for all `A`, `t`, `B` is lax, since `t A ≤ B`
gives `A = A ∩ t⁻¹ B`. -/
theorem IsLax.of_le_infComap
    (le : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
    f (A.infComap (t.mapAlgebraMap R) B) ≤ (f A).infComap (t.map σ) (f B)) : IsLax σ f where
  mem_hom t A B maps := by
    rw [← Sub.infComap_eq_left maps]
    exact (Sub.le_infComap_iff.1 (le A t B)).2

variable (h : IsLax σ f)
include h

open Matrix

/-- A lax function is monotone. -/
theorem IsLax.monotone : Monotone (f (ι := ι)) := fun A B => by
  classical
  simpa [Sub.one_mem_hom_iff_le] using h.mem_hom (1 : Matrix ι ι O) (A := A) (B := B)

/-- A lax function satisfies `t (f A) + f B ≤ f (t A + B)`. -/
theorem IsLax.mapSup_le (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    (f A).mapSup (t.map σ) (f B) ≤ f (A.mapSup (t.mapAlgebraMap R) B) :=
  Sub.mapSup_le_iff.2 ⟨h.mem_hom t (Sub.mem_hom_mapSup _ _ _), h.monotone (Sub.right_le_mapSup ..)⟩

/-- A lax function satisfies `f (A ∩ t⁻¹ B) ≤ f A ∩ t⁻¹ (f B)`. -/
theorem IsLax.le_infComap (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    f (A.infComap (t.mapAlgebraMap R) B) ≤ (f A).infComap (t.map σ) (f B) :=
  Sub.le_infComap_iff.2 ⟨h.monotone (Sub.infComap_le_left ..),
    h.mem_hom t (Sub.mem_hom_infComap _ _ _)⟩

/-- A lax function commutes with finite products of subspaces. -/
theorem IsLax.map_pi {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, M.Sub (μ j)) :
    f (Sub.pi e A) = Sub.pi e fun j => f (A j) := by
  -- Apply laxness to the inclusions of the factors and to the projections.
  classical
  refine Sub.eq_pi_iff.2 fun j => ?_
  obtain ⟨into, onto⟩ := (Sub.eq_pi_iff (P := Sub.pi e A)).1 rfl j
  constructor
  · -- The inclusion maps `A j` into the product, so `f (A j)` into `f` of the product.
    simpa [← submatrix_map] using h.mem_hom ((1 : Matrix ι ι O).submatrix id (e ∘ .mk j))
      (by simpa [← submatrix_map] using into)
  · -- The projection maps the product into `A j`.
    simpa [selectionMatrix_map] using h.mem_hom (selectionMatrix O (e ∘ .mk j))
      (by simpa [selectionMatrix_map] using onto)

/-- A lax function commutes with direct sums `A ⊕ B`. -/
theorem IsLax.map_directSum (A : M.Sub ι) (B : M.Sub κ) :
    f (A.directSum B) = (f A).directSum (f B) :=
  (h.map_pi ..).trans (congrArg _ (funext (Bool.rec rfl rfl)))

/-- A lax function commutes with boxes `∏ i, U i`. -/
theorem IsLax.map_box (U : ι → M.Sub Unit) : f (Sub.box U) = Sub.box fun i => f (U i) :=
  h.map_pi _ U

end Lax

/-! ### Reductions -/

open MetricLattice

variable (M) in
/-- A reduction of `M` (over the `O`-algebra `R`) to `N` (over `S`) along `σ : O →+* S`: a lax
function on subspaces that preserves differences of values in each power. It imitates
`A ↦ (A ∩ Oⁿ) mod 𝔭` for subspaces `A` of `Kⁿ`, with `O` a discrete valuation ring, `R = K` its
fraction field and `𝔭` its maximal ideal. It need not come from a linear map. Only differences are
kept, so that `A ↦ π A` on `O`-lattices, which lowers all log volumes in `K ^ ι` by `|ι|`, is
covered too. The name comes from the example: the notion also covers the passage from `K` to its
completion (`PlaceModule.IntegralStructure`) and all maps of valued modules (`Hom`). -/
structure Reduction (σ : O →+* S) (N : ValuedModule S) where
  /-- The function on subspaces: `app A` is the reduction of `A`. -/
  app : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι
  /-- If a matrix `t` over `O` maps `A` into `B`, then `σ(t)` maps `app A` into `app B`. -/
  isLax : IsLax σ app
  /-- All values in `W ^ ι` change by one constant. -/
  val_sub : ∀ {ι} [Fintype ι] (A B : M.Sub ι), val (app A) - val (app B) = val A - val B

namespace Reduction

variable {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)

/-- A reduction does not increase distances. -/
theorem dist_app_le (A B : M.Sub ι) : dist (r.app A) (r.app B) ≤ dist A B :=
  dist_apply_le_of_val_sub_le r.isLax.monotone (r.val_sub ..).le

@[fun_prop] theorem continuous_app : Continuous (r.app (ι := ι)) :=
  (LipschitzWith.mk_one r.dist_app_le).continuous

/-- A reduction misses `A ∩ t⁻¹ B` and `t A + B` by the same amount, for a matrix `t` over `O`. For
`t = (p)`, `A = W` and `B = 0` over `ℚ`, modulo `p` the kernel gains the dimension that the image
loses. -/
theorem dist_app_infComap (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    dist (r.app (A.infComap (t.mapAlgebraMap R) B)) ((r.app A).infComap (t.map σ) (r.app B)) =
      dist (r.app (A.mapSup (t.mapAlgebraMap R) B)) ((r.app A).mapSup (t.map σ) (r.app B)) := by
  -- Both pairs are comparable by laxness. Use the modular law before and after the reduction.
  have before := val_mapSup_add_val_infComap A (t.mapAlgebraMap R) B
  have after := val_mapSup_add_val_infComap (r.app A) (t.map σ) (r.app B)
  rw [dist_of_le (r.isLax.le_infComap A t B), dist_comm, dist_of_le (r.isLax.mapSup_le A t B)]
  linarith [r.val_sub A (A.infComap (t.mapAlgebraMap R) B),
    r.val_sub (A.mapSup (t.mapAlgebraMap R) B) B]

/-- A reduction commutes with powers `U ^ ι`. -/
theorem app_pow (U : M.Sub Unit) : r.app (U.pow ι) = (r.app U).pow ι := r.isLax.map_box _

end Reduction

/-! ### Maps of valued modules -/

variable (M N) in
/-- A map of valued modules over `R`: a reduction along the identity of `R` that commutes with
`A ∩ t⁻¹ B`. So it commutes with `t A + B` and keeps the distance `val (A + B) - val (A ∩ B)` of
subspaces. An example is `A ↦ A ⊕ A`, from `W = K ^ d` to `W = K ^ (2 d)`; it keeps values, which
are the dimensions divided by `d` and by `2 d` (`RankModule`). -/
structure Hom extends M.Reduction (.id R) N where
  /-- The function commutes with relative preimages `A ∩ t⁻¹ B`; this makes it lax. -/
  app_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι R) B,
    app (A.infComap t B) = (app A).infComap t (app B)
  isLax := .of_le_infComap fun A t B => (app_infComap A t B).le

namespace Hom

@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] (A : M.Sub ι), φ.app A = ψ.app A) :
    φ = ψ := by
  obtain ⟨⟨⟩⟩ := φ
  obtain ⟨⟨⟩⟩ := ψ
  congr
  exact funext₃ h

/-- The maps from a valued module to itself form a monoid under composition. -/
instance : Monoid (M.Hom M) where
  one :=
    { app A := A
      app_infComap _ _ _ := rfl
      val_sub _ _ := rfl }
  mul φ ψ :=
    { app A := φ.app (ψ.app A)
      app_infComap A t B := by rw [ψ.app_infComap, φ.app_infComap]
      val_sub A B := by rw [φ.val_sub, ψ.val_sub] }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem one_app (A : M.Sub ι) : (1 : M.Hom M).app A = A := rfl

@[simp] theorem mul_app (φ ψ : M.Hom M) (A : M.Sub ι) : (φ * ψ).app A = φ.app (ψ.app A) := rfl

variable (φ : Hom M N)

/-- A map of valued modules commutes with relative images `t A + B`, since it misses them by as much
as it misses `A ∩ t⁻¹ B`. -/
theorem app_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B) :
    φ.app (A.mapSup t B) = (φ.app A).mapSup t (φ.app B) :=
  dist_eq_zero.1 <| (φ.dist_app_infComap A t B).symm.trans (dist_eq_zero.2 (φ.app_infComap A t B))

/-- A map of valued modules preserves intersections. -/
theorem app_inf (A B : M.Sub ι) : φ.app (A ⊓ B) = φ.app A ⊓ φ.app B := φ.app_infComap ..

/-- A map of valued modules preserves sums. -/
theorem app_sup (A B : M.Sub ι) : φ.app (A ⊔ B) = φ.app A ⊔ φ.app B := φ.app_mapSup ..

end Hom

/-- The reduction `r` is equivariant for the maps `φ` of `M` and `ψ` of `N` to themselves:
`r (φ A) = ψ (r A)` for all subspaces `A` of all powers. In use `φ` and `ψ` are the maps by which
one symmetry acts on `M` and on `N`. -/
def Reduction.IsEquivariant {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)
    (φ : M.Hom M) (ψ : N.Hom N) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), r.app (φ.app A) = ψ.app (r.app A)

end ValuedModule

end

/- Original module New.Foundations.RankModule.Definable -/
@[expose] public section

/-!
# Definable subspaces and positive primitive formulas

This file names subspaces by matrices; steps 3 and 4 build and compare modules through these names.
Let `M` be a `RankModule` over a commutative ring `R`, with subspaces `U a` of `W`. A positive
primitive formula (`PPFormula`) is a pair of matrices `k`, `p` with a label `a j` for each column,
such that `[k; p]`, that is `k` stacked on `p`, is surjective. It defines `p (X ∩ ker k)` for the
box `X = ∏ j, U (a j)`; thus `k = (1 1)`, `p = (1 0)` define `U a ∩ U b`. Block matrices give
formulas for the two operations `t A + B` and `A ∩ t⁻¹ B` (`eval_mapSup`, `eval_infComap`).

A subspace of a power `W ^ ι` is *definable* from the `U a` (`IsDefinableFrom`) if the two
operations build it from them, `0` and the powers of `W`. Images, preimages, sums, intersections and
products of definable subspaces are definable. Main result (`PPFormula.exists_eval_eq`): over the
field of fractions of a domain, each definable subspace is defined by a formula over the domain, if
`0` and `W` are among the `U a`. The dimension of `p (X ∩ ker k)` is `dim [k; p] X - dim k X`
(`RankModule.dim_map_infKer`). So the dimensions of the *spans* `∑ j, v j • U (a j)`, the images of
boxes, determine those of all definable subspaces. `RankModule.GeneratedHom` and
`RankModule.LogVolume` use formulas.

Reference: pp formulas are closed under sums, meets, images and preimages: Prest, Purity, Spectra
and Localisation, 2009, §1.1 (pp conditions); Ziegler, Model theory of modules, 1984.
-/

namespace ValuedModule

variable {R : Type} [CommRing R] {M : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ### Formulas -/

open Matrix in
/-- A positive primitive formula, as in the model theory of modules:
`∃ x, (∀ j, x j ∈ U (label j)) ∧ k x = 0 ∧ p x = y` in free variables `y` indexed by `ι`, where `k`
and `p` are matrices over `R` and the unary predicates `U a` are named by labels `a : T`. It is
given by `k`, `p` and a label for each of their columns. For example, `k = (1 1)` and `p = (1 0)`
with the labels `a`, `b` define `U a ∩ U b`. The matrix `[k; p]`, that is `k` stacked on `p`, is to
be surjective. The reason is that a formula will get a log volume from the covolumes of the images
of a lattice under `k` and `[k; p]` (`PPFormula.logVolume`), and these images must have full rank.
This is no restriction if some `U z` is zero: replace `[k; p]` by `[k 1 0; p 0 1]`, with the label
`z` on the new columns. -/
structure PPFormula (R : Type) [CommRing R] (T : Type*) (ι : Type) where
  /-- The index type of the bound variables `x j`, the columns of both matrices. -/
  {Var : Type}
  /-- The index type of the equations, the rows of `k`. -/
  {Eqn : Type}
  [fintypeVar : Fintype Var]
  [fintypeEqn : Fintype Eqn]
  /-- The label of each bound variable; it names the subspace over which the variable ranges. -/
  label : Var → T
  /-- The matrix `k` of the equations `k x = 0`. -/
  eqn : Matrix Eqn Var R
  /-- The matrix `p` that gives the free variables as `y = p x`. -/
  out : Matrix ι Var R
  /-- The matrix `[k; p]` is surjective over `R`. -/
  onto : (eqn.fromRows out).mulVec.Surjective

attribute [instance] PPFormula.fintypeVar PPFormula.fintypeEqn

namespace PPFormula

open Matrix

variable {T : Type*} (w : PPFormula R T ι) (t : Matrix κ ι R) (w' : PPFormula R T κ)

/-- The formula for the box `∏ i, U (a i)`: no equations, and the identity as output matrix `p`. -/
abbrev box [DecidableEq ι] (a : ι → T) : PPFormula R T ι where
  Eqn := Empty
  label := a
  eqn := 0
  out := 1
  onto y := ⟨y ∘ .inr, by simp [funext_iff]⟩

omit [Fintype ι] in
/-- The formula with the same matrices and the labels changed by `f`. -/
abbrev relabel {T'} (f : T → T') : PPFormula R T' ι := { w with label := f ∘ w.label }

/-- The matrix `[k; p]`: the equations `k` stacked on the output matrix `p`. -/
abbrev rows : Matrix (w.Eqn ⊕ ι) w.Var R := w.eqn.fromRows w.out

omit [Fintype ι] in
variable {w} in
/-- The matrix of the equations of a formula is surjective. -/
theorem surjective_eqn : w.eqn.mulVec.Surjective :=
  Sum.inl_injective.surjective_comp_right.comp w.onto

/-- The formula for the relative preimage `A ∩ t⁻¹ B`, where `w = (k, p)` defines `A` and
`w' = (k', p')` defines `B`: the equations are `k x = 0`, `k' x' = 0` and `t p x + p' x' = 0`, and
the output is `p x`. The sign of `x'` does not matter; with this sign the equations are the `rows`
of the formula for `t A + B`. -/
abbrev infComap : PPFormula R T ι where
  label := Sum.elim w.label w'.label
  eqn := (fromBlocks w.eqn 0 0 w'.eqn).fromRows (fromCols (t * w.out) w'.out)
  out := fromCols w.out 0
  onto := by
    -- Solve `k x = e`, `p x = y` first, then `k' x' = e'`, `t p x + p' x' = z`.
    simp only [Function.Surjective, Sum.forall_fun_iff_forall_elim]
    intro e e' z y
    obtain ⟨x, eq⟩ := w.onto (Sum.elim e y)
    obtain ⟨x', eq'⟩ := w'.onto (Sum.elim e' (z - (t * w.out) *ᵥ x))
    exact ⟨Sum.elim x x', by simp_all [Sum.elim_eq_iff, fromBlocks_mulVec]⟩

/-- The formula for the relative image `t A + B`, where `w = (k, p)` defines `A` and `w' = (k', p')`
defines `B`: the equations are `k x = 0` and `k' x' = 0`, and the output is `t p x + p' x'`. Its
`rows` are the equations of the formula for `A ∩ t⁻¹ B`, so they are surjective. -/
abbrev mapSup : PPFormula R T κ where
  label := Sum.elim w.label w'.label
  eqn := fromBlocks w.eqn 0 0 w'.eqn
  out := fromCols (t * w.out) w'.out
  onto := (w.infComap t w').surjective_eqn

variable {S : Type} [CommRing S] (σ : R →+* S) {N : RankModule S} (U : T → N.Sub Unit)

/-- The subspace `p (X ∩ ker k)` of `W ^ ι` that a formula `w` over `R` defines in a rank module
over `S`, along a ring map `σ : R → S`. Here `k = w.eqn`, `p = w.out`, and `X = ∏ j, U (w.label j)`:
each label `a` is read as the subspace `U a` of `W`. -/
noncomputable def eval : N.Sub ι :=
  ((Sub.box fun j => U (w.label j)).infKer (w.eqn.map σ)).map (w.out.map σ)

/-- The formula of a box defines the subspace `∏ i, U (a i)`. -/
theorem eval_box [DecidableEq ι] (a : ι → T) : (box a).eval σ U = Sub.box fun i => U (a i) := by
  simp [eval, Sub.infKer]

/-- If `w` defines `A` and `w'` defines `B`, then `w.mapSup t w'` defines `t A + B`. -/
theorem eval_mapSup : (w.mapSup t w').eval σ U = (w.eval σ U).mapSup (t.map σ) (w'.eval σ U) := by
  -- Let `A = p (X ∩ ker k)` and `B = p' (X' ∩ ker k')`. Then `t A + B` is the image under
  -- `(t p, p')` of `(X ∩ ker k) × (X' ∩ ker k')`, which is `(X × X') ∩ ker [k 0; 0 k']`.
  unfold eval
  rw [← Sub.map_directSum_mul_fromCols, ← Sub.infKer_directSum_fromBlocks]
  -- These are the box and the matrices of `w.mapSup t w'`, as `σ` acts block by block.
  simp [Sub.box_sum, Function.comp_def, fromBlocks_map, fromCols_map, Matrix.map_mul]

/-- If `w` defines `A` and `w'` defines `B`, then `w.infComap t w'` defines `A ∩ t⁻¹ B`. -/
theorem eval_infComap :
    (w.infComap t w').eval σ U = (w.eval σ U).infComap (t.map σ) (w'.eval σ U) := by
  -- Let `A = p (X ∩ ker k)` and `B = p' (X' ∩ ker k')`. Then `A ∩ t⁻¹ B` is the image under
  -- `(p, 0)` of the kernel of `(t p, p')` on
  -- `(X ∩ ker k) × (X' ∩ ker k') = (X × X') ∩ ker [k 0; 0 k']`. The two kernels meet in the kernel
  -- of the stacked matrix.
  unfold eval
  rw [← Sub.map_infKer_directSum, ← Sub.infKer_directSum_fromBlocks, ← Sub.infKer_fromRows]
  -- These are the box and the matrices of `w.infComap t w'`, as `σ` acts block by block.
  simp [Sub.box_sum, Function.comp_def, fromRows_map, fromBlocks_map, fromCols_map, Matrix.map_mul]

end PPFormula

/-! ### Definable subspaces -/

/-- The subspaces *definable* from a set `𝒰` of subspaces of `W`: those that the operations
`t A + B` and `A ∩ t⁻¹ B` build from members of `𝒰`, zero subspaces and whole powers `W ^ ι`.
Examples are `U ∩ (U' + U'')` in `W` and `{(x, x + y) : x ∈ U, y ∈ U'}` in `W ^ 2`, for `U`, `U'`,
`U''` in `𝒰`. The set `𝒰` *generates* the rank module when these subspaces are dense. -/
inductive IsDefinableFrom (𝒰 : Set (M.Sub Unit)) : ∀ {ι : Type} [Fintype ι], M.Sub ι → Prop
  | of_mem {U} : U ∈ 𝒰 → IsDefinableFrom 𝒰 U
  | bot {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊥ : M.Sub ι)
  | top {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊤ : M.Sub ι)
  | mapSup {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.mapSup t B)
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.infComap t B)

namespace IsDefinableFrom

variable {𝒰 : Set (M.Sub Unit)} {A B : M.Sub ι}

theorem map (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.map t) :=
  hA.mapSup t bot

theorem infKer (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.infKer t) :=
  hA.infComap t bot

theorem comap (hA : IsDefinableFrom 𝒰 A) (t : Matrix ι κ R) : IsDefinableFrom 𝒰 (A.comap t) :=
  top.infComap t hA

theorem sup (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) : IsDefinableFrom 𝒰 (A ⊔ B) :=
  hA.mapSup _ hB

theorem inf (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) : IsDefinableFrom 𝒰 (A ⊓ B) :=
  hA.infComap _ hB

/-- Finite intersections of definable subspaces are definable, the empty one included. -/
theorem iInf {J : Type*} [Finite J] {A : J → M.Sub ι} (hA : ∀ j, IsDefinableFrom 𝒰 (A j)) :
    IsDefinableFrom 𝒰 (⨅ j, A j) :=
  InfClosed.iInf_mem (s := {B | IsDefinableFrom 𝒰 B}) (fun _ hB _ => inf hB) top hA

/-- A product of finitely many definable subspaces is definable, as it is the intersection of their
preimages under the projections to the blocks. -/
theorem pi {μ : κ → Type} [∀ j, Fintype (μ j)] {e : (Σ j, μ j) ≃ ι} {A : ∀ j, M.Sub (μ j)}
    (hA : ∀ j, IsDefinableFrom 𝒰 (A j)) : IsDefinableFrom 𝒰 (Sub.pi e A) := by
  convert iInf fun j => (hA j).comap (.selectionMatrix R (e ∘ .mk j))
  simp [Sub.ext_iff, RankModule.mem_iInf]

theorem directSum {B : M.Sub κ} (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) :
    IsDefinableFrom 𝒰 (A.directSum B) := pi (Bool.rec hA hB)

theorem box {U : ι → M.Sub Unit} (hU : ∀ i, IsDefinableFrom 𝒰 (U i)) :
    IsDefinableFrom 𝒰 (Sub.box U) := pi hU

end IsDefinableFrom

/-- **Clearing denominators.** In a rank module over the field of fractions of `R`, let `0`,
`W` and the members of `𝒰` be among the subspaces `U a`. Then every subspace definable from `𝒰` is
defined from the `U a` by a formula over `R`. -/
theorem PPFormula.exists_eval_eq {K : Type} {T : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {N : RankModule K} {U : T → N.Sub Unit} {𝒰}
    (among : 𝒰 ∪ {⊥, ⊤} ⊆ Set.range U) {A : N.Sub ι} (definable : IsDefinableFrom 𝒰 A) :
    ∃ w : PPFormula R T ι, w.eval (algebraMap R K) U = A := by
  -- Powers of the `U a` are boxes.
  classical
  have pow {ι : Type} [Fintype ι] {V} (mem : V ∈ 𝒰 ∪ {⊥, ⊤}) :
      ∃ w : PPFormula R T ι, w.eval (algebraMap R K) U = V.pow ι := by
    obtain ⟨a, rfl⟩ := among mem
    exact ⟨box fun _ => a, eval_box ..⟩
  -- For an operation along `t` take a multiple `t' = c t` with entries in `R`; the unit `c` does
  -- not change the result.
  induction definable with
  | of_mem mem => simpa using pow (ι := Unit) (.inl mem)
  | bot => simpa using pow (V := ⊥) (by simp)
  | top => simpa using pow (V := ⊤) (by simp)
  | mapSup _ t _ hA hB =>
    obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro hA hB
    obtain ⟨c, t', unit, eq : t'.map _ = c • t⟩ := t.exists_mapAlgebraMap_eq_smul (O := R)
    exact ⟨w.mapSup t' w', by rw [eval_mapSup, eq, Sub.mapSup_smul_of_isUnit unit]⟩
  | infComap _ t _ hA hB =>
    obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro hA hB
    obtain ⟨c, t', unit, eq : t'.map _ = c • t⟩ := t.exists_mapAlgebraMap_eq_smul (O := R)
    exact ⟨w.infComap t' w', by rw [eval_infComap, eq, Sub.infComap_smul_of_isUnit unit]⟩

end ValuedModule

end

/- Original module New.Foundations.RankModule.Continuity -/
@[expose] public section

/-!
# Codimension bounds and continuity of the operations

This file gives the metric facts on which completion, dimension theory and places rest (steps 3 and
4 of the overview take limits of subspaces throughout). Let `M` be a `ValuedModule` over a
commutative ring `R`. Its subspaces `M.Sub ι` of `W ^ ι` (`M.Sub Unit` for `W` itself) have a value
`val`, a dimension or log volume. The number `relVal A B = val A - val (A ∩ B)` is the codimension
of `A ∩ B` in `A`, and the distance of `A` and `B` is `relVal A B + relVal B A`.

Main result (`relVal_le_sum`): if `t j x ∈ C j` for all `x ∈ X`, the conditions `t j x ∈ B j` cut
the value of `X` by at most `∑ j, relVal (C j) (B j)`; a refinement covers triangular systems. For
the projections of a product it gives `relVal_pi_le`, so a box `∏ i, U i` is a Lipschitz function of
its sides. The operations `t A + B` and `A ∩ t⁻¹ B` are continuous too. `RankModule.Dimension`
applies the bounds to rank modules.
-/

namespace ValuedModule

open MetricLattice

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J]

/-! ### The codimension of a system of conditions -/

/-- If `t` maps `X` into `C`, the condition `t x ∈ B` cuts the value of `X` by at most the
codimension of `C ∩ B` in `C`. -/
theorem relVal_infComap_le {X : M.Sub ι} {t : Matrix κ ι R} {B C : M.Sub κ} (maps : t ∈ X.hom C) :
    relVal X (X.infComap t B) ≤ relVal C B := by
  -- By the modular law the cost is what `t X` adds to `B`.
  have image : X.mapSup t B ≤ C ⊔ B :=
    Sub.mapSup_le_iff.2 ⟨Sub.hom_mono le_rfl le_sup_left maps, le_sup_right⟩
  rw [relVal_of_ge (Sub.infComap_le_left ..), relVal_eq_val_sup_sub]
  linarith [val_mono image, val_mapSup_add_val_infComap X t B]

/-- **Conditions one at a time.** Let `X`, `Y`, `B j`, `C j` be subspaces and `t j` matrices. Impose
the conditions `t j x ∈ B j`, `j ∈ s`, on the `x ∈ X`, and let `Y` contain all solutions;
`(t j).onTuples x` is `t j x`. If always `t j x ∈ C j`, the codimension `relVal X Y` of `X ∩ Y` in
`X` is at most the sum of the codimensions of the `C j ∩ B j` in the `C j`. This is the case of
constant `g`. In general `t j x ∈ C j` is needed only for the `x` that obey the conditions `k` with
`g k < g j`, which are imposed first; `g` need not be injective. For example, let
`X = {(x₁, x₂) : x₁ - x₂ ∈ U}` and impose `x₂ ∈ B₂` first. This confines `x₁` to `C₁ = U + B₂`, so
the condition `x₁ ∈ B₁` then costs at most the codimension of `C₁ ∩ B₁` in `C₁`. For `B j = 0` and
`Y = 0` this is the count by echelon form: a space of polynomials has at most the total dimension of
its spaces `C j` of first nonzero coefficients. -/
theorem relVal_le_sum {J α : Type} [LinearOrder α] {μ : J → Type} [∀ j, Fintype (μ j)]
    (s : Finset J) (g : J → α) (t : ∀ j, Matrix (μ j) ι R) {B C : ∀ j, M.Sub (μ j)} {X Y : M.Sub ι}
    (bound : ∀ x ∈ X, ∀ j ∈ s, (∀ k ∈ s, g k < g j → (t k).onTuples x ∈ B k) →
      (t j).onTuples x ∈ C j)
    (solutions : ∀ x ∈ X, (∀ j ∈ s, (t j).onTuples x ∈ B j) → x ∈ Y) :
    relVal X Y ≤ ∑ j ∈ s, relVal (C j) (B j) := by
  classical
  induction s using Finset.induction_on_min_value g generalizing X with
  | empty => exact relVal_nonpos_iff.2 (by simpa using! solutions)
  | insert j s notMem first ih =>
    -- The first condition cuts out `X'`.
    let X' := X.infComap (t j) (B j)
    have cut : relVal X X' ≤ relVal (C j) (B j) :=
      relVal_infComap_le (Sub.mem_hom.2 fun x hx => bound x hx j (by simp) (by grind))
    -- On `X'` the other conditions remain.
    have rest : relVal X' Y ≤ ∑ k ∈ s, relVal (C k) (B k) := by
      simp only [Finset.forall_mem_insert] at bound solutions
      exact ih (by grind [Sub.mem_infComap]) (by grind [Sub.mem_infComap])
    grw [relVal_triangle X X', cut, rest, Finset.sum_insert notMem]

/-- For finite products `A = ∏ j, A j` and `B = ∏ j, B j`, the codimension `val A - val (A ∩ B)` is
at most the sum of the codimensions `val (A j) - val (A j ∩ B j)`. The bijection `e` only numbers
the coordinates of the product. -/
theorem relVal_pi_le {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ κ)
    (A B : ∀ j, M.Sub (μ j)) :
    relVal (Sub.pi e A) (Sub.pi e B) ≤ ∑ j, relVal (A j) (B j) :=
  relVal_le_sum _ (fun _ => 0) (fun j => .selectionMatrix R (e ∘ .mk j)) (by simp) (by simp)

/-! ### Continuity of the operations -/

/-- For a fixed matrix `t`, the subspace `t A + B` depends continuously on `(A, B)`. -/
@[fun_prop]
theorem continuous_mapSup (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.mapSup t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_mapSup

/-- For a fixed matrix `t`, the subspace `A ∩ t⁻¹ B` depends continuously on `(A, B)`. -/
@[fun_prop]
theorem continuous_infComap (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.infComap t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_infComap

/-- A product depends continuously on its factors. -/
theorem continuous_pi {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ κ) :
    Continuous (Sub.pi (M := M) e) := by
  refine (LipschitzWith.of_dist_le' (K := Fintype.card J) fun A B => ?_).continuous
  have le : dist (Sub.pi e A) (Sub.pi e B) ≤ ∑ j, dist (A j) (B j) := by
    simpa only [dist_eq_relVal_add_relVal, Finset.sum_add_distrib] using
      add_le_add (relVal_pi_le e A B) (relVal_pi_le e B A)
  grw [le, dist_le_pi_dist A B]
  simp

/-- A box depends continuously on its sides. -/
@[fun_prop]
theorem continuous_box : Continuous (Sub.box : (ι → M.Sub Unit) → M.Sub ι) := continuous_pi _

end ValuedModule

end

/- Original module New.Foundations.RankModule.Dimension -/
@[expose] public section

/-!
# Dimension in a rank module

This file carries the known dimension formulas of linear algebra over to rank modules, for use in
all later steps. A rank module `M` over a commutative ring `R` is an `R`-module `W` with chosen
submodules of the powers `W ^ ι`, the subspaces `M.Sub ι`, each with a real dimension `dim` (another
name for the value `val`). They include `0` and `W ^ ι`, of dimension `|ι|`, and
`dim (t A + B) + dim (A ∩ t⁻¹ B) = dim A + dim B` for every matrix `t`. In the code `t A`, `t⁻¹ B`
and `A ∩ ker t` are `A.map t`, `B.comap t` and `A.infKer t`, and `Sub.pi e A` is `∏ j, A j`, with
its coordinates numbered by `e`.

Dimension is additive on products (`dim_pi`) and obeys rank–nullity,
`dim (t A) + dim (A ∩ ker t) = dim A` (`dim_map_add_dim_infKer`). A
reduction, like `A ↦ A ∩ Oⁿ` modulo a prime, keeps by definition only differences of values; between
rank modules it keeps dimensions (`Reduction.dim_app`). The last section treats maps of rank modules
(`ValuedModule.Hom`), reductions that commute with `t A + B` and `A ∩ t⁻¹ B`.
-/

open ValuedModule MetricLattice

variable {R : Type} [CommRing R] {M N : RankModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace RankModule

variable {A B : M.Sub ι}

/-- The dimension of a subspace of a rank module: its value, a real number, with `dim W = 1`. For
`W = ℤ / p ^ n` and length divided by `n`, the subspace `p W` has dimension `(n - 1) / n`. It
satisfies rank–nullity (`dim_map_add_dim_infKer`). -/
noncomputable abbrev dim (A : M.Sub ι) : ℝ := val A

/-- The zero subspace has dimension zero. -/
theorem dim_bot : dim (⊥ : M.Sub ι) = 0 := M.valuation_bot ι

/-- The dimension is monotone. -/
@[gcongr] theorem dim_mono (h : A ≤ B) : dim A ≤ dim B := val_mono h

/-! ### Direct sums and products -/

/-- The whole space `W ^ ι` has dimension `|ι|`. -/
@[simp] theorem dim_top : dim (⊤ : M.Sub ι) = Fintype.card ι := M.val_top ι

variable (M) in
/-- The module `W` has dimension one: `dim_top` for `ι = Unit`, written with `val`. -/
theorem val_top_unit : val (⊤ : M.Sub Unit) = 1 := dim_top.trans (by simp)

/-- The dimension of a finite product of subspaces is the sum of their dimensions. -/
theorem dim_pi {τ : J → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι) (A : ∀ j, M.Sub (τ j)) :
    dim (Sub.pi e A) = ∑ j, dim (A j) := by
  -- Both the dimension and the codimension are subadditive.
  apply le_antisymm
  · simpa [relVal, dim_bot] using relVal_pi_le e A fun _ => ⊥
  · simpa [relVal, dim_top, ← Fintype.card_congr e, sub_add] using
      relVal_pi_le e (fun _ => ⊤) A

/-- The box `∏ i, U i` in `W ^ ι` has dimension `∑ i, dim (U i)`. -/
theorem dim_box (U : ι → M.Sub Unit) : dim (Sub.box U) = ∑ i, dim (U i) := dim_pi _ U

/-- The power `U ^ ι` has dimension `|ι| * dim U`. -/
theorem dim_pow (U : M.Sub Unit) : dim (U.pow ι) = Fintype.card ι * dim U := by
  simp [dim_box]

/-- Every subspace of the empty power of `W` has dimension zero. -/
theorem dim_of_isEmpty [IsEmpty ι] (A : M.Sub ι) : dim A = 0 := by
  rw [Subsingleton.elim A ⊥, dim_bot]

/-! ### Rank–nullity -/

/-- **Rank–nullity**: the dimensions of the image and kernel of `t` on `A` add up to `dim A`. -/
theorem dim_map_add_dim_infKer (t : Matrix κ ι R) (A : M.Sub ι) :
    dim (A.map t) + dim (A.infKer t) = dim A := by
  simpa [dim_bot] using! val_mapSup_add_val_infComap A t ⊥

/-- Passing to the images under a matrix does not increase distances. -/
theorem dist_map_le (t : Matrix κ ι R) (A B : M.Sub ι) : dist (A.map t) (B.map t) ≤ dist A B := by
  have contracts : dist (A.map t) (B.map t) + dist (A.infKer t) (B.infKer t) ≤
      dist A B + dist (⊥ : M.Sub κ) ⊥ := Premodule.dist_mapSup_add_dist_infComap_le
  simpa using le_of_add_le_of_nonneg_left contracts dist_nonneg

/-- The dimension of `p (A ∩ ker k)` is `dim (q A) - dim (k A)`, where `q` is the matrix with the
rows of `k` and of `p`. -/
theorem dim_map_infKer (A : M.Sub ι) (k : Matrix μ ι R) (p : Matrix κ ι R) :
    dim ((A.infKer k).map p) = dim (A.map (k.fromRows p)) - dim (A.map k) := by
  linarith [A.infKer_fromRows k p ▸ dim_map_add_dim_infKer (k.fromRows p) A,
    dim_map_add_dim_infKer k A, dim_map_add_dim_infKer p (A.infKer k)]

/-- The preimage of `B` under a matrix with a right inverse has the codimension of `B`. -/
theorem dim_comap_of_right_inverse [DecidableEq κ] {t : Matrix κ ι R}
    (onto : ∃ s : Matrix ι κ R, t * s = 1) (B : M.Sub κ) :
    dim (B.comap t) = Fintype.card ι - Fintype.card κ + dim B := by
  -- This is the modular law for `W ^ ι` and `B`, as `t` maps `W ^ ι` onto `W ^ κ`.
  have modular : Fintype.card κ + dim (B.comap t) = Fintype.card ι + dim B := by
    simpa [Sub.mapSup_eq, Sub.map_top_of_mul_eq_one onto.choose_spec] using!
      val_mapSup_add_val_infComap ⊤ t B
  linarith

/-- Let `t` map `S ∩ U` into `V`. Passing from `S`, `T` to `S ∩ t⁻¹ T`, `t S + T` does not lower the
total dimension of the parts in `U` and `V`:
`dim (S ∩ U) + dim (T ∩ V) ≤ dim (S ∩ t⁻¹ T ∩ U) + dim ((t S + T) ∩ V)`. -/
theorem dim_inf_add_dim_inf_le {S U : M.Sub ι} {t : Matrix κ ι R} {V : M.Sub κ}
    (maps : t ∈ (S ⊓ U).hom V) (T : M.Sub κ) :
    dim (S ⊓ U) + dim (T ⊓ V) ≤ dim (S.infComap t T ⊓ U) + dim (S.mapSup t T ⊓ V) := by
  -- Use the modular law for `S ∩ U` and `T ∩ V`.
  have kernel_le : (S ⊓ U).infComap t (T ⊓ V) ≤ S.infComap t T ⊓ U :=
    le_inf (Sub.infComap_mono inf_le_left inf_le_left)
      ((Sub.infComap_le_left ..).trans inf_le_right)
  have image_le : (S ⊓ U).mapSup t (T ⊓ V) ≤ S.mapSup t T ⊓ V :=
    le_inf (Sub.mapSup_mono inf_le_left inf_le_left) (Sub.mapSup_le_iff.2 ⟨maps, inf_le_right⟩)
  linarith [dim_mono kernel_le, dim_mono image_le, val_mapSup_add_val_infComap (S ⊓ U) t (T ⊓ V)]

/-! ### Finite infima and suprema -/

/-- The supremum of finitely many subspaces of `W` itself is their sum as submodules. -/
theorem toSubmodule_iSup {I : Type*} [Finite I] (A : I → M.Sub Unit) :
    (⨆ i, A i).toSubmodule = ⨆ i, (A i).toSubmodule := by
  have := Fintype.ofFinite I
  simpa [Finset.sup_univ_eq_iSup] using!
    Finset.apply_sup_eq_sup_comp (s := .univ) (f := A) _ Sub.toSubmodule_sup Sub.toSubmodule_bot

/-- Let the matrices `t j` map `A` into subspaces `C j`. The codimension in `A` of the part on which
`t j x ∈ B j` for all `j` is at most the sum of the codimensions of the `C j ∩ B j` in the `C j`. -/
theorem relVal_iInf_comap_le {τ : J → Type} [∀ j, Fintype (τ j)] {t : ∀ j, Matrix (τ j) ι R}
    {B C : ∀ j, M.Sub (τ j)} (maps : ∀ j, A.map (t j) ≤ C j) :
    relVal A (⨅ j, (B j).comap (t j)) ≤ ∑ j, relVal (C j) (B j) :=
  relVal_le_sum _ (fun _ => 0) t (fun x hx j _ _ => maps j (Sub.mem_map.2 ⟨x, hx, rfl⟩))
    (by simp [mem_iInf])

end RankModule

open RankModule CompleteMetricLattice

/-!
### Reductions of rank modules

Here `M` is over an `O`-algebra `R`, `N` is over a ring `k`, and `σ : O → k`; think of `O = ℤ_(p)`,
`R = ℚ` and `k = 𝔽_p`. The subspace `r.app A` is the reduction of `A`. A matrix `t` over `O` is read
over `R` as `t.mapAlgebraMap R` and over `k` as `t.map σ`.
-/

namespace ValuedModule.Reduction

variable {O k : Type} [CommRing O] [CommRing k] [Algebra O R] {σ : O →+* k} {N : RankModule k}
  (r : M.Reduction σ N)

/-- **Reductions preserve dimensions.** A reduction shifts all values in `W ^ ι` by one constant
`c`. The image of `0` has dimension `c ≥ 0`, and that of `W ^ ι` has dimension `|ι| + c ≤ |ι|`. -/
theorem dim_app (A : M.Sub ι) : dim (r.app A) = dim A := by
  apply le_antisymm
  · linarith [r.val_sub A ⊤, val_le_val_top (r.app (⊤ : M.Sub ι)), M.val_top ι, N.val_top ι]
  · linarith [r.val_sub A ⊥, val_nonneg (r.app (⊥ : M.Sub ι)), M.valuation_bot ι]

@[simp] theorem app_bot : r.app (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_of_val_nonpos ((r.dim_app ⊥).trans dim_bot).le

@[simp] theorem app_top : r.app (⊤ : M.Sub ι) = ⊤ :=
  eq_of_le_of_val_le le_top (by simp [dim_app])

/-- We have `r (t⁻¹ B) ≤ σ(t)⁻¹ (r B)` for a matrix `t` over `O`. The inclusion can be strict:
reduce modulo `p` with `t = (p)` and `B = 0`. -/
theorem app_comap_le (t : Matrix κ ι O) (B : M.Sub κ) :
    r.app (B.comap (t.mapAlgebraMap R)) ≤ (r.app B).comap (t.map σ) :=
  (r.isLax.le_infComap ⊤ t B).trans (Sub.infComap_mono le_top le_rfl)

/-- We have `σ(t) (r A) ≤ r (t A)` for a matrix `t` over `O`. The inclusion can be strict: reduce
modulo `p` with `t = (p)` and `A = W`. -/
theorem map_app_le (t : Matrix κ ι O) (A : M.Sub ι) :
    (r.app A).map (t.map σ) ≤ r.app (A.map (t.mapAlgebraMap R)) :=
  (Sub.mapSup_mono le_rfl bot_le).trans (r.isLax.mapSup_le A t ⊥)

/-- We have `r (A ∩ ker t) ≤ r A ∩ ker σ(t)` for a matrix `t` over `O`. -/
theorem app_infKer_le (t : Matrix κ ι O) (A : M.Sub ι) :
    r.app (A.infKer (t.mapAlgebraMap R)) ≤ (r.app A).infKer (t.map σ) := by
  simpa only [app_bot] using! r.isLax.le_infComap A t ⊥

end ValuedModule.Reduction

/-!
### Maps of rank modules

A map of rank modules `φ : M.Hom N` acts on subspaces by `φ.app`; unlike a reduction it commutes
with images and kernels exactly. The last two lemmas carry definable subspaces along `φ`, for
`Model.OfLogVolume`.
-/

namespace ValuedModule.Hom

variable (φ : M.Hom N)

/-- A map of rank modules commutes with images `t A`. -/
theorem app_map (t : Matrix κ ι R) (A : M.Sub ι) : φ.app (A.map t) = (φ.app A).map t := by
  rw [Sub.map, φ.app_mapSup, φ.app_bot, Sub.map]

/-- A map of rank modules commutes with relative kernels `A ∩ ker t`. -/
theorem app_infKer (A : M.Sub ι) (t : Matrix κ ι R) : φ.app (A.infKer t) = (φ.app A).infKer t := by
  rw [Sub.infKer, φ.app_infComap, φ.app_bot, Sub.infKer]

/-- A map of rank modules takes the subspace that a formula defines from the `U a` to the one that
it defines from their images. -/
theorem app_eval {O : Type} {T : Type*} [CommRing O] (σ : O →+* R) (w : PPFormula O T ι)
    (U : T → M.Sub Unit) : φ.app (w.eval σ U) = w.eval σ fun a => φ.app (U a) := by
  simp only [PPFormula.eval, app_map, app_infKer, φ.isLax.map_box]

end ValuedModule.Hom

namespace ValuedModule.IsDefinableFrom

variable {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

/-- A map of rank modules that takes `𝒰` into `𝒱` takes subspaces definable from `𝒰` to subspaces
definable from `𝒱`. -/
theorem app {A : M.Sub ι} (hA : IsDefinableFrom 𝒰 A) (φ : M.Hom N) (maps : Set.MapsTo φ.app 𝒰 𝒱) :
    IsDefinableFrom 𝒱 (φ.app A) := by
  induction hA with
  | of_mem mem => exact of_mem (maps mem)
  | bot => simpa using bot
  | top => simpa using top
  | mapSup _ t _ hA hB => simpa only [φ.app_mapSup] using hA.mapSup t hB
  | infComap _ t _ hA hB => simpa only [φ.app_infComap] using hA.infComap t hB

/-- If the members of `𝒱` are images of members of `𝒰` under a map of rank modules, the subspaces
definable from `𝒱` are images of subspaces definable from `𝒰`. -/
theorem exists_app_eq {B : N.Sub ι} (hB : IsDefinableFrom 𝒱 B) (φ : M.Hom N)
    (onto : Set.SurjOn φ.app 𝒰 𝒱) : ∃ A, IsDefinableFrom 𝒰 A ∧ φ.app A = B := by
  induction hB with
  | of_mem mem => exact (onto mem).imp fun _ => .imp_left of_mem
  | bot => exact ⟨⊥, bot, φ.app_bot⟩
  | top => exact ⟨⊤, top, φ.app_top⟩
  | mapSup _ t _ ih ih' =>
    obtain ⟨⟨A, hA, rfl⟩, B, hB, rfl⟩ := And.intro ih ih'
    exact ⟨_, hA.mapSup t hB, φ.app_mapSup ..⟩
  | infComap _ t _ ih ih' =>
    obtain ⟨⟨A, hA, rfl⟩, B, hB, rfl⟩ := And.intro ih ih'
    exact ⟨_, hA.infComap t hB, φ.app_infComap ..⟩

end ValuedModule.IsDefinableFrom

end

/- Original module New.Foundations.RankModule.Filtration -/
@[expose] public section

/-!
# Filtrations of a rank module

This file sets up the filtrations that play random variables in steps 3 to 8. Let `M` be a
`RankModule` over a commutative ring `R`. A filtration of `W` is a decreasing left-continuous family
of subspaces `x_a = x.step a`, `a` real (`RealFiltration`), like the events `{X ≥ a}` of a variable
with `E X² < ∞`, the dimension being the probability. Filtrations have a distance, multiples, an
inner product, a mean and a sum `x ∔ y` (`coneAdd`, not associative in general), the filtration with
`x_a ∩ y_b ≤ (x ∔ y)_(a + b) ≤ x_a + y_b`. If `W = K ^ N` and `x`, `y` give weights `xᵢ`, `yᵢ` to
one basis, then `x ∔ y` has the weights `xᵢ + yᵢ`, `⟪x, y⟫ = ∑ xᵢ yᵢ / N` and the mean of `x` is
`∑ xᵢ / N`. On `W ^ ι` the total dimension is `|ι|`, and means are not divided by it.

Direct sums are taken step by step: `pi` for blocks `W ^ κ`, `box` for blocks `W`, `pow` for equal
terms. They add squared distances (`Filtration.dist_pi_sq`), hence inner products and means, and
commute with `∔` (`Filtration.pi_coneAdd`), which `Place.Pairing` and `Sections.JetFiltration` use.
The integral of a filtration over a subspace is supermodular (`inner_indicator_supermodular`), the
linear algebra behind the local terms of the heights of step 4. A
reduction, like reduction modulo a prime, keeps norms and means, but not always inner products, as
two lines may reduce to one. A map of rank modules (`Hom`) also keeps intersections, so distances,
sums and inner products (`RealFiltration.isConeEmbedding_map`).
-/

open ValuedModule
open scoped NNReal RealInnerProductSpace CatZeroCone

variable {R : Type} [CommRing R] {M : RankModule R} {ι : Type} [Fintype ι]

namespace RankModule

variable (M) in
/-- The filtrations of `W`: decreasing left-continuous families `x_a` (`a` real) of subspaces of `W`
with finite second moment. If `dim x_a` is read as `P(X ≥ a)`, this is `E X² < ∞`: the function
`|a| * tail` is integrable, the tail being `1 - dim x_a` for `a ≤ 0` and `dim x_a` for `a > 0`. So
`x_a` tends to `W` at `-∞` and to `0` at `+∞`. A *jump* is a number at which the steps drop, a value
of `X`. For example, the indicator of a subspace `S` has `x_a = W` for `a ≤ 0`, `x_a = S` for
`0 < a ≤ 1` and `x_a = 0` for `a > 1`, with jumps at `0` and `1`. -/
abbrev Filtration : Type 1 := RealFiltration (M.Sub Unit)

/-! ### Direct sums and powers -/

namespace Filtration

open MeasureTheory MetricLattice RealFiltration

section Pi

variable {J κ : Type} [Fintype J] [Fintype κ] (e : (Σ _ : J, κ) ≃ ι)
  (y y' : J → RealFiltration (M.Sub κ))

/-- The direct sum of filtrations `y j` of `W ^ κ`: the filtration of `W ^ ι` whose step at `a` is
the product of the steps of the `y j` at `a`, where `e` splits the coordinates into blocks `κ`. -/
noncomputable def pi : RealFiltration (M.Sub ι) where
  step a := Sub.pi e fun j => (y j).step a
  antitone_step _ _ le := Sub.pi_mono fun j => (y j).antitone_step le
  continuousWithinAt_step a := (ValuedModule.continuous_pi e).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.2 fun j => (y j).continuousWithinAt_step a)
  integrable_mul := by
    -- The dimensions of the terms add up, and so do their tails.
    have tails (a) : tail (fun a => Sub.pi e (y · |>.step a)) a = ∑ j, tail (y j).step a := by
      by_cases le : a ≤ 0 <;> simp [tail_eq, le, dim_pi, ← Fintype.card_congr e]
    simpa only [tails, Finset.mul_sum] using
      integrable_finsetSum .univ fun j _ => (y j).integrable_mul

theorem step_pi (a : ℝ) : (pi e y).step a = Sub.pi e fun j => (y j).step a := rfl

/-- The direct sum of copies of the constant `c` is the constant `c`. -/
theorem pi_const (c : ℝ) : pi (M := M) e (fun _ => const c) = const c := by
  ext1 a
  by_cases le : a ≤ c <;> simp [step_pi, step_const, le]

theorem pi_zero : pi (M := M) e (fun _ => 0) = 0 := by simpa only [const_zero] using pi_const e 0

/-- **Pythagoras.** The squared distance of two direct sums of filtrations is the sum of the squared
distances of the terms. -/
theorem dist_pi_sq : dist (pi e y) (pi e y') ^ 2 = ∑ j, dist (y j) (y' j) ^ 2 := by
  -- The integrand is the dimension of one step modulo another, which is additive on products.
  have gap (q) : levelGap (pi e y) (pi e y') q = ∑ j, levelGap (y j) (y' j) q := by
    by_cases lt : q.2 < q.1 <;> simp [levelGap, lt, relVal, step_pi, Sub.pi_inf_pi, dim_pi]
  simp only [dist_sq_eq_integral, gap, ← Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_levelGap ..]

/-- The inner product of two direct sums of filtrations is the sum of the inner products of the
terms. -/
theorem inner_pi : ⟪pi e y, pi e y'⟫ = ∑ j, ⟪y j, y' j⟫ := by
  -- Norms are distances from `0`, and inner products follow by polarisation.
  have norm (y) : ‖pi (M := M) e y‖ ^ 2 = ∑ j, ‖y j‖ ^ 2 := by
    simpa only [CatZeroCone.norm_def, pi_zero] using dist_pi_sq e y fun _ => 0
  simp [CatZeroCone.inner_def, norm, dist_pi_sq, ← Finset.sum_div, Finset.sum_add_distrib]

/-- The mean of a direct sum of filtrations is the sum of their means, as the mean is the inner
product with the constant `1`. -/
theorem mean_pi : (pi e y).mean = ∑ j, (y j).mean := by
  simpa [pi_const, inner_const_right] using inner_pi e y fun _ => const 1

/-- The direct sum of the sums `y j ∔ y' j` is the sum of the two direct sums. -/
theorem pi_coneAdd : pi e (fun j => y j ∔ y' j) = pi e y ∔ pi e y' := by
  -- Its step `a + b` contains the meet of the steps `a` and `b`, so it lies above the sum, and
  -- the means agree.
  refine (eq_of_le_of_mean_le (coneAdd_le fun a b => ?_) ?_).symm
  · exact Sub.pi_inf_pi.trans_le (Sub.pi_mono fun _ => step_inf_step_le_step_coneAdd ..)
  · simp [mean_pi, mean_coneAdd, Finset.sum_add_distrib]

end Pi

/-- The direct sum of filtrations `y i` of `W`, a filtration of `W ^ ι`. -/
noncomputable abbrev box (y : ι → M.Filtration) : RealFiltration (M.Sub ι) := pi (.sigmaPUnit ι) y

/-- The power `x ^ ι` of a filtration of `W`, the direct sum of copies of `x`: the filtration of
`W ^ ι` whose step at `a` is `(x.step a) ^ ι`. -/
noncomputable abbrev pow (x : M.Filtration) (ι : Type) [Fintype ι] : RealFiltration (M.Sub ι) :=
  box fun _ => x

theorem pow_unit (x : M.Filtration) : x.pow Unit = x := RealFiltration.ext fun _ => Sub.pow_unit _

theorem shift_pow (x : M.Filtration) (c : ℝ) : pow (x.shift c) ι = (x.pow ι).shift c :=
  rfl

end Filtration

/-! ### Integrals over subspaces

The *integral* of a filtration `X` over a subspace `S` is the inner product `⟪1_S, X⟫` with
`1_S = indicator S`, like `E[X 1_S]`. If `X` has finitely many jumps `a`, it is the sum of the
`a * d a`, where `d a` is the drop of `dim (S ∩ Xₐ)` at `a`. -/

open RealFiltration MeasureTheory in
/-- **Supermodularity of integrals.** Let `X`, `Y` be filtrations and `S`, `T` subspaces of `W ^ ι`,
`W ^ κ`, and let `t` map `S ∩ Xₐ` into `Yₐ` for all `a`. Then the integral of `X` over `S` plus that
of `Y` over `T` is at most the integral of `X` over `S ∩ t⁻¹ T` plus that of `Y` over `t S + T`. For
`X = 1_U` and `Y = 1_V` this is `dim_inf_add_dim_inf_le`. -/
theorem inner_indicator_supermodular {κ : Type} [Fintype κ] {X : RealFiltration (M.Sub ι)}
    {Y : RealFiltration (M.Sub κ)} {S : M.Sub ι} {t : Matrix κ ι R}
    (maps : ∀ a, t ∈ (S ⊓ X.step a).hom (Y.step a)) (T : M.Sub κ) :
    ⟪indicator S, X⟫ + ⟪indicator T, Y⟫ ≤
      ⟪indicator (S.infComap t T), X⟫ + ⟪indicator (S.mapSup t T), Y⟫ := by
  -- Each inner product is an integral over `a`, and the inequality holds for the integrands.
  simp only [inner_indicator_eq_lovasz_val_inf, lovasz, ← integral_add, integrable_val_inf_sub]
  have integrable (S T) := (X.integrable_val_inf_sub S).add (Y.integrable_val_inf_sub T)
  refine integral_mono (integrable ..) (integrable ..) fun a => ?_
  -- The integrand is `dim (S ⊓ X.step a)`, less `dim S` if `a ≤ 0`; the terms taken off cancel.
  simp only [step_zero]
  split_ifs <;> simp only [inf_top_eq, inf_bot_eq] <;>
    linarith [val_mapSup_add_val_infComap S t T, dim_inf_add_dim_inf_le (maps a) T]

end RankModule

/-! ### Reductions -/

namespace ValuedModule.Reduction

variable {O S : Type} [CommRing O] [CommRing S] [Algebra O R] {σ : O →+* S} {N : RankModule S}
  (r : M.Reduction σ N) (x : M.Filtration)

/-- A reduction as a map of metric lattices (`MetricLatticeHom`) on the subspaces of `W ^ ι`: it is
monotone and preserves the whole space and the dimension. So it acts on filtrations step by step,
as `x.map r.subspaceHom`, and keeps multiples, norms and means. -/
noncomputable def subspaceHom : MetricLatticeHom (M.Sub ι) (N.Sub ι) where
  toOrderHom := ⟨_, r.isLax.monotone⟩
  val_map := r.dim_app
  map_top' := r.app_top

/-- Reducing the steps `xₐ ^ ι` of the power of a filtration `x` gives the power of the reduced
filtration. -/
theorem map_pow : (x.pow ι).map r.subspaceHom = RankModule.Filtration.pow (x.map r.subspaceHom) ι :=
  RealFiltration.ext fun a => r.app_pow (x.step a)

/-- If a reduction commutes with the maps `φ`, `ψ` on subspaces, it commutes with them on
filtrations. -/
theorem map_action {φ : M.Hom M} {ψ : N.Hom N} (h : r.IsEquivariant φ ψ) (x : M.Filtration) :
    (x.map φ.subspaceHom).map r.subspaceHom = (x.map r.subspaceHom).map ψ.subspaceHom :=
  RealFiltration.ext fun c => h (x.step c)

end ValuedModule.Reduction

end

/- Original module New.Foundations.Place.Basic -/
@[expose] public section

/-!
# Place modules: lattices over a valued field, axiomatically

**The folder** (*Basics* of the overview) gives the finite places of an Arakelov theory for modules
with a real dimension. Classically, over a valued field `K` with ring `o` and uniformiser `π`, a
subspace `V ⊆ K ^ ι` comes first and is measured by the lattice `V ∩ o ^ ι`. Here the lattices come
first, and a subspace is a compatible sequence of lattices modulo `π ^ n`. This is used twice. Step
3 (Gaussian model) knows only log volumes of lattices and gets its subspaces in this way; there `π`
is a formal variable, as in a ring of power series. Step 4 (adelic model) has a place module for
each prime, with `π` of order one at that prime, and matches its subspaces with such sequences. Read
`Basic`, `Ray`, `GenericFibre` (subspaces from lattices), `IntegralStructure`, `Reduction` (lattices
from subspaces), then `Pairing` (the main file).

**This file** gives the axioms. Keep in mind `O = ℤ`, `W = K = ℚ_p`, `o = ℤ_p`, `π = p` and the
lattices `S ⊆ K ^ ι` (`ι` finite), of *log volume* `val S = log_p [S : o ^ ι]`, the length relative
to `o ^ ι`.

A `PlaceModule` over a ring `O` has chosen submodules `P.Sub ι` of the powers of an
`O`-module `W`, again called lattices, and a base lattice `o ⊆ W`. The log volume is strictly
increasing and obeys `val (t S + T) + val (S ∩ t⁻¹ T) = val S + val T` for matrices `t` over `O`;
the distance is `val (S + T) - val (S ∩ T)`. The main tool is the *layer*, which recovers
`V ∩ o ^ ι` modulo `π ^ n` from a deeper approximation of `V`. Main results, for `Place.Ray`: layers
are respected by matrices (`isLax_layer`), compose (`layer_layer`) and have known log volumes
(`val_layer`).

In Lean `S.mapSup t T` is `t S + T`, `S.infComap t T` is `S ∩ t⁻¹ T`, `t ∈ S.hom T` says `t S ≤ T`,
`(P.twist s).app S` is `π ^ s S`, and `g.1.app S` is `g S` for a symmetry `g`.

## Glossary

* *place module* (`PlaceModule`): lattices with a log volume, a base lattice `o` and powers `π ^ s`.
* *twist* (`twist`): the homothety `S ↦ π ^ s S`.
* *ball* (`ball`): `B_φ = π ^ φ o ^ ι`; the integer `φ` is its *depth*. The lattice `S` *modulo*
  `π ^ φ` is `S + B_φ`.
* *layer* (`layer`): the points of a lattice that are divisible by `π ^ s`, divided by it and read
  modulo `π ^ n`.
* *number of conditions* (`Sub.conditions`): the length of `u X` modulo `D`.
* *lax* (`IsLax`): said of a map `f` on lattices such that `t S ≤ T` implies `t (f S) ≤ f T`.
-/

open Filter Topology Set ValuedModule MetricLattice

/-! ### Counting conditions -/

namespace ValuedModule.Sub

variable {R ι κ ρ : Type} [CommRing R] [Fintype ι] [Fintype κ] [Fintype ρ] {M : ValuedModule R}
  (X : M.Sub κ) (u : Matrix ρ κ R) (D : M.Sub ρ)

/-- The number of conditions that `u x ∈ D` imposes on the points `x` of `X`: the length of `u X`
modulo `D`. Example: `a x ≡ 0` modulo `p ^ d` imposes `d - min (ord a) d` conditions on `ℤ_p`. -/
noncomputable def conditions : ℝ := val (X.mapSup u D) - val D

/-- The number of conditions is the length of `X` modulo the solutions, by the modular law. -/
theorem conditions_eq : X.conditions u D = val X - val (X.infComap u D) := by
  rw [conditions, sub_eq_sub_iff_add_eq_add, val_mapSup_add_val_infComap]

/-- The solutions of two systems are the solutions of the second among those of the first. -/
theorem infComap_fromRows (p : Matrix ι κ R) (E : M.Sub ι) :
    X.infComap (p.fromRows u) (E.directSum D) = (X.infComap p E).infComap u D := by
  simp [Sub.ext_iff, Matrix.onTuples_fromRows, and_assoc]

/-- **Chain rule.** Two systems may be imposed in turn, the second on the solutions of the first. -/
theorem conditions_fromRows (p : Matrix ι κ R) (E : M.Sub ι) :
    X.conditions (p.fromRows u) (E.directSum D) =
      X.conditions p E + (X.infComap p E).conditions u D := by
  simp only [conditions_eq, infComap_fromRows, sub_add_sub_cancel]

variable {X u D}

/-- If `u B ≤ D`, then `u (t Y + B) + D = u t Y + D`. -/
theorem mapSup_mapSup {B} (maps : u ∈ B.hom D) (Y : M.Sub ι) (t) :
    (Y.mapSup t B).mapSup u D = Y.mapSup (u * t) D := by
  -- The two sides lie in the same subspaces.
  refine eq_of_forall_ge_iff fun _ => ?_
  simp only [mapSup_le_iff]
  exact and_congr_left fun le => M.mem_mapSup.trans (and_iff_left (hom_mono le_rfl le maps))

/-- The number of conditions grows with `X`, and by no more than `X`. -/
theorem conditions_sub_mem_Icc {X'} (le : X ≤ X') :
    X'.conditions u D - X.conditions u D ∈ Icc 0 (val X' - val X) := by
  have images : val (X.mapSup u D) ≤ val (X'.mapSup u D) := val_mono (mapSup_mono le le_rfl)
  have solutions : val (X.infComap u D) ≤ val (X'.infComap u D) :=
    val_mono (infComap_mono le le_rfl)
  exact ⟨by simpa [conditions], by linarith [X.conditions_eq u D, X'.conditions_eq u D]⟩

end ValuedModule.Sub

/-- A place module over `O` imitates the lattices in the powers of a valued field with valuation
ring `o` and uniformiser `π`. It is a complete valued module (chosen submodules of the powers of a
module, with a strictly increasing modular function `val`) whose submodules are called lattices and
whose `val` is called the log volume, with a base lattice `o` and the powers `π ^ s`, `s ∈ ℤ`. The
log volume is a real length, in the unit in which `o / π o` has length one; the factor `log N𝔭`
enters in step 4. The valuation need not be discrete: a valuation ring `V` of `ℚ̄` above `p`, with
`π = p` and `V / a V` of the length `ord_p a`, is the picture in step 4 for the ground field `ℚ`. -/
structure PlaceModule (O : Type) [CommRing O] extends ValuedModule O where
  /-- Cauchy sequences of lattices converge, for the distance `val (S + T) - val (S ∩ T)`. -/
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  /-- The base lattice `o` in the first power (`ι = Unit`), which plays the valuation ring. -/
  base : toValuedModule.Sub Unit
  /-- The powers `π ^ s` of the uniformiser. No element `π` is given: `twist s` is the map
  `S ↦ π ^ s S` of valued modules, with `π ^ 0 = 1` and `π ^ (s + t) = π ^ s π ^ t` (`AddChar`). -/
  twist : AddChar ℤ (toValuedModule.Hom toValuedModule)
  /-- The lattice `π o` lies in `o`. -/
  twist_base_le : (twist 1).app base ≤ base
  /-- The lattice `(π ^ s o) ^ ι` has the log volume `-s |ι|`. -/
  val_base_pow : ∀ (s : ℤ) ι [Fintype ι],
    val (((twist s).app base).pow ι) = -(s * Fintype.card ι)

attribute [instance] PlaceModule.completeSpace

namespace PlaceModule

variable {O : Type} [CommRing O] (P : PlaceModule O) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The ball `B_φ = (π ^ φ o) ^ ι = π ^ φ o ^ ι` of depth `φ`, which imitates the ball of radius
`|π| ^ φ` for the sup norm. A lattice `S` is read modulo `π ^ φ` as `S + B_φ`. -/
noncomputable def ball (φ : ℤ) (ι : Type) [Fintype ι] : P.Sub ι := ((P.twist φ).app P.base).pow ι

variable {P} {φ : ℤ}

/-! ### Twists -/

/-- `π ^ (s + t) S = π ^ s (π ^ t S)`. -/
theorem twist_add (s t : ℤ) (S : P.Sub ι) :
    (P.twist (s + t)).app S = (P.twist s).app ((P.twist t).app S) := by
  rw [AddChar.map_add_eq_mul, Hom.mul_app]

/-- The ball `π ^ φ o ^ ι` has log volume `-φ |ι|`. -/
theorem val_ball (φ : ℤ) : val (P.ball φ ι) = -(φ * Fintype.card ι) := P.val_base_pow φ ι

/-- `π ^ s B_φ = B_(s + φ)`. -/
theorem twist_ball (s φ : ℤ) : (P.twist s).app (P.ball φ ι) = P.ball (s + φ) ι := by
  rw [ball, Reduction.app_pow, ← twist_add, ball]

/-- Multiplication by `π ^ s` lowers the log volume by `s` for each coordinate, as it does for
`o ^ ι`. -/
theorem val_twist (s : ℤ) (S : P.Sub ι) : val ((P.twist s).app S) = val S - s * Fintype.card ι := by
  have shift : val ((P.twist s).app S) - val (P.ball s ι) = val S - val (P.ball 0 ι) := by
    simpa [twist_ball] using (P.twist s).val_sub S (P.ball 0 ι)
  simpa [val_ball, eq_sub_iff_add_eq] using shift

/-! ### Balls -/

/-- Deeper balls are smaller: apply `π ^ φ` to `π o ≤ o`. -/
theorem ball_antitone : Antitone fun φ => P.ball φ ι := antitone_int_of_succ_le fun φ => by
  rw [ball, twist_add]
  exact Sub.box_mono fun _ => (P.twist φ).isLax.monotone P.twist_base_le

/-- A ball is the product of the balls of the same depth in arity one. -/
theorem ball_eq_box (φ : ℤ) : P.ball φ ι = Sub.box fun _ => P.ball φ Unit := by
  rw [ball, ball, Sub.pow_unit]

/-- The ball `π ^ n o ^ ι` lies in `∏ π ^ dᵢ o` if all `dᵢ ≤ n`. -/
theorem ball_le_box {n : ℕ} {d : ι → ℕ} (le : ∀ i, d i ≤ n) :
    P.ball n ι ≤ .box fun i => P.ball (d i) Unit :=
  (ball_eq_box _).trans_le (Sub.box_mono fun i => ball_antitone (Nat.cast_le.2 (le i)))

/-- A matrix over `O` maps the ball of depth `φ` into the ball of depth `φ`. So it maps smaller
lattices into larger ones. -/
theorem mem_hom_of_le_ball {X Y} (hX : X ≤ P.ball φ ι) (hY : P.ball φ κ ≤ Y) (g : Matrix κ ι O) :
    g ∈ X.hom Y :=
  Sub.hom_mono hX hY (Sub.mem_pow_hom_pow g _)

/-- If `T` contains the ball `B_φ`, then `g (S + B_φ) + T = g S + T`. -/
theorem sup_ball_mapSup (S : P.Sub ι) (g : Matrix κ ι O) {T : P.Sub κ} (le : P.ball φ κ ≤ T) :
    (S ⊔ P.ball φ ι).mapSup g T = S.mapSup g T := by
  classical simpa using Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl le g) S 1

/-- Cutting by balls of one depth commutes with preimages:
`(B_φ ∩ X) ∩ g⁻¹ (B_φ ∩ Y) = B_φ ∩ (X ∩ g⁻¹ Y)`. -/
theorem ball_inf_infComap (X : P.Sub ι) (g : Matrix κ ι O) (Y : P.Sub κ) (φ : ℤ) :
    (P.ball φ ι ⊓ X).infComap g (P.ball φ κ ⊓ Y) = P.ball φ ι ⊓ X.infComap g Y := by
  simp +contextual [Sub.ext_iff, iff_def, Sub.mem_hom.1 (mem_hom_of_le_ball le_rfl le_rfl g)]

/-- If `X` and `Y` contain the balls of depth `φ`, so does `X ∩ t⁻¹ Y`. -/
theorem ball_le_infComap (t : Matrix κ ι O) {X Y} (hX : P.ball φ ι ≤ X) (hY : P.ball φ κ ≤ Y) :
    P.ball φ ι ≤ X.infComap t Y :=
  Sub.le_infComap_iff.2 ⟨hX, mem_hom_of_le_ball le_rfl hY t⟩

/-- The points of `X` that are divisible by `π ^ s`, divided by it, have the log volume
`val X - val (X + B_s)`, by the modular law. -/
theorem val_ball_inf_twist (X : P.Sub ι) (s : ℤ) :
    val (P.ball 0 ι ⊓ (P.twist (-s)).app X) = val X - val (X ⊔ P.ball s ι) := by
  have meet : P.ball 0 ι ⊓ (P.twist (-s)).app X = (P.twist (-s)).app (X ⊓ P.ball s ι) := by
    rw [Hom.app_inf, twist_ball, neg_add_cancel, inf_comm]
  have modular := val_sup_add_val_inf X (P.ball s ι)
  rw [val_ball] at modular
  rw [meet, val_twist, Int.cast_neg]
  linarith

/-! ### Layers -/

section Layer

variable (s n : ℕ) (X : P.Sub ι)

/-- The layer `(π ^ (-s) X ∩ o ^ ι) + B_n` of a lattice `X` between the depths `s` and `s + n`, of
*thickness* `n`: the points of `X` that are divisible by `π ^ s`, divided by it and read modulo
`π ^ n`. In base `π` it takes the points whose first `s` digits vanish and moves the next `n` digits
to the front, so it lies between `B_n` and `B_0`. For `X = π ^ a o` it is `π ^ e o` with
`e = min (max (a - s) 0) n`.

Layers saturate. The lattice `X = o (π, π) + π³ o²` approximates the line `V = K (1, 1)`, but
through a vector that is not primitive. Its layer for `s = 1`, `n = 2` is `o (1, 1) + π² o²`, which
is `(V ∩ o²) + B_2`. -/
noncomputable def layer : P.Sub ι := P.ball 0 ι ⊓ (P.twist (-s)).app X ⊔ P.ball n ι

/-- One may reduce modulo `π ^ (s + n)` first and divide by `π ^ s` afterwards (modular law). -/
theorem layer_eq : layer s n X = P.ball 0 ι ⊓ (P.twist (-s)).app (X ⊔ P.ball (s + n : ℕ) ι) := by
  simp [layer, Hom.app_sup, twist_ball, inf_sup_assoc_of_le _ (ball_antitone n.cast_nonneg)]

/-- The layer of the ball `B_φ` is the ball of depth `φ - s`, moved into `[0, n]`. -/
theorem layer_ball (φ : ℤ) : layer s n (P.ball φ ι) = P.ball (min (max 0 (-s + φ)) n) ι := by
  simp [layer, twist_ball, ← ball_antitone.map_inf, ← ball_antitone.map_sup]

/-- A layer of thickness `n` lies between `B_n` and `B_0`. -/
theorem layer_mem_Icc : layer s n X ∈ Icc (P.ball n ι) (P.ball 0 ι) :=
  ⟨le_sup_right, (layer_eq ..).trans_le inf_le_left⟩

/-- **Layers are respected by matrices.** A matrix over `O` that maps one lattice into another does
the same to their layers (`IsLax`). The identity map of `O` says that the matrix acts with the same
entries before and after taking layers. -/
theorem isLax_layer : IsLax (.id O) (layer (P := P) s n) := .of_le_infComap fun X t Y => by
  rw [layer, Hom.app_infComap, ← ball_inf_infComap]
  exact sup_le (Sub.infComap_mono le_sup_left le_sup_left)
    (ball_le_infComap _ le_sup_right le_sup_right)

@[fun_prop] theorem continuous_layer : Continuous (layer s n : P.Sub ι → _) :=
  (continuous_const.inf (P.twist _).continuous_app).sup continuous_const

/-- **Log volume of a layer.** The layer between the depths `s` and `s + n` has the log volume
`val (X + B_(s + n)) - val (X + B_s)`. -/
theorem val_layer : val (layer s n X) = val (X ⊔ P.ball (s + n : ℕ) ι) - val (X ⊔ P.ball s ι) := by
  rw [layer_eq, val_ball_inf_twist, sup_assoc, sup_of_le_right (ball_antitone (by simp))]

variable {X} in
/-- The log volumes of the layers of thickness one add up to that of a lattice between `B_n` and
`B_0`: the sum telescopes. -/
theorem sum_val_layer (mem : X ∈ Icc (P.ball n ι) (P.ball 0 ι)) :
    ∑ j ∈ .range n, val (layer j 1 X) = val X := by
  simp only [val_layer, Finset.sum_range_sub fun j : ℕ => val (X ⊔ P.ball j ι)]
  simp [sup_of_le_left mem.1, sup_of_le_right mem.2, val_ball]

variable {s n} in
/-- **A layer of a layer is a layer.** Dropping `k` digits and then `s` digits drops `k + s`, if the
first layer has a thickness `m ≥ s + n`. -/
theorem layer_layer {m} (le : s + n ≤ m) (k : ℕ) : layer s n (layer k m X) = layer (k + s) n X :=
  calc _ = P.ball 0 ι ⊓ (P.twist (-s)).app (layer k (s + n) X) := by
        rw [layer_eq, layer, sup_assoc, sup_of_le_right (ball_antitone (by omega)), layer]
    _ = P.ball 0 ι ⊓ P.ball (-s) ι ⊓
          (P.twist (-(k + s : ℕ))).app (X ⊔ P.ball (k + s + n : ℕ) ι) := by
        simp [layer_eq, Hom.app_inf, twist_ball, ← twist_add, inf_assoc, add_assoc]
    _ = _ := by rw [inf_of_le_left (ball_antitone (by simp)), layer_eq]

end Layer

/-! ### Symmetries -/

variable (P) in
/-- The symmetries of a place module: the maps of the underlying valued module to itself that fix
`o` and commute with the powers of `π`. They imitate the isometric automorphisms of a valued
field. -/
def symmetries : Submonoid (P.toValuedModule.Hom P.toValuedModule) where
  carrier := {g | g.app P.base = P.base ∧ ∀ s, Commute g (P.twist s)}
  one_mem' := ⟨rfl, fun _ => .one_left _⟩
  mul_mem' hg hg' := ⟨by rw [Hom.mul_app, hg'.1, hg.1], fun s => (hg.2 s).mul_left (hg'.2 s)⟩

variable (g : P.symmetries)

/-- `g (π ^ s S) = π ^ s (g S)`. -/
theorem app_twist (s : ℤ) (S : P.Sub ι) :
    g.1.app ((P.twist s).app S) = (P.twist s).app (g.1.app S) :=
  have ⟨_, commutes⟩ := g.2
  congr($(commutes s).app S)

/-- A symmetry of a place module fixes the balls. -/
theorem app_ball (φ : ℤ) : g.1.app (P.ball φ ι) = P.ball φ ι := by
  have ⟨fixes, _⟩ := g.2
  rw [ball, Reduction.app_pow, app_twist, fixes]

/-- A symmetry of a place module commutes with layers. -/
theorem app_layer (s n : ℕ) (S : P.Sub ι) : g.1.app (layer s n S) = layer s n (g.1.app S) := by
  simp only [layer, Hom.app_sup, Hom.app_inf, app_ball, app_twist]

/-- A symmetry of a place module preserves log volumes, as it fixes `o ^ ι`. -/
theorem val_app (S : P.Sub ι) : val (g.1.app S) = val S := by
  simpa [app_ball] using g.1.val_sub S (P.ball 0 ι)

end PlaceModule


end

/- Original module New.Foundations.Place.Ray -/
@[expose] public section

/-!
# Rays of lattices

At a place only lattices are given (`Place.Basic`). This file defines the families of lattices that
stand for subspaces; `Place.GenericFibre` makes a rank module of them. Let `P` be a place module
(lattices with a log volume `val`, a base lattice `o`, powers `π ^ s`). A subspace `V` of `K ^ ι` is
seen through the lattices `A n = (V ∩ o ^ ι) + π ^ n o ^ ι`, `n ∈ ℕ`, of log volume
`n (dim V - |ι|)`. Each `A n` is a layer of all deeper ones (`layer`: divide by a power of `π`, keep
the integral points, reduce modulo `π ^ n`). A *depth shift* (`depthShift`, one for each pair
`k, l ∈ ℕ`) replaces the members of a family by layers of deeper ones, and a *ray* (`IsRay`) is a
family that all depth shifts fix.

For rays `A`, `B` and a matrix `t`, the families `t (A n) + B n` and `A n ∩ t⁻¹ (B n)` need not be
rays. Depth shifts enlarge the first and shrink the second, so they converge to rays
(`isRay_limitRay`), called `t A + B` and `A ∩ t⁻¹ B`. Main results: these are the least ray above
the first family and the greatest ray below the second (`mem_hom_limitRay_iff`), and their log
volumes grow at the same rates as those of the families (`IsRay.tendsto_val_mapSup_div`,
`IsRay.tendsto_val_infComap_div`). Convergence is depth by depth. In this file `B` is a ray, and
balls are written `π ^ n o ^ ι`.
-/

open Filter Topology Set ValuedModule MetricLattice

variable {O : Type} [CommRing O] {ι κ : Type} [Fintype ι] [Fintype κ]

namespace PlaceModule

variable {P : PlaceModule O} {A X : ℕ → P.Sub ι} {B X' : ℕ → P.Sub κ} {t : Matrix κ ι O}
  {s m n : ℕ}

/-! ### Depth shifts and their limits -/

/-- The depth shift by `(k, l)` of a family `X` of lattices: its member at the depth `n` is the
layer of `X (k + n + l)` between the depths `k` and `k + n`. Of the `k + n + l` digits in base `π`
it drops the first `k` and the last `l`. For example, take the map `t = π ^ a` on a line.
* The index `k` saturates. The images `X n = π ^ a o + π ^ n o` are shifted, for `k ≥ a`, to the
  constant family `o`, which stands for the image of `t`, the whole line.
* The index `l` keeps only the points that lift to deeper members. The solutions
  `X n = π ^ (n - a) o ∩ o` of `t x ≡ 0` modulo `π ^ n` are shifted, for `l ≥ a`, to the family
  `π ^ n o`, which stands for the kernel of `t`, the zero subspace. -/
noncomputable def depthShift (q : ℕ × ℕ) (X : ℕ → P.Sub ι) (n : ℕ) : P.Sub ι :=
  layer q.1 n (X (q.1 + n + q.2))

/-- Depth shifts compose by adding. -/
theorem depthShift_depthShift (q q') :
    depthShift q (depthShift q' X) = depthShift (q' + q) X := funext fun n => by
  simp only [depthShift, layer_layer _ le_self_add, Prod.fst_add, Prod.snd_add]
  ring_nf

theorem depthShift_mono (q) : Monotone (depthShift (P := P) (ι := ι) q) :=
  fun _ _ le _ => (isLax_layer ..).monotone (le _)

theorem continuous_depthShift (q) : Continuous (depthShift (P := P) (ι := ι) q) := by
  unfold depthShift
  fun_prop

/-- A ray: a family of lattices that all depth shifts fix. It imitates `(V ∩ o ^ ι) + π ^ n o ^ ι`
for a subspace `V`; if `V` is proper, this is a geodesic ray in the building of `GL` from `o ^ ι`
towards `V`. For the line `V = K (1, 1)` it is `o (1, 1) + π ^ n o²`. -/
def IsRay (A : ℕ → P.Sub ι) : Prop := ∀ q, depthShift q A = A

/-- A limit of families is a ray if each depth shift of the families has the same limit, as depth
shifts are continuous. -/
theorem isRay_of_tendsto {α} {l : Filter α} [l.NeBot] {u : α → ℕ → P.Sub ι}
    (limit : Tendsto u l (𝓝 X)) (shifted : ∀ q, Tendsto (depthShift q <| u ·) l (𝓝 X)) : IsRay X :=
  fun q => tendsto_nhds_unique (((continuous_depthShift q).tendsto X).comp limit) (shifted q)

/-- The balls `π ^ n o ^ ι` form a ray, that of the zero subspace. -/
theorem isRay_ball : IsRay (P.ball · ι) := fun q => funext fun n =>
  (layer_ball ..).trans (congrArg (P.ball · ι) (by omega))

/-- The constant family `o ^ ι` is a ray, that of the whole space. -/
theorem isRay_const : IsRay fun _ => P.ball 0 ι := fun q => funext fun n =>
  (layer_ball ..).trans (congrArg (P.ball · ι) (by omega))

/-- A monotone or antitone net of families, with members between `π ^ n o ^ ι` and `o ^ ι`,
converges depth by depth. -/
theorem exists_tendsto_of_mem_Icc {α : Type} [SemilatticeSup α] [Nonempty α] {u : α → ℕ → P.Sub ι}
    (mono : Monotone u ∨ Antitone u) (mem : ∀ i (n : ℕ), u i n ∈ Icc (P.ball n ι) (P.ball 0 ι)) :
    ∃ Y, Tendsto u atTop (𝓝 Y) := by
  suffices ∀ n, ∃ Y, Tendsto (u · n) atTop (𝓝 Y) by simpa [tendsto_pi_nhds, Classical.skolem]
  obtain mono | anti := mono
  · exact fun n => exists_tendsto_of_monotone (mono.apply₂ n) fun i => val_mono (mem i n).2
  · exact fun n => exists_tendsto_of_antitone (anti.apply₂ n) fun i => val_mono (mem i n).1

variable (X) in
/-- The limit, depth by depth and if it exists, of the depth shifts of a family by `(k, l)` as
`k, l → ∞`. For the reductions modulo `π ^ n` of a submodule of `o ^ ι` it imitates the integral
points of the span; for the solutions of linear equations modulo `π ^ n`, those that lift to exact
solutions. Both cases are worked out on a line at `depthShift`. -/
noncomputable def limitRay : ℕ → P.Sub ι := limUnder atTop (depthShift · X)

section Limit

variable (h : (∀ q, X ≤ depthShift q X) ∨ ∀ q, depthShift q X ≤ X)
include h

/-- If all depth shifts enlarge a family, or all shrink it, they converge. -/
theorem tendsto_limitRay : Tendsto (depthShift · X) atTop (𝓝 (limitRay X)) := by
  -- A later depth shift is an earlier one applied to a depth shift of `X`. So the net is monotone.
  have later {q q'} (le : q ≤ q') : depthShift q' X = depthShift q (depthShift (q' - q) X) := by
    rw [depthShift_depthShift, tsub_add_cancel_of_le le]
  refine tendsto_nhds_limUnder (exists_tendsto_of_mem_Icc ?_ fun _ _ => layer_mem_Icc ..)
  obtain rises | falls := h
  · exact .inl fun q _ le => (depthShift_mono q (rises _)).trans_eq (later le).symm
  · exact .inr fun q _ le => (later le).trans_le (depthShift_mono q (falls _))

/-- If all depth shifts enlarge a family, or all shrink it, their limit is a ray. -/
theorem isRay_limitRay : IsRay (limitRay X) :=
  isRay_of_tendsto (tendsto_limitRay h) fun q => by
    -- The depth shift by `q` moves the net from `q'` on to `q' + q`.
    simpa only [depthShift_depthShift] using!
      (tendsto_limitRay h).comp (tendsto_atTop_mono (fun _ => le_self_add) tendsto_id)

/-- **The limit ray keeps the growth rate of the log volume.** Let all depth shifts enlarge the
family `X`, or all shrink it, and let `Y` be its limit ray. Suppose that
`val (depthShift (k, k) X 1) = val (X (k + 1)) - val (X k)` for all `k` (`layers`). Then
`val (X m) / m`, the Cesàro mean of these increments plus `val (X 0) / m`, tends to `val (Y 1)`.
This is the growth rate of `Y`, as `val (Y m) = m val (Y 1)` (`IsRay.val_eq`). The hypothesis
holds for the two families made from rays and a matrix (`IsRay.tendsto_val_mapSup_div`,
`IsRay.tendsto_val_infComap_div`). -/
theorem tendsto_val_div_val_limitRay
    (layers : ∀ k, val (layer k 1 (X (k + 1 + k))) = val (X (k + 1)) - val (X k)) :
    Tendsto (fun m : ℕ => val (X m) / m) atTop (𝓝 (val (limitRay X 1))) := by
  -- The increments are log volumes of the depth shifts by `(k, k)`. They converge, hence so do
  -- their means.
  have shifts : Tendsto (fun k => layer k 1 (X (k + 1 + k))) atTop (𝓝 (limitRay X 1)) :=
    ((tendsto_pi_nhds.1 (tendsto_limitRay h) 1).comp tendsto_atTop_diagonal :)
  have increments :
      Tendsto (fun k => val (X (k + 1)) - val (X k)) atTop (𝓝 (val (limitRay X 1))) :=
    ((continuous_val.tendsto _).comp shifts).congr layers
  simpa [Finset.sum_range_sub (val <| X ·), inv_mul_eq_div, sub_div] using
    increments.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (val (X 0)))

end Limit

/-- **Universal property of limit rays.** Let all depth shifts enlarge the family `X` and shrink the
family `X'`. A matrix maps the limit ray of `X` into that of `X'` if and only if it maps `X` into
`X'`, depth by depth. Take the identity matrix, and a ray for one of the two families: the limit ray
of `X` is the least ray above `X`, and that of `X'` is the greatest ray below `X'`. -/
theorem mem_hom_limitRay_iff (rises : ∀ q, X ≤ depthShift q X) (falls : ∀ q, depthShift q X' ≤ X') :
    (∀ n, t ∈ (limitRay X n).hom (limitRay X' n)) ↔ ∀ n, t ∈ (X n).hom (X' n) := by
  have limit := tendsto_pi_nhds.1 (tendsto_limitRay (.inl rises))
  have limit' := tendsto_pi_nhds.1 (tendsto_limitRay (.inr falls))
  refine ⟨fun maps n => ?_, fun maps n => ?_⟩
  · -- The first limit contains `X`, and the second lies in `X'`.
    exact Sub.hom_mono (ge_of_tendsto' (limit n) (rises · n))
      (le_of_tendsto' (limit' n) (falls · n)) (maps n)
  · -- The relation `t S ≤ T` is closed, and it passes to layers.
    have closed : IsClosed {Z : P.Sub ι × P.Sub κ | t ∈ Z.1.hom Z.2} := by
      simpa [Sub.mapSup_le_iff] using
        isClosed_le (continuous_mapSup (M := P.toValuedModule) t) continuous_snd
    exact closed.mem_of_tendsto ((limit n).prodMk_nhds (limit' n))
      (.of_forall fun q => (isLax_layer ..).mem_hom t (maps _))

/-! ### Rays -/

namespace IsRay

variable (h : IsRay A)
include h

/-- The member of a ray at the depth `n` is each layer of thickness `n` of a deeper member. -/
theorem layer_eq (le : s + n ≤ m) : layer s n (A m) = A n := by
  obtain ⟨l, rfl⟩ := exists_add_of_le le
  exact congrFun (h (s, l)) n

/-- The member of a ray at the depth `n` lies between `π ^ n o ^ ι` and `o ^ ι`. -/
theorem mem_Icc (n : ℕ) : A n ∈ Icc (P.ball n ι) (P.ball 0 ι) := h 0 ▸ layer_mem_Icc ..

/-- The member of a ray at the depth `n` is the reduction modulo `π ^ n` of the deeper ones. -/
theorem sup_ball (le : n ≤ m) : A m ⊔ P.ball n ι = A n := by
  simpa [layer, (h.mem_Icc m).2] using h.layer_eq ((zero_add n).trans_le le)

/-- The points of `A (s + n)` that are divisible by `π ^ s`, divided by it, form `A n`. -/
theorem ball_inf_twist (s n : ℕ) : P.ball 0 ι ⊓ (P.twist (-s)).app (A (s + n)) = A n := by
  rw [← h.layer_eq (le_refl (s + n)), PlaceModule.layer_eq, h.sup_ball le_rfl]

/-- The log volume of a ray is linear in the depth, as all layers of thickness one of `A n` are
`A 1`. -/
theorem val_eq (n : ℕ) : val (A n) = n * val (A 1) := by
  have layers : ∀ j ∈ Finset.range n, val (layer j 1 (A n)) = val (A 1) :=
    fun j lt => congrArg val (h.layer_eq (Finset.mem_range.1 lt))
  simp [← sum_val_layer n (h.mem_Icc n), Finset.sum_congr rfl layers]

/-- The log volume of a ray grows at the rate `val (A 1)`. -/
theorem tendsto_val_div : Tendsto (fun m : ℕ => val (A m) / m) atTop (𝓝 (val (A 1))) :=
  tendsto_nhds_of_eventually_eq
    ((eventually_ne_atTop 0).mono fun m ne => by simp [h.val_eq m, ne])

/-- A ray is its own limit ray, as its depth shifts are constant. -/
theorem limitRay_eq : limitRay A = A := (tendsto_const_nhds.congr (h · |>.symm)).limUnder_eq

/-! ### Two rays and a matrix

Below, `A` and `B` are rays and `t` is a matrix. The local notation `image` is the family
`t (A n) + B n`, and `preimage` is the family `A n ∩ t⁻¹ (B n)`. -/

variable (hB : IsRay B) (t)
include hB

local notation "image" => fun n => Sub.mapSup (A n) t (B n)
local notation "preimage" => fun n => Sub.infComap (A n) t (B n)

/-- Depth shifts enlarge the family `t (A n) + B n`. -/
theorem mapSup_le_depthShift (q) : image ≤ depthShift q image := fun n =>
  calc image n = (depthShift q A n).mapSup t (depthShift q B n) := by rw [h, hB]
    _ ≤ depthShift q image n := (isLax_layer ..).mapSup_le ..

/-- Depth shifts shrink the family `A n ∩ t⁻¹ (B n)`. -/
theorem depthShift_le_infComap (q) : depthShift q preimage ≤ preimage := fun n =>
  calc depthShift q preimage n
    _ ≤ (depthShift q A n).infComap t (depthShift q B n) := (isLax_layer ..).le_infComap ..
    _ = preimage n := by rw [h, hB]

/-- The lattice `t (A n) + B n` is the reduction modulo `π ^ n` of the deeper ones. -/
theorem mapSup_sup_ball (le : n ≤ m) : image m ⊔ P.ball n κ = image n := by
  -- Both sides are `t (A m) + B m + π ^ n o ^ κ`, as `t` maps the ball into the ball.
  simp only [← hB.sup_ball le, ← h.sup_ball le, sup_ball_mapSup _ _ le_sup_right]
  exact eq_of_forall_ge_iff (by simp [Sub.mapSup_le_iff, and_assoc])

/-- The log volume of the lattice `t (A m) + B m` (`mapSup`), divided by `m`, tends to the log
volume at the depth one of the ray `t A + B`, the limit ray of these lattices. -/
theorem tendsto_val_mapSup_div :
    Tendsto (fun m : ℕ => val (image m) / m) atTop (𝓝 (val (limitRay image 1))) :=
  tendsto_val_div_val_limitRay (.inl (h.mapSup_le_depthShift t hB)) fun k => by
    rw [val_layer, h.mapSup_sup_ball t hB le_self_add, h.mapSup_sup_ball t hB le_add_self]

/-- The log volume of `A r ∩ t⁻¹ (B r)` modulo `π ^ s`: its points that are divisible by `π ^ s` are
`π ^ s` times those of `A m ∩ t⁻¹ (B m)`, where `s + m = r`. -/
theorem val_infComap_sup_ball {r} (sum : s + m = r) :
    val (preimage r ⊔ P.ball s ι) = val (preimage r) - val (preimage m) := by
  have divided : P.ball 0 ι ⊓ (P.twist (-s)).app (preimage (s + m)) = preimage m := by
    rw [Hom.app_infComap, ← ball_inf_infComap, h.ball_inf_twist, hB.ball_inf_twist]
  rw [← sum, ← divided, val_ball_inf_twist, sub_sub_cancel]

/-- The log volume of the lattice `A m ∩ t⁻¹ (B m)` (`infComap`), divided by `m`, tends to the log
volume at the depth one of the ray `A ∩ t⁻¹ B`, the limit ray of these lattices. -/
theorem tendsto_val_infComap_div :
    Tendsto (fun m : ℕ => val (preimage m) / m) atTop (𝓝 (val (limitRay preimage 1))) := by
  -- The layer has the log volume modulo `π ^ (k + 1)` less that modulo `π ^ k`.
  refine tendsto_val_div_val_limitRay (.inr (h.depthShift_le_infComap t hB)) fun k => ?_
  rw [val_layer, h.val_infComap_sup_ball t hB rfl, h.val_infComap_sup_ball t hB (add_comm ..),
    sub_sub_sub_cancel_left]

end IsRay

end PlaceModule

end

/- Original module New.Foundations.Place.GenericFibre -/
@[expose] public section

/-!
# The generic fibre of a place module

This file recovers subspaces, with their dimensions, from axiomatic lattices. In step 3 it supplies
the subspaces of the Gaussian model (`Model.Gaussian.Model.Steps`), and in step 4 the subspaces over
the completion at a prime (`Place.IntegralStructure`). Let `P` be a place module over a ring `O`,
modelled on the lattices in `K ^ ι` for a valued field `K` with valuation ring `o`. A *ray*
(`IsRay`) is a family of lattices `A n` (in Lean `A.1 n`) like `(V ∩ o ^ ι) + π ^ n o ^ ι` for a
subspace `V` over the completion of `K`; the line `K (1, 1)` gives `o (1, 1) + π ^ n o²`. The log
volume of `A n` is `n (r - |ι|)` for a real number `r`, the *rank* of `A`. In Lean `val (A.1 n)` is
that log volume, while `val A` and `dim A` are both the rank.

Main result: the rays form a rank module (`RankModule`: a complete system of subspaces with a real
dimension and rank–nullity), the *generic fibre* (`genericFibre`). Its scalars are still `O`. The
rays `t A + B` and `A ∩ t⁻¹ B` are limits of depth shifts (`Place.Ray`). Their ranks are growth
rates of log volumes, so rank–nullity follows from the modular law of lattices, and dimensions of
images are growth rates of counts (`tendsto_conditions_div`). Symmetries act on rays (`rayAction`).
The name is unrelated to `ParabolicBundle.GenericFibre`, over `ℙ¹`.
-/

open Filter Topology ValuedModule RankModule MetricLattice

noncomputable section

namespace PlaceModule

variable {O : Type} [CommRing O] {P : PlaceModule O} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (P) in
/-- The rays (`IsRay`: families like `(V ∩ o ^ ι) + π ^ n o ^ ι` for a subspace `V`) as a valued
module. It is `genericFibre` without its least and greatest subspaces, and `P.rayModule.Sub ι` is by
definition `P.genericFibre.Sub ι`. A matrix maps the ray `A` into the ray `B` if it maps `A n` into
`B n` for all `n`. The value is the rank `val (A 1) + |ι|`, the dimension modulo `π`. The rays
`t A + B` and `A ∩ t⁻¹ B` are the least ray above the family `t (A n) + B n` and the greatest ray
below the family `A n ∩ t⁻¹ (B n)` (`limitRay`, `mem_hom_limitRay_iff`).

The main axioms of a `ValuedModule` to check: a matrix `s` maps `t A + B` into a ray `Y` if and
only if `s t` maps `A` and `s` maps `B` into `Y` (`mem_mapSup`), dually for `A ∩ t⁻¹ B`
(`mem_infComap`), rank–nullity (`modular`), and rays `A ≤ B` of the same rank are equal
(`eq_of_val_le`). -/
def rayModule : ValuedModule O where
  Obj ι _ := {A : ℕ → P.Sub ι // IsRay A}
  hom A B := ⨅ n, (A.1 n).hom (B.1 n)
  mapSup A t B := ⟨_, isRay_limitRay (.inl (A.2.mapSup_le_depthShift t B.2))⟩
  infComap A t B := ⟨_, isRay_limitRay (.inr (A.2.depthShift_le_infComap t B.2))⟩
  val {ι} _ A := val (A.1 1) + Fintype.card ι
  nonempty _ _ := ⟨⟨_, isRay_ball⟩⟩
  one_mem := by simp [Sub.one_mem_hom_iff_le]
  mul_mem hs ht := by
    simp only [Submodule.mem_iInf] at *
    exact fun n => P.mul_mem (hs n) (ht n)
  mem_mapSup {_ _ _ _ _ _ A B Y s t} := by
    -- Depth shifts enlarge the sums and fix `Y`, which is its own limit ray.
    simpa only [Submodule.mem_iInf, ← forall_and, ← P.mem_mapSup, Y.2.limitRay_eq] using
      mem_hom_limitRay_iff (A.2.mapSup_le_depthShift t B.2) (Y.2 · |>.le)
  mem_infComap {_ _ _ _ _ _ A B X s t} := by
    -- Depth shifts shrink the preimages and fix `X`, which is its own limit ray.
    simpa only [Submodule.mem_iInf, ← forall_and, ← P.mem_infComap, X.2.limitRay_eq] using
      mem_hom_limitRay_iff (X.2 · |>.ge) (A.2.depthShift_le_infComap t B.2)
  modular A t B := by
    -- Divide the modular law at the depth `m` by `m`, and let `m` tend to infinity.
    have rates := (A.2.tendsto_val_mapSup_div t B.2).add (A.2.tendsto_val_infComap_div t B.2)
    have law (m : ℕ) : val (A.1 m) / m + val (B.1 m) / m =
        val ((A.1 m).mapSup t (B.1 m)) / m + val ((A.1 m).infComap t (B.1 m)) / m := by
      rw [← add_div, ← add_div, val_mapSup_add_val_infComap]
    linarith [tendsto_nhds_unique rates ((A.2.tendsto_val_div.add B.2.tendsto_val_div).congr law)]
  eq_of_val_le {_ _ _ A B} le ge := Subtype.ext <| funext fun n => by
    refine eq_of_le_of_val_le (Sub.one_mem_hom_iff_le.1 ((Submodule.mem_iInf _).1 le n)) ?_
    grw [A.2.val_eq, B.2.val_eq, le_of_add_le_add_right ge]

variable {A A' : P.rayModule.Sub ι} {t : Matrix κ ι O} {B : P.rayModule.Sub κ}

/-- A matrix maps a ray into another if and only if it does so at every depth. -/
theorem mem_hom_ray_iff : t ∈ A.hom B ↔ ∀ n, t ∈ (A.1 n).hom (B.1 n) :=
  Submodule.mem_iInf _

/-- For rays, `A ≤ A'` if and only if `A n ≤ A' n` at every depth `n`. -/
theorem ray_le_iff : A ≤ A' ↔ A.1 ≤ A'.1 := by
  classical simp only [← Sub.one_mem_hom_iff_le, mem_hom_ray_iff, Pi.le_def]

/-- The map from a ray to its lattice at the depth `n` is lax (`IsLax`): if a matrix `t` maps the
ray `A` into the ray `B`, then it maps `A n` into `B n`. -/
theorem isLax_ray (n : ℕ) : IsLax (.id O) fun {ι} _ (A : P.rayModule.Sub ι) => A.1 n :=
  ⟨fun _ _ _ maps => mem_hom_ray_iff.1 maps n⟩

variable (A t B)

/-- A ray of rank `r = val A` has the log volume `n (r - |ι|)` at the depth `n`. On the left `val`
is a log volume, on the right a rank. -/
theorem val_ray (n : ℕ) : val (A.1 n) = n * (val A - Fintype.card ι) :=
  (A.2.val_eq n).trans (congrArg _ (add_sub_cancel_right ..).symm)

/-- Cauchy sequences of rays converge, for the distance `rank (A + A') - rank (A ∩ A')`. -/
instance : CompleteSpace (P.rayModule.Sub ι) := by
  refine completeSpace_of_monotone_or_antitone fun {u} monotone _ => ?_
  -- A monotone sequence converges at each depth, and the limit is a ray.
  replace monotone : Monotone (u · |>.1) ∨ Antitone (u · |>.1) := by
    simpa only [Monotone, Antitone, ray_le_iff] using monotone
  obtain ⟨X, limit⟩ := exists_tendsto_of_mem_Icc monotone fun k => (u k).2.mem_Icc
  let A : P.rayModule.Sub ι :=
    ⟨X, isRay_of_tendsto limit fun q => limit.congr fun k => ((u k).2 q).symm⟩
  -- The terms are comparable with `A`, so they tend to it as soon as their ranks do.
  have comparable (k) : u k ≤ A ∨ A ≤ u k := by
    obtain mono | anti := monotone
    · exact .inl (ray_le_iff.2 (mono.ge_of_tendsto limit k))
    · exact .inr (ray_le_iff.2 (anti.le_of_tendsto limit k))
  have ranks : Tendsto (fun k => val (u k)) atTop (𝓝 (val A)) :=
    ((continuous_val.tendsto _).comp (tendsto_pi_nhds.1 limit 1)).add_const _
  exact ⟨A, (tendsto_iff_tendsto_val comparable).2 ranks⟩

variable (P) in
/-- **The generic fibre** of a place module: the rank module whose subspaces are the rays and whose
dimension is the rank. It imitates the passage from `o` to its field of fractions `K`, a subspace
`V` of `K ^ ι` being given by the lattices `(V ∩ o ^ ι) + π ^ n o ^ ι`; for a discrete valuation
such families are the subspaces over the completion of `K`. The scalars remain `O`, as only matrices
over `O` act on lattices. The ray of the balls `π ^ n o ^ ι` is the zero subspace, and the constant
family `o ^ ι` is the whole space. -/
def genericFibre : RankModule O where
  toValuedModule := P.rayModule
  boundedOrder ι _ :=
    { bot := ⟨_, isRay_ball⟩
      top := ⟨_, isRay_const⟩
      bot_le A := ray_le_iff.2 (A.2.mem_Icc · |>.1)
      le_top A := ray_le_iff.2 (A.2.mem_Icc · |>.2) }
  valuation_bot ι _ := show val (P.ball (1 : ℕ) ι) + _ = 0 by simp [val_ball]
  val_top ι _ := show val (P.ball 0 ι) + _ = _ by simp [val_ball]

/-- **Dimension as a growth rate.** The number of conditions that `t x ≡ 0` modulo `π ^ m` imposes
on the lattice `A m` of a ray, divided by `m`, tends to the dimension of `t A`. -/
theorem tendsto_conditions_div (A : P.genericFibre.Sub ι) (t : Matrix κ ι O) :
    Tendsto (fun m : ℕ => (A.1 m).conditions t (P.ball m κ) / m) atTop (𝓝 (dim (A.map t))) := by
  -- The image is the ray `t A + B`, for the ray `B` of the balls. Subtract the growth rates.
  simpa [Sub.conditions, val_ball, add_div, neg_div] using!
    (A.2.tendsto_val_mapSup_div t isRay_ball).sub
      (isRay_ball (P := P) (ι := κ)).tendsto_val_div

/-! ### Symmetries -/

variable (P) in
/-- The symmetries of a place module act on its generic fibre, by `(g A) n = g (A n)`. This is a
ray because `g` commutes with layers, and `g` commutes with `A ∩ t⁻¹ B` on rays by passage to the
limit. -/
def rayAction : P.symmetries →* P.genericFibre.Hom P.genericFibre where
  toFun g :=
    { app A := ⟨fun n => g.1.app (A.1 n), fun _ => funext fun n => by
        rw [depthShift, ← app_layer, A.2.layer_eq le_self_add]⟩
      app_infComap A t B := Subtype.ext <| .symm <| Tendsto.limUnder_eq <|
        tendsto_pi_nhds.2 fun n => by
          -- Both sides are the limit of the images under `g` of the layers of `A m ∩ t⁻¹ (B m)`.
          have limit := tendsto_limitRay (.inr (A.2.depthShift_le_infComap t B.2))
          simpa only [Function.comp_def, depthShift, app_layer, Hom.app_infComap] using!
            (g.1.continuous_app.tendsto _).comp (tendsto_pi_nhds.1 limit n)
      val_sub A B := congr($(val_app g (A.1 1)) + _ - ($(val_app g (B.1 1)) + _)) }
  map_one' := Hom.ext fun _ _ _ => Subtype.ext (by simp)
  map_mul' _ _ := Hom.ext fun _ _ _ => Subtype.ext (by simp)

end PlaceModule

end
end

/- Original module New.Foundations.Place.IntegralStructure -/
@[expose] public section

/-!
# Integral structures and the index of a matrix

In step 4 (adelic model) each subspace over a number field gets its integral points at a prime. This
file defines such an assignment, an *integral structure* `L`, and the *index*, which measures its
failure to commute with images and enters the term of a prime in the slope inequality. The model: a
subspace `S` of `ℚ ^ ι` has the lattices `lat S n = (S ∩ o ^ ι) + π ^ n o ^ ι`, with `o = ℤ_p`,
`π = p`. In general a ring `O` (here `ℤ`) maps to a ring `K` (here `ℚ`), the scalars of the
subspaces (`M`, a rank module), and to a ring `R` (here `ℤ_p`), the scalars of the lattices (`P`, a
place module). So a matrix `t` over `O` acts on both sides, as `t.mapAlgebraMap K` and
`t.mapAlgebraMap R`. In step 4, `K` is a number field, `O = 𝓞 K`, and `R` holds all algebraic
integers, so that `𝔽̄_p` acts on `o / π o`. Then `o` is no discrete valuation ring: picture a
valuation ring `V` of `K̄` above the prime, with `V / π ^ s V` of length `s`. The ring `V / π V` is
no field, but it contains `𝔽̄_p`.

One has `t (lat S n) + π ^ n o ^ κ ≤ lat (t S) n`, and the index of `t` on `S` modulo `π ^ n` is the
length of the quotient (`truncatedIndex`). Main results: it grows with `n` (`truncatedIndex_mono`),
its supremum is the index (`index`), and it bounds the error when conditions on `t S` or on
`S ∩ ker t` are counted on `S` (`conditions_map_sub_mem_Icc`, `conditions_infKer_sub_mem_Icc`).
`Place.Reduction` comes next.
-/

open ValuedModule RankModule MetricLattice Matrix

variable {O K R : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

namespace PlaceModule

variable (O) in
/-- Let `M` be a rank module over a ring `K` and `P` a place module over a ring `R`, both
`O`-algebras. An integral structure imitates `S ↦ S ∩ ℤ_(p) ^ ι` for subspaces `S` of `ℚ ^ ι`, read
modulo the powers of `p`. It is a `Reduction` of `M` to the generic fibre of `P`. Here that word
only names the following three fields; the map itself plays the passage from `ℚ` to `ℚ_p`.
* `app`: each subspace `S` has a ray (`IsRay`) of lattices `lat S n`.
* `isLax`: a matrix over `O` that maps `S` into `T` maps `lat S n` into `lat T n`.
* `val_sub`: differences of dimensions are preserved, so the ray of `S` has the rank `dim S`. -/
structure IntegralStructure (P : PlaceModule R) (M : RankModule K) extends
  M.Reduction (algebraMap O R) P.genericFibre

namespace IntegralStructure

variable {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)

/-- The lattice `lat S n`, the member at depth `n` of the ray of `S`. It plays
`(S ∩ o ^ ι) + π ^ n o ^ ι`. -/
def lattice (S : M.Sub ι) : ℕ → P.Sub ι := (L.app S).1

theorem isRay (S : M.Sub ι) : IsRay (L.lattice S) := (L.app S).2

/-- The ray of `S` has the rank `dim S`: the log volume of `lat S n` is `n (dim S - |ι|)`. -/
theorem val_lattice (S : M.Sub ι) (n : ℕ) : val (L.lattice S n) = n * (dim S - Fintype.card ι) :=
  L.dim_app S ▸ val_ray (L.app S) n

/-- A matrix over `O` that maps one subspace into another does the same to their lattices. -/
theorem isLax_lattice (n : ℕ) : IsLax (algebraMap O R) (L.lattice · n) :=
  ⟨fun t _ _ maps => mem_hom_ray_iff.1 (L.isLax.mem_hom t maps) n⟩

variable {L} in
/-- If `L` is equivariant for a map `φ` on the subspaces and a symmetry `g` of the place module,
then `lat (φ S) n = g (lat S n)`. -/
theorem lattice_app {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) (S : M.Sub ι) (n : ℕ) :
    L.lattice (φ.app S) n = g.1.app (L.lattice S n) := congr(($(equivariant S)).1 n)

/-- The lattices of the zero subspace are the balls. -/
theorem lattice_bot (n : ℕ) : L.lattice (⊥ : M.Sub ι) n = P.ball n ι := congr(($L.app_bot).1 n)

/-! ### The index -/

section Index

variable (t : Matrix κ ι O) (S : M.Sub ι)

/-- The index modulo `π ^ n` of the matrix `t` on `S`:
`val (lat (t S) n) - val (t (lat S n) + B_n)`, with `B_n = π ^ n o ^ κ`. It imitates the length of
`lat (t S) / t (lat S)` modulo `π ^ n`. For `t = (a)`, `a ≠ 0`, on the line `S = K` it is the
minimum of `n` and the order of `a`. -/
noncomputable def truncatedIndex (n : ℕ) : ℝ :=
  val (L.lattice (S.map (t.mapAlgebraMap K)) n) - val
    ((L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ))

/-- The index of the matrix `t` on `S`, the supremum over `n` of the indices modulo `π ^ n`. It
imitates the length of `lat (t S) / t (lat S)`, so it is the logarithm of a group index, in the unit
in which `o / π o` has length one. For `t = (a)`, `a ≠ 0`, on `S = K` it is the order of `a`.

In finite rank the indices modulo `π ^ n` are bounded. With real dimensions they are means over
infinitely many lines, and the axioms give no bound. If there is none, `⨆` has the junk value `0`,
so the theorems on `index` assume `HasFiniteIndex`. Step 4 deduces the bound from its height on
subspaces (`AdelicModel.Presentation.hasFiniteIndex`). -/
noncomputable def index : ℝ := ⨆ n, L.truncatedIndex t S n

/-- The index of `t` on `S` is finite: the indices modulo the `π ^ n` are bounded. -/
abbrev HasFiniteIndex : Prop := BddAbove (.range (L.truncatedIndex t S))

-- `Y[m]`: the solutions of `t x ≡ 0` modulo `π ^ m` in `lat S m`. `Z[m]`: `lat (S ∩ ker t) m`.
local notation:max "Y[" m "]" =>
  Sub.infComap (lattice L S m) (Matrix.mapAlgebraMap R t) (ball P (m : ℕ) κ)
local notation:max "Z[" m "]" => lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) m

/-- The image of the integral points of `S` lies in those of `t S`:
`t (lat S n) + π ^ n o ^ κ ≤ lat (t S) n`. -/
theorem mapSup_lattice_le (n : ℕ) : (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ) ≤
    L.lattice (S.map (t.mapAlgebraMap K)) n := by
  simpa only [lattice_bot] using! (L.isLax_lattice n).mapSup_le S t ⊥

/-- The integral points of `S ∩ ker t` solve `t x ≡ 0` modulo `π ^ n`. -/
theorem lattice_infKer_le (n : ℕ) : Z[n] ≤ Y[n] := by
  simpa only [lattice_bot] using! (L.isLax_lattice n).le_infComap S t ⊥

theorem truncatedIndex_nonneg (n : ℕ) : 0 ≤ L.truncatedIndex t S n :=
  sub_nonneg.2 (val_mono (L.mapSup_lattice_le t S n))

/-! ### The index in counts of conditions

In this section the index is always read modulo a power of `π` (`truncatedIndex`), modulo `π ^ n`
if no other power is named. -/

variable {n k : ℕ}

/-- The congruences `t x ≡ 0` modulo `π ^ n` impose `n dim (t S)` conditions, less the index. -/
theorem conditions_lattice (n : ℕ) : (L.lattice S n).conditions (t.mapAlgebraMap R) (P.ball n κ) =
    n * dim (S.map (t.mapAlgebraMap K)) - L.truncatedIndex t S n := by
  rw [Sub.conditions, truncatedIndex, val_lattice, val_ball, Int.cast_natCast]
  ring

/-- **Conditions on an image.** Let `D` contain `π ^ n o ^ ρ`. Then `u y ∈ D` imposes no fewer
conditions on `lat (t S)` than `u t x ∈ D` on `lat S`, and more by at most the index of `t`. -/
theorem conditions_map_sub_mem_Icc {D} (deep : P.ball n ρ ≤ D) (u : Matrix ρ κ O) :
    (L.lattice (S.map (t.mapAlgebraMap K)) n).conditions (u.mapAlgebraMap R) D -
      (L.lattice S n).conditions ((u * t).mapAlgebraMap R) D ∈
        Set.Icc 0 (L.truncatedIndex t S n) := by
  simp only [Matrix.map_mul, Sub.conditions, ← Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl deep _)]
  exact Sub.conditions_sub_mem_Icc (L.mapSup_lattice_le t S n)

/-- **The index on kernels.** The log volume of the solutions of `t x ≡ 0` modulo `π ^ n` in
`lat S n` exceeds that of `lat (S ∩ ker t) n` by the index, by rank–nullity. -/
theorem truncatedIndex_eq_val_infComap_sub (n : ℕ) :
    L.truncatedIndex t S n = val Y[n] - val Z[n] := by
  have count := L.conditions_lattice t S n
  rw [Sub.conditions_eq, val_lattice, ← dim_map_add_dim_infKer (t.mapAlgebraMap K) S] at count
  linear_combination count + L.val_lattice (S.infKer (t.mapAlgebraMap K)) n

/-- Modulo `π ^ n` the solutions of `t x ≡ 0` modulo `π ^ (n + k)` contain `lat (S ∩ ker t) n`. -/
theorem lattice_infKer_le_sup_ball (n k : ℕ) : Z[n] ≤ Y[n + k] ⊔ P.ball n ι := calc
  _ = Z[n + k] ⊔ P.ball n ι := ((L.isRay _).sup_ball le_self_add).symm
  _ ≤ Y[n + k] ⊔ P.ball n ι := sup_le_sup_right (L.lattice_infKer_le t S _) _

/-- Modulo `π ^ n` the solutions of `t x ≡ 0` modulo `π ^ (n + k)` exceed `lat (S ∩ ker t) n` by the
growth of the index from `k` to `n + k`. -/
theorem truncatedIndex_add_sub : L.truncatedIndex t S (n + k) - L.truncatedIndex t S k =
    val (Y[n + k] ⊔ P.ball n ι) - val Z[n] := by
  rw [(L.isRay S).val_infComap_sup_ball _ isRay_ball rfl]
  simp only [truncatedIndex_eq_val_infComap_sub, val_lattice, Nat.cast_add]
  ring

/-- **The index modulo `π ^ n` is monotone** in `n`, as its growth is an excess of lattices. -/
theorem truncatedIndex_mono : Monotone (L.truncatedIndex t S) := fun k m le => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [← sub_nonneg, truncatedIndex_add_sub, sub_nonneg]
  exact val_mono (L.lattice_infKer_le_sup_ball t S n k)

/-- **Conditions on a kernel.** On `lat S` impose `t x ≡ 0` modulo `π ^ (n + k)` and `uⱼ x ≡ 0`
modulo lower powers `π ^ dⱼ`, `dⱼ ≤ n`. One expects `(n + k) dim (t S)` conditions and those of `u`
on `lat (S ∩ ker t)`. There are fewer, by a number between the indices (`truncatedIndex`) of `t`
modulo `π ^ k` and modulo `π ^ (n + k)`. Example: for `t = (c)` of order `m`, `u = (1)` and `d = n`
on `S = K` one expects `n + k` and finds `max (n + k - m) n`. -/
theorem conditions_infKer_sub_mem_Icc {d : ρ → ℕ} (le : ∀ j, d j ≤ n) (u : Matrix ρ ι O) :
    (n + k : ℕ) * dim (S.map (t.mapAlgebraMap K)) +
        Z[n].conditions (u.mapAlgebraMap R) (.box fun j => P.ball (d j) Unit) -
      (L.lattice S (n + k)).conditions ((t.fromRows u).mapAlgebraMap R)
        (.box fun j => P.ball (Sum.elim (fun _ => n + k) d j : ℕ) Unit) ∈
        Set.Icc (L.truncatedIndex t S k) (L.truncatedIndex t S (n + k)) := by
  -- The lattice of the right sides is the ball for `t` beside the lattice `D` for `u`.
  set D : P.Sub ρ := .box fun j => P.ball (d j) Unit
  have split : .box (fun j => P.ball (Sum.elim (fun _ => n + k) d j : ℕ) Unit) =
      (P.ball (n + k : ℕ) κ).directSum D := by
    rw [ball_eq_box (ι := κ)]
    exact Sub.box_sum _
  -- Modulo `π ^ n` the solutions `Y[n + k]` contain `Z[n]` and exceed it by `i (n + k) - i k`. So
  -- the numbers `c` of conditions of `u` on the two differ by no more.
  set i := L.truncatedIndex t S
  let c (X : P.Sub ι) := X.conditions (u.mapAlgebraMap R) D
  have same : c (Y[n + k] ⊔ P.ball n ι) = c Y[n + k] := by
    simp only [c, Sub.conditions, sup_ball_mapSup _ _ (ball_le_box le), D]
  have near : c Y[n + k] - c Z[n] ∈ Set.Icc 0 (i (n + k) - i k) := by
    rw [← same, truncatedIndex_add_sub]
    exact Sub.conditions_sub_mem_Icc (L.lattice_infKer_le_sup_ball t S n k)
  -- Impose `t` on `lat S`, which costs `i (n + k)` conditions fewer than expected, then `u` on the
  -- solutions. The expected numbers `(n + k) dim (t S)` cancel.
  convert_to i (n + k) - (c Y[n + k] - c Z[n]) ∈ _
  · simp only [split, fromRows_map, Sub.conditions_fromRows, conditions_lattice, c, i]
    ring
  -- This lies between `i k` and `i (n + k)`.
  exact ⟨le_sub_comm.1 near.2, sub_le_self _ near.1⟩

/-- The index of `u` on `t S` is at most that of `u t` on `S`. -/
theorem truncatedIndex_map_le (u : Matrix ρ κ O) :
    L.truncatedIndex u (S.map (t.mapAlgebraMap K)) n ≤ L.truncatedIndex (u * t) S n := by
  -- Both are excesses of the lattice of `u t S`. On the left it is over the image of `lat (t S)`,
  -- on the right over that of the smaller `t (lat S) + B_n`.
  simp only [truncatedIndex, Sub.map_map, Matrix.map_mul,
    ← Sub.mapSup_mapSup (mem_hom_of_le_ball (φ := n) le_rfl le_rfl _)]
  exact sub_le_sub_left (val_mono (Sub.mapSup_mono (L.mapSup_lattice_le t S n) le_rfl)) _

/-- The index of `u` on `S ∩ ker t` is at most that of `t` and `u` together on `S`. -/
theorem truncatedIndex_infKer_le (u : Matrix ρ ι O) :
    L.truncatedIndex u (S.infKer (t.mapAlgebraMap K)) n ≤ L.truncatedIndex (t.fromRows u) S n := by
  -- Both are excesses over the lattice of `S ∩ ker t ∩ ker u`. On the left `u x ≡ 0` is solved in
  -- `Z[n]`, on the right in the larger `Y[n]`.
  have split : P.ball n (κ ⊕ ρ) = (P.ball n κ).directSum (P.ball n ρ) := Sub.box_sum _
  simp only [truncatedIndex_eq_val_infComap_sub, fromRows_map, split, Sub.infKer_fromRows,
    Sub.infComap_fromRows]
  exact sub_le_sub_right (val_mono (Sub.infComap_mono (L.lattice_infKer_le t S n) le_rfl)) _

end Index

end IntegralStructure

end PlaceModule


end

/- Original module New.Foundations.RankModule.Subquotient -/
@[expose] public section

/-!
# Subquotients of a valued module

This file makes a rank module out of subspaces that lie between two given ones, as the submodules
between `B ≤ A` are those of `A / B`. It builds `o / ϖ ^ n o` for a uniformiser `ϖ`, the target of
reduction modulo a prime power in steps 4 and 6 (`Place.Reduction`). It also builds the module
generated by given subspaces in step 3 (`Model.OfLogVolume`), which keeps only some of the
subspaces between the two; hence the families below. Let `N` be a `ValuedModule` over a commutative
ring `R`, with the operations `t A + B` and `A ∩ t⁻¹ B` and the value `val`; `A.hom B` is the
module of the matrices that map `A` into `B`.

A `Subquotient` `𝒲` is a topologically closed set of subspaces of each `W ^ ι`, stable under both
operations, with least and greatest members `⊥`, `⊤` whose values differ by `n |ι|`. Main result
(`Subquotient.rankModule`): if `N` is complete and `n ≥ 1`, the members form a rank module with
dimension `(val - val ⊥) / n`. The scalars may be changed to any ring `S` that maps to `R` modulo
the annihilator of `⊤ / ⊥`, such as the residue field for `o / ϖ o`. For a member `A`, `A.1` is `A`
as a subspace of `N`; so `val A.1` is the old value and `val A` the new one.
-/

open MetricLattice

noncomputable section

namespace ValuedModule

variable {R S ι κ : Type} [CommRing R] [CommRing S] {N : ValuedModule R}
  [Fintype ι] [Fintype κ]

variable (N) in
/-- A family of subspaces of the powers `W ^ ι` that is closed for the distance of subspaces, is
stable under relative images `t A + B` and relative preimages `A ∩ t⁻¹ B`, and has a least member
`⊥` and a greatest member `⊤` in each power. It imitates the family of the submodules of the powers
of a module of length `n`; an example is the family of the lattices between `(ϖ ^ n o) ^ ι` and
`o ^ ι` over a discrete valuation ring `o` with uniformiser `ϖ`. -/
structure Subquotient (n : ℕ) where
  /-- The set of the members in each power `W ^ ι`. -/
  carrier : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  /-- The members in `W ^ ι` form a closed set in the metric space of the subspaces. -/
  isClosed : ∀ ι [Fintype ι], IsClosed (carrier ι)
  /-- With `A` and `B`, also `t A + B` and `A ∩ t⁻¹ B` are members, for every matrix `t`. -/
  mapSup_infComap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ carrier ι,
    ∀ B ∈ carrier κ, A.mapSup t B ∈ carrier κ ∧ A.infComap t B ∈ carrier ι
  /-- In each power there are a least and a greatest member. -/
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (carrier ι)]
  /-- In `W ^ ι` the values of the greatest and the least member differ by `n |ι|`. -/
  val_top : ∀ ι [Fintype ι], val (⊤ : carrier ι).1 - val (⊥ : carrier ι).1 = n * Fintype.card ι

attribute [instance] Subquotient.boundedOrder

namespace Subquotient

variable {n : ℕ} (𝒲 : N.Subquotient n)

/-- The annihilator of `⊤ / ⊥`: the ideal of the scalars that map the greatest member in `W` into
the least. Matrices congruent modulo it act alike on members (`mem_hom_congr`). -/
def annihilator : Ideal R :=
  ((⊤ : 𝒲.carrier Unit).1.hom (⊥ : 𝒲.carrier Unit).1).comap (LinearMap.toSpanSingleton R _ 1)

/- Below, `π` is the quotient map from `R` to `R` modulo the annihilator, not a uniformiser. -/
local notation "π" => Ideal.Quotient.mk 𝒲.annihilator

section Congr

variable {𝒲} {A : 𝒲.carrier ι} {B : 𝒲.carrier κ} {t t' : Matrix κ ι R}

/-- If the entries of `t` lie in the annihilator of `⊤ / ⊥`, so that `π` kills them, then `t` maps
any member `A` of the subquotient into any member `B`. -/
theorem mem_hom_of_map_eq_zero (zero : t.map π = 0) : t ∈ A.1.hom B.1 := by
  -- The matrix is a sum of products of a column, a scalar in the annihilator and a row. A row
  -- `ρ` maps `A` into `⊤`, as `ρ A + ⊥` is a member; a column `γ` maps `⊥` into `B`, as
  -- `⊥ ∩ γ⁻¹ B` is a member.
  classical
  have row (ρ) : ρ ∈ A.1.hom (⊤ : 𝒲.carrier Unit).1 := by
    let image : 𝒲.carrier Unit := ⟨_, (𝒲.mapSup_infComap_mem ρ _ A.2 _ (⊥ : 𝒲.carrier Unit).2).1⟩
    exact (Sub.mapSup_le_iff.1 (le_top (a := image))).1
  have column (γ) : γ ∈ (⊥ : 𝒲.carrier Unit).1.hom B.1 := by
    let preimage : 𝒲.carrier Unit := ⟨_, (𝒲.mapSup_infComap_mem γ _ (⊥ : 𝒲.carrier Unit).2 _ B.2).2⟩
    exact (Sub.le_infComap_iff.1 (bot_le (a := preimage))).2
  rw [t.matrix_eq_sum_single]
  refine sum_mem fun j _ => sum_mem fun i _ => ?_
  simpa using N.mul_mem (column (.single j () 1))
    (N.mul_mem (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ zero j i)) (row (.single () i 1)))

/-- Of two matrices that are congruent modulo the annihilator, one maps the member `A` into the
member `B` iff the other does. -/
theorem mem_hom_congr (eq : t.map π = t'.map π) : t ∈ A.1.hom B.1 ↔ t' ∈ A.1.hom B.1 := by
  have difference : t - t' ∈ A.1.hom B.1 := mem_hom_of_map_eq_zero (by simp [Matrix.map_sub, eq])
  simpa using add_mem_cancel_left (y := t') difference

end Congr

/-! ### The members as a rank module -/

variable [NeZero n] (ℓ : S →+* R ⧸ 𝒲.annihilator)

/- For `c` in `S`, `lift c` is a chosen representative in `R` of the class `ℓ c`. -/
local notation "lift" => fun c => Quotient.out (ℓ c)

attribute [local simp] Function.comp_def

/-- The members of the subquotient `𝒲` of the valued module `N` over `R`, that is the subspaces in
its families `𝒲.carrier ι`, as the objects of a valued module over a ring `S` with a map `ℓ` to `R`
modulo `𝒲.annihilator`. The value of a member `A` of arity `ι` is `(val A.1 - val ⊥) / n`, where
`⊥` is the least member of that arity and `n |ι|` is the value of the greatest less that of the
least. A matrix `t` over `S` acts like `t.map lift`, whose entries are chosen representatives in
`R` of those of `ℓ t`. The map `lift` respects sums and products only modulo the annihilator, but
congruent matrices act alike (`mem_hom_congr`), so the laws pass over from `N`. -/
def valuedModule : ValuedModule S where
  Obj ι _ := 𝒲.carrier ι
  hom A B :=
    { carrier := {t | t.map lift ∈ A.1.hom B.1}
      zero_mem' := (mem_hom_congr (by simp)).2 (zero_mem _)
      add_mem' hs ht := (mem_hom_congr (by ext; simp)).2 (add_mem hs ht)
      smul_mem' c _ ht := (mem_hom_congr (by ext; simp)).2 (Submodule.smul_mem _ (lift c) ht) }
  mapSup A t B := ⟨_, (𝒲.mapSup_infComap_mem (t.map lift) _ A.2 _ B.2).1⟩
  infComap A t B := ⟨_, (𝒲.mapSup_infComap_mem (t.map lift) _ A.2 _ B.2).2⟩
  val {ι} _ A := (val A.1 - val (⊥ : 𝒲.carrier ι).1) / n
  nonempty _ _ := ⟨⊥⟩
  one_mem A := (mem_hom_congr (by simp)).2 (N.one_mem A.1)
  mul_mem hs ht := (mem_hom_congr (by simp)).2 (N.mul_mem hs ht)
  mem_mapSup := N.mem_mapSup.trans (and_congr_left' (mem_hom_congr (by simp)))
  mem_infComap := N.mem_infComap.trans (and_congr_right' (mem_hom_congr (by simp)))
  modular A t B := by linear_combination val_mapSup_add_val_infComap A.1 (t.map lift) B.1 / n
  eq_of_val_le le ge := Subtype.ext (N.eq_of_val_le ((mem_hom_congr (by simp)).1 le)
    (by simpa [div_le_div_iff_of_pos_right, NeZero.pos] using! ge))

section Inclusion

variable {𝒲 ℓ} {A A' : (𝒲.valuedModule ℓ).Sub ι} {B : (𝒲.valuedModule ℓ).Sub κ}
  {t : Matrix κ ι S} {t' : Matrix κ ι R}

/-- The value `val A.1` of a member in `N` is `n` times its value `val A` in the subquotient plus
the value of the least member. -/
theorem val_coe (A : (𝒲.valuedModule ℓ).Sub ι) : val A.1 = n * val A + val (⊥ : 𝒲.carrier ι).1 :=
  eq_add_of_sub_eq (mul_div_cancel₀ _ (NeZero.ne (n : ℝ))).symm

/-- Differences of values in the subquotient are those in `N` divided by `n`. -/
theorem val_sub (A A' : (𝒲.valuedModule ℓ).Sub ι) : val A - val A' = (val A.1 - val A'.1) / n := by
  simp [val_coe, ← mul_sub, NeZero.ne]

/-- A matrix `t` over `S` maps `A` into `B` iff a lift `t'` of `ℓ t` to `R` does so in `N`. -/
theorem mem_hom_iff (eq : t.map ℓ = t'.map π) : t ∈ A.hom B ↔ t' ∈ A.1.hom B.1 :=
  mem_hom_congr (by simp [← eq])

/-- Members are ordered in the subquotient as they are in `N`. -/
theorem coe_le_coe : A.1 ≤ A'.1 ↔ A ≤ A' := by
  classical
  rw [← Sub.one_mem_hom_iff_le, ← Sub.one_mem_hom_iff_le, mem_hom_iff (t' := 1) (by simp)]

/-- The relative preimage `A ∩ t⁻¹ B` under a matrix `t` over `S` may be taken in `N`, with any lift
`t'` of `ℓ t` to `R`. -/
theorem coe_infComap (eq : t.map ℓ = t'.map π) : (A.infComap t B).1 = A.1.infComap t' B.1 :=
  Sub.infComap_eq_of_sub_mem_hom (mem_hom_of_map_eq_zero (by simp [Matrix.map_sub, ← eq]))

/-- The sum `t A + B` may be taken in `N` as well, with any lift `t'` of `ℓ t` to `R`. -/
theorem coe_mapSup (eq : t.map ℓ = t'.map π) : (A.mapSup t B).1 = A.1.mapSup t' B.1 :=
  Sub.mapSup_eq_of_sub_mem_hom (mem_hom_of_map_eq_zero (by simp [Matrix.map_sub, ← eq]))

/-- The length in `N` of a member modulo another is `n` times its dimension in the subquotient. -/
theorem relVal_coe (A A' : (𝒲.valuedModule ℓ).Sub ι) : relVal A.1 A'.1 = n * relVal A A' := by
  have inf : (A ⊓ A').1 = A.1 ⊓ A'.1 := coe_infComap (by simp)
  simp only [relVal, ← inf, val_coe]
  ring

/-- The inclusion of the members in the subspaces of `N` multiplies distances by `n`. -/
theorem dist_coe (A A' : (𝒲.valuedModule ℓ).Sub ι) : dist A.1 A'.1 = n * dist A A' := by
  simp only [dist_eq_relVal_add_relVal, relVal_coe, mul_add]

/-- The members carry the uniform structure induced from `N`, as distances are multiplied by `n`. -/
theorem isUniformInducing_coe :
    IsUniformInducing fun A : (𝒲.valuedModule ℓ).Sub ι => A.1 :=
  Dilation.isUniformInducing (Dilation.mkOfDistEq _ ⟨n, NeZero.ne _, dist_coe⟩)

end Inclusion

/-- **Subquotients.** If `N` is complete, the members form a rank module with dimension
`(val A.1 - val ⊥) / n`, over any ring `S` with a map `ℓ` to `R` modulo the annihilator. For the
lattices between `(ϖ ^ n o) ^ ι` and `o ^ ι` over `R = o`, the annihilator is `ϖ ^ n o`, and one may
take `S = o / ϖ ^ n o` and for `ℓ` the identity. The module is complete because the inclusion in `N`
multiplies distances by `n` and has closed range. -/
def rankModule [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)] : RankModule S where
  toValuedModule := 𝒲.valuedModule ℓ
  boundedOrder ι _ :=
    { bot := (⊥ : 𝒲.carrier ι)
      top := (⊤ : 𝒲.carrier ι)
      bot_le _ := coe_le_coe.1 (bot_le (α := 𝒲.carrier ι))
      le_top _ := coe_le_coe.1 (le_top (α := 𝒲.carrier ι)) }
  completeSpace ι _ :=
    isUniformInducing_coe.completeSpace (Subtype.range_val.symm ▸ (𝒲.isClosed ι).isComplete)
  valuation_bot _ _ := div_eq_zero_iff.2 (.inl (sub_self _))
  val_top ι _ := div_eq_of_eq_mul (NeZero.ne _) ((𝒲.val_top ι).trans (mul_comm ..))

/-- An action of `G` on the subspaces of `N` that maps members to members restricts to an action on
the members. -/
def action {G : Type*} [Monoid G] (a : G →* N.Hom N)
    (keeps : ∀ g ι [Fintype ι], ∀ A ∈ 𝒲.carrier ι, (a g).app A ∈ 𝒲.carrier ι) :
    G →* (𝒲.valuedModule ℓ).Hom (𝒲.valuedModule ℓ) where
  toFun g :=
    { app A := ⟨_, keeps g _ _ A.2⟩
      app_infComap _ _ _ := Subtype.ext ((a g).app_infComap ..)
      val_sub A B := (val_sub ..).trans (by rw [Reduction.val_sub, val_sub]) }
  map_one' := Hom.ext fun _ _ _ => Subtype.ext (by simp)
  map_mul' _ _ := Hom.ext fun _ _ _ => Subtype.ext (by simp)

end Subquotient

end ValuedModule

end
end

/- Original module New.Foundations.Place.Reduction -/
@[expose] public section

/-!
# Reduction modulo powers of the uniformiser

This file reduces subspaces modulo `π ^ n`. The case `n = 1` gives the reduction of the adelic model
at a prime (step 4, `Model.Adelic.Reduction`), and the limit `n → ∞` gives the local height pairing
(`Place.Pairing`). As in `Place.IntegralStructure`, `M` holds the subspaces (over a ring `K`), `P`
the lattices (over a ring `R`), `O` maps to `K` and `R`, and `L` gives the lattices `lat S n`, like
`(S ∩ o ^ ι) + B_n` with `B_n = π ^ n o ^ ι`. Think of `O = ℤ`, `K = ℚ`, `R = o = ℤ_p`, `π = p`. For
`n ≥ 1` the lattices between `B_n` and `B_0`, with length divided by `n` as dimension, form a rank
module `o / π ^ n o` (`adicQuotient`), and `S ↦ Ŝ = lat S n` keeps dimensions (`reductionAlong`).

Main result (`mul_dist_map_eq_truncatedIndex`): reduction commutes with the image under a matrix
`t`, and so with the kernel (`Reduction.dist_app_infComap`), up to `i / n` dimensions, where `i` is
the index of `t` modulo `π ^ n` (`truncatedIndex`). Example: for `t = (p)` on `S = ℚ` one has `t S =
S`, but `t Ŝ = p ℤ / p ^ n ℤ`, and `i = 1`. A bounded index is thus negligible as `n → ∞`. The
sections on the adic filtration (`adicFiltration`) and the graded module (`graded`) prepare
`Place.Pairing` and can be skipped until then.
-/

open Filter Topology ValuedModule RankModule MetricLattice RealFiltration
open Subquotient (coe_le_coe coe_mapSup mem_hom_iff)
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlaceModule

variable {O K R k : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  [CommRing k] {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ### The rank module `o / π ^ n o`

The ring `R` acts on `o / π ^ n o` through `R / Ann`, where `Ann` is the annihilator
(`Subquotient.annihilator`), the ideal of the scalars that map `o` into `π ^ n o`. So each ring map
`ℓ` from a ring `k` to `R / Ann` makes it a rank module over `k`, written
`(P.ballInterval n).rankModule ℓ`; `adicQuotient` is the case `k = O`. To reduce matrices one also
needs a map `σ : O → k` such that `ℓ ∘ σ` is the given map from `O` to `R / Ann` (the hypothesis
`above`). Example, for `n = 1`: `O = ℤ`, `R = ℤ_p`, `k = R / Ann = 𝔽_p`, `ℓ` is the identity and `σ`
is reduction modulo `p`. -/

section Level

variable {P : PlaceModule R} (n : ℕ) [NeZero n]

variable (P) in
/-- The lattices between `π ^ n o ^ ι` and `o ^ ι`, in all arities, as a closed family that is
stable under `t X + Y` and `X ∩ t⁻¹ Y`. They stand for the submodules of `(o / π ^ n o) ^ ι`. -/
noncomputable def ballInterval : P.Subquotient n where
  carrier ι _ := Set.Icc (P.ball n ι) (P.ball 0 ι)
  isClosed _ _ := isClosed_Icc
  mapSup_infComap_mem t X hX Y hY := by
    -- The matrix `t` preserves the two balls.
    have image : X.mapSup t Y ≤ P.ball 0 _ :=
      Sub.mapSup_le_iff.2 ⟨mem_hom_of_le_ball hX.2 le_rfl t, hY.2⟩
    exact ⟨⟨hY.1.trans (Sub.right_le_mapSup ..), image⟩,
      ball_le_infComap t hX.1 hY.1, (Sub.infComap_le_left ..).trans hX.2⟩
  boundedOrder ι _ :=
    have : Fact (P.ball n ι ≤ P.ball 0 ι) := ⟨ball_antitone n.cast_nonneg⟩
    inferInstance
  val_top := by simp [val_ball]

variable (O P) in
/-- The rank module `o / π ^ n o` over `O`. Its subspaces are the lattices between `π ^ n o ^ ι` and
`o ^ ι`, and the dimension is the length (the log volume relative to `π ^ n o ^ ι`) divided by `n`,
so that the whole space has dimension one. -/
noncomputable def adicQuotient : RankModule O := (P.ballInterval n).rankModule (algebraMap O _)

variable {n}

variable (P) in
/-- The symmetries of `P` act on the submodules of `(o / π ^ n o) ^ ι`: they fix each
`π ^ s o ^ ι`, so they map the lattices between `π ^ n o ^ ι` and `o ^ ι` to such lattices. The
quotient is regarded as a module over `k` through `ℓ`. -/
noncomputable def quotientAction (ℓ : k →+* _) : P.symmetries →*
    ((P.ballInterval n).rankModule ℓ).Hom ((P.ballInterval n).rankModule ℓ) :=
  (P.ballInterval n).action ℓ P.symmetries.subtype fun g ι _ A mem => by
    simpa only [app_ball] using! g.1.isLax.monotone.mapsTo_Icc mem

/-! ### The filtration by the powers of `π` -/

variable (O P n ι) in
/-- The adic filtration `Ξ` of `(o / π ^ n o) ^ ι`: it gives a vector its `π`-adic depth less `n`.
Its step at an integer `k` with `-n ≤ k ≤ 0` is the ball `π ^ (n + k) o ^ ι`, the part that
`π ^ (-k)` kills. So its jumps are `-n, …, -1`, with graded pieces of dimension `|ι| / n`. The depth
`n - (-k).toNat`, a difference of natural numbers, is `n + k` moved into `[0, n]`.
The constant `n` cancels in the pairings made from `Ξ`; it is taken off so that a larger submodule
has a smaller total weight. -/
noncomputable def adicFiltration : RealFiltration ((P.adicQuotient O n).Sub ι) :=
  .ofInt (m := -n) (n := 1)
    (s := fun k => ⟨P.ball (n - (-k).toNat : ℕ) ι,
      ball_antitone (by omega), ball_antitone (by omega)⟩)
    (fun _ _ _ => coe_le_coe.1 (ball_antitone (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))

/-- The step at `a` of the adic filtration is the ball of depth `n + ⌈a⌉`, moved into `[0, n]`. -/
theorem coe_step_adicFiltration (a : ℝ) :
    ((P.adicFiltration O ι n).step a).1 = P.ball (n - (-⌈a⌉).toNat : ℕ) ι := rfl

/-- The mean `-(n + 1) / 2` of the jumps `j - n`, `j < n`, of the adic filtration modulo `π ^ n`. -/
noncomputable def meanAdicJump (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, (j - n : ℝ)

/-- The adic filtration in arity `ι` is the `ι`-th power of the one in arity one, since a ball is a
product of balls. -/
theorem adicFiltration_eq_pow : P.adicFiltration O ι n =
    Filtration.pow (P.adicFiltration O Unit n) ι := by
  -- Products of submodules of `o / π ^ n o` are products of lattices, as the inclusion is lax.
  have lax : IsLax (M := (P.adicQuotient O n).toValuedModule) (algebraMap O R) (·.1) :=
    ⟨fun _ _ _ => (mem_hom_iff rfl).1⟩
  -- In each arity the step `a` is a ball of the same depth.
  refine RealFiltration.ext fun a => Subtype.ext ?_
  calc _ = Sub.box fun _ : ι => ((P.adicFiltration O Unit n).step a).1 := by
        rw [coe_step_adicFiltration, ball_eq_box, coe_step_adicFiltration]
    _ = _ := (lax.map_box _).symm

variable (n) in
/-- A scalar `c` that kills `o / π ^ e o`, so is divisible by `π ^ e`, maps the step `a` of the adic
filtration into the step `a + e`. -/
theorem map_step_adicFiltration_le {c : O} {e : ℕ}
    (mem : algebraMap O R c ∈ (P.ballInterval e).annihilator) [DecidableEq ι] (a : ℝ) :
    ((P.adicFiltration O ι n).step a).map (c • 1) ≤ (P.adicFiltration O ι n).step (a + e) := by
  -- The scalar matrix `t` is `0` modulo the annihilator, so it maps `B_0` into `B_e`.
  let t := (c • 1 : Matrix ι ι O).mapAlgebraMap R
  have divisible : t ∈ (P.ball 0 ι).hom (P.ball e ι) := by
    refine (P.ballInterval e).mem_hom_of_map_eq_zero (A := ⊤) (B := ⊥) ?_
    simp [t, Matrix.smul_one_eq_diagonal, Ideal.Quotient.eq_zero_iff_mem.2 mem]
  -- Multiply both balls by `π ^ s`.
  have maps (s : ℤ) : t ∈ (P.ball (s + 0) ι).hom (P.ball (s + e) ι) := by
    rw [← twist_ball, ← twist_ball]
    exact (P.twist s).isLax.mem_hom t divisible
  -- The step `a` is a ball `B_s`, and the step `a + e` is a ball of depth at most `s + e`.
  let s : ℕ := n - (-⌈a⌉).toNat
  have deeper : P.ball (s + e) ι ≤ ((P.adicFiltration O ι n).step (a + e)).1 := by
    rw [coe_step_adicFiltration, Int.ceil_add_natCast]
    exact ball_antitone (by omega)
  exact Sub.map_le_iff_mem_hom.2 ((mem_hom_iff rfl).2 (Sub.hom_mono le_rfl deeper (maps s)))

/-- The *total weight* `⟪1_X, Ξ⟫` (the product with the indicator of `X`) for the adic filtration
`Ξ` of a submodule `X` of `(o / π ^ n o) ^ ι` is minus the mean of the lengths (`relVal`) of `X`
modulo `π ^ (n - k)`, `k < n`. For `X = π ^ k o / π ^ n o` it is `-(n - k) (n - k + 1) / (2 n)`.
This is `-(n + 1) / 2` for `k = 0`, and for fixed `k` it exceeds that by `k + o(1)`, the index of
`π ^ k o` in `o`. -/
theorem inner_indicator_adicFiltration (X : (P.adicQuotient O n).Sub ι) :
    ⟪indicator X, P.adicFiltration O ι n⟫ =
      -((n : ℝ)⁻¹ * ∑ k ∈ .range n, relVal X.1 (P.ball (n - k : ℕ) ι)) := by
  -- The jumps are integers in `[-n, 0]`, and the step at `-k` is the ball of depth `n - k`.
  set Ξ := P.adicFiltration O ι n
  have ceil (a : ℝ) : Ξ.step ⌈a⌉ = Ξ.step a := Subtype.ext (by simp [Ξ, coe_step_adicFiltration])
  have bounds : Ξ ∈ Set.Icc (const (-n)) (const (0 : ℕ)) := ofInt_mem_Icc ..
  have step (k : ℕ) : (Ξ.step (-k)).1 = P.ball (n - k : ℕ) ι := by
    simp [Ξ, coe_step_adicFiltration, Int.ceil_neg]
  -- The total weight is minus the sum of the dimensions of `X` modulo the steps.
  have total : ⟪indicator X, Ξ⟫ = -∑ k ∈ .range n, relVal X (Ξ.step (-k)) := by
    simp [inner_indicator_eq_sum ceil bounds, relVal]
  -- Lengths are `n` times dimensions.
  have length (k : ℕ) : relVal X.1 (P.ball (n - k : ℕ) ι) = n * relVal X (Ξ.step (-k)) :=
    step k ▸ Subquotient.relVal_coe X _
  simp [total, length, ← Finset.mul_sum, NeZero.ne]

/-- A larger submodule has a smaller total weight for the adic filtration, whose jumps are
negative. -/
theorem antitone_inner_indicator_adicFiltration :
    Antitone fun X : (P.adicQuotient O n).Sub ι => ⟪indicator X, P.adicFiltration O ι n⟫ :=
  fun X Y le => by
    simp only [inner_indicator_adicFiltration]
    gcongr
    exact relVal_mono (coe_le_coe.2 le) le_rfl

end Level

/-! ### The associated graded module

This section serves the bound `pairing_le_inner_reduction` of `Place.Pairing`. The *order* `j`
counts powers of `π`. -/

section Graded

variable {P : PlaceModule R} (ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator) (j : ℕ) (X : P.Sub ι)

/-- The leading terms of order `j` of a lattice `X`: the layer `(π ^ (-j) X ∩ o ^ ι) + π o ^ ι`, as
a subspace of `(o / π o) ^ ι` over a ring `k` that acts through `ℓ`. For `X = o (π, 1) + π² o²` it
is the line through `(0, 1)` if `j ≤ 1` and the plane if `j ≥ 2`. -/
noncomputable def leadingTerms : ((P.ballInterval 1).rankModule ℓ).Sub ι :=
  ⟨layer j 1 X, layer_mem_Icc ..⟩

variable (O ι) (n : ℕ+)

/-- The associated graded module: a submodule of `(o / π ^ n o) ^ ι` is sent to the direct sum of
its leading terms of the orders `j < n`, in `n` copies of `(o / π o) ^ ι`. The coordinates of the
target are the pairs `(j, i)`, written `Σ _ : Fin n, ι`, and `Rescaled` divides its dimensions by
`n`. So on both sides the dimension is the length divided by `n`, and it is preserved. Example:
`p ℤ / p³ ℤ` goes to `(0, 𝔽_p, 𝔽_p)`. -/
noncomputable def graded : MetricLatticeHom ((P.adicQuotient O n).Sub ι)
    (Rescaled (((P.ballInterval 1).rankModule ℓ).Sub (Σ _ : Fin n, ι)) n) :=
  let gr (A : (P.adicQuotient O n).Sub ι) := Sub.pi (.refl _) fun j : Fin n => leadingTerms ℓ j A.1
  have length (A) : dim (gr A) = n * dim A := by
    -- The log volumes of the layers add up to that of `A`.
    have term (j : ℕ) : val (layer j 1 A.1) =
        (1 : ℕ) * dim (leadingTerms ℓ j A.1) + val (P.ball (1 : ℕ) ι) :=
      Subquotient.val_coe (leadingTerms ℓ j A.1)
    have degree : val A.1 = n * dim A + val (P.ball n ι) := Subquotient.val_coe A
    simpa [gr, dim_pi, Finset.sum_range, Finset.sum_add_distrib, term, degree, val_ball] using
      sum_val_layer n A.2
  { toFun := gr
    monotone' _ _ le := Sub.pi_mono fun j =>
      coe_le_coe.1 ((isLax_layer j 1).monotone (coe_le_coe.2 le))
    val_map A := (div_eq_iff (by simp)).2 ((length A).trans (mul_comm ..))
    map_top' := show gr ⊤ = ⊤ from eq_of_le_of_val_le le_top (by simp [length, dim_top]) }

/-- In the graded module the adic filtration has the jump `j - n` on the summand of order `j`. -/
theorem map_graded_adicFiltration : (P.adicFiltration O ι n).map (graded O ι ℓ n) =
    rescale n (Filtration.pi (.refl _) fun j : Fin n => const (j - n)) := by
  -- Both steps at `a` are direct sums over `j`; compare the summands as lattices. On the left it is
  -- the layer `j` of a ball of some depth `m`, so the ball of depth `m - j` moved into `[0, 1]`.
  refine RealFiltration.ext fun a => congrArg (Sub.pi _) (funext fun j => Subtype.ext ?_)
  let m : ℕ := n - (-⌈a⌉).toNat
  have jump : a ≤ j - n ↔ m ≤ j := by
    rw [← Int.cast_natCast j, ← Int.cast_natCast n, ← Int.cast_sub, ← Int.ceil_le]
    omega
  calc layer j 1 (P.ball m ι) = P.ball (min (max 0 (-j.1 + m)) 1) ι := layer_ball ..
    _ = P.ball (if m ≤ j then 0 else 1) ι := congrArg (P.ball · ι) (by omega)
    _ = _ := by
      -- On the right it is `⊤` (depth `0`) if `a ≤ j - n`, and `⊥` (depth `1`) otherwise.
      simp only [step_const, jump]
      split_ifs <;> rfl

end Graded

/-! ### Reduction of subspaces -/

namespace IntegralStructure

variable {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M) {σ : O →+* k}

variable (n : ℕ) [NeZero n]

section Scalars

variable {ℓ : k →+* R ⧸ (P.ballInterval n).annihilator} (above : ℓ.comp σ = algebraMap O _)

/-- The reduction modulo `π ^ n` along a map `σ` from the ring of scalars `O` to a ring `k`. It
sends a subspace `S` to its integral points modulo `π ^ n` (the lattice `lat S n`, which imitates
`(S ∩ o ^ ι) + π ^ n o ^ ι`), read as a `k`-submodule of `(o / π ^ n o) ^ ι`. The ring map `ℓ` makes
`k` act on `o / π ^ n o`, in such a way that `σ a` acts like `a` for each `a` in `O` (`above`). For
`n = 1` and a residue field `k` this is the reduction of subspaces modulo a prime. -/
noncomputable def reductionAlong : M.Reduction σ ((P.ballInterval n).rankModule ℓ) :=
  let red {ι} [Fintype ι] (S : M.Sub ι) : ((P.ballInterval n).rankModule ℓ).Sub ι :=
    ⟨L.lattice S n, (L.isRay S).mem_Icc n⟩
  { app := red
    isLax := ⟨fun t S T maps => (mem_hom_iff (A := red S) (B := red T) congr(t.map $above)).2
      ((L.isLax_lattice n).mem_hom t maps)⟩
    val_sub S T := (Subquotient.val_sub (red S) (red T)).trans <| by
      simp [red, val_lattice, ← mul_sub, NeZero.ne] }

variable {L} in
/-- If taking integral points commutes with a symmetry, so does reduction modulo `π ^ n`. -/
theorem isEquivariant_reductionAlong {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) :
    (L.reductionAlong n above).IsEquivariant φ (P.quotientAction ℓ g) :=
  fun S => Subtype.ext (lattice_app equivariant S n)

variable (t : Matrix κ ι O) (S : M.Sub ι)

/-- The image `t Ŝ` of a reduction is the lattice `t (lat S n) + B_n`. -/
theorem coe_map_reductionAlong : (((L.reductionAlong n above).app S).map (t.map σ)).1 =
    (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ) := coe_mapSup congr(t.map $above)

/-- **Reduction and images.** The image `t Ŝ` of the reduction of `S` modulo `π ^ n` lacks `i / n`
dimensions of the reduction of `t S`, where `i` is the index of `t` on `S` modulo `π ^ n`
(`truncatedIndex`). As one of the two contains the other, `dist` is the difference of their
dimensions. -/
theorem mul_dist_map_eq_truncatedIndex : letI r := L.reductionAlong n above
    n * dist (r.app (S.map (t.mapAlgebraMap K))) ((r.app S).map (t.map σ)) =
      L.truncatedIndex t S n := by
  have lax := coe_le_coe.2 ((L.reductionAlong n above).map_app_le t S)
  rw [truncatedIndex, ← L.coe_map_reductionAlong n above, dist_comm]
  exact (Subquotient.dist_coe ..).symm.trans (dist_of_le lax)

end Scalars

/-- The reduction modulo `π ^ n`, `S ↦ Ŝ = lat S n` in `(o / π ^ n o) ^ ι`, a module over `O`. It
preserves dimensions. -/
noncomputable def reduction : M.Reduction (.id O) (P.adicQuotient O n) :=
  L.reductionAlong n rfl

/-- **Total weight of an image.** The total weight of `t Ŝ` for the adic filtration `Ξ` is the mean
of the jumps `j - n`, `j < n`, of `Ξ` times `dim (t S)`, plus the mean of the indices of `t` modulo
`π, …, π ^ n`. For the length of `t Ŝ` modulo `π ^ k` is `k dim (t S)` less the index. -/
theorem inner_indicator_map_reduction (t : Matrix κ ι O) (S : M.Sub ι) :
    ⟪indicator (((L.reduction n).app S).map t), P.adicFiltration O κ n⟫ =
      meanAdicJump n * dim (S.map (t.mapAlgebraMap K)) +
        (n : ℝ)⁻¹ * ∑ k ∈ .range n, L.truncatedIndex t S (n - k) := by
  -- The image is the lattice `X`, whose length modulo `π ^ k` counts the conditions `t x ≡ 0`.
  let X := (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ)
  have image : (((L.reduction n).app S).map t).1 = X :=
    L.coe_map_reductionAlong (σ := .id O) n rfl ..
  have length (j : Fin n) : relVal X (P.ball (n - j : ℕ) κ) =
      -((j - n) * dim (S.map (t.mapAlgebraMap K)) + L.truncatedIndex t S (n - j)) := by
    -- With `k = n - j ≤ n`, the sum of `X` and the ball of depth `k` is `t Ŝ + π ^ k o ^ κ`, so the
    -- length is that of `conditions_lattice`: `k dim (t S)` less the index modulo `π ^ k`.
    rw [relVal_eq_val_sup_sub, (L.isRay S).mapSup_sup_ball _ isRay_ball (Nat.sub_le ..),
      ← Sub.conditions, conditions_lattice]
    push_cast [j.2.le]
    ring
  calc
    _ = -((n : ℝ)⁻¹ * ∑ j : Fin n, relVal X (P.ball (n - j : ℕ) κ)) := by
        rw [inner_indicator_adicFiltration, image, Finset.sum_range]
    _ = _ := by
        -- Insert `length` and split the sum.
        simp only [length, Finset.sum_neg_distrib, mul_neg, neg_neg, Finset.sum_add_distrib,
          ← Finset.sum_mul, mul_add, meanAdicJump, mul_assoc, Finset.sum_range]

/-- Let `y` be a filtration by subspaces and `ŷ` its reduction modulo `π ^ n`, step by step. The
inner product of `ŷ` with the adic filtration `Ξ` is `meanAdicJump n = -(n + 1) / 2` times `y.mean`,
the sum of the jumps of `y` weighted by the dimensions of the graded pieces. Analogy:
`E (X Y) = E X * E Y` for independent random variables. -/
theorem inner_map_adicFiltration (y : RealFiltration (M.Sub ι)) :
    ⟪y.map (L.reduction n).subspaceHom, P.adicFiltration O ι n⟫ = meanAdicJump n * y.mean := by
  -- The identity matrix has no index, so the total weight of `Ŝ` is proportional to `dim S`.
  -- Integrate this over the steps `S` of `y`.
  classical
  have index (S k) : L.truncatedIndex (1 : Matrix ι ι O) S k = 0 := by
    simp [truncatedIndex, ((L.isRay S).mem_Icc k).1]
  have weight (S : M.Sub ι) : ⟪indicator ((L.reduction n).subspaceHom S),
      P.adicFiltration O ι n⟫ = meanAdicJump n * val S := by
    simpa [index] using! L.inner_indicator_map_reduction n (1 : Matrix ι ι O) S
  simp only [inner_eq_lovasz (y.map _), lovasz_map, weight, lovasz_const_mul, mean]

end IntegralStructure

end PlaceModule

end

/- Original module New.Foundations.Place.Pairing -/
@[expose] public section

/-!
# The pairing of two filtrations at a place

This is the main file of the folder (*Basics* of the overview). It defines the local term `b (y, x)`
at one place of a height pairing of two filtrations. The model: `K` is a discretely valued field
with ring `o` and uniformiser `π`, and `x` has the steps `x_a ⊆ K ^ ι`. If a basis `e_i` of `o ^ ι`
is adapted to `x`, with integer jumps `a_i`, the *Rees lattice* is
`E = ⨁ π ^ (-a_i) o e_i = ∑_k π ^ (-k) (x_k ∩ o ^ ι)`. The *degree change* of a subspace `S` is the
length `val (S ∩ E) - val (S ∩ o ^ ι)`, and `b (y, x)` integrates it over the steps of `y`. In the
file only the lattices `lat S n` of an `IntegralStructure` exist, so `b` is a limit of inner
products modulo `π ^ n` (`pairing`). Hats are reductions modulo `π ^ n`, bars modulo `π`.

Main results: `b (y, x) ≤ ⟪ȳ, x̄⟫` (`pairing_le_inner_reduction`; step 6,
`Lift.FiltrationCone.LocalPairing`); and the local term of the slope inequality of step 4
(`pair_indicator_add_index_le`), which imitates `(S ∩ E) + (T ∩ E) ⊆ (S + T) ∩ E`. In the simplest
case, with `χ` the degree change, it reads `χ S + χ T ≤ χ (S ∩ T) + χ (S + T) + i`, where `i` is the
length of `lat (S + T) / (lat S + lat T)`. Step 4 sums this over the primes with the weights `log N𝔭
/ [K : ℚ]`; the indices are part of the degree there, and the sum is the finite part of
`AdelicModel.slope_inequality`. The theorem is for a filtration `x` of a rank module `W`, taken in
each coordinate of `W ^ ι`, and allows a matrix that maps one such Rees lattice into another
(`reesHom`). The indices are assumed to be finite, as they are in the model. In finite rank the part
that does not involve the index is known (Cornut 2018, 5.2.12–14).
-/

open Filter Topology Set MeasureTheory MetricLattice CatZeroCone RealFiltration
  ValuedModule RankModule FiltrationPairing
open scoped NNReal RealInnerProductSpace

namespace PlaceModule.IntegralStructure

variable {O K R ι κ : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
    [Fintype ι] [Fintype κ]
  {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M)
  (y x : RealFiltration (M.Sub ι))

/-! ### The pairing modulo `π ^ n` -/

section Level

/-- The *Rees filtration* of a filtration `x` records its Rees lattice
`E = ∑_k π ^ (-k) (x_k ∩ o ^ ι)` modulo `π ^ n`. It is a filtration of `(o / π ^ n o) ^ ι`: in the
model of a valued field its step at an integer `a` is the image of `π ^ (n + a) E ∩ o ^ ι`. It is
defined as the sum `Ξ ∔ x̂` of the adic filtration `Ξ` (images of the `π ^ k o ^ ι`) and the
reduction `x̂` (images of the `x_k ∩ o ^ ι`, given by `L.lattice`). The sum adds jumps, so its step
at `a` contains all `Ξ_k ∩ x̂_(a - k)`. In rank one, if `x` has the jump `c`, then `E = π ^ (-c) o`,
and `Ξ ∔ x̂` is `Ξ` with all jumps raised by `c`. Example: `n = 2`, and `x` has the jump `1` on the
line through `e₁` and `0` on the quotient of `K ^ 2`. Then `E = π⁻¹ o e₁ + o e₂`. The steps of `Ξ`
at `-2, -1, 0` are the images of `o ^ 2`, `π o ^ 2`, `0`, and those of `Ξ ∔ x̂` at `-2, -1, 0, 1`
are the images of `o ^ 2`, `o e₁ + π o e₂`, `π o e₁`, `0`. -/
noncomputable def reesFiltration (n : ℕ) [NeZero n] :
    RealFiltration ((P.adicQuotient O n).Sub ι) :=
  P.adicFiltration O ι n ∔ x.map (L.reduction n).subspaceHom

/-- The Rees filtration of `x + c` is that of `x`, with all jumps raised by `c`. -/
theorem reesFiltration_shift (c : ℝ) (n : ℕ) [NeZero n] :
    L.reesFiltration (x.shift c) n = (L.reesFiltration x n).shift c := by
  rw [reesFiltration, map_shift, coneAdd_shift, reesFiltration]

/-! Below, a ring `k` acts on `o / π o` through `ℓ`, and `σ a` acts like `a ∈ O` (`above`). The
notation `red` is the reduction `y ↦ ȳ` of filtrations modulo `π`, `gr` the passage to the graded
module, and `directSum` a sum of `n` filtrations, with dimensions divided by `n`. -/

variable (n : ℕ+) {k : Type} [CommRing k] {σ : O →+* k}
  {ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator} (above : ℓ.comp σ = algebraMap O _)

local notation "gr" => RealFiltration.map (graded O ι ℓ n)
local notation "red" => RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))
local notation "Ξ" => adicFiltration O ι P n
local notation "directSum" u => rescale n (Filtration.pi (J := Fin n) (Equiv.refl _) u)

/-- The graded module of a reduced filtration is the direct sum of `n` copies of the filtration
reduced modulo `π`, since all layers of thickness one of a ray agree. -/
theorem map_graded : gr (y.map (L.reduction n).subspaceHom) = directSum fun _ => red y :=
  RealFiltration.ext fun _ => congrArg (Sub.pi _) <| funext fun j =>
    Subtype.ext ((L.isRay _).layer_eq j.2)

/-- **The pairing modulo `π ^ n` is bounded by the reductions modulo `π`**:
`⟪ŷ, Ξ ∔ x̂⟫ - ⟪ŷ, Ξ⟫ ≤ ⟪ȳ, x̄⟫`. Hats are reductions modulo `π ^ n`, and bars are reductions modulo
`π`, over any ring that acts on `o / π o`. The filtration `Ξ ∔ x̂` (`reesFiltration`) adds the
jumps of `x̂` to those of the adic filtration `Ξ`. The limit `n → ∞` is
`pairing_le_inner_reduction`. -/
theorem inner_reesFiltration_sub_le : letI y' := y.map (L.reduction n).subspaceHom
    ⟪y', L.reesFiltration x n⟫ - ⟪y', Ξ⟫ ≤ ⟪red y, red x⟫ := by
  -- Pass to the graded module, which can only raise inner products. There the bound is an
  -- equality: on the summand of order `j` the filtration `Ξ` is the constant `j - n`, and adding
  -- it translates.
  let f := (L.reduction n).subspaceHom (ι := ι)
  have contracts := isNormPreservingContraction_map (graded O ι ℓ n)
  have graded_inner (v w) := calc ⟪gr (map f v), gr Ξ ∔ gr (map f w)⟫
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, ⟪red v, const (j - n) ∔ red w⟫ := by
        rw [L.map_graded v n above, L.map_graded w n above, map_graded_adicFiltration,
          ← rescale_coneAdd, ← Filtration.pi_coneAdd, inner_rescale, Filtration.inner_pi]
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, (⟪red v, red w⟫ + (j - n) * v.mean) := by
        simp only [coneAdd_comm (const _), coneAdd_const, inner_shift, mean_map]
    _ = ⟪red v, red w⟫ + ⟪v.map f, Ξ⟫ := by
        simp [f, inner_map_adicFiltration, meanAdicJump, Finset.sum_add_distrib, ← Finset.sum_mul,
          mul_add, mul_assoc]
  -- The case `w = 0`: the product of `Ξ` with `x̂` is preserved, and hence their sum.
  have preserved : ⟪gr Ξ, gr (x.map f)⟫ ≤ ⟪Ξ, x.map f⟫ := by
    simpa [RealFiltration.map_zero, coneAdd_zero, inner_comm] using (graded_inner x 0).le
  refine sub_le_iff_le_add.2 <| calc ⟪y.map f, Ξ ∔ x.map f⟫
    _ ≤ ⟪gr (y.map f), gr (Ξ ∔ x.map f)⟫ := contracts.inner_le_inner_map ..
    _ = ⟪red y, red x⟫ + ⟪y.map f, Ξ⟫ := by
        rw [contracts.map_coneAdd_of_inner_le preserved, graded_inner]

end Level

/-! ### The limit -/

/-- **The pairing at a place** of two filtrations `y`, `x` by subspaces: `b (y, x)` is the limit of
`⟪ŷ, Ξ ∔ x̂⟫ - ⟪ŷ, Ξ⟫` as `n → ∞`. Here hats are reductions modulo `π ^ n`, `Ξ` is the adic
filtration, and `Ξ ∔ x̂` records the Rees lattice `E` of `x`. The terms are bounded by `‖x‖ ‖y‖`, so
a limit along an ultrafilter exists. The pairing has the factor `ν = 1`: it counts lengths.

In the model, let `x` have integer jumps in `[0, r]` and `y = 1_S`. The term is the sum over `c ≥ 1`
of `1 / n` times the difference of the lengths of the parts of `Ŝ` in the steps `c - n` of `Ξ ∔ x̂`
and of `Ξ`. For `r ≤ c ≤ n` this difference is the length of `(S ∩ π ^ c E) / (S ∩ π ^ c o ^ ι)`,
which does not depend on `c`, and the other `c` contribute `O(1 / n)`. So
`b (1_S, x) = val (S ∩ E) - val (S ∩ o ^ ι)`; for example `b (1_S, 1_T) = dim (S̄ ∩ T̄)`. -/
noncomputable def pairing : FiltrationPairing (M.Sub ι) 1 :=
  .ofTower (L.reduction · |>.subspaceHom) (P.adicFiltration O ι ·)

variable {x}

/-- **The pairing is bounded by the reductions.** One has `b (y, x) ≤ ⟪ȳ, x̄⟫` for the reductions
modulo `π`, over any ring `k` that acts on `o / π o` through a map `ℓ` such that `σ a` acts like
`a ∈ O` (`above`). With `⟪y, x⟫ ≤ b (y, x)` this confines the pairing between two inner products. -/
theorem pairing_le_inner_reduction {k : Type} [CommRing k] {σ : O →+* k} {ℓ : k →+* _}
    (above : ℓ.comp σ = _)
    (y x : RealFiltration (M.Sub ι)) : letI r := (L.reductionAlong 1 above).subspaceHom
    L.pairing.pair y x ≤ ⟪y.map r, x.map r⟫ :=
  le_of_tendsto' (tendsto_ofTower ..) fun _ => L.inner_reesFiltration_sub_le y x _ above

/-- The pairing at a place of two filtrations `y`, `x` of the space itself (`ι = Unit`) does not
change when both are moved by a map `φ` on subspaces, if the integral structure `L` turns `φ` into a
symmetry `g` of the place module: `lat (φ S) n = g (lat S n)`. -/
theorem pairing_action {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) (y x : M.Filtration) :
    L.pairing.pair (y.map φ.subspaceHom) (x.map φ.subspaceHom) = L.pairing.pair y x := by
  -- The terms `⟪ŷ, Ξ ∔ x̂⟫ - ⟪ŷ, Ξ⟫` of the two limits agree: modulo `π ^ n`, `g` acts by a map
  -- `f` that preserves sums, inner products and `Ξ`.
  refine tendsto_nhds_unique ((tendsto_ofTower ..).congr fun n => ?_) (tendsto_ofTower ..)
  let ψ : (P.adicQuotient O n).Hom (P.adicQuotient O n) := P.quotientAction _ g
  let f := ψ.subspaceHom (ι := Unit)
  have fixed : (P.adicFiltration O Unit n).map f = P.adicFiltration O Unit n :=
    -- The steps are balls.
    RealFiltration.ext fun _ => Subtype.ext (app_ball ..)
  have commutes : (L.reduction n).IsEquivariant φ ψ :=
    isEquivariant_reductionAlong n rfl equivariant
  have embeds := isConeEmbedding_map f ψ.app_inf
  simp only [f, Reduction.map_action _ commutes, ← embeds.map_inner (y.map _), embeds.map_coneAdd,
    fixed]

/-! ### Matrices that map one Rees lattice into another

A filtration `x` of `W` has a Rees lattice `E` in `W`, and so the lattice `E ^ ι` in each `W ^ ι`.
The matrices that map one such lattice into another form a module (`reesHom`). Membership in it is
the hypothesis of `pair_indicator_add_index_le`, and so of the slope inequality of step 4. For
example a scalar of order one maps `E` into `π E`, the Rees lattice of `x - 1`
(`smul_mem_reesHom`). -/

/-- The matrices `t` over `O` with `t (S ∩ E ^ ι) ≤ F ^ κ`, where `S` is a subspace of `W ^ ι`,
`E = ∑_k π ^ (-k) (x_k ∩ o)` is the Rees lattice of the filtration `x` of `W` and `F` is that of
`z`. Modulo `π ^ n` the lattices `E ^ ι` and `F ^ κ` are recorded by their Rees
filtrations (`reesFiltration`). So this asks, for all `n ≥ 1` and on the reduction of `S`, that `t`
map each step of the first filtration into the same step of the second. For example every matrix
does so if `x = z` (`mem_reesHom_self`). In the model this condition implies the inclusion, and for
`S = W ^ ι` and integer jumps it is equivalent to it. For other `S` it can be stronger, as small `n`
count too. -/
noncomputable def reesHom (S : M.Sub ι) (x z : M.Filtration) : Submodule O (Matrix κ ι O) :=
  ⨅ (n : ℕ+) (a : ℝ), ((L.reduction n).app S ⊓ (L.reesFiltration (x.pow ι) n).step a).hom
    ((L.reesFiltration (z.pow κ) n).step a)

section ReesHom

variable {t : Matrix κ ι O} {S : M.Sub ι} {x z : M.Filtration}

/-- The condition on vectors: if `v` lies in the reduction of `S` and in the step `a` for `x`, then
`t v` lies in the step `a` for `z`. -/
theorem mem_reesHom : t ∈ L.reesHom S x z ↔ ∀ (n : ℕ+) a, ∀ v ∈ (L.reduction n).app S,
    v ∈ (L.reesFiltration (x.pow ι) n).step a →
      t.onTuples v ∈ (L.reesFiltration (z.pow κ) n).step a := by
  simp [reesHom, Sub.mem_hom]

/-- Every matrix over `O` maps `E ^ ι` into `E ^ κ`, for the Rees lattice `E` of a filtration. -/
theorem mem_reesHom_self : t ∈ L.reesHom S x x := L.mem_reesHom.2 fun n a v _ => by
  have power (ι) [Fintype ι] : L.reesFiltration (x.pow ι) n =
      Filtration.pow (L.reesFiltration x n) ι := by
    rw [reesFiltration, adicFiltration_eq_pow, Reduction.map_pow, ← Filtration.pi_coneAdd]
    rfl
  -- The steps are powers `U ^ ι`, `U ^ κ` of one submodule, which every matrix respects.
  rw [power, power]
  exact Sub.mem_hom.1 (Sub.mem_pow_hom_pow ..) v

/-- Let `E`, `F` be Rees lattices, and let the matrix `i` have a left inverse `g` over `O`, so that
`i S ∩ E ^ μ = i (S ∩ E ^ ι)`. If `r i` maps `S ∩ E ^ ι` into `F ^ κ`, then `r` maps `i S ∩ E ^ μ`
into `F ^ κ`. -/
theorem mem_reesHom_map_of_mul_eq_one {μ : Type} [Fintype μ] [DecidableEq ι] {r : Matrix κ μ O}
    {i : Matrix μ ι O} {g : Matrix ι μ O} (inverse : g * i = 1) (maps : r * i ∈ L.reesHom S x z) :
    r ∈ L.reesHom (S.map (i.mapAlgebraMap K)) x z := L.mem_reesHom.2 fun n a v hv depth => by
  -- A matrix `u` maps `i S` onto `u i S`, so it takes `v` into the reduction of `u i S`.
  have reduces {ρ} [Fintype ρ] (u : Matrix ρ μ O) :
      u.onTuples v ∈ (L.reduction n).app (S.map ((u * i).mapAlgebraMap K)) := by
    simpa [← Sub.map_map] using! (L.reduction n).map_app_le u _ (Sub.mem_map.2 ⟨v, hv, rfl⟩)
  -- For `u = g` this is the reduction of `S`, and for `u = r - r i g` it is zero, as `u i = 0`.
  have back : g.onTuples v ∈ (L.reduction n).app S := by simpa [inverse] using reduces g
  have same : r.onTuples v = (r * i * g).onTuples v := by
    simpa [Matrix.sub_mul, Matrix.mul_assoc, inverse, sub_eq_zero] using reduces (r - r * i * g)
  rw [same, Matrix.onTuples_mul]
  exact L.mem_reesHom.1 maps n a _ back (L.mem_reesHom.1 L.mem_reesHom_self n a v hv depth)

/-- A scalar factor `a` that kills `o / π ^ e o` makes the values divisible by `π ^ e`. Let `E`, `F`
be the Rees lattices of `x`, `z` and let `t (S ∩ E ^ ι) ≤ F ^ κ`. Then `a t` has its values in
`π ^ e F`, the Rees lattice of `z - e`. -/
theorem smul_mem_reesHom (maps : t ∈ L.reesHom S x z) {a : O} {e : ℕ}
    (mem : algebraMap O R a ∈ (P.ballInterval e).annihilator) :
    a • t ∈ L.reesHom S x (z.shift (-e)) := L.mem_reesHom.2 fun n c v hv depth => by
  -- The scalar raises the adic filtration `Ξ` by `e` and keeps the steps of the reduction `w` of
  -- `z ^ κ`. So it maps the steps of `Ξ ∔ w` into those of `(Ξ - e) ∔ w = (Ξ ∔ w) - e`.
  classical
  let Ξ := P.adicFiltration O κ n
  let w := (z.pow κ).map (L.reduction n).subspaceHom
  have raises (b : ℝ) : (Ξ.step b).map (a • 1) ≤ (Ξ.shift (-e)).step b := by
    simpa [step_shift] using map_step_adicFiltration_le n mem b
  have keeps (b : ℝ) : (w.step b).map (a • 1) ≤ w.step b :=
    Sub.map_le_iff_mem_hom.2 (Submodule.smul_mem _ a ((P.adicQuotient O n).one_mem _))
  have scalar : ((Ξ ∔ w).step c).map (a • 1) ≤ (Ξ.shift (-e) ∔ w).step c :=
    map_step_coneAdd_le (fun _ _ => (Sub.gc_map_comap _).l_sup) raises keeps c
  rw [Filtration.shift_pow, reesFiltration_shift, reesFiltration, ← shift_coneAdd]
  exact scalar (Sub.mem_map.2 ⟨_, L.mem_reesHom.1 maps n c v hv depth, by simp⟩)

/-- Let `x` be a filtration of `W` and `α, e ≥ 0`, `c` real; `α x` is `x` with its jumps multiplied
by `α`, and `E` is its Rees lattice. A row `t` over `O` that maps `S` into the step at `c` of `e x`
maps `S ∩ E ^ ι` into the Rees lattice `F` of `(α + e) x` with all jumps lowered by `c`, in the
sense of `reesHom`. For an integer `c`, `F` plays `π ^ c` times the Rees lattice of `(α + e) x`. -/
theorem mem_reesHom_of_map_le {t : Matrix Unit ι O} {α e : ℝ≥0} {c : ℝ}
    (le : S.map (t.mapAlgebraMap K) ≤ (e • x).step c) :
    t ∈ L.reesHom S (α • x) (((α + e) • x).shift (-c)) :=
    L.mem_reesHom.2 fun n a v hv depth => by
  -- Modulo `π ^ n` let `Ξ` record `E`, and let `w` be the reduction of `e x`. The values lie in a
  -- step of each. Jumps add in `Ξ ∔ w`, which records the lattice of `(α + e) x`.
  let Ξ := L.reesFiltration (α • x) n
  let w := (e • x).map (L.reduction n).subspaceHom
  have reduced : t.onTuples v ∈ w.step c :=
    Sub.mem_hom.1 ((L.reduction n).isLax.mem_hom t (Sub.map_le_iff_mem_hom.1 le)) v hv
  have keeps : t.onTuples v ∈ Ξ.step a := by
    simpa only [Filtration.pow_unit] using
      L.mem_reesHom.1 (L.mem_reesHom_self (t := t)) n a v hv depth
  have target : L.reesFiltration ((α + e) • x) n = Ξ ∔ w := by
    simp [Ξ, w, reesFiltration, RealFiltration.map_smul, coneAdd_smul_coneAdd_smul]
  rw [Filtration.pow_unit, reesFiltration_shift, target, step_shift, sub_neg_eq_add]
  exact step_inf_step_le_step_coneAdd Ξ w a c (Sub.mem_inf.2 ⟨keeps, reduced⟩)

end ReesHom

/-! ### Degree change plus index

This section proves `pair_indicator_add_index_le`; `p` and `q` are matrices. Call `⟪1_X, w⟫` the
*total weight* of a submodule `X` for a filtration `w`. Modulo `π ^ n` the total weights for a Rees
lattice are supermodular (`inner_indicator_supermodular`). For the image `p Â` of a reduction it is
the degree change of `S = p A`, plus the index of `p` on `A`, plus `-(n + 1) / 2 * dim S`, up to
`o(1)` (`tendsto_pair_indicator_add_index`). In the inequality the dimensions cancel. -/

section Index

/-! The local notation `I[p, A, n]` is `p Â`, the image under the matrix `p` of the reduction of `A`
modulo `π ^ n`, and `w[X, n]` is the total weight of `X` for the adic filtration `Ξ`. In the
comments `c = -(n + 1) / 2` is the mean of the jumps of `Ξ` (`meanAdicJump`). -/

local notation "I[" p ", " A ", " n "]" => Sub.map p (Reduction.app (reduction L n) A)
local notation "w[" X ", " n "]" => ⟪RealFiltration.indicator X, adicFiltration O _ P n⟫

section Image

variable {p : Matrix κ ι O} {A : M.Sub ι} (bounded : L.HasFiniteIndex p A)
include bounded

local notation "S" => Sub.map (Matrix.mapAlgebraMap K p) A

/-- **The index as a limit of total weights.** Let the index of `p` on `A` (`index`, the length of
the integral points of `S = p A` modulo the images of those of `A`) be finite. The total weight of
`p Â` for the adic filtration exceeds `c dim S`, that of `Ŝ`, and the difference tends to the
index, along the ultrafilter. -/
theorem tendsto_index : Tendsto (fun n : ℕ+ => w[I[p, A, n], n] - meanAdicJump n * dim S)
    (hyperfilter ℕ+) (𝓝 (L.index p A)) := by
  -- The number is the mean of the indices `i k` modulo `π ^ (k + 1)`, `k < n`, which increase to
  -- the index. So it is a Cesàro mean, with the same limit.
  let i (k) := L.truncatedIndex p A (k + 1)
  have limit : Tendsto i atTop (𝓝 (L.index p A)) :=
    (tendsto_atTop_ciSup (L.truncatedIndex_mono p A) bounded).comp (tendsto_add_atTop_nat 1)
  refine (limit.cesaro.comp PNat.tendsto_hyperfilter_atTop).congr fun n => ?_
  rw [inner_indicator_map_reduction, add_sub_cancel_left, Function.comp, ← Finset.sum_range_reflect]
  exact congrArg _ (Finset.sum_congr rfl fun k mem => congrArg (L.truncatedIndex p A) (by grind))

/-- The image `p Â` is within `index / n` of the reduction of `S = p A`, if the index is finite. -/
theorem mul_dist_le_index (n : ℕ+) : n * dist ((L.reduction n).app S) I[p, A, n] ≤ L.index p A :=
  (L.mul_dist_map_eq_truncatedIndex (σ := .id O) n rfl p A).trans_le (le_ciSup bounded _)

/-- **Degree change plus index as a limit.** Let the index of `p` on `A` be finite, and let `Â` be
the reduction of `A` modulo `π ^ n`. Let `Ξ` be the adic filtration and `E = Ξ ∔ x̂`. Then, along
the ultrafilter `hyperfilter ℕ+`, `⟪1_(p Â), E⟫ - c dim S` tends to the degree change of `S = p A`
plus the index. -/
theorem tendsto_pair_indicator_add_index (x) :
    Tendsto
      (fun n : ℕ+ => ⟪indicator I[p, A, n], L.reesFiltration x n⟫ - meanAdicJump n * dim S)
      (hyperfilter ℕ+) (𝓝 (L.pairing.pair (indicator S) x + L.index p A)) := by
  -- Take off and add the total weight of `p Â` for `Ξ`.
  refine .congr (fun n => sub_add_sub_cancel _ w[I[p, A, n], n] _) ?_
  exact (tendsto_ofTower_indicator x _ (L.mul_dist_le_index bounded)).add
    (L.tendsto_index bounded)

end Image

/-- **Degree change plus index is supermodular.** Let `E` be the Rees lattice of a filtration `x` of
`W`, taken in each coordinate. For a subspace presented as an image `S = p A`, let `j p A x` be the
degree change of `S` for `E` plus the index of `p` on `A`; in the model this is the length of
`S ∩ E` relative to `p (lat A)`. Let `T = q B`, and let `t` map `S ∩ E` into the Rees lattice of
`z`, in the sense of `reesHom`.
Then `j S + j T ≤ j (S ∩ t⁻¹ T) + j (t S + T)`, for `x` in the source of `t` and `z` in its
target, if the four indices are finite. The last two subspaces are presented as `t S + T = r D` and
`S ∩ t⁻¹ T = (p, 0) Z`, where `r = (t p, q)`, `D = A ⊕ B` and `Z = D ∩ ker r`.

For `p = q = t = 1` and `z = x`, with `χ` the degree change, it reads
`χ S + χ T ≤ χ (S ∩ T) + χ (S + T) + i`, where `i` is the length of `lat (S + T) / (lat S + lat T)`.
The index is needed: for distinct lines `S`, `T` of a plane that agree modulo `π`, and `x = 1_S`,
this is `1 + 1 ≤ 0 + 1 + i`. Step 4 computes an analogue of the Arakelov degree of a subspace from
a presentation, and this is the term of one prime in its slope inequality
(`Model.Adelic.Degree.SlopeInequality`). -/
theorem pair_indicator_add_index_le {μ ν : Type} [Fintype μ] [Fintype ν] {p : Matrix ι μ O} {A}
    {q : Matrix κ ν O} {B} {t : Matrix κ ι O} {x z : M.Filtration} :
    let j {ι μ : Type} [Fintype ι] [Fintype μ] (p : Matrix ι μ O) (A : M.Sub μ)
        (x : M.Filtration) :=
      L.pairing.pair (indicator (A.map (p.mapAlgebraMap K))) (x.pow ι) + L.index p A
    let r := (t * p).fromCols q
    let D := A.directSum B
    let Z := D.infKer (r.mapAlgebraMap K)
    t ∈ L.reesHom (A.map (p.mapAlgebraMap K)) x z → L.HasFiniteIndex p A → L.HasFiniteIndex q B →
      L.HasFiniteIndex (p.fromCols 0) Z → L.HasFiniteIndex r D →
    j p A x + j q B z ≤ j (p.fromCols 0) Z x + j r D z := by
  -- Modulo `π ^ n` let `X`, `Y` be the images of the reductions of `A`, `B`. That of `D` is
  -- `t X + Y`, and `X ∩ t⁻¹ Y` is the image `C` of the solutions `N` of `r x = 0`.
  intro j r D Z maps hA hB hZ hD
  set u := p.fromCols (0 : Matrix ι ν O) with u_eq
  let N (n : ℕ+) := ((L.reduction n).app D).infKer r
  let C (n : ℕ+) := (N n).map u
  let E (n : ℕ+) := L.reesFiltration (x.pow ι) n
  let F (n : ℕ+) := L.reesFiltration (z.pow κ) n
  have supermodular (n : ℕ+) : ⟪indicator I[p, A, n], E n⟫ + ⟪indicator I[q, B, n], F n⟫ ≤
      ⟪indicator (C n), E n⟫ + ⟪indicator I[r, D, n], F n⟫ := by
    have sum : (L.reduction n).app D = ((L.reduction n).app A).directSum ((L.reduction n).app B) :=
      (L.reduction n).isLax.map_directSum A B
    have meet : C n = I[p, A, n].infComap t I[q, B, n] := by
      simp only [C, N, sum, r, u_eq, Sub.map_infKer_directSum]
    have join : I[r, D, n] = I[p, A, n].mapSup t I[q, B, n] := by
      simp only [sum, r, Sub.map_directSum_mul_fromCols]
    -- The image `X` lies in the reduction of `p A`, on which `t` maps steps of `E` into steps of
    -- `F`.
    have inside : I[p, A, n] ≤ (L.reduction n).app (A.map (p.mapAlgebraMap K)) :=
      (L.reduction n).map_app_le p A
    simp only [reesHom, Submodule.mem_iInf] at maps
    have steps (a) : t ∈ (I[p, A, n] ⊓ (E n).step a).hom ((F n).step a) :=
      Sub.hom_mono (inf_le_inf_right _ inside) le_rfl (maps n a)
    rw [meet, join]
    exact inner_indicator_supermodular steps _
  -- The solutions `N` contain the reduction of `Z`, so `C` has the smaller total weight.
  have antitone (n : ℕ+) : w[C n, n] ≤ w[I[u, Z, n], n] :=
    antitone_inner_indicator_adicFiltration (Sub.map_mono u ((L.reduction n).app_infKer_le r D))
  -- By rank–nullity they exceed it by what the image `r D̂` lacks in the reduction of `r D`.
  have excess (n : ℕ+) := calc n * dist I[u, Z, n] (C n)
    _ ≤ n * dist ((L.reduction n).app Z) (N n) := by grw [RankModule.dist_map_le]
    _ = n * dist ((L.reduction n).app (D.map (r.mapAlgebraMap K))) I[r, D, n] :=
        congrArg _ <| by
          simpa only [Reduction.app_bot] using! (L.reduction n).dist_app_infComap D r ⊥
    _ ≤ L.index r D := L.mul_dist_le_index hD n
  -- So the `C n` are within `O(1 / n)` of the reductions of `U = u Z`, and give its degree change.
  let U := Z.map (u.mapAlgebraMap K)
  have near (n : ℕ+) : n * dist ((L.reduction n).app U) (C n) ≤ L.index u Z + L.index r D := by
    grw [dist_triangle _ I[u, Z, n], mul_add, L.mul_dist_le_index hZ n, excess n]
  have cut : Tendsto (fun n => ⟪indicator (C n), E n⟫ - w[C n, n]) (hyperfilter ℕ+)
      (𝓝 (L.pairing.pair (indicator U) (x.pow ι))) := tendsto_ofTower_indicator _ _ near
  -- The dimension formula for `S = p A` and `T = q B`, with `U = S ∩ t⁻¹ T` and
  -- `V = r D = t S + T`.
  let S := A.map (p.mapAlgebraMap K)
  let T := B.map (q.mapAlgebraMap K)
  let V := D.map (r.mapAlgebraMap K)
  have meet : U = S.infComap (t.mapAlgebraMap K) T := by
    simp [S, T, U, Z, D, r, u_eq, Matrix.fromCols_map, Sub.map_infKer_directSum]
  have join : V = S.mapSup (t.mapAlgebraMap K) T := by
    simp [S, T, V, D, r, Matrix.fromCols_map, Sub.map_directSum_mul_fromCols]
  have rank : dim V + dim U = dim S + dim T := by rw [meet, join, val_mapSup_add_val_infComap]
  -- Both sides are limits. Compare the `n`-th terms, in which the dimensions cancel.
  have left : Tendsto (fun n : ℕ+ => (⟪indicator I[p, A, n], E n⟫ - meanAdicJump n * dim S) +
      (⟪indicator I[q, B, n], F n⟫ - meanAdicJump n * dim T))
      (hyperfilter ℕ+) (𝓝 (j p A x + j q B z)) :=
    (L.tendsto_pair_indicator_add_index hA _).add (L.tendsto_pair_indicator_add_index hB _)
  have right : Tendsto (fun n : ℕ+ =>
      (⟪indicator (C n), E n⟫ - w[C n, n] + (w[I[u, Z, n], n] - meanAdicJump n * dim U)) +
      (⟪indicator I[r, D, n], F n⟫ - meanAdicJump n * dim V))
      (hyperfilter ℕ+) (𝓝 (j u Z x + j r D z)) :=
    (cut.add (L.tendsto_index hZ)).add (L.tendsto_pair_indicator_add_index hD _)
  refine le_of_tendsto_of_tendsto' left right fun n => ?_
  linear_combination supermodular n + antitone n + meanAdicJump n * rank

end Index

end PlaceModule.IntegralStructure


end

/- Original module Lib.Combinatorics.CardBound -/
@[expose] public section

/-!
# Bounds on the size of finite sets

This file collects elementary counting lemmas that are used throughout the development. The
predicate `Set.CardLE s x` says that the set `s` is finite and has at most `x` elements, for a real
number `x`. Such bounds add under unions and multiply under products, covers and fibrations
(`CardLE.union`, `CardLE.pi`, `CardLE.of_cover`, `CardLE.of_fibers`). A set that injects into the
bounded integer vectors is small (`InjOn.exists_finset_card_le_of_abs_le`).

There are two further counts. The integer points of a triangle are counted row by row
(`Int.abs_ncard_triangle_sub_le`). The real numbers of bounded logarithm fall into a bounded number
of classes of small relative diameter (`Real.exists_classes_mul_abs_sub_le`). The file ends with
three forms of the pigeonhole principle.
-/

namespace Set

variable {α β : Type*} {s t : Set α} {x y : ℝ}

/-- The set `s` is finite and has at most `x` elements. The bound `x` is a real number, so that it
can be combined with analytic estimates. -/
def CardLE (s : Set α) (x : ℝ) : Prop := s.Finite ∧ (s.ncard : ℝ) ≤ x

theorem cardLE_natCast_iff {n : ℕ} : s.CardLE n ↔ s.encard ≤ n := by
  rw [CardLE, Nat.cast_le, encard_le_coe_iff_finite_ncard_le]

/-- A bound passes to subsets and may be increased. -/
theorem CardLE.mono (h : t.CardLE x) (hst : s ⊆ t) (hxy : x ≤ y) : s.CardLE y :=
  ⟨h.1.subset hst, by grw [ncard_le_ncard hst h.1, h.2, hxy]⟩

/-- A union of sets with at most `x` and `y` elements has at most `x + y` elements. -/
theorem CardLE.union (hs : s.CardLE x) (ht : t.CardLE y) : (s ∪ t).CardLE (x + y) :=
  ⟨hs.1.union ht.1, by grw [ncard_union_le, Nat.cast_add, hs.2, ht.2]⟩

/-- A finite union of sets with at most `x i` elements has at most `∑ x i` elements. -/
theorem CardLE.biUnion {ι : Type*} (I : Finset ι) {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i ∈ I, (s i).CardLE (x i)) : (⋃ i ∈ I, s i).CardLE (∑ i ∈ I, x i) := by
  refine ⟨I.finite_toSet.biUnion fun i hi ↦ (h i hi).1, ?_⟩
  grw [I.set_ncard_biUnion_le, Nat.cast_sum]
  exact Finset.sum_le_sum fun i hi ↦ (h i hi).2

/-- An image of a set with at most `x` elements has at most `x` elements. -/
theorem CardLE.image (h : s.CardLE x) (f : α → β) : (f '' s).CardLE x :=
  ⟨h.1.image f, by grw [ncard_image_le h.1, h.2]⟩

/-- A set that injects into a set with at most `x` elements has at most `x` elements. -/
theorem CardLE.of_injOn {t : Set β} (h : t.CardLE x) {f : α → β} (maps : MapsTo f s t)
    (inj : InjOn f s) : s.CardLE x :=
  ⟨h.1.of_injOn maps inj, by grw [ncard_le_ncard_of_injOn f maps inj h.1, h.2]⟩

/-- A set covered by at most `x` sets with at most `y` elements each has at most `x * y`
elements. -/
theorem CardLE.of_cover {t : Set β} (h : t.CardLE x) {S : β → Set α} (hy : 0 ≤ y)
    (hS : ∀ b ∈ t, (S b).CardLE y) (cover : ∀ a ∈ s, ∃ b ∈ t, a ∈ S b) : s.CardLE (x * y) := by
  obtain ⟨T, rfl⟩ := h.1.exists_finset_coe
  exact (CardLE.biUnion T hS).mono (by simpa [subset_def]) (by grw [← h.2]; simp)

/-- If `s` maps to a set with at most `x` elements and each fibre has at most `y` elements, then `s`
has at most `x * y` elements. -/
theorem CardLE.of_fibers {t : Set β} (h : t.CardLE x) {f : α → β} (maps : MapsTo f s t)
    (hy : 0 ≤ y) (fiber : ∀ b ∈ t, {a ∈ s | f a = b}.CardLE y) : s.CardLE (x * y) :=
  h.of_cover hy fiber fun _ ha ↦ ⟨_, maps ha, ha, rfl⟩

/-- A finite product of sets with at most `x i` elements has at most `∏ x i` elements. -/
theorem CardLE.pi {ι : Type*} [Fintype ι] {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i, (s i).CardLE (x i)) : (univ.pi s).CardLE (∏ i, x i) := by
  refine ⟨Finite.pi fun i ↦ (h i).1, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi s), Nat.card_pi, Nat.cast_prod]
  gcongr with i
  exact (h i).2

/-- **Representatives.** If `f` maps `s` into a finite set `T`, then a subset of `s` with at most as
many elements as `T` contains a point of each fibre of `f` on `s`. -/
theorem MapsTo.exists_finset_representatives {f : α → β} {T : Finset β} (maps : MapsTo f s T) :
    ∃ S : Finset α, ↑S ⊆ s ∧ S.card ≤ T.card ∧ ∀ a ∈ s, ∃ b ∈ S, f b = f a := by
  obtain ⟨S, subset, bijective⟩ := s.exists_subset_bijOn f
  lift S to Finset α using T.finite_toSet.of_injOn (maps.mono_left subset) bijective.injOn
  exact ⟨S, subset, Finset.card_le_card_of_injOn f (maps.mono_left subset) bijective.injOn,
    fun a ha ↦ bijective.surjOn ⟨a, ha, rfl⟩⟩

/-- A finite nonempty set with at most `n` elements can be listed, with repetitions, in length
`n`. -/
theorem Finite.exists_range_eq (finite : s.Finite) (nonempty : s.Nonempty) {n : ℕ}
    (le : s.ncard ≤ n) : ∃ t : Fin n → α, range t = s := by
  have := finite.fintype
  obtain ⟨t, onto⟩ : ∃ t : Fin n → s, t.Surjective := Function.exists_surjective_iff.2
    ⟨⟨fun _ ↦ nonempty.to_subtype.some⟩, Function.Embedding.nonempty_of_card_le (by simpa)⟩
  exact ⟨(↑) ∘ t, by simp [onto.range_comp]⟩

/-! ### Integer points -/

/-- **Counting by bounded integer vectors.** If a set `s` injects into the integer vectors with `n`
entries, each at most `B` in absolute value, then it is a finite set with at most `(2 B + 1) ^ n`
elements. -/
theorem InjOn.exists_finset_card_le_of_abs_le {ι : Type*} [Fintype ι] {v : α → ι → ℤ} {B : ℕ}
    (inj : InjOn v s) (le : ∀ a ∈ s, ∀ i, |v a i| ≤ B) :
    ∃ S : Finset α, S = s ∧ S.card ≤ (2 * B + 1) ^ Fintype.card ι := by
  classical
  have box : MapsTo v s (Finset.Icc (-B : ι → ℤ) B) := by
    simpa [MapsTo, abs_le, Pi.le_def, forall_and] using le
  lift s to Finset α using (Finset.finite_toSet _).of_injOn box inj
  refine ⟨s, rfl, (Finset.card_le_card_of_injOn v box inj).trans_eq ?_⟩
  simp [Pi.card_Icc, show (B + 1 + B : ℤ).toNat = 2 * B + 1 by omega]

/-- The number of integers in a real interval differs from its length by at most one. -/
theorem _root_.Int.abs_card_Icc_ceil_floor_sub_le {a b : ℝ} (hab : a ≤ b) :
    |((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) - (b - a)| ≤ 1 := by
  have ceil_le : ⌈a⌉ ≤ ⌊b⌋ + 1 := (Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one b)
  have card_eq : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = ⌊b⌋ + 1 - ⌈a⌉ :=
    mod_cast Int.card_Icc_of_le _ _ ceil_le
  rw [card_eq, abs_le]
  constructor
  · linarith [Int.lt_floor_add_one b, Int.ceil_lt_add_one a]
  · linarith [Int.floor_le b, Int.le_ceil a]

/-- The triangle `0 ≤ y`, `β y ≤ x`, `x + r y ≤ (β + r) n` meets `n + 1` rows of integer points, in
segments of total length `(β + r) n (n + 1) / 2`. The number of its integer points differs from this
length by at most one for each row. -/
theorem _root_.Int.abs_ncard_triangle_sub_le {β r : ℝ} (pos : 0 < β + r) (n : ℕ) :
    |{(u, v) : ℤ × ℤ | (0 ≤ v ∧ β * v ≤ u) ∧ u + r * v ≤ (β + r) * n}.ncard -
      (β + r) / 2 * n * (n + 1)| ≤ n + 1 := by
  -- The row `v`, for `v = 0, …, n`, has the length `(β + r) (n - v)`. Add up the errors of the
  -- rows.
  let row (v : ℕ) : Finset ℤ := Finset.Icc ⌈β * v⌉ ⌊(β + r) * n - r * v⌋
  have error (v) (hv : v ∈ Finset.range (n + 1)) : |(row v).card - (β + r) * (n - v)| ≤ 1 := by
    have v_le : (v : ℝ) ≤ n := mod_cast Finset.mem_range_succ_iff.1 hv
    convert Int.abs_card_Icc_ceil_floor_sub_le (a := β * v) (b := (β + r) * n - r * v)
      (by nlinarith) using 3
    ring
  have lengths : ∑ v ∈ Finset.range (n + 1), (β + r) * (n - v) = (β + r) / 2 * n * (n + 1) := by
    -- The sum telescopes.
    convert Finset.sum_range_sub' (fun v : ℕ ↦ (β + r) / 2 * (n - v) * (n + 1 - v)) (n + 1)
      using 2 <;> push_cast <;> ring
  have count : |((Finset.range (n + 1)).sigma row).card - (β + r) / 2 * n * (n + 1)| ≤ n + 1 := by
    grw [Finset.card_sigma, Nat.cast_sum, ← lengths, ← Finset.sum_sub_distrib,
      Finset.abs_sum_le_sum_abs, Finset.sum_le_sum error]
    simp
  -- The rows make up the triangle.
  convert count using 4
  rw [← ncard_coe_finset, eq_comm]
  refine ncard_congr (fun x _ ↦ (x.2, x.1)) ?maps (by grind) ?onto
  case maps => simp [row, Int.ceil_le, Int.le_floor, le_sub_iff_add_le]
  case onto =>
    rintro ⟨u, v⟩ ⟨⟨v_nonneg, left⟩, right⟩
    lift v to ℕ using v_nonneg
    have v_le : (v : ℤ) ≤ (n : ℝ) := by nlinarith
    exact ⟨⟨v, u⟩, by simp_all [row, Int.ceil_le, Int.le_floor, le_sub_iff_add_le], rfl⟩

end Set

/-- Real numbers of bounded logarithm can be divided into few sets of nearly equal numbers. Let
`L ≥ 1` be the bound for the logarithm and `1 / P ≤ 1` the relative error allowed. There is a map
`f`, whose fibres are these sets, that takes at most `18 L P` values on the `r` with
`|log |r|| ≤ L`, and such that `f r = f s` implies `P |r - s| ≤ |r|`. The number `0` is among these
`r`, as `log 0 = 0`. -/
theorem Real.exists_classes_mul_abs_sub_le {P L : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) :
    ∃ f : ℝ → SignType × ℤ, (f '' {r | |log r| ≤ L}).CardLE (18 * L * P) ∧
      ∀ r s, f r = f s → P * |r - s| ≤ |r| := by
  -- The class of `r` is given by its sign and the integer part of `2 P log |r|`.
  refine ⟨fun r ↦ (SignType.sign r, ⌊2 * P * log r⌋), ?few, fun r s same ↦ ?close⟩
  case few =>
    let x := 2 * P * L
    have large : 2 ≤ x := by nlinarith
    let box : Finset (SignType × ℤ) := .univ ×ˢ .Icc ⌊-x⌋ ⌊x⌋
    have card_eq : (box.card : ℤ) = 3 * (⌊x⌋ + 1 - ⌊-x⌋) := by
      rw [Finset.card_product, Nat.cast_mul,
        Int.card_Icc_of_le _ _ (Int.le_add_one (Int.floor_mono (by linarith)))]
      rfl
    refine Set.CardLE.mono ⟨box.finite_toSet, le_rfl⟩ (Set.image_subset_iff.2 fun r hr ↦ ?_) ?_
    · have le : |2 * P * log r| ≤ x := by grw [abs_mul, abs_of_pos (by positivity), hr.out]
      simpa [box] using ⟨Int.floor_mono (neg_le_of_abs_le le), Int.floor_mono (le_of_abs_le le)⟩
    · rify at card_eq
      rw [Set.ncard_coe_finset, card_eq]
      linarith [Int.floor_le x, Int.lt_floor_add_one (-x)]
  case close =>
    -- We have `s = r exp t`, where `2 P |t| < 1`.
    obtain ⟨sign_eq, floor_eq⟩ := Prod.mk.inj same
    let t := log s - log r
    have close : 2 * P * |t| < 1 := by
      simpa [← mul_sub, abs_mul, abs_of_pos (one_pos.trans_le hP)] using
        Int.abs_sub_lt_one_of_floor_eq_floor floor_eq.symm
    have polar (x : ℝ) : SignType.sign x * exp (log x) = x := by
      obtain rfl | ne := eq_or_ne x 0 <;> simp [*, exp_log_eq_abs]
    have s_eq := calc s = SignType.sign r * exp (log r + t) := by simp [t, sign_eq, polar]
      _ = r * exp t := by rw [exp_add, ← mul_assoc, polar]
    calc P * |r - s| = P * |exp t - 1| * |r| := by
          rw [s_eq, abs_sub_comm, ← mul_sub_one, abs_mul]
          ring
      _ ≤ P * (2 * |t|) * |r| := by grw [abs_exp_sub_one_le (by nlinarith [abs_nonneg t])]
      _ ≤ |r| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-! ### The pigeonhole principle -/

/-- In characteristic zero, one of the numbers `0, …, |B|` lies outside the finite set `B`. -/
theorem Set.Finite.exists_natCast_notMem {R : Type*} [AddMonoidWithOne R] [CharZero R] {B : Set R}
    (hB : B.Finite) : ∃ n ≤ B.ncard, (n : R) ∉ B := by
  by_contra! mem
  exact Nat.not_succ_le_self _ <| Set.le_ncard_of_inj_on_range Nat.cast
    (fun n hn ↦ mem n (Nat.le_of_lt_succ hn)) (fun _ _ _ _ eq ↦ Nat.cast_injective eq) hB

/-- Given a monotone sequence `u` and `n` points, at one of the steps `j ≤ n` no point is passed:
those below `u (j + 1)` are below `u j`. In a linear order the interval `(u j, u (j + 1)]` contains
none of the points. -/
theorem Monotone.exists_gap {ι α : Type*} [Fintype ι] [Preorder α] {u : ℕ → α} (mono : Monotone u)
    (a : ι → α) : ∃ j ≤ Fintype.card ι, ∀ i, a i ≤ u (j + 1) → a i ≤ u j := by
  -- Otherwise choose a point `f j` that is passed at step `j`. No point is passed twice.
  by_contra! crowded
  choose f new old using fun j : Fin (Fintype.card ι + 1) ↦ crowded j j.is_le
  have injective : f.Injective :=
    .of_lt_imp_ne fun j k lt eq ↦ old k (by grw [← eq, new j, mono lt])
  simpa using Fintype.card_le_of_injective f injective

/-- **Thue's lemma.** Let `f` be a homomorphism from a lattice of rank `d > 0` to a finite group
with at most `t ^ d` elements, where `t ≥ 0`. Its kernel has a nonzero member whose coordinates in a
given basis are at most `t` in absolute value. -/
theorem Module.Basis.exists_map_eq_zero_abs_repr_le {κ M G : Type*} [Fintype κ] [Nonempty κ]
    [AddCommGroup M] [AddGroup G] [Finite G] (b : Basis κ ℤ M) (f : M →+ G) {t : ℝ} (nonneg : 0 ≤ t)
    (le : Nat.card G ≤ t ^ Fintype.card κ) : ∃ a ≠ 0, f a = 0 ∧ ∀ k, |(b.repr a k : ℝ)| ≤ t := by
  -- Two points with coordinates in `[0, t]` have the same image. Take their difference.
  choose point coord using fun u : κ → Fin (⌊t⌋₊ + 1) ↦ b.equivFun.surjective (u ·)
  replace coord (u k) : b.repr (point u) k = u k := congrFun (coord u) k
  have lt : Nat.card G < Nat.card (κ → Fin (⌊t⌋₊ + 1)) := by
    rify [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := κ)]
    grw [le, ← Nat.lt_floor_add_one]
  obtain ⟨u, u', same : f (point u) = f (point u'), ne⟩ :=
    Function.not_injective_iff.1 (mt (Nat.card_le_card_of_injective (f ∘ point)) lt.not_ge)
  have close (k) : |b.repr (point u - point u') k| ≤ ⌊t⌋₊ := by grind [Finsupp.sub_apply]
  refine ⟨point u - point u', ?_, by simp [same],
    fun k ↦ (Nat.floor_le nonneg).trans' (mod_cast close k)⟩
  simpa [sub_eq_zero, b.ext_elem_iff, coord, Fin.val_inj, funext_iff] using ne

end

/- Original module Lib.Probability.SampleSpace -/
@[expose] public section

/-!
# The sample space and its local permutations

This folder is discrete probability by counting, for the steps Gaussian model, Digits and Lift (3, 5
and 6), which attach filtrations to random variables. This file gives one sample space that always
has room for further independent variables. Read next `Balanced` and `Independent`, which has the
main theorem: two uniform variables of one type differ by a local permutation. `Resampling`,
`Shear`, `LatticeBox` and `SmallCarry` treat special variables; `Uniform` and `Quantile` stand
apart.

`SampleSpace` is the product of the rings `ZMod q`, each `q ≥ 1` occurring countably often. An index
`(q, l)` is a *site*, a coordinate is a *symbol*, and the symbols on a finite set of sites form a
*pattern*; the sites `(2, 0)` and `(3, 0)` carry six patterns, which count as equally likely. A
variable *depends on finitely many coordinates* (`DependsOnFinite`) if it is a function of a
pattern, that is, a cylinder function. A *local permutation* (`LocalPerm`) permutes the patterns on
a finite set of sites and changes no other symbol. These are the measure-preserving changes of
variable that move a variable to fresh sites, and the filtrations are equivariant for them. Those on
a given finite set of sites form a finite group (`localPermsOn`), over which step 4 averages.
-/

open Function Filter

namespace Discrete

/-- A site is an index `(q, l)` of the product `SampleSpace`. It carries a residue modulo `q`, and
the number `l` distinguishes infinitely many independent copies. -/
abbrev Site : Type := ℕ+ × ℕ

/-- The symbols at the site `(q, l)`, that is, the values of the coordinate there: the residues
modulo `q`. -/
abbrev Symbol (n : Site) : Type := ZMod n.1

/-- The sample space: an outcome is a choice of a symbol at every site. -/
abbrev SampleSpace : Type := ∀ n : Site, Symbol n

/-- A pattern on a finite set of sites is a choice of a symbol at each of them. -/
abbrev Pattern (I : Finset Site) : Type := ∀ n : I, Symbol n

/-- The pattern of an outcome on `I`: its restriction to these sites. -/
def pattern (I : Finset Site) (ω : SampleSpace) : Pattern I := fun n => ω n

variable {α β : Type*}

/-- A random variable *depends on finitely many coordinates*, or is a cylinder function, if
the pattern on some finite set of sites determines its value. -/
def DependsOnFinite (X : SampleSpace → α) : Prop := ∃ I, X.FactorsThrough (pattern I)

/-- Two random variables regarded as one, with values in the product. -/
abbrev pair {Ω : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)

variable {X X' : SampleSpace → α} {Y : SampleSpace → β} {I J : Finset Site}

/-! ### Patterns -/

theorem pattern_updateFinset (ω : SampleSpace) (w : Pattern I) :
    pattern I (updateFinset ω I w) = w :=
  restrict_updateFinset ω w

theorem pattern_surjective (I : Finset Site) : Surjective (pattern I) :=
  fun w => ⟨updateFinset 0 I w, pattern_updateFinset 0 w⟩

/-- A variable that depends only on the sites in `I` depends only on those in any larger set. -/
theorem _root_.Function.FactorsThrough.pattern_mono (hX : X.FactorsThrough (pattern I))
    (le : I ⊆ J) : X.FactorsThrough (pattern J) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨n, le n.2⟩)

/-- The outcome with a given pattern on `I` and the symbol zero at all other sites. -/
def ofPattern (I : Finset Site) : Pattern I → SampleSpace := updateFinset (0 : SampleSpace) I

/-- A variable `X` that depends only on the sites in `I` is the function `X ∘ ofPattern I` of the
pattern on `I`. -/
theorem comp_ofPattern_comp_pattern (hX : X.FactorsThrough (pattern I)) :
    (X ∘ ofPattern I) ∘ pattern I = X :=
  funext fun _ => hX (pattern_updateFinset ..)

/-! ### Variables that depend on finitely many coordinates -/

/-- A cylinder function depends only on the sites in `I`, for all large finite sets `I`. -/
theorem DependsOnFinite.eventually_factorsThrough (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, X.FactorsThrough (pattern I) :=
  hX.elim fun I hI => (eventually_ge_atTop I).mono fun _ => hI.pattern_mono

/-- A cylinder function is a function of a pattern. -/
protected theorem DependsOnFinite.exists_eq_comp_pattern (hX : DependsOnFinite X) :
    ∃ I f, X = f ∘ pattern I :=
  hX.imp fun _ h => ⟨_, (comp_ofPattern_comp_pattern h).symm⟩

/-- A cylinder function `X` is the function `X ∘ ofPattern I` of the pattern on `I` for all large
`I`. -/
theorem DependsOnFinite.eventually_comp_pattern (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, (X ∘ ofPattern I) ∘ pattern I = X :=
  hX.eventually_factorsThrough.mono fun _ => comp_ofPattern_comp_pattern

theorem dependsOnFinite_pattern (I : Finset Site) : DependsOnFinite (pattern I) := ⟨I, .rfl⟩

theorem dependsOnFinite_apply (n : Site) : DependsOnFinite (· n) :=
  ⟨{n}, fun _ _ agree => congrFun agree ⟨n, by simp⟩⟩

theorem DependsOnFinite.const (a : α) : DependsOnFinite fun _ => a := ⟨∅, fun _ _ _ => rfl⟩

/-- If `X` depends on finitely many coordinates, then so does every function of `X`. -/
theorem DependsOnFinite.of_factorsThrough (hX : DependsOnFinite X) (h : Y.FactorsThrough X) :
    DependsOnFinite Y := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun _ _ agree => h (hI agree)⟩

theorem DependsOnFinite.comp (hX : DependsOnFinite X) (f : α → β) : DependsOnFinite (f ∘ X) :=
  hX.of_factorsThrough fun _ _ => congrArg f

/-- Two cylinder functions are functions of the same pattern. -/
theorem DependsOnFinite.exists_eq_comp_pattern_and (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    ∃ I f g, X = f ∘ pattern I ∧ Y = g ∘ pattern I :=
  have ⟨I, left, right⟩ := (hX.eventually_comp_pattern.and hY.eventually_comp_pattern).exists
  ⟨I, _, _, left.symm, right.symm⟩

theorem DependsOnFinite.prodMk (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    DependsOnFinite (pair X Y) := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  exact (dependsOnFinite_pattern I).comp (pair f g)

theorem DependsOnFinite.add [Add α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X + X') :=
  (hX.prodMk hX').comp fun p => p.1 + p.2

theorem DependsOnFinite.sub [Sub α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X - X') :=
  (hX.prodMk hX').comp fun p => p.1 - p.2

theorem DependsOnFinite.finite_range (hX : DependsOnFinite X) : (Set.range X).Finite := by
  obtain ⟨I, f, rfl⟩ := hX.exists_eq_comp_pattern
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ f)

/-! ### The group of local permutations -/

/-- A permutation `e` of the patterns on `I` acts on outcomes: apply `e` to the pattern on `I` and
keep the other symbols. An outcome is the pair of these two parts, and `e` acts on the first. -/
def extendPerm (I : Finset Site) : Equiv.Perm (Pattern I) →* Equiv.Perm SampleSpace :=
  (Equiv.piEquivPiSubtypeProd (· ∈ I) Symbol).symm.permCongrHom.toMonoidHom.comp <|
    .mk' (·.prodCongr 1) fun _ _ => rfl

theorem extendPerm_apply (e ω) : extendPerm I e ω = updateFinset ω I (e (pattern I ω)) := rfl

theorem pattern_extendPerm (e ω) : pattern I (extendPerm I e ω) = e (pattern I ω) :=
  pattern_updateFinset ..

/-- The permutations of the sample space that permute the patterns on `I` and leave the other
symbols unchanged: a copy of the symmetric group of these patterns. An example is the exchange of
the symbols at two sites `(q, l)` and `(q, l')` of `I`. -/
def localPermsOn (I : Finset Site) : Subgroup (Equiv.Perm SampleSpace) := (extendPerm I).range

/-- A local permutation on `I` keeps the symbols off `I`. -/
theorem apply_eq_of_mem_localPermsOn {g} (hg : g ∈ localPermsOn I) (ω) : ∀ n ∉ I, g ω n = ω n := by
  obtain ⟨e, rfl⟩ := hg
  simp +contextual [extendPerm_apply, updateFinset]

/-- A local permutation on `I` permutes the patterns on `I`. -/
theorem exists_pattern_apply {g} (hg : g ∈ localPermsOn I) :
    ∃ e : Equiv.Perm (Pattern I), ∀ ω, pattern I (g ω) = e (pattern I ω) := by
  obtain ⟨e, rfl⟩ := hg
  exact ⟨e, pattern_extendPerm e⟩

/-- The group of local permutations: those that lie in `localPermsOn I` for all large finite sets
`I` of sites. Adding the symbol at `(2, 0)` to those at all other sites `(2, l)` is not an example:
it changes infinitely many symbols. -/
def localPerms : Subgroup (Equiv.Perm SampleSpace) where
  carrier := {g | ∀ᶠ I in atTop, g ∈ localPermsOn I}
  one_mem' := .of_forall fun _ => one_mem _
  mul_mem' hg hk := hg.mp (hk.mono fun _ hk hg => mul_mem hg hk)
  inv_mem' hg := hg.mono fun _ => inv_mem

/-- A permutation is local if it leaves the symbols outside a finite set `I` of sites unchanged, and
each new symbol on `I` depends on only finitely many of the old symbols. -/
theorem mem_localPerms {g : Equiv.Perm SampleSpace} (outside : ∀ ω, ∀ n ∉ I, g ω n = ω n)
    (inside : ∀ n ∈ I, DependsOnFinite (g · n)) : g ∈ localPerms := by
  -- For large `J` the new pattern on `J` is a function `e` of the old one. It is onto, as `g` is.
  filter_upwards [eventually_ge_atTop I,
    (eventually_all_finset I).2 (inside · · |>.eventually_factorsThrough)] with J le known
  obtain ⟨e, he⟩ : ∃ e, pattern J ∘ g = e ∘ pattern J :=
    (factorsThrough_iff _).1 fun ω ω' agree => funext fun n => by
      by_cases hn : n.1 ∈ I
      · exact known n hn agree
      · simpa [pattern, outside _ n hn] using congrFun agree n
  have onto : Surjective (e ∘ pattern J) := he ▸ (pattern_surjective J).comp g.surjective
  have bijective : Bijective e := onto.of_comp.bijective_of_finite
  -- So `e` is a permutation, and its extension agrees with `g` at the sites in `J` and off `J`.
  refine ⟨.ofBijective e bijective, Equiv.ext fun ω => funext fun n => ?_⟩
  have moved : e (pattern J ω) = pattern J (g ω) := (congrFun he ω).symm
  by_cases hn : n ∈ J
  · simp [extendPerm_apply, moved, updateFinset, pattern, hn]
  · simp [extendPerm_apply, updateFinset, hn, outside ω n (mt (le ·) hn)]

/-- The group of local permutations, as a type. -/
abbrev LocalPerm : Type := localPerms

/-- A local permutation lies in `localPermsOn I` for all large finite sets `I` of sites. -/
theorem LocalPerm.eventually_mem_localPermsOn (g : LocalPerm) :
    ∀ᶠ I in atTop, g.1 ∈ localPermsOn I := g.2

/-- Every permutation of the patterns on `I` is the effect of a local permutation. -/
theorem exists_localPerm_pattern_eq (e : Equiv.Perm (Pattern I)) :
    ∃ g : LocalPerm, ∀ ω, pattern I (g.1 ω) = e (pattern I ω) :=
  have mem : extendPerm I e ∈ localPerms := mem_localPerms (apply_eq_of_mem_localPermsOn ⟨e, rfl⟩)
    fun n hn => ⟨I, fun _ _ agree => by simp [extendPerm_apply, updateFinset, hn, agree]⟩
  ⟨⟨_, mem⟩, pattern_extendPerm e⟩

/-- There are finitely many local permutations on `I`. -/
instance (I : Finset Site) : Finite ((localPermsOn I).subgroupOf localPerms) :=
  (Set.finite_range (extendPerm I)).preimage Subtype.val_injective.injOn

/-! ### The action on variables -/

variable {g : LocalPerm}

/-- Local permutations act on random variables: `g • X` is `X ∘ g⁻¹`. -/
instance : MulAction LocalPerm (SampleSpace → α) := arrowAction

/-- A local permutation that fixes `X` fixes every function of `X`. -/
theorem smul_eq_self_of_factorsThrough (h : Y.FactorsThrough X) (hg : g • X = X) : g • Y = Y :=
  funext fun ω => h (congrFun hg ω)

/-- The local permutations on `I` fix every variable that depends only on a finite set of sites
disjoint from `I`. -/
theorem smul_eq_self_of_disjoint (hX : X.FactorsThrough (pattern J)) (hIJ : Disjoint I J)
    (hg : g.1 ∈ localPermsOn I) : g • X = X :=
  funext fun ω => hX <| funext fun n =>
    apply_eq_of_mem_localPermsOn (inv_mem hg) ω n (Finset.disjoint_right.1 hIJ n.2)

/-- If `X` depends only on the sites in `I`, then so does its image under a local permutation on
`I`. -/
theorem factorsThrough_smul (hg : g.1 ∈ localPermsOn I) (hX : X.FactorsThrough (pattern I)) :
    (g • X).FactorsThrough (pattern I) := by
  obtain ⟨e, he⟩ := exists_pattern_apply (inv_mem hg)
  intro ω ω' agree
  have same : pattern I (g.1⁻¹ ω) = pattern I (g.1⁻¹ ω') := by rw [he, he, agree]
  exact hX same

theorem DependsOnFinite.smul (hX : DependsOnFinite X) (g : LocalPerm) :
    DependsOnFinite (g • X) := by
  obtain ⟨I, hI, hg⟩ := (hX.eventually_factorsThrough.and g.eventually_mem_localPermsOn).exists
  exact ⟨I, factorsThrough_smul hg hI⟩

end Discrete

end

/- Original module Lib.Probability.Balanced -/
@[expose] public section

/-!
# Balanced maps: maps with fibres of equal size

A balanced map takes the uniform distribution to the uniform distribution; `Independent` defines
uniform random variables by this notion. The steps Gaussian model and Digits (3 and 5) attach to
variables filtrations that are equivariant under permutations of the sample space. So they need two
variables with the same law to differ by a permutation, and bijections replace measures.

A map `f : α → β` is balanced (`Discrete.IsBalanced`) if, for some bijection of `α` with a product
`β × γ`, it is the first projection. For finite sets this says that all fibres have the same size.
Examples are bijections, projections of a product onto some coordinates, and surjective group
homomorphisms such as `ZMod 6 → ZMod 3`. No map from three points to two is balanced.

Main results, for a finite nonempty source: two balanced maps `α → β` differ by a permutation of `α`
(`IsBalanced.exists_perm`), and if `f` and `g ∘ f` are balanced, so is `g` (`IsBalanced.of_comp`).
-/

open Function

namespace Discrete

variable {α β γ δ : Type} {f f' : α → β}

/-- A map `f : α → β` is balanced if it is the first coordinate of a bijection of `α` with a product
`β × γ`. For finite sets this says that all fibres of `f` have the same size, so that `f` takes the
uniform distribution to the uniform distribution. -/
def IsBalanced (f : α → β) : Prop := ∃ (γ : Type) (r : α → γ), Bijective fun a => (f a, r a)

theorem isBalanced_fst : IsBalanced (Prod.fst : α × β → α) := ⟨_, Prod.snd, bijective_id⟩

theorem isBalanced_snd : IsBalanced (Prod.snd : α × β → β) := ⟨_, Prod.fst, Prod.swap_bijective⟩

namespace IsBalanced

theorem of_bijective (hf : Bijective f) : IsBalanced f :=
  ⟨Unit, fun _ => (), (Equiv.prodPUnit β).symm.bijective.comp hf⟩

/-- A composite of balanced maps is balanced. -/
theorem comp {g : β → γ} : IsBalanced g → IsBalanced f → IsBalanced (g ∘ f) :=
  fun ⟨_, _, hg⟩
    ⟨_, _, hf⟩ => ⟨_, _, (Equiv.prodAssoc ..).bijective.comp ((hg.prodMap bijective_id).comp hf)⟩

/-- The product of two balanced maps is balanced. -/
theorem prodMap {g : γ → δ} : IsBalanced f → IsBalanced g → IsBalanced (Prod.map f g) :=
  fun ⟨_, _, hf⟩ ⟨_, _, hg⟩ => ⟨_, _, (Equiv.prodProdProdComm ..).bijective.comp (hf.prodMap hg)⟩

/-- The product of a family of balanced maps is balanced. -/
theorem piMap {σ : Type} {α β : σ → Type} {f : ∀ i, α i → β i} (hf : ∀ i, IsBalanced (f i)) :
    IsBalanced (Pi.map f) := by
  choose γ r bijective using hf
  exact ⟨_, _, (Equiv.arrowProdEquivProdArrow ..).bijective.comp (.piMap bijective)⟩

/-- A balanced map with a nonempty source is surjective. The map from the empty set to any set is
balanced too, as all its fibres are empty. -/
theorem surjective [Nonempty α] : IsBalanced f → Surjective f := fun ⟨_, r, hf⟩ =>
  have := Nonempty.map r ‹_›
  Prod.fst_surjective.comp hf.2

/-- A map whose fibres are all in bijection with one set is balanced. -/
theorem of_fibre_equiv (e : ∀ b, {a // f a = b} ≃ γ) : IsBalanced f :=
  ⟨_, _, ((Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e)).bijective⟩

/-- A surjective homomorphism of groups is balanced: its fibres are the cosets of the kernel. -/
theorem of_surjective_addMonoidHom [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f) :
    IsBalanced f :=
  of_fibre_equiv (f.fiberEquivKerOfSurjective hf)

/-! ### The main results, by counting fibres -/

variable [Finite α] [Nonempty α]

/-- Under a balanced map `α → β`, with `α` finite and nonempty, the preimage of a set of `n` points
has `n |α| / |β|` points. -/
theorem card_preimage (hf : IsBalanced f) (p : β → Prop) :
    Nat.card {a // p (f a)} = Nat.card {b // p b} * (Nat.card α / Nat.card β) := by
  have := Finite.of_surjective f hf.surjective
  have := Nonempty.map f ‹_›
  obtain ⟨γ, r, bijective⟩ := hf
  let e := Equiv.ofBijective _ bijective
  have part : {a // p (f a)} ≃ {b // p b} × γ :=
    (e.subtypeEquiv fun _ => .rfl).trans Equiv.prodSubtypeFstEquivSubtypeProd
  simp [Nat.card_congr part, Nat.card_congr e, Nat.card_pos]

/-- **Balanced maps differ by a permutation.** For two balanced maps `f`, `f'` from a finite
nonempty set to the same set there is a permutation `e` of the source with `f ∘ e = f'`. -/
theorem exists_perm (hf : IsBalanced f) (hf' : IsBalanced f') : ∃ e : Equiv.Perm α, f ∘ e = f' :=
  have same (b) : Nat.card {a // f' a = b} = Nat.card {a // f a = b} :=
    (hf'.card_preimage (· = b)).trans (hf.card_preimage (· = b)).symm
  ⟨_, funext (Equiv.ofFiberEquiv_map fun b => (Finite.card_eq.1 (same b)).some)⟩

/-- **Cancellation of a balanced map.** If `g ∘ f` and `f` are balanced and the source of `f` is
finite and nonempty, then `g` is balanced. -/
theorem of_comp {g : β → γ} (h : IsBalanced (g ∘ f)) (hf : IsBalanced f) : IsBalanced g := by
  -- Count a fibre of `g ∘ f` in two ways.
  have := Finite.of_surjective f hf.surjective
  let k := Nat.card α / Nat.card β
  have ne : k ≠ 0 := fun zero => by simpa [k, zero, Nat.card_pos.ne'] using hf.card_preimage ⊤
  have fibre (c) : Nat.card {b // g b = c} * k = Nat.card α / Nat.card γ := by
    simpa [k, ← hf.card_preimage] using h.card_preimage (· = c)
  exact of_fibre_equiv fun c => Finite.equivFinOfCardEq (Nat.eq_div_of_mul_eq_left ne (fibre c))

end IsBalanced

/-! ### Further examples -/

theorem isBalanced_id : IsBalanced (id : α → α) := .of_bijective bijective_id

/-- The projection of a product onto a family of distinct coordinates is balanced. -/
theorem isBalanced_restrict {σ τ : Type} {α : σ → Type} {i : τ → σ} (hi : Injective i) :
    IsBalanced fun (a : ∀ s, α s) t => a (i t) := by
  classical
  exact (IsBalanced.of_bijective
    (Equiv.piCongrLeft (fun s : Set.range i => α s) (.ofInjective i hi)).symm.bijective).comp
    ⟨_, _, (Equiv.piEquivPiSubtypeProd (· ∈ Set.range i) α).bijective⟩

/-- The projection of a product onto one coordinate is balanced. -/
theorem isBalanced_eval {σ : Type} {α : σ → Type} (s : σ) : IsBalanced fun a : ∀ s, α s => a s := by
  classical exact ⟨_, _, (Equiv.piSplitAt s α).bijective⟩

/-- The shear `(a, b) ↦ (a + κ b, b)` is a bijection. -/
theorem bijective_shear [AddGroup α] (κ : β → α) : Bijective fun q : α × β => (q.1 + κ q.2, q.2) :=
  (Equiv.prodCongrLeft fun b => .addRight (κ b)).bijective

end Discrete

end

/- Original module Lib.Probability.Independent -/
@[expose] public section

/-!
# Uniform and independent variables

This file defines uniform and independent random variables by counting; entropy and the steps Digits
and Lift (5 and 6) rest on it. A variable is a function on `SampleSpace`, a product of rings
`ZMod q` indexed by *sites*. A *pattern* gives the coordinates at finitely many sites, and a
variable is *local* if it is a function of a pattern. It is `Uniform` if this function has fibres of
equal size. Two variables are `Independent` if they are functions of the two members of a uniform
pair.

A local permutation `g` permutes the patterns on finitely many sites, and moves `X` to `X ∘ g⁻¹`.
Main result (`Uniform.exists_smul_eq`): two uniform variables of one type differ by such a move. So
a variable independent of `Z` can be moved off any finite set of sites while `Z` stays fixed
(`Independent.exists_fixing_factorsThrough`).

The rules for independence come from bijections of a uniform pair. In a group, a uniform variable
independent of `Y` stays so when a function of `Y` is added (the one-time pad,
`Uniform.add_comp_and_independent`). So a uniform digit can be put on top of another
(`Uniform.add_of_uniform_mk`). Step 6 uses this, and `Uniform.exists_mk_eq`, for residues of random
integers.
-/

open Function Filter

namespace Discrete

variable {α β γ δ σ τ : Type} {I J : Finset Site}

theorem factorsThrough_pair_left (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.fst h

theorem factorsThrough_pair_right (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z'.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.snd h

/-! ### Uniform variables -/

/-- A random variable is uniform if it is a balanced function of the pattern on a finite set of
sites, that is, a function whose fibres all have the same size. It then takes every value of its
type with the same probability. -/
def Uniform (E : SampleSpace → α) : Prop := ∃ I π, IsBalanced π ∧ E = π ∘ pattern I

variable {E E₁ E₂ : SampleSpace → α} {E' : SampleSpace → β}

/-- The restriction of an outcome to a finite set of sites is a uniform variable. -/
theorem uniform_pattern (I : Finset Site) : Uniform (pattern I) := ⟨I, id, isBalanced_id, rfl⟩

namespace Uniform

theorem nonempty (_ : Uniform E) : Nonempty α := ⟨E 0⟩

section

variable (h : Uniform E)
include h

/-- A balanced function of a uniform variable is uniform. -/
theorem comp {f : α → β} (hf : IsBalanced f) : Uniform (f ∘ E) :=
  have ⟨I, _, hπ, eq⟩ := h
  ⟨I, _, hf.comp hπ, congrArg (f ∘ ·) eq⟩

/-- The image of a uniform variable under an isomorphism of any kind is uniform. -/
theorem comp_equiv {F : Type} [EquivLike F α β] (e : F) : Uniform (e ∘ E) :=
  h.comp (.of_bijective (EquivLike.bijective e))

theorem dependsOnFinite : DependsOnFinite E :=
  h.elim fun I ⟨π, _, eq⟩ => eq ▸ (dependsOnFinite_pattern I).comp π

theorem surjective : Surjective E :=
  h.elim fun I ⟨_, hπ, eq⟩ => eq ▸ hπ.surjective.comp (pattern_surjective I)

theorem finite : Finite α := h.elim fun _ ⟨π, hπ, _⟩ => Finite.of_surjective π hπ.surjective

/-- A uniform variable is a balanced function of the pattern on `J` for all large finite sets of
sites `J`, because the restriction of patterns to fewer sites is balanced. -/
theorem eventually_exists_eq_comp_pattern :
    ∀ᶠ J in atTop, ∃ π, IsBalanced π ∧ E = π ∘ pattern J := by
  obtain ⟨I, π, hπ, rfl⟩ := h
  filter_upwards [eventually_ge_atTop I] with J le
  exact ⟨_, hπ.comp
    (isBalanced_restrict (α := fun n : J => Symbol n) (Set.inclusion_injective le)), rfl⟩

/-- A map that takes one uniform variable to a uniform variable is balanced. -/
theorem isBalanced_of_comp {f : α → β} (hf : Uniform (f ∘ E)) : IsBalanced f := by
  obtain ⟨I, ⟨π, hπ, rfl⟩, π', hπ', eq⟩ :=
    (h.eventually_exists_eq_comp_pattern.and hf.eventually_exists_eq_comp_pattern).exists
  obtain rfl : f ∘ π = π' := (pattern_surjective I).injective_comp_right eq
  exact hπ'.of_comp hπ

/-- A uniform variable remains uniform when it is moved by a local permutation. -/
theorem smul (g : LocalPerm) : Uniform (g • E) := by
  obtain ⟨I, hg, π, hπ, rfl⟩ :=
    (g⁻¹.eventually_mem_localPermsOn.and h.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  exact ⟨I, π ∘ e, hπ.comp (.of_bijective e.bijective), funext fun ω => congrArg π (he ω)⟩

end

/-- **Uniform variables differ by a local permutation.** If `E₁` and `E₂` are uniform with values in
the same type, then `E₁ ∘ g⁻¹ = E₂` for some local permutation `g`. -/
theorem exists_smul_eq (h₁ : Uniform E₁) (h₂ : Uniform E₂) : ∃ g : LocalPerm, g • E₁ = E₂ := by
  obtain ⟨I, ⟨π₁, hπ₁, rfl⟩, π₂, hπ₂, rfl⟩ :=
    (h₁.eventually_exists_eq_comp_pattern.and h₂.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, rfl⟩ := hπ₁.exists_perm hπ₂
  obtain ⟨g, acts⟩ := exists_localPerm_pattern_eq e
  exact ⟨g⁻¹, funext fun ω => congrArg π₁ (acts ω)⟩

/-- One local permutation takes the members of a uniform pair to those of any other of its type. -/
theorem exists_smul_eq_and {D' : SampleSpace → β} (h₁ : Uniform (pair E₁ E'))
    (h₂ : Uniform (pair E₂ D')) : ∃ g : LocalPerm, g • E₁ = E₂ ∧ g • E' = D' :=
  (h₁.exists_smul_eq h₂).imp fun _ eq => ⟨congrArg (Prod.fst ∘ ·) eq, congrArg (Prod.snd ∘ ·) eq⟩

theorem fst (h : Uniform (pair E E')) : Uniform E := h.comp isBalanced_fst

theorem snd (h : Uniform (pair E E')) : Uniform E' := h.comp isBalanced_snd

theorem swap (h : Uniform (pair E E')) : Uniform (pair E' E) :=
  h.comp (.of_bijective Prod.swap_bijective)

/-- A uniform pair stays uniform if a function of its second member is added to the first. -/
theorem shear [AddGroup α] (h : Uniform (pair E E')) (κ : β → α) : Uniform (pair (E + κ ∘ E') E') :=
  h.comp (.of_bijective (bijective_shear κ))

variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h

/-- A tuple formed from distinct coordinates of a uniform tuple is uniform. -/
theorem subfamily {i : τ → σ} (hi : Injective i) : Uniform fun ω t => E ω (i t) :=
  h.comp (isBalanced_restrict hi)

theorem apply (i : σ) : Uniform (E · i) := h.comp (isBalanced_eval i)

/-- A coordinate of a uniform tuple and the tuple of all the others form a uniform pair. -/
theorem splitAt (i : σ) : Uniform (pair (E · i) fun ω (j : {j // j ≠ i}) => E ω j) := by
  classical exact h.comp_equiv (Equiv.piSplitAt i α)

end Uniform

variable (α) in
/-- For every nonempty finite type and finite set of sites `I`, there are a finite set of sites `J`
disjoint from `I` and a uniform variable with values in that type that has the same level sets as
the pattern on `J`. -/
theorem exists_uniform_ker_eq_ker_pattern [Finite α] [Nonempty α] (I : Finset Site) :
    ∃ J, Disjoint J I ∧ ∃ E : SampleSpace → α, Uniform E ∧ Setoid.ker E = .ker (pattern J) := by
  -- One site `(q, l)` with an unused `l` is enough.
  obtain ⟨l, hl⟩ := (I.image Prod.snd).exists_notMem
  let J : Finset Site := {(⟨Nat.card α, Nat.card_pos⟩, l)}
  obtain ⟨e⟩ : Nonempty (Pattern J ≃ α) := Finite.card_eq.1 (by simp [J])
  exact ⟨J, by grind [Finset.disjoint_left], _, (uniform_pattern J).comp_equiv e,
    Setoid.ext fun _ _ => e.injective.eq_iff⟩

/-- A uniform variable has the same level sets as the image, under some local permutation, of the
pattern on some finite set of sites. -/
theorem Uniform.exists_ker_eq_ker_smul (h : Uniform E) :
    ∃ (g : LocalPerm) (I : Finset Site), Setoid.ker E = Setoid.ker (g • pattern I) := by
  obtain ⟨_, _⟩ := And.intro h.finite h.nonempty
  obtain ⟨I, -, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern α ∅
  obtain ⟨g, rfl⟩ := hW.exists_smul_eq h
  exact ⟨g, I, Setoid.ext fun _ _ => Setoid.ext_iff.1 reads _ _⟩

variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}

/-! ### Two independent variables -/

/-- Two random variables are independent if they are functions of the two members of a uniform pair.
Then both are local and their joint law is the product of their laws. The converse holds too, but is
not proved here: if both are functions of a pattern with `N` values, and `Z = a` and `Z' = b` hold
for `n` and `n'` of these, then after adding a site with `N` symbols both hold for `n n'` patterns,
which can be arranged as a rectangle in an `N × N` square. -/
def Independent (Z : SampleSpace → α) (Z' : SampleSpace → β) : Prop :=
  ∃ (γ δ : Type) (E : SampleSpace → γ) (E' : SampleSpace → δ) (f : γ → α) (f' : δ → β),
    Uniform (pair E E') ∧ Z = f ∘ E ∧ Z' = f' ∘ E'

theorem Uniform.independent (h : Uniform (pair E E')) : Independent E E' :=
  ⟨_, _, E, E', id, id, h, rfl, rfl⟩

/-- Two independent uniform variables form a uniform pair. -/
theorem Independent.uniform_pair (h : Independent E E') (hE : Uniform E) (hE' : Uniform E') :
    Uniform (pair E E') := by
  obtain ⟨_, _, A, A', f, f', both, rfl, rfl⟩ := h
  exact both.comp ((both.fst.isBalanced_of_comp hE).prodMap (both.snd.isBalanced_of_comp hE'))

theorem Independent.comp (h : Independent Z Z') (g : α → γ) (g' : β → δ) :
    Independent (g ∘ Z) (g' ∘ Z') := by
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  exact ⟨_, _, E, E', g ∘ f, g' ∘ f', both, rfl, rfl⟩

/-- If `Z` and `Z'` are independent, `Y` is determined by `Z`, and `Y'` is determined by `Z'`, then
`Y` and `Y'` are independent. -/
theorem Independent.mono (h : Independent Z Z') (hY : Y.FactorsThrough Z)
    (hY' : Y'.FactorsThrough Z') : Independent Y Y' := by
  rw [← hY.extend_comp fun _ => Y 0, ← hY'.extend_comp fun _ => Y' 0]
  exact h.comp _ _

/-- The patterns on disjoint sets of sites are independent. -/
theorem independent_pattern (disjoint : Disjoint I J) : Independent (pattern I) (pattern J) :=
  Uniform.independent <| (uniform_pattern _).comp_equiv (Equiv.piFinsetUnion Symbol disjoint).symm

/-- A local variable is independent of the constant variable. -/
theorem DependsOnFinite.independent_unit (hZ : DependsOnFinite Z) : Independent Z fun _ => () :=
  hZ.elim fun I hI =>
    (independent_pattern (Finset.disjoint_empty_right I)).mono hI fun _ _ _ => rfl

variable (α) in
/-- For every local variable `Y` and every nonempty finite type, there is a uniform variable with
values in that type that is independent of `Y`. -/
theorem DependsOnFinite.exists_uniform_independent [Finite α] [Nonempty α]
    (hY : DependsOnFinite Y) :
    ∃ E : SampleSpace → α, Uniform E ∧ Independent E Y :=
  have ⟨I, hI⟩ := hY
  have ⟨_, fresh, E, hE, reads⟩ := exists_uniform_ker_eq_ker_pattern α I
  ⟨E, hE, (independent_pattern fresh).mono reads.ge hI⟩

variable (α) in
/-- A uniform variable has a partner in every nonempty finite type with which it is jointly
uniform. -/
theorem Uniform.exists_uniform_pair [Finite α] [Nonempty α] (h : Uniform E') :
    ∃ E : SampleSpace → α, Uniform (pair E E') :=
  have ⟨E, hE, fresh⟩ := h.dependsOnFinite.exists_uniform_independent α
  ⟨E, fresh.uniform_pair hE h⟩

namespace Independent

theorem symm : Independent Z Z' → Independent Z' Z :=
  fun ⟨_, _, _, _, _, _, both, left, right⟩ => ⟨_, _, _, _, _, _, both.swap, right, left⟩

/-- The first of two independent variables is local. -/
theorem left : Independent Z Z' → DependsOnFinite Z :=
  fun ⟨_, _, _, _, f, _, both, left, _⟩ => left ▸ both.fst.dependsOnFinite.comp f

/-- The second of two independent variables is local. -/
theorem right (h : Independent Z Z') : DependsOnFinite Z' := h.symm.left

theorem comp_left (h : Independent Z Z') (f : α → γ) : Independent (f ∘ Z) Z' := h.comp f id

theorem of_pair_left (h : Independent Z (pair Y Y')) : Independent Z Y := h.comp id Prod.fst

theorem of_pair_right (h : Independent Z (pair Y Y')) : Independent Z Y' := h.comp id Prod.snd

/-- **An independent variable can be moved to fresh sites.** If `Z'` is independent of `Z` and `I`
is a finite set of sites, then some local permutation `g` with `Z ∘ g⁻¹ = Z` moves `Z'` to a
variable `Z' ∘ g⁻¹` that depends only on finitely many sites outside `I`. -/
theorem exists_fixing_factorsThrough (h : Independent Z Z') (I : Finset Site) :
    ∃ g : LocalPerm, g • Z = Z ∧
      ∃ J, Disjoint I J ∧ (g • Z').FactorsThrough (pattern J) := by
  -- Move the uniform pair `(E, E')` of which `Z` and `Z'` are functions to `(E, W)`, where `W`
  -- depends neither on `I` nor on the sites of `E`.
  obtain ⟨_, γ, E, E', f, f', both, rfl, rfl⟩ := h
  obtain ⟨K, hK⟩ := both.fst.dependsOnFinite
  obtain ⟨_, _⟩ := And.intro both.snd.finite both.snd.nonempty
  obtain ⟨J, fresh, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern γ (I ∪ K)
  obtain ⟨hJI, hJK⟩ : Disjoint J I ∧ Disjoint J K := Finset.disjoint_union_right.1 fresh
  have target : Uniform (pair E W) :=
    ((independent_pattern hJK.symm).mono hK reads.ge).uniform_pair both.fst hW
  obtain ⟨g, fixes, rfl⟩ := both.exists_smul_eq_and target
  exact ⟨g, congrArg (f ∘ ·) fixes, J, hJI.symm, fun _ _ agree => congrArg f' (reads.ge agree)⟩

end Independent

/-- **Independent copies.** A local variable `Z` has an independent copy `Z ∘ g⁻¹` such that the
local permutation `g` exchanges the two. -/
theorem DependsOnFinite.exists_smul_smul_eq (hZ : DependsOnFinite Z) :
    ∃ g : LocalPerm, Independent (g • Z) Z ∧ g • g • Z = Z := by
  -- Write `Z` as a function of a pattern, and exchange the pattern with a fresh uniform `E`.
  obtain ⟨I, f, rfl⟩ := hZ.exists_eq_comp_pattern
  obtain ⟨E, joint⟩ := (uniform_pattern I).exists_uniform_pair (Pattern I)
  obtain ⟨g, rfl, back⟩ := joint.swap.exists_smul_eq_and joint
  exact ⟨g, joint.independent.comp f f, congrArg (f ∘ ·) back⟩

/-! ### Independence from a uniform variable; the one-time pad -/

namespace Uniform

/-- If `Y` is independent of the uniform variable `E`, then `Y` is a function of a variable `T` such
that the pair `(E, T)` is uniform. -/
theorem exists_eq_comp_of_independent (h : Uniform E) (hY : Independent E Y) :
    ∃ (δ : Type) (T : SampleSpace → δ) (f : δ → γ), Uniform (pair E T) ∧ Y = f ∘ T := by
  obtain ⟨_, δ, _, T, _, f, both, rfl, eq⟩ := hY
  exact ⟨δ, T, f, (both.independent.comp_left _).uniform_pair h both.snd, eq⟩

/-- **The one-time pad.** If `E` is uniform in a finite group and independent of `Y`, then so is the
sum of `E` and any function of `Y`. -/
theorem add_comp_and_independent [AddGroup α] (h : Uniform E) (hY : Independent E Y) (κ : γ → α) :
    Uniform (E + κ ∘ Y) ∧ Independent (E + κ ∘ Y) Y := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have sheared : Uniform (pair (E + κ ∘ f ∘ T) T) := joint.shear (κ ∘ f)
  exact ⟨sheared.fst, sheared.independent.comp id f⟩

/-- If the uniform pair `(E, E')` is independent of `Y`, then `E` is independent of `(Y, E')`. -/
theorem independent_pair (h : Uniform (pair E E')) (hY : Independent (pair E E') Y) :
    Independent E (pair Y E') := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have regrouped : Uniform (pair E (pair E' T)) := joint.comp_equiv (Equiv.prodAssoc ..)
  exact regrouped.independent.comp id fun p => (f p.2, p.1)

section Tuple

variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h

/-- A coordinate of a uniform tuple is independent of the tuple of any finite set of other
coordinates. -/
theorem independent_of_notMem {s : Finset σ} {i : σ} (hi : i ∉ s) :
    Independent (E · i) fun ω (j : s) => E ω j :=
  (h.splitAt i).independent.comp id fun x (j : s) => x ⟨j, ne_of_mem_of_not_mem j.2 hi⟩

end Tuple

/-! ### Subgroups and quotients -/

open QuotientAddGroup

variable [AddCommGroup α]

/-- **A uniform member of a subgroup spreads a uniform class.** Let `U` be uniform in the subgroup
`H` and independent of a variable `T` whose class modulo `H` is uniform. Then `T + U` is uniform.
For the multiples of `p` in `ℤ / p²`: if the low digit of `T` is uniform and an independent uniform
high digit is added, the sum is uniform modulo `p²`. -/
theorem add_of_uniform_mk {H : AddSubgroup α} {U : SampleSpace → H} {T : SampleSpace → α}
    (h : Uniform U) (hT : Independent U T) (low : Uniform (mk' H ∘ T)) :
    Uniform (T + Subtype.val ∘ U) := by
  -- With the representatives `b.out` of the classes, a point has two digits: it is `b.out + u` with
  -- `u` in `H`. The sum has the digit `b` of `T`, and its digit `u` is `U` plus a function of `T`.
  let high (a : α) : H := ⟨-(a : α ⧸ H).out + a, QuotientAddGroup.eq.1 (out_eq' _)⟩
  have digits : Bijective fun p : H × α ⧸ H => p.2.out + p.1 :=
    bijective_iff_has_inverse.2
      ⟨fun a => (high a, a), fun p => by simp [high], fun a => by simp [high]⟩
  obtain ⟨uniform, indep⟩ := h.add_comp_and_independent hT high
  have joint : Uniform (pair (U + high ∘ T) (mk' H ∘ T)) :=
    (indep.comp id _).uniform_pair uniform low
  convert joint.comp (.of_bijective digits) using 1
  funext ω
  simp [high]
  abel

/-- **Classes modulo two subgroups.** Let `Λ`, `Λ'` be subgroups of an abelian group, and let `Z` be
uniform modulo `Λ ⊓ Λ'`. Then its class modulo `Λ` has the same level sets as the pair of its class
modulo `Λ ⊔ Λ'` and a variable `U` that is uniform jointly with the class modulo `Λ'`. For example,
if an integer is uniform modulo `12`, its class modulo `4` consists of its parity and a bit that is
independent of its class modulo `6`. -/
theorem exists_mk_eq {Λ Λ' : AddSubgroup α} (h : Uniform (mk' (Λ ⊓ Λ') ∘ Z)) :
    ∃ (τ : Type) (U : SampleSpace → τ), Uniform (pair U (mk' Λ' ∘ Z)) ∧
      Setoid.ker (pair (mk' (Λ ⊔ Λ') ∘ Z) U) = Setoid.ker (mk' Λ ∘ Z) := by
  -- The reduction `p` from `Λ` to `Λ ⊔ Λ'` is balanced; let `r` be the other coordinate.
  let p := map Λ (Λ ⊔ Λ') (.id α) le_sup_left
  obtain ⟨τ, r, bijective⟩ : ∃ (τ : Type) (r : α ⧸ Λ → τ), Bijective fun c => (p c, r c) :=
    IsBalanced.of_surjective_addMonoidHom p (.of_comp (g := mk) mk_surjective)
  have eq_iff (x y : α) : (x : α ⧸ Λ) = y ↔ (x : α ⧸ Λ ⊔ Λ') = y ∧ r x = r y :=
    bijective.1.eq_iff.symm.trans Prod.ext_iff
  -- Send a class modulo `Λ ⊓ Λ'` to its part `r` and its class modulo `Λ'`. This map is bijective.
  let ψ (c : α ⧸ Λ ⊓ Λ') := (r (map _ Λ (.id α) inf_le_left c), map _ Λ' (.id α) inf_le_right c)
  have ψ_eq (x : α) : ψ x = (r x, ↑x) := rfl
  have injective : Injective ψ := mk_surjective.forall₂.2 fun x y same => by
    rw [ψ_eq, ψ_eq, Prod.mk.injEq, QuotientAddGroup.eq] at same
    obtain ⟨same_r, mem : -x + y ∈ Λ'⟩ := same
    have left : (x : α ⧸ Λ) = y :=
      (eq_iff x y).2 ⟨QuotientAddGroup.eq.2 (AddSubgroup.mem_sup_right mem), same_r⟩
    exact QuotientAddGroup.eq.2 ⟨QuotientAddGroup.eq.1 left, mem⟩
  have onto : Surjective ψ := fun (u, y) => by
    -- Take `x` with the part `u` and `-x + y = v + v'`. Then `x + v` serves.
    obtain ⟨y, rfl⟩ := mk_surjective y
    obtain ⟨x, hx⟩ := bijective.2.comp mk_surjective (y, u)
    obtain ⟨agree : (x : α ⧸ Λ ⊔ Λ') = y, rfl⟩ := Prod.mk.inj hx
    obtain ⟨v, hv, v', hv', sum : v + v' = -x + y⟩ :=
      AddSubgroup.mem_sup.1 (QuotientAddGroup.eq.1 agree)
    have right : (↑(x + v) : α ⧸ Λ') = y :=
      QuotientAddGroup.eq.2 (by simpa [add_assoc, ← sum] using hv')
    exact ⟨↑(x + v), by rw [ψ_eq, mk_add_of_mem x hv, right]⟩
  refine ⟨τ, r ∘ mk' Λ ∘ Z, h.comp (.of_bijective ⟨injective, onto⟩), Setoid.ext fun _ _ => ?_⟩
  exact Prod.ext_iff.trans (eq_iff ..).symm

end Uniform

end Discrete

end

/- Original module New.Model.Gaussian.Profile.Basic -/
@[expose] public section

/-!
# Partition profiles

This file begins step 3 of the overview (Gaussian model, main theorem in `Gaussian.Main`). The
folder `Profile` supplies the index set of the Gaussian process that this step imitates in linear
algebra: profiles label the rows and columns of matrices, and a Gaussian model has one filtration
`F(x)` for each profile `x`. Read `Basic` (profiles, local permutations, dilations), then `Copies`
(independent copies and rotations, with the main theorem `eventually_smul_eq_copy`), then
`Frame` (linear coordinates).

The sample space is the product of the rings `ZMod q` over the sites `n = (q, l)`, with `q ≥ 1` any
integer and `l ∈ ℕ` (`Lib.Probability.SampleSpace`); the symbols are uniform and independent. Give
each site a real coefficient `ξ n`, zero for almost all `n`. At the level `t ∈ ℝ` call two outcomes
equivalent if they agree at all sites with `t ≤ ξ n`. A `PartitionProfile` is the image of this
family of partitions under a local permutation. The level `t` is a threshold for coefficients, not
the index `b` of the filtration `F(x)`. A profile names `X = ∑ ξ n X n`, for independent centred
Gaussians `X n` of variance `log q`, the entropy of the symbol (`siteVariance`). No such variable is
constructed; the name records laws proved later. A Gaussian rank gives the `1 × 1` matrix `1` with
the column profile `x` the value `E exp X` (`Rank.Defs`), `F(x)_b` has laws of the event `{X ≥ b}`,
and `F` is additive in `ξ`, so that among the `F(η)` the filtration `F(-ξ)` serves as `-F(ξ)`
(`Model.Basic`, `splits_map_neg`).

Why partitions, and not just the vectors `ξ`? Step 5 attaches to each random variable `Z` that reads
finitely many sites a filtration modulo `p` that depends only on the partition by the values of `Z`
and has the entropy of `Z` as squared norm (`ModP.norm_info_sq`). For bits `a`, `b` at two sites the
local permutation `(a, b) ↦ (a, a + b)` takes the partition by `b` to that by `a + b`, so these must
be treated alike. Independent Gaussian variables at the sites cannot be permuted so (see
`GaussianModel`).

Local permutations act on profiles, and `ℝ≥0` acts by dilating the level, which multiplies `ξ`
(`ofCoeffs_smul`); the actions commute (`localPerm_nnreal_smul_comm`).

## Glossary

* symbol, pattern: the coordinate of an outcome at a site; its restriction to a finite set `I` of
  sites (`pattern I`). `sitePartition s`: outcomes are equivalent if they agree on `s`. Partitions
  are ordered as in `Setoid`, so `⨅` is the common refinement. A partition *knows* a function of the
  outcome if the function is constant on its classes.
* local permutation (`LocalPerm`): a permutation `g` of the outcomes that, for some finite `I`,
  permutes the patterns on `I` and keeps all other symbols (`localPermsOn I`). Outcomes are
  equivalent for `g • x` if their images under `g⁻¹` are so for `x`, and `g • Z = Z ∘ g⁻¹` for a
  random variable `Z`.
* `DependsOnFinite Z`: `Z` depends on finitely many sites. `Uniform Z`: moreover it takes all values
  of its type with equal probability. `Independent Z Z'`: `Z` and `Z'` are functions of the two
  members of a uniform pair.
* coefficients (`ofCoeffs`): the finitely supported function `ξ`, and its profile for `g = 1`.
* profile (`PartitionProfile`): the family of partitions above, coarser at higher levels.
* block (`block`): the profile with the coefficient `c` on a finite set of sites and `0` elsewhere.
* copy, rotation, symmetry (file `Copies`): `c₀ x ⊕ c₁ x` is `c₀ x` on the sites with even `l` and
  `c₁ x` on those with odd `l`; a rotation is a map `x ↦ c₀ x ⊕ c₁ x` with `c₀, c₁ ≥ 0` and
  `c₀² + c₁² = 1`.
* label, shift, frame (file `Frame`): a label `(x, β)` names `X + β`, with a real shift `β`. A frame
  is the set of the labels with one `g`; it has the linear coordinates `(ξ, β)`.
-/

open Finset
open scoped NNReal

noncomputable section

namespace Discrete

variable {I : Finset Site} {g : LocalPerm} {ξ : Site →₀ ℝ} {t : ℝ} {ω ω' : SampleSpace}

/-- The partition by the sites in `s`: two outcomes are equivalent if they have the same symbols at
all sites of `s`. It is the analogue of the σ-algebra that these coordinates generate. A larger `s`
gives a finer partition. -/
def sitePartition (s : Set Site) : Setoid SampleSpace := Setoid.ker s.domRestrict

theorem sitePartition_iff {s : Set Site} : sitePartition s ω ω' ↔ ∀ n ∈ s, ω n = ω' n :=
  Set.domRestrict_eq_iff

/-- A local permutation on `I` keeps the symbols off `I`, so it keeps their partition. -/
theorem sitePartition_compl_apply {g} (hg : g ∈ localPermsOn I) :
    sitePartition Iᶜ (g ω) (g ω') ↔ sitePartition Iᶜ ω ω' := by
  simp +contextual [sitePartition_iff, apply_eq_of_mem_localPermsOn hg]

/-- The number `∑ (ξ n)² log q` for coefficients `ξ`, where `q` is the number of symbols at the site
`n`, so that `log q` is the entropy of its uniform symbol. It is the variance of the Gaussian
variable that `ξ` names. Modulo `p` the filtration of a random variable has its entropy as
squared norm (`ModP.norm_info_sq`). -/
def siteVariance (ξ : Site →₀ ℝ) : ℝ := ξ.sum fun n t => t ^ 2 * Real.log n.1

theorem siteVariance_nonneg : 0 ≤ siteVariance ξ := sum_nonneg fun _ _ => by positivity

@[simp] theorem siteVariance_smul (c : ℝ) : siteVariance (c • ξ) = c ^ 2 * siteVariance ξ := by
  simp [siteVariance, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_pow, mul_assoc]

@[simp] theorem siteVariance_neg : siteVariance (-ξ) = siteVariance ξ := by
  simpa using siteVariance_smul (ξ := ξ) (-1)

/-- A profile: a family of partitions of the sample space, indexed by a real level `t`, the images
of the `sitePartition {n | t ≤ ξ n}` under a local permutation `g`, for finitely supported
coefficients `ξ`. It imitates a decreasing filtration of a vector space. The log of the number of
classes of patterns plays the dimension: it drops by `log q` as `t` passes `ξ n`. This is not the
filtration `F(x)`: the level `t` is compared with coefficients, the index `b` of `F(x)_b` with
values of `X`, and no formula gives `F(x)_t` from the partition at `t`. In the construction a level
becomes a position on an edge in the plane (`Rank.MatrixLayout`). Example: `g = 1`, `ξ m = 1`,
`ξ n = -1` and `ξ = 0` elsewhere. The partition knows all symbols for `t ≤ -1`, all but that at `n`
for `-1 < t ≤ 0`, only that at `m` for `0 < t ≤ 1`, and none for `t > 1`. Example: the sites
`(p, i)`, `i < k`, hold the digits of a residue modulo `p ^ k` and have coefficients `a₀ ≥ a₁ ≥ ⋯`.
At a level `t > 0` the residue is known modulo `p ^ #{i | t ≤ aᵢ}`. -/
@[ext] structure PartitionProfile where
  /-- The partition at the level `t`: the outcomes that can no longer be told apart. -/
  partitionAt : ℝ → Setoid SampleSpace
  /-- The partitions come from a pair `(g, ξ)`. -/
  exists_coeffs : ∃ (g : LocalPerm) (ξ : Site →₀ ℝ),
    partitionAt = fun t => (sitePartition {n | t ≤ ξ n}).comap g⁻¹.1

instance : CoeFun PartitionProfile fun _ => ℝ → Setoid SampleSpace := ⟨PartitionProfile.partitionAt⟩

namespace PartitionProfile

/-- The profile of the coefficients `ξ`: at the level `t` two outcomes are equivalent if they agree
at all sites `n` with `t ≤ ξ n`. Every profile is the image of one of these under a local
permutation (`exists_eq`). -/
def ofCoeffs (ξ : Site →₀ ℝ) : PartitionProfile := ⟨(sitePartition {n | · ≤ ξ n}), 1, ξ, rfl⟩

theorem ofCoeffs_iff : ofCoeffs ξ t ω ω' ↔ ∀ n, t ≤ ξ n → ω n = ω' n := sitePartition_iff

/-- A local permutation transports the partition at each level: the classes for `g • x` are the
images under `g` of those for `x`. So if `g` exchanges the symbols at two sites, it exchanges their
coefficients. -/
instance : MulAction LocalPerm PartitionProfile where
  smul g x := ⟨fun t => (x t).comap g⁻¹.1,
    have ⟨k, ξ, known⟩ := x.exists_coeffs
    ⟨g * k, ξ, known ▸ rfl⟩⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Every profile is the image under a local permutation of the profile of some `ξ`. -/
theorem exists_eq (x : PartitionProfile) : ∃ (g : LocalPerm) (ξ : _), g • ofCoeffs ξ = x :=
  x.exists_coeffs.imp fun _ => .imp fun _ known => .symm (PartitionProfile.ext known)

/-- Outcomes that are equivalent at all levels are equal. -/
theorem eq_of_forall (x : PartitionProfile) (h : ∀ t, x t ω ω') : ω = ω' := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  exact g.1.symm.injective (funext fun n => ofCoeffs_iff.1 (h (ξ n)) n le_rfl)

/-- Outcomes are equivalent for `g • x` if their images under `g⁻¹` are so for `x`. -/
theorem smul_iff {x : PartitionProfile} : (g • x) t ω ω' ↔ x t (g⁻¹.1 ω) (g⁻¹.1 ω') := .rfl

/-! ### Finite support -/

/-- Coefficients supported on `I` compare the symbols off `I` exactly at the levels `t ≤ 0`. -/
theorem ofCoeffs_iff_of_subset (inside : ξ.support ⊆ I) : ofCoeffs ξ t ω ω' ↔
    (∀ n : I, t ≤ ξ n → pattern I ω n = pattern I ω' n) ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  simp only [ofCoeffs_iff, pattern, Subtype.forall, sitePartition_iff, Set.mem_compl_iff, mem_coe]
  -- Split the sites into those in `I` and the others, where `ξ = 0`.
  grind

/-- **Normal form.** For all large finite sets `I` of sites there are relations `r t` on the
patterns on `I` such that two outcomes are equivalent at the level `t` if and only if their patterns
are related by `r t` and, for `t ≤ 0`, they agree at all sites off `I`. -/
theorem eventually_exists_rel_pattern (x : PartitionProfile) :
    ∀ᶠ I in Filter.atTop, ∃ r : ℝ → Pattern I → Pattern I → Prop, ∀ t ω ω',
      x t ω ω' ↔ r t (pattern I ω) (pattern I ω') ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  -- Let `x = g • ofCoeffs ξ`, where `g⁻¹` acts on the patterns on `I` as `e`.
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  filter_upwards [g⁻¹.eventually_mem_localPermsOn, Filter.eventually_ge_atTop ξ.support]
    with I hg inside
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  refine ⟨fun t v w => ∀ n : I, t ≤ ξ n → e v n = e w n, fun t ω ω' => ?_⟩
  rw [smul_iff, ofCoeffs_iff_of_subset inside, he, he, sitePartition_compl_apply hg]

/-! ### Blocks -/

/-- The profile with the coefficient `c` at the sites of `I` and `0` elsewhere: the pattern on `I`
is known at the levels `t ≤ c`, the other symbols at the levels `t ≤ 0`. It names `c ∑ n ∈ I, X n`.
Example: `block 1 I` is the partition by the pattern on `I` at the levels in `(0, 1]`, and its
variance `∑ log q` is the entropy of that pattern. -/
abbrev block (c : ℝ) (I : Finset Site) : PartitionProfile := ofCoeffs (.indicator I fun _ _ => c)

/-- The coefficients of `block (-1) I` are the negatives of those of `block 1 I`. -/
theorem block_neg (I : Finset Site) : block (-1) I = ofCoeffs (-.indicator I fun _ _ => 1) :=
  congrArg ofCoeffs (by ext; grind [Finsupp.neg_apply, Finsupp.indicator_apply])

/-- A block compares the patterns on `I` up to the level `c`, and the other symbols up to `0`. -/
theorem block_iff {c : ℝ} : block c I t ω ω' ↔
    (t ≤ c → pattern I ω = pattern I ω') ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  simp [ofCoeffs_iff_of_subset (Finsupp.support_indicator_subset ..), funext_iff,
    forall_comm (α := t ≤ c), Finsupp.indicator_apply, -Subtype.forall]

/-- A local permutation on `I` fixes each block on `I`, as it permutes the patterns on `I` and keeps
the other symbols. -/
theorem smul_block (hg : g.1 ∈ localPermsOn I) (c : ℝ) : g • block c I = block c I := by
  replace hg : g⁻¹.1 ∈ localPermsOn I := inv_mem hg
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  ext
  rw [smul_iff, block_iff, block_iff, he, he, e.apply_eq_iff_eq, sitePartition_compl_apply hg]

/-- A local permutation that leaves the pattern on `I` of every outcome unchanged fixes
`block 1 I`. -/
theorem smul_block_one (hg : g • pattern I = pattern I) : g • block 1 I = block 1 I := by
  have compares {t ω ω'} :
      block 1 I t ω ω' ↔ (t ≤ 1 → pattern I ω = pattern I ω') ∧ (t ≤ 0 → ω = ω') := by
    simp only [block_iff, funext_iff, pattern, Subtype.forall, sitePartition_iff, Set.mem_compl_iff]
    -- At the levels `t ≤ 0` the block compares all symbols, as `0 ≤ 1`.
    grind
  have fixed (ω) : pattern I (g⁻¹.1 ω) = pattern I ω := congrFun hg ω
  ext
  rw [smul_iff, compares, compares, fixed, fixed, g⁻¹.1.apply_eq_iff_eq]

/-! ### Dilations -/

/-- The common refinement of the partitions for `ξ` at all levels `s` with `t ≤ c s` is the
partition for `c ξ` at the level `t`. -/
theorem iInf_dilate (c : ℝ≥0) (ξ : Site →₀ ℝ) (t : ℝ) :
    ⨅ (s) (_ : t ≤ c * s), sitePartition {n | s ≤ ξ n} = sitePartition {n | t ≤ (c • ξ) n} := by
  ext ω ω'
  simp only [Setoid.iInf_iff, sitePartition_iff]
  exact ⟨fun h n le => h (ξ n) le n (le_refl (ξ n)),
    fun h s le n later => h n (le.trans (mul_le_mul_of_nonneg_left later c.2))⟩

/-- The profile of `ξ = 0`: discrete at the levels `t ≤ 0`, with one class at the levels `t > 0`. -/
instance : Zero PartitionProfile := ⟨ofCoeffs 0⟩

/-- Dilation of the level by `c ≥ 0`: the partition at `t` is the common refinement of those at the
levels `s` with `t ≤ c s`. It multiplies the coefficients by `c`; this form also covers `c = 0`. -/
instance : SMul ℝ≥0 PartitionProfile where
  smul c x := ⟨fun t => ⨅ (s) (_ : t ≤ c * s), x s, x.exists_coeffs.imp fun g ⟨ξ, known⟩ =>
    ⟨c • ξ, by simp only [known, ← iInf_dilate, Setoid.comap_iInf]⟩⟩

theorem ofCoeffs_zero : ofCoeffs 0 = 0 := rfl

theorem zero_iff : (0 : PartitionProfile) t ω ω' ↔ (t ≤ 0 → ω = ω') :=
  ofCoeffs_iff.trans (by simp [funext_iff, forall_comm (β := t ≤ 0)])

/-- Dilating the profile of `ξ` by `c` gives the profile of `c ξ`. -/
theorem ofCoeffs_smul (c : ℝ≥0) (ξ) : ofCoeffs (c • ξ) = c • ofCoeffs ξ :=
  PartitionProfile.ext (funext fun t => (iInf_dilate c ξ t).symm)

/-- Local permutations fix the zero profile. -/
protected theorem smul_zero (g : LocalPerm) : g • (0 : PartitionProfile) = 0 := by
  ext
  exact zero_iff.trans (by simp [zero_iff])

/-- Dilation of the level commutes with local permutations, as common refinements do. -/
theorem localPerm_nnreal_smul_comm (g : LocalPerm) (c : ℝ≥0) (x : PartitionProfile) :
    g • c • x = c • g • x := by
  refine PartitionProfile.ext (funext fun _ => ?_)
  exact (Setoid.comap_iInf ..).trans (iInf_congr fun _ => Setoid.comap_iInf ..)

/-- In the coordinates `(g, ξ)`, dilation by `c` keeps `g` and multiplies `ξ` by `c`. -/
theorem nnreal_smul_smul_ofCoeffs (c : ℝ≥0) (g : LocalPerm) (ξ) :
    c • g • ofCoeffs ξ = g • ofCoeffs (c • ξ) := by
  rw [ofCoeffs_smul, localPerm_nnreal_smul_comm]

instance : MulActionWithZero ℝ≥0 PartitionProfile where
  one_smul x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    rw [nnreal_smul_smul_ofCoeffs, one_smul]
  mul_smul _ _ x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    simp only [nnreal_smul_smul_ofCoeffs, mul_smul]
  smul_zero c := (ofCoeffs_smul c 0).symm.trans (congrArg _ (smul_zero c))
  zero_smul x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    rw [nnreal_smul_smul_ofCoeffs, zero_smul, ofCoeffs_zero, PartitionProfile.smul_zero]

end PartitionProfile

end Discrete

end
end

/- Original module New.Model.Gaussian.Profile.Copies -/
@[expose] public section

/-!
# Copies and rotations of profiles

This file belongs to step 3 of the overview (Gaussian model). It builds the monoid `Symmetry`, under
which convex log volumes are invariant and models equivariant; a Gaussian rank is invariant under
local permutations, and a rotation takes it to another one. A profile `x = g • ofCoeffs ξ`
(`Profile.Basic`) names a centred Gaussian variable `X = ∑ ξ n X n`, summed over the sites
`n = (q, l)`; call `l` the index of the site. The sites with even and with odd index are two copies
of all sites. For `c₀, c₁ ≥ 0` with `c₀² + c₁² = 1` (`UnitPair`) the *rotation* `rotation c` takes
`x` to the profile `c₀ x ⊕ c₁ x` (`rotate`) that is `c₀ x` on the first copy and `c₁ x` on
the second; it names `c₀ X + c₁ X'` for an independent copy `X'`. Rotations and local permutations
generate `Symmetry`.

Main idea: an injection `e` of the indices agrees on a finite set `D` of sites with a local
permutation `g` (`relabelOn e D`). For large `D` a profile `x` compares patterns on `D` and treats
all other sites alike, so `g • x` is `x` moved along `e` (`eventually_relabelOn_smul`). "Limit"
below means this equality for all large `D`; no topology is involved. So invariance under local
permutations passes to the copies `x ⊕ 0` and `0 ⊕ x`
(`eventually_smul_eq_copy`). A local permutation exchanges the two copies
(`exists_smul_copy_eq_copy_rev`), which `Model.Rotation` uses to show that copies are orthogonal.
And on finitely many given profiles any two rotations commute up to a local permutation
(`exists_smul_rotate_rotate`), so rotations of ranks commute (`Rank.Defs`). Steps 5 and 6 use this
fact on random variables: independent ones can be moved to different copies
(`Independent.exists_smul_eq_comp_restrictCopy`).

The `a`-th copy, `a = 0, 1`: of an index, `indexCopy a l = 2 l + a`; of a site, `siteCopy a`; of a
variable `Z`, `Z ∘ restrictCopy a`, which reads `Z` on these sites; of a profile, `Symmetry.copy a`.
-/

open Finset Filter Function
open scoped NNReal

noncomputable section

namespace Discrete

/-! ### Copies of the sites -/

variable (e : ℕ ↪ ℕ) (a : Fin 2) {J D : Finset Site}

/-- The embedding `(q, l) ↦ (q, e l)` of the sites into themselves. -/
def relabelSite : Site ↪ Site := .prodMap (.refl _) e

/-- The outcome whose symbol at the site `(q, l)` is that of `ω` at `(q, e l)`. -/
def relabel (ω : SampleSpace) : SampleSpace := fun n => ω (relabelSite e n)

/-- If `X` depends only on the sites in `D`, then `X ∘ relabel e` depends only on their images. -/
theorem _root_.Function.FactorsThrough.comp_relabel {α : Type} {X : SampleSpace → α}
    (hX : X.FactorsThrough (pattern D)) :
    (X ∘ relabel e).FactorsThrough (pattern (D.map (relabelSite e))) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨_, mem_map_of_mem _ n.2⟩)

/-- The map `l ↦ 2 l + a` of the indices of sites, for `a = 0, 1`. -/
def indexCopy : ℕ ↪ ℕ := ⟨(2 * · + a), fun _ => by grind⟩

/-- The embedding `(q, l) ↦ (q, 2 l + a)` of the sites into themselves, for `a = 0, 1`. The two
images are disjoint and cover all sites. -/
abbrev siteCopy : Site ↪ Site := relabelSite (indexCopy a)

/-- The outcome formed by the symbols of `ω` on the `a`-th copy of the sites: the `a`-th projection
of the sample space, seen as its own square. -/
abbrev restrictCopy : SampleSpace → SampleSpace := relabel (indexCopy a)

/-- A property holds at all sites if and only if it holds on both copies. -/
theorem forall_site {p : Site → Prop} : (∀ n, p n) ↔ ∀ a m, p (siteCopy a m) :=
  ⟨fun h _ _ => h _, fun h (q, l) => Nat.div_add_mod l 2 ▸ h (.ofNat 2 l) (q, l / 2)⟩

variable {a} in
theorem siteCopy_inj {b : Fin 2} {m n : Site} : siteCopy a m = siteCopy b n ↔ a = b ∧ m = n := by
  change (m.1, 2 * m.2 + a) = (n.1, 2 * n.2 + b) ↔ _
  grind

theorem disjoint_map_siteCopy : Disjoint (J.map (siteCopy 0)) (D.map (siteCopy 1)) :=
  disjoint_left.2 (by simp [siteCopy_inj, -Prod.forall, -Prod.exists])

theorem symbol_congr (ω : SampleSpace) {q l l'} (eq : l = l') : ω (q, l) = ω (q, l') := eq ▸ rfl

/-- The sample space is its own square: an outcome is the pair of its restrictions to the two copies
of the sites, as each site lies in exactly one copy. -/
theorem bijective_restrictCopy : Bijective fun (ω : SampleSpace) a => restrictCopy a ω :=
  -- The pairs of a copy and a site are in bijection with the sites. Reindex by them and curry.
  have sites : Bijective fun p : Σ _, Site => siteCopy p.1 p.2 :=
    ⟨fun _ _ => by simp [siteCopy_inj, Sigma.ext_iff], forall_site.2 fun a n => ⟨⟨a, n⟩, rfl⟩⟩
  (((Equiv.ofBijective _ sites).piCongrLeft Discrete.Symbol).symm.trans
    (.piCurry fun _ => Discrete.Symbol)).bijective

/-- **Two local permutations act as one.** For local permutations `k 0`, `k 1` some `g` acts as
`k a` on the `a`-th copy of the sites. This is stated for the inverses, which move partitions. -/
theorem exists_restrictCopy_inv_apply (k : Fin 2 → LocalPerm) : ∃ g : LocalPerm,
    ∀ a ω, restrictCopy a (g⁻¹.1 ω) = (k a)⁻¹.1 (restrictCopy a ω) := by
  -- Let `u` act on the factors of the square by the inverses of the `k a`, and put `g = u⁻¹`.
  let split := Equiv.ofBijective _ bijective_restrictCopy
  let u := split.symm.permCongr (.piCongrRight fun a => (k a)⁻¹.1)
  have acts (a ω n) : u ω (siteCopy a n) = (k a)⁻¹.1 (restrictCopy a ω) n :=
    congrFun₂ (split.apply_symm_apply _) a n
  suffices mem : u ∈ localPerms from ⟨⟨u, mem⟩⁻¹, fun a ω => funext (acts a ω)⟩
  -- If both live on `D`, then `u` keeps the symbols off the union `I` of the two copies of `D`.
  obtain ⟨D, hk⟩ := (eventually_all.2 fun a => (k a)⁻¹.eventually_mem_localPermsOn).exists
  let I := univ.biUnion (D.map <| siteCopy ·)
  have outside (ω a n) (hn : siteCopy a n ∉ I) : u ω (siteCopy a n) = restrictCopy a ω n := by
    rw [acts, apply_eq_of_mem_localPermsOn (hk a)]
    simpa [I, siteCopy_inj, -Prod.exists] using hn
  -- A new symbol is a local variable that is read on one of the copies.
  have inside (a n) : DependsOnFinite (u · (siteCopy a n)) := by
    obtain ⟨_, known⟩ : DependsOnFinite ((k a)⁻¹.1 · n) := (dependsOnFinite_apply n).smul (k a)
    simp only [acts]
    exact ⟨_, known.comp_relabel _⟩
  exact mem_localPerms (fun ω => forall_site.2 (outside ω)) (forall_site.2 fun a n _ => inside a n)

/-! ### A change of the indices is a limit of local permutations

Example: let `e l = 2 l`, and let `ξ` be supported on `D = {(2, 0), (2, 1)}`. Moving `ofCoeffs ξ`
along `e` puts the two coefficients at `(2, 0)` and `(2, 2)`. The exchange `g` of the sites `(2, 1)`
and `(2, 2)`, a local permutation, does the same. For `g • ofCoeffs ξ` compares the outcomes
`g⁻¹ ω`, and the symbol of `g⁻¹ ω` at `(2, 1)` is that of `ω` at `(2, 2)`, as for `relabel e ω`.
So sites and coefficients move forward along `e`, and outcomes are pulled back.

A local permutation `g` moves a random variable `X` to `g • X = X ∘ g⁻¹`. `DependsOnFinite X` says
that `X` depends on finitely many sites. `Uniform X` says that it does and takes all values of its
type with equal probability. `Independent X Y` says that `X` is a function of `E` and `Y` of `E'`
for a uniform pair `(E, E')`. -/

variable (D) in
/-- Let `e` be an injection of the indices and `D` a finite set of sites. Some local permutation `g`
moves each site `(q, l)` of `D` to `(q, e l)`, and the other sites onto those off the image of `D`.
So `g⁻¹ ω` has the pattern of `relabel e ω` on `D`, and `g⁻¹ ω`, `g⁻¹ ω'` agree off `D` if and only
if `ω`, `ω'` agree off the image of `D`. -/
theorem exists_localPerm_permuting_sites : ∃ g : LocalPerm,
    (∀ ω, pattern D (g⁻¹.1 ω) = pattern D (relabel e ω)) ∧
      ∀ ω ω', sitePartition Dᶜ (g⁻¹.1 ω) (g⁻¹.1 ω') ↔ sitePartition (relabelSite e '' D)ᶜ ω ω' := by
  -- For each size `q` extend `e` to a permutation of the set `L` of the indices of the sites in `D`
  -- and in its image.
  let I := D ∪ D.map (relabelSite e)
  have extend (q) : ∃ σ : Equiv.Perm ℕ, ∀ l, ((q, l) ∈ D → σ l = e l) ∧ ((q, l) ∉ I → σ l = l) := by
    let L := I.preimage (q, ·) (Prod.mk_right_injective q).injOn
    have maps : {l : L | (q, l.1) ∈ D}.MapsTo (e ·.1) L :=
      fun _ hl => mem_preimage.2 (mem_union_right _ (mem_map_of_mem _ hl))
    obtain ⟨σ, hσ⟩ := maps.exists_equiv_extend_of_card_eq (by simp) (by simp [Set.InjOn])
    refine ⟨.ofSubtype σ, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · exact (Equiv.Perm.ofSubtype_apply_coe σ ⟨l, by grind [mem_preimage]⟩).trans (hσ _ hl)
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simpa [L])
  choose σ copied outside using extend
  -- Reading the symbols at the permuted sites is a local permutation. Take its inverse.
  let π := Equiv.prodCongrRight σ
  let read : LocalPerm := ⟨(π.piCongrLeft Discrete.Symbol).symm,
    mem_localPerms (fun ω _ hn => symbol_congr ω (outside _ _ hn)) fun n _ =>
      dependsOnFinite_apply (π n)⟩
  refine ⟨read⁻¹, fun ω => funext fun n => symbol_congr ω (copied _ _ n.2), fun ω ω' => ?_⟩
  -- As `π` maps `D` onto its image under `e`, it maps the complements onto each other.
  have image : relabelSite e '' D = π '' D :=
    Set.image_congr fun n hn => Prod.ext rfl (copied _ _ hn).symm
  rw [image, ← π.image_compl, sitePartition_iff, sitePartition_iff, Set.forall_mem_image]
  -- Both sides say that `ω` and `ω'` agree at the sites `π n` with `n` off `D`.
  rfl

variable (D) in
/-- A local permutation that permutes the sites as the injection `e` of the indices does on the
finite set `D`. The map `relabel e` need not be a local permutation; the inverses of these agree
with it on larger and larger sets. -/
def relabelOn : LocalPerm := (exists_localPerm_permuting_sites e D).choose

/-- On `D` the inverse of `relabelOn e D` agrees with `relabel e`. -/
theorem pattern_relabelOn_inv (ω) : pattern D ((relabelOn e D)⁻¹.1 ω) = pattern D (relabel e ω) :=
  (exists_localPerm_permuting_sites e D).choose_spec.1 ω

/-- The outcomes `g⁻¹ ω`, `g⁻¹ ω'` for `g = relabelOn e D` agree off `D` if and only if
`relabel e ω`, `relabel e ω'` do and `ω`, `ω'` agree off the image of `e`. -/
theorem sitePartition_relabelOn_inv (ω ω') :
    sitePartition Dᶜ ((relabelOn e D)⁻¹.1 ω) ((relabelOn e D)⁻¹.1 ω') ↔
      sitePartition Dᶜ (relabel e ω) (relabel e ω') ∧
        sitePartition (Set.range (relabelSite e))ᶜ ω ω' := by
  -- A site off the image of `D` is the image of a site off `D`, or not an image.
  refine ((exists_localPerm_permuting_sites e D).choose_spec.2 ..).trans ?_
  simp only [(relabelSite e).injective.compl_image_eq, sitePartition_iff, Set.forall_mem_union,
    Set.forall_mem_image]
  rfl

/-- **Relabelling is a limit of local permutations.** A profile `x` gives for each real level `t` a
partition `x t` of the outcomes. Let `y` be `x` moved along `e`: for `y`, `ω` and `ω'` are
equivalent at the level `t` if and only if `relabel e ω` and `relabel e ω'` are so for `x` and, when
`t ≤ 0`, the outcomes `ω` and `ω'` agree at the sites `(q, l)` with `l` not a value of `e`. The last
clause is how a profile treats a site of coefficient zero: its symbol is known up to the level `0`
and not above. Then the local permutation `relabelOn e D` takes `x` to `y` for all large finite sets
`D` of sites. -/
theorem PartitionProfile.eventually_relabelOn_smul {x y : PartitionProfile}
    (read : ∀ t ω ω', y t ω ω' ↔ x t (relabel e ω) (relabel e ω') ∧
      (t ≤ 0 → sitePartition (Set.range (relabelSite e))ᶜ ω ω')) :
    ∀ᶠ D in atTop, relabelOn e D • x = y := by
  -- Put `x` into the normal form on `D` on both sides: a relation between patterns on `D` and, for
  -- `t ≤ 0`, agreement off `D`.
  filter_upwards [x.eventually_exists_rel_pattern] with D ⟨r, normal⟩
  ext t ω ω'
  calc (relabelOn e D • x) t ω ω'
    _ ↔ r t (pattern D (relabel e ω)) (pattern D (relabel e ω')) ∧
        (t ≤ 0 → sitePartition Dᶜ (relabel e ω) (relabel e ω') ∧
          sitePartition (Set.range (relabelSite e))ᶜ ω ω') := by
        simp only [smul_iff, normal, pattern_relabelOn_inv, sitePartition_relabelOn_inv]
    _ ↔ y t ω ω' := by rw [read, normal, imp_and, and_assoc]

section

variable {α β : Type} {X : SampleSpace → α} {Y : SampleSpace → β}

/-- If `X` depends on finitely many sites, then `relabelOn e D` takes it to `X ∘ relabel e` for all
large `D`. -/
theorem DependsOnFinite.eventually_smul_eq (hX : DependsOnFinite X) :
    ∀ᶠ D in atTop, relabelOn e D • X = X ∘ relabel e := by
  filter_upwards [hX.eventually_factorsThrough] with D hD
  exact funext fun ω => hD (pattern_relabelOn_inv e ω)

/-- A copy of a uniform variable is uniform. -/
theorem Uniform.comp_restrictCopy (hX : Uniform X) : Uniform (X ∘ restrictCopy a) :=
  (hX.dependsOnFinite.eventually_smul_eq (indexCopy a)).exists.elim fun _ eq => eq ▸ hX.smul _

/-- Variables of finitely many sites are independent when they are read on different copies. -/
theorem DependsOnFinite.independent_comp_restrictCopy (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    Independent (X ∘ restrictCopy 0) (Y ∘ restrictCopy 1) :=
  have ⟨⟨_, hX⟩, _, hY⟩ := And.intro hX hY
  (independent_pattern disjoint_map_siteCopy).mono (hX.comp_relabel _) (hY.comp_relabel _)

/-- If `X` and `Y` are independent (so depend on finitely many sites), one local permutation takes
`X` to its first copy and `Y` to its second copy. -/
theorem Independent.exists_smul_eq_comp_restrictCopy (h : Independent X Y) :
    ∃ g : LocalPerm, g • X = X ∘ restrictCopy 0 ∧ g • Y = Y ∘ restrictCopy 1 := by
  -- Let `X` and `Y` be functions of the members of a uniform pair `(E, E')`. The first copy of `E`
  -- and the second copy of `E'` form a uniform pair too, so some `g` takes one pair to the other.
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  have copies : Uniform (pair (E ∘ restrictCopy 0) (E' ∘ restrictCopy 1)) :=
    (both.fst.dependsOnFinite.independent_comp_restrictCopy both.snd.dependsOnFinite).uniform_pair
      (both.fst.comp_restrictCopy 0) (both.snd.comp_restrictCopy 1)
  exact (both.exists_smul_eq_and copies).imp fun _ => .imp (congrArg (f ∘ ·)) (congrArg (f' ∘ ·))

end

/-! ### Rotations and copies -/

/-- A point `(c₀, c₁) = (c 0, c 1)` of the unit circle with both coordinates `≥ 0`, the parameter of
a rotation. -/
structure UnitPair where
  /-- The two coordinates. -/
  toFun : Fin 2 → ℝ≥0
  /-- The point lies on the unit circle. -/
  sq_add_sq : toFun 0 ^ 2 + toFun 1 ^ 2 = 1

instance : CoeFun UnitPair fun _ => Fin 2 → ℝ≥0 := ⟨UnitPair.toFun⟩

/-- For `s, t ≥ 0` the vector `(√s, √t)` is `√(s + t)` times a point of the unit circle. -/
theorem UnitPair.exists_mul_sqrt_eq (s t : ℝ≥0) :
    ∃ c : UnitPair, c 0 * .sqrt (s + t) = .sqrt s ∧ c 1 * .sqrt (s + t) = .sqrt t := by
  obtain zero | ne := eq_or_ne (s + t) 0
  · exact ⟨⟨![1, 0], by simp⟩, by simp_all⟩
  · refine ⟨⟨![.sqrt (s / (s + t)), .sqrt (t / (s + t))], ?_⟩, by simp [← NNReal.sqrt_mul, ne]⟩
    simp [← add_div, ne]

variable (c : UnitPair)

/-- The linear map on coefficients that gives the `a`-th copy of the site `n` the coefficient
`c a * ξ n`. -/
def rotateCoeffs : Module.End ℝ (Site →₀ ℝ) := ∑ a, c a • Finsupp.lmapDomain ℝ ℝ (siteCopy a)

theorem rotateCoeffs_apply (ξ n) : rotateCoeffs c ξ (siteCopy a n) = (c a • ξ) n := by
  fin_cases a <;>
    simp [rotateCoeffs, Finsupp.mapDomain_apply, (siteCopy _).injective, siteCopy_inj, -Prod.exists]

/-- A rotation keeps the variance, as the two copies of the sites are disjoint. -/
theorem siteVariance_rotateCoeffs (ξ) : siteVariance (rotateCoeffs c ξ) = siteVariance ξ :=
  calc _ = siteVariance ((c 0 • ξ).embDomain (siteCopy 0) + (c 1 • ξ).embDomain (siteCopy 1)) := by
        simp [rotateCoeffs, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_smul]
    _ = siteVariance (c 0 • ξ) + siteVariance (c 1 • ξ) := by
        rw [siteVariance, Finsupp.sum_add_index_of_disjoint disjoint_map_siteCopy]
        exact congrArg₂ _ Finsupp.sum_embDomain Finsupp.sum_embDomain
    _ = _ := by
        simp [NNReal.smul_def, ← add_mul, ← NNReal.coe_pow, ← NNReal.coe_add, c.sq_add_sq]

namespace PartitionProfile

/-- Outcomes are equivalent for the rotated coefficients if and only if they are so for `c a • ξ` on
the `a`-th copy of the sites, for both `a`. -/
theorem ofCoeffs_rotateCoeffs_iff {ξ t ω ω'} : ofCoeffs (rotateCoeffs c ξ) t ω ω' ↔
    ∀ a, ofCoeffs (c a • ξ) t (restrictCopy a ω) (restrictCopy a ω') := by
  rw [ofCoeffs_iff, forall_site]
  simp only [rotateCoeffs_apply]
  exact forall_congr' fun _ => ofCoeffs_iff.symm

/-- The profile `c₀ x ⊕ c₁ x` that is `c a • x` on the `a`-th copy of the sites: two outcomes are
equivalent at the level `t` if for both `a` their restrictions to the `a`-th copy are equivalent for
`c a • x`. It names `c₀ X + c₁ X'`, where `X` is the variable of `x` and `X'` an independent copy;
as `c₀² + c₁² = 1`, this has the law of `X`. Example: the coefficient `1` at the site `(q, 0)`
becomes `c₀` at `(q, 0)` and `c₁` at `(q, 1)`. -/
def rotate (x : PartitionProfile) : PartitionProfile where
  partitionAt t := ⨅ a, ((c a • x) t).comap (restrictCopy a)
  exists_coeffs := by
    -- For `x = g • ofCoeffs ξ` rotate `ξ`, and let `k` act as `g` on both copies.
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨k, acts⟩ := exists_restrictCopy_inv_apply fun _ => g
    simp only [nnreal_smul_smul_ofCoeffs]
    refine ⟨k, rotateCoeffs c ξ, ?_⟩
    ext t ω ω'
    calc _ ↔ ∀ a, (g • ofCoeffs (c a • ξ)) t (restrictCopy a ω) (restrictCopy a ω') :=
          Setoid.iInf_iff
      _ ↔ (k • ofCoeffs (rotateCoeffs c ξ)) t ω ω' := by
          simp only [smul_iff, ofCoeffs_rotateCoeffs_iff, acts]

/-! ### Symmetries -/

/-- The symmetries of profiles: the monoid of maps that the local permutations and the rotations
generate. It is not a group, since a copy is not surjective. Convex log volumes are invariant under
symmetries, and symmetries act on lattices and models. -/
def Symmetry : Type := Submonoid.closure (M := Function.End PartitionProfile)
  (.range (MulAction.toEndHom (M := LocalPerm)) ∪ .range rotate)
deriving Monoid

instance : MulAction Symmetry PartitionProfile := Submonoid.mulAction _

/-- A local permutation as a symmetry. -/
def Symmetry.ofLocalPerm : LocalPerm →* Symmetry :=
  MulAction.toEndHom.codRestrict _ fun g => Submonoid.subset_closure (.inl ⟨g, rfl⟩)

namespace Symmetry

variable {X : Type*} [MulAction Symmetry X]

/-- An action of `Symmetry` restricts along `ofLocalPerm` to one of the local permutations. On
profiles this is, by definition, the action of `Profile.Basic`. -/
instance (priority := low) : MulAction LocalPerm X := .compHom X ofLocalPerm

theorem ofLocalPerm_smul (g : LocalPerm) (x : X) : ofLocalPerm g • x = g • x := rfl

/-- If the symmetries act by isometries, so do the local permutations. -/
instance [PseudoEMetricSpace X] [IsIsometricSMul Symmetry X] : IsIsometricSMul LocalPerm X :=
  ⟨(isometry_smul _ <| ofLocalPerm ·)⟩

/-- If the symmetries commute with dilations, so do the local permutations. -/
instance [SMul ℝ≥0 X] [SMulCommClass Symmetry ℝ≥0 X] : SMulCommClass LocalPerm ℝ≥0 X :=
  ⟨(smul_comm <| ofLocalPerm ·)⟩

end Symmetry

/-- The rotation `x ↦ c₀ x ⊕ c₁ x` (`rotate`) as a symmetry. -/
def Symmetry.rotation : Symmetry := ⟨rotate c, Submonoid.subset_closure (.inr ⟨c, rfl⟩)⟩

open Symmetry (rotation)

/-- Outcomes are equivalent for `c₀ x ⊕ c₁ x` if and only if they are so on both copies. -/
theorem rotation_smul_iff {x : PartitionProfile} {t ω ω'} :
    (rotation c • x) t ω ω' ↔ ∀ a, (c a • x) t (restrictCopy a ω) (restrictCopy a ω') :=
  Setoid.iInf_iff

/-- The `a`-th copy: it takes `x` to the profile that is `x` on the `a`-th copy of the sites and
zero on the other, the rotation by `(1, 0)` or `(0, 1)`. This stands for a variable with the law
of `x`, and copies on different sides stand for independent ones. -/
abbrev Symmetry.copy : Symmetry := .rotation ⟨Pi.single a 1, by fin_cases a <;> simp⟩

open Symmetry (copy)

/-- The `a`-th copy of `x` compares outcomes by `x` on the `a`-th copy of the sites and, like the
zero profile, by all symbols on the other copy at the levels `t ≤ 0`. -/
theorem copy_smul_iff {x : PartitionProfile} {t ω ω'} :
    (copy a • x) t ω ω' ↔ x t (restrictCopy a ω) (restrictCopy a ω') ∧
      (t ≤ 0 → restrictCopy a.rev ω = restrictCopy a.rev ω') := by
  -- The two sides of the rotation are `1 • x = x` and `0 • x = 0`.
  have sides : (copy a • x) t ω ω' ↔ ((1 : ℝ≥0) • x) t (restrictCopy a ω) (restrictCopy a ω') ∧
      ((0 : ℝ≥0) • x) t (restrictCopy a.rev ω) (restrictCopy a.rev ω') := by
    rw [rotation_smul_iff, Fin.forall_fin_two]
    fin_cases a
    · rfl
    · exact and_comm
  rw [sides, one_smul, zero_smul, zero_iff]

/-- A property of local permutations and rotations that passes to products holds for all
symmetries. -/
@[elab_as_elim] theorem Symmetry.induction_on {P : Symmetry → Prop} (φ)
    (renamed : ∀ g, P (ofLocalPerm g)) (rotated : ∀ c, P (rotation c))
    (mul : ∀ φ φ', P φ → P φ' → P (φ * φ')) : P φ := by
  refine Submonoid.closure_induction (motive := fun φ mem => P ⟨φ, mem⟩) ?_ (renamed 1)
    (fun _ _ _ _ => mul _ _) φ.2
  rintro _ (⟨g, rfl⟩ | ⟨c, rfl⟩)
  exacts [renamed g, rotated c]

/-! ### Laws of rotations -/

theorem rotate_ofCoeffs (ξ) : rotation c • ofCoeffs ξ = ofCoeffs (rotateCoeffs c ξ) := by
  ext
  rw [rotation_smul_iff, ofCoeffs_rotateCoeffs_iff]
  exact forall_congr' fun a => by rw [ofCoeffs_smul]

/-- For each local permutation `g` some `k` takes `c₀ x ⊕ c₁ x` to `c₀ (g x) ⊕ c₁ (g x)` for all `c`
and `x`: it acts as `g` on both copies of the sites. -/
theorem exists_smul_rotate (g : LocalPerm) : ∃ k : LocalPerm,
    ∀ (c : UnitPair) (x : PartitionProfile), k • rotation c • x = rotation c • g • x := by
  refine (exists_restrictCopy_inv_apply fun _ => g).imp fun _ acts c x => ?_
  ext
  rw [smul_iff, rotation_smul_iff, rotation_smul_iff]
  exact forall_congr' fun a => by rw [acts, acts, ← smul_iff, localPerm_nnreal_smul_comm]

/-- Symmetries commute with dilations of the level. -/
instance : SMulCommClass Symmetry ℝ≥0 PartitionProfile where
  smul_comm φ t := by
    induction φ using Symmetry.induction_on with
    | renamed g => exact localPerm_nnreal_smul_comm g t
    | rotated c =>
      -- A rotation is linear in the coefficients.
      intro x
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      obtain ⟨k, moved⟩ := exists_smul_rotate g
      simp only [nnreal_smul_smul_ofCoeffs, ← moved, rotate_ofCoeffs, LinearMap.map_smul_of_tower]
    | mul _ _ left right => exact fun x => by rw [mul_smul, right, left, mul_smul]

/-- Symmetries fix the zero profile. -/
@[simp] theorem Symmetry.smul_zero (φ : Symmetry) : φ • (0 : PartitionProfile) = 0 := by
  simpa using smul_comm φ (0 : ℝ≥0) (0 : PartitionProfile)

/-- One local permutation moves the first copies `x ⊕ 0` as `g 0` moves `x`, and the second copies
`0 ⊕ x` as `g 1` moves `x`. -/
theorem exists_smul_copy (g : Fin 2 → LocalPerm) : ∃ k : LocalPerm,
    ∀ a (x : PartitionProfile), k • copy a • x = copy a • g a • x := by
  refine (exists_restrictCopy_inv_apply g).imp fun _ acts a x => ?_
  ext
  rw [smul_iff, copy_smul_iff, copy_smul_iff, smul_iff]
  -- On the other copy all symbols are compared, and a permutation keeps equality.
  simp only [acts, Equiv.apply_eq_iff_eq]

/-- **A copy is a limit of local permutations.** The `a`-th copy of `x` is `x` on the `a`-th copy of
the sites and zero on the other. For all large finite sets `D` of sites it equals the image of `x`
under the local permutation that carries `D` to its `a`-th copy. -/
theorem eventually_smul_eq_copy (x : PartitionProfile) :
    ∀ᶠ D in atTop, relabelOn (indexCopy a) D • x = copy a • x := by
  refine eventually_relabelOn_smul _ fun t ω ω' => ?_
  -- The sites off the `a`-th copy form the other copy.
  have other : (Set.range (siteCopy a))ᶜ = Set.range (siteCopy a.rev) :=
    Set.ext <| forall_site.2 fun b n => by
      fin_cases a <;> fin_cases b <;> simp [siteCopy_inj, -Prod.exists]
  rw [copy_smul_iff, other, sitePartition_iff, Set.forall_mem_range, funext_iff]
  -- Both sides compare by `x` on the `a`-th copy and, for `t ≤ 0`, all symbols on the other copy.
  rfl

/-- A permutation `e` of the indices acts on finitely many profiles as a local permutation does: if
each `y i` is the profile `x i` read at the sites moved by `e`, then one local permutation takes all
`x i` to the `y i`. -/
theorem exists_smul_eq_of_relabel (e : Equiv.Perm ℕ) {ι : Type} [Finite ι]
    {x y : ι → PartitionProfile}
    (read : ∀ i t ω ω', x i t (relabel e ω) (relabel e ω') ↔ y i t ω ω') :
    ∃ k : LocalPerm, ∀ i, k • x i = y i :=
  -- As `e` is onto, no site lies off its image.
  have moved (i) : ∀ᶠ D in atTop, relabelOn e D • x i = y i :=
    eventually_relabelOn_smul _ (by simp [read, sitePartition_iff, relabelSite])
  (eventually_all.2 moved).exists.elim fun _ all => ⟨_, all⟩

/-- **The two copies can be exchanged.** The copies of a profile `x` are `x ⊕ 0`, on the sites with
even index, and `0 ⊕ x`, on those with odd index. One permutation of the sample space that involves
finitely many sites takes `z 0 ⊕ 0` to `0 ⊕ z 0` and `0 ⊕ z 1` to `z 1 ⊕ 0`. -/
theorem exists_smul_copy_eq_copy_rev (z : Fin 2 → PartitionProfile) :
    ∃ k : LocalPerm, ∀ a, k • copy a • z a = copy a.rev • z a := by
  -- Let `e` change the last binary digit of the indices.
  let flip (l : ℕ) := l / 2 * 2 + (1 - l % 2)
  let e := Involutive.toPerm flip fun _ => by grind
  have copies (a ω) : restrictCopy a (relabel e ω) = restrictCopy a.rev ω := funext fun n =>
    symbol_congr ω (show flip (2 * n.2 + a) = 2 * n.2 + a.rev by grind)
  exact exists_smul_eq_of_relabel e fun a t ω ω' => by simp only [copy_smul_iff, copies]

/-- **Rotations commute up to a local permutation.** Apply the rotations `x ↦ c₀ x ⊕ c₁ x` and
`x ↦ d₀ x ⊕ d₁ x` in the two orders to finitely many profiles `x i`. One permutation of the sample
space that involves finitely many sites takes the results in one order to those in the other. -/
theorem exists_smul_rotate_rotate (d : UnitPair) {ι : Type} [Finite ι] (x : ι → PartitionProfile) :
    ∃ k : LocalPerm, ∀ i, k • rotation c • rotation d • x i = rotation d • rotation c • x i := by
  -- Let `e` exchange the last two binary digits of the indices.
  let swap (l : ℕ) := l / 4 * 4 + l % 2 * 2 + l / 2 % 2
  let e := Involutive.toPerm swap fun _ => by grind
  let quarter (a b ω) := restrictCopy b (restrictCopy a ω)
  have copies (a b ω) : quarter a b (relabel e ω) = quarter b a ω := funext fun n =>
    symbol_congr ω (show swap (2 * (2 * _ + b) + a) = 2 * (2 * _ + a) + b by grind)
  -- Two rotations compare outcomes on the four quarters of the sites.
  have quarters (c d : UnitPair) (x : PartitionProfile) (t ω ω') :
      (rotation c • rotation d • x) t ω ω' ↔
        ∀ a b, (d b • c a • x) t (quarter a b ω) (quarter a b ω') :=
    (rotation_smul_iff c).trans <| forall_congr' fun a => by
      rw [← smul_comm (rotation d), rotation_smul_iff]
  refine exists_smul_eq_of_relabel e fun i t ω ω' => ?_
  simp only [quarters, copies]
  -- It is left to exchange the names of the quarters and the order of the two scalars.
  exact forall_comm.trans (forall₂_congr fun a b => by rw [smul_comm])

end PartitionProfile

end Discrete

end
end

/- Original module New.Foundations.RankModule.Completion -/
@[expose] public section

/-!
# Completion of premodules and extension by continuity

This file supplies the two limit constructions by which step 3 (Gaussian model) turns numbers into
modules. Let `C` be a `Premodule` over a commutative ring `R`: objects with operations `t A + B`,
`A ∩ t⁻¹ B` and a monotone modular value `val`, with the pseudometric `val (A + A') - val (A ∩ A')`.
An example is the union, as `N` doubles, of the subspaces of the `(K ^ N) ^ ι`, with the dimension
divided by `N`; its dimensions are dyadic, and the completion fills in the real ones between.

First result (`Premodule.completion`, `toSub`): the objects map with dense range to the subspaces of
a complete valued module. The operations and `val` extend by uniform continuity; `t` maps `X` into
`Y` if `t X + Y = Y`, and the laws follow from identities that pass to the limit. Second result
(`exists_extension_of_denseRange`): let the formulas `p (∏ j, U (a j) ∩ ker k)` (`PPFormula`) name a
dense set of subspaces of one module, and also subspaces of a second, complete one, with the same
differences of values and compatibly with `A ∩ t⁻¹ B`. Then passing from the first subspace of a
formula to the second extends to all subspaces. So a function on subspaces can be given on formulas.
`RankModule.LogVolume`, `RankModule.GeneratedHom` and `Sections.Subbundle` use this file.
-/

open ValuedModule MetricLattice UniformSpace

variable {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/- The term `closed` proves that an equation of continuous functions is a closed condition. -/
local notation "closed" => isClosed_eq (by fun_prop) (by fun_prop)

namespace Premodule

variable {C : Premodule R} {A : C.Obj ι} {B : C.Obj κ} {t : Matrix κ ι R}

open Classical

attribute [local instance] preorder pseudoMetricSpace

/-! ### The completion -/

open Completion

variable {X X' : Completion (C.Obj ι)} {Y : Completion (C.Obj κ)} {Z : Completion (C.Obj μ)}

/- Local notation in the completion: `sup X t Y` is `t X + Y`, `inf X t Y` is `X ∩ t⁻¹ Y` and `v` is
`val`, each extended by continuity. These `sup` and `inf` take a matrix and are not the operations
of a lattice. -/
local notation "sup" X:max t:max Y:max => Completion.map₂ (mapSup C · t ·) X Y
local notation "inf" X:max t:max Y:max => Completion.map₂ (infComap C · t ·) X Y
local notation "v" => Completion.extension (val C)

attribute [local fun_prop] continuous_map₂ continuous_extension
attribute [local simp] map₂_coe_coe extension_coe uniformContinuous_mapSup
  uniformContinuous_infComap uniformContinuous_val

/-- Objects that lie in the same objects have the same image in the completion. -/
theorem coe_eq_of_forall_ge_iff {A' : C.Obj ι}
    (h : ∀ D : C.Obj ι, 1 ∈ C.hom A D ↔ 1 ∈ C.hom A' D) : (A : Completion (C.Obj ι)) = A' := by
  rw [← dist_le_zero, Completion.dist_eq, dist_def]
  linarith [val_mapSup_le ((h A').2 (le_refl A')) le_rfl,
    val_mapSup_le le_rfl ((h A).1 (le_refl A))]

/-- If `t` maps `A` into `B`, then `t A + B` and `B` have the same image in the completion. -/
@[local simp] theorem coe_mapSup (ht : t ∈ C.hom A B) :
    (C.mapSup A t B : Completion (C.Obj κ)) = B :=
  coe_eq_of_forall_ge_iff fun _ => C.mem_mapSup.trans (and_iff_right_of_imp (C.mul_mem · ht))

/-- The distance in the completion is `2 val (X + X') - val X - val X'`, as for objects. -/
theorem completion_dist : dist X X' = 2 * v (sup X 1 X') - v X - v X' :=
  induction_on₂ X X' closed (by simp [dist_def])

/-! An inclusion `t X ≤ Y` in the completion means `t X + Y = Y`. So the laws on inclusions follow
from identities between the operations, and these pass from objects to limits. -/

/-- The identity `s (t X + Y) + Z = s t X + (s Y + Z)`. -/
theorem mapSup_assoc (s : Matrix μ κ R) : sup (sup X t Y) s Z = sup X (s * t) (sup Y s Z) := by
  refine induction_on₃ X Y Z closed fun A B D => ?_
  simp only [map₂_coe_coe, uniformContinuous_mapSup]
  exact coe_eq_of_forall_ge_iff (by simp [C.mem_mapSup, and_assoc])

variable (X Y) in
/-- For `X` and `Y` in the metric completions, the module of the matrices `t` with `t X + Y = Y`.
They play the part of the matrices that map `X` into `Y`. -/
def completionHom : Submodule R (Matrix κ ι R) := by
  refine .ofLinearComb {t | sup X t Y = Y} ⟨0, induction_on₂ X Y closed (by simp)⟩
    fun s hs t ht a b => ?_
  -- The sum `s X + (t X + Y)` absorbs `(a s + b t) X`, and here it is `Y`.
  have absorbs : sup X (a • s + b • t) (sup X s (sup X t Y)) = sup X s (sup X t Y) := by
    refine induction_on₂ X Y closed fun A B => ?_
    simp only [map₂_coe_coe, uniformContinuous_mapSup]
    exact coe_eq_of_forall_ge_iff (by simp +contextual [C.mem_mapSup, add_mem, Submodule.smul_mem])
  rwa [ht.out, hs.out] at absorbs

@[local simp] theorem mem_completionHom : t ∈ completionHom X Y ↔ sup X t Y = Y := .rfl

/-- If `t` maps `X` into `Y` and `s` maps `Y` into `Z`, then `s t` maps `X` into `Z`. -/
theorem mul_mem_completionHom {s : Matrix μ κ R} (hs : s ∈ completionHom Y Z)
    (ht : t ∈ completionHom X Y) : s * t ∈ completionHom X Z :=
  calc sup X (s * t) Z = sup (sup X t Y) s Z := by rw [mapSup_assoc, hs.out]
    _ = Z := by rw [ht.out, hs.out]

/-- The universal property of `t X + Y` in the completion: `s` maps it into `Z` if and only if `s t`
maps `X` into `Z` and `s` maps `Y` into `Z`. -/
theorem mem_completionHom_mapSup {s : Matrix μ κ R} :
    s ∈ completionHom (sup X t Y) Z ↔ s * t ∈ completionHom X Z ∧ s ∈ completionHom Y Z := by
  refine ⟨fun hs => ?_, fun ⟨from_X, from_Y⟩ => ?_⟩
  · -- Compose with the two maps into the sum.
    have into : sup X t (sup X t Y) = sup X t Y ∧ sup Y 1 (sup X t Y) = sup X t Y :=
      induction_on₂ X Y (.inter closed closed) (by simp [mem_mapSup_self])
    simpa using into.imp (mul_mem_completionHom hs) (mul_mem_completionHom hs)
  · -- We have `s (t X + Y) + Z = s t X + (s Y + Z) = s t X + Z = Z`.
    rw [mem_completionHom, mapSup_assoc, from_Y.out, from_X.out]

/-- The universal property of `X ∩ t⁻¹ Y` in the completion: `s` maps `Z` into it if and only if `s`
maps `Z` into `X` and `t s` maps `Z` into `Y`. -/
theorem mem_completionHom_infComap {s : Matrix ι μ R} :
    s ∈ completionHom Z (inf X t Y) ↔ s ∈ completionHom Z X ∧ t * s ∈ completionHom Z Y := by
  refine ⟨fun hs => ?_, fun ⟨to_X, to_Y⟩ => ?_⟩
  · -- Compose with the two maps out of the preimage.
    have out : sup (inf X t Y) 1 X = X ∧ sup (inf X t Y) t Y = Y :=
      induction_on₂ X Y (.inter closed closed) (by simp [mem_infComap_self])
    simpa using out.imp (mul_mem_completionHom · hs) (mul_mem_completionHom · hs)
  · -- The matrix `s` always maps `Z` into `(s Z + X) ∩ t⁻¹ (t s Z + Y)`, as it does for objects.
    -- Here the two sums are `X` and `Y`.
    have maps : s ∈ completionHom Z (inf (sup Z s X) t (sup Z (t * s) Y)) :=
      induction_on₃ X Y Z closed (by simp [C.mem_infComap, mem_mapSup_self])
    rwa [to_X.out, to_Y.out] at maps

variable (C) in
/-- **The completion** of a premodule as a valued module: its objects are the elements of the metric
completions of the objects, with the continuous extensions of the two operations and of the value.
-/
noncomputable def completion : ValuedModule R where
  Obj ι _ := Completion (C.Obj ι)
  hom := completionHom
  mapSup X t Y := sup X t Y
  infComap X t Y := inf X t Y
  val := v
  nonempty ι _ := (C.nonempty ι).map (↑)
  one_mem X := induction_on X closed (by simp [C.one_mem])
  mul_mem := mul_mem_completionHom
  mem_mapSup := mem_completionHom_mapSup
  mem_infComap := mem_completionHom_infComap
  modular X t Y := induction_on₂ X Y closed (by simp [C.modular])
  eq_of_val_le {_ _ _ X X'} le ge := dist_le_zero.1 <| by
    -- As `X + X' = X'`, the distance is `val X' - val X`.
    rw [completion_dist, show sup X _ X' = X' by convert le.out]
    linarith

variable (ι) in
/-- The identity, as an isometry from the metric completion of the objects to the subspaces of
`C.completion` with their distance `val (X + X') - val (X ∩ X')`. -/
noncomputable def completionEquiv : Completion (C.Obj ι) ≃ᵢ C.completion.Sub ι :=
  ⟨.refl _, .of_dist_eq fun _ _ => completion_dist.symm⟩

/-- The completion of a premodule is complete. -/
instance : CompleteSpace (C.completion.Sub ι) := (completionEquiv ι).symm.completeSpace

variable (C) in
/-- The canonical map from the objects of `C` to the subspaces of `C.completion`: an object goes to
its image in the metric completion of the objects, read as a subspace (`completionEquiv`). -/
noncomputable def toSub (A : C.Obj ι) : C.completion.Sub ι := completionEquiv ι A

variable (C ι) in
/-- The subspaces of objects are dense among all subspaces of the completion. -/
theorem denseRange_toSub : DenseRange (C.toSub (ι := ι)) :=
  (completionEquiv ι).surjective.denseRange.comp denseRange_coe (completionEquiv ι).continuous

/-- If `t` maps the object `A` into the object `B`, it maps the subspace of `A` into that of `B`. -/
theorem mem_toSub_hom (ht : t ∈ C.hom A B) : t ∈ (C.toSub A).hom (C.toSub B) :=
  show sup ↑A t ↑B = B by simp [ht]

variable (A t B)

/-- The map to the completion commutes with `t A + B`. -/
theorem toSub_mapSup : C.toSub (C.mapSup A t B) = (C.toSub A).mapSup t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_mapSup).symm

/-- The map to the completion commutes with `A ∩ t⁻¹ B`. -/
theorem toSub_infComap : C.toSub (C.infComap A t B) = (C.toSub A).infComap t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_infComap).symm

/-- The map to the completion preserves the value. -/
theorem val_toSub : MetricLattice.val (C.toSub A) = C.val A := extension_coe uniformContinuous_val A

attribute [irreducible] completion

end Premodule

/-! ### Extension by continuity -/

/-- **The extension theorem.** Let `M` be a valued module over an `O`-algebra `K` (any commutative
ring; `t.mapAlgebraMap K` is `t` read over `K`) and `N` a complete one over `R`, on which matrices
over `O` act through `σ`. A formula (`PPFormula`) is a pair of matrices `k`, `p` over `O` with a
label in `T` for each column, and `w.infComap t w'` is the formula for `A ∩ t⁻¹ B`. Let `φ` and `ψ`
assign subspaces of `M` and of `N` to formulas, both taking `w.infComap t w'` to the relative
preimage of the subspaces of `w` and `w'`. Suppose that
`val (ψ w) - val (ψ w') = val (φ w) - val (φ w')` and that `φ` has dense range. Then `φ w ↦ ψ w`
extends to a function `r.app` on all subspaces that keeps differences of `val` and commutes with
relative preimages. So it is a `Reduction`: `t A ≤ B` implies `σ(t) (r A) ≤ r B`. Intersections
suffice to keep distances, as `dist A B = val A + val B - 2 val (A ∩ B)`. In step 4, `O` is the ring
of integers of a number field `K`, the functions `φ`, `ψ` evaluate formulas at given subspaces
(`PPFormula.eval`), and `r` plays `A ↦ A ∩ O_𝔭ⁿ` for a prime `𝔭`. -/
theorem ValuedModule.exists_extension_of_denseRange {O K T : Type} [CommRing O] [CommRing K]
    [Algebra O K] (σ : O →+* R) {M : ValuedModule K} {N : ValuedModule R}
    [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)]
    {φ : ∀ {ι} [Fintype ι], PPFormula O T ι → M.Sub ι}
    {ψ : ∀ {ι} [Fintype ι], PPFormula O T ι → N.Sub ι}
    (dense : ∀ ι [Fintype ι], DenseRange (φ (ι := ι)))
    (φ_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] w (t : Matrix κ ι O) w',
      φ (w.infComap t w') = (φ w).infComap (t.mapAlgebraMap K) (φ w'))
    (ψ_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] w (t : Matrix κ ι O) w',
      ψ (w.infComap t w') = (ψ w).infComap (t.map σ) (ψ w'))
    (val_sub : ∀ {ι} [Fintype ι] (w w' : PPFormula O T ι),
      val (ψ w) - val (ψ w') = val (φ w) - val (φ w')) :
    ∃ r : M.Reduction σ N, (∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
      r.app (A.infComap (t.mapAlgebraMap K) B) = (r.app A).infComap (t.map σ) (r.app B)) ∧
      ∀ {ι} [Fintype ι] (w : PPFormula O T ι), r.app (φ w) = ψ w := by
  -- Distances are read on meets, so `ψ` is an isometric function of `φ` and extends by continuity.
  classical
  have dist_le (ι : Type) [Fintype ι] (w w' : PPFormula O T ι) :
      dist (ψ w) (ψ w') ≤ dist (φ w) (φ w') := by
    let meet := w.infComap 1 w'
    obtain ⟨hφ, hψ⟩ : φ meet = φ w ⊓ φ w' ∧ ψ meet = ψ w ⊓ ψ w' := by
      simp [meet, φ_infComap, ψ_infComap]
    simp only [dist_eq_val_add_sub, ← hφ, ← hψ]
    linarith [val_sub w meet, val_sub w' meet]
  choose f continuous agree using fun ι [Fintype ι] =>
    (dense ι).exists_continuous_extension (dist_le ι)
  -- The two sides of each law depend continuously on `X`, `Y`, and agree at values of `φ`.
  have val_f {ι : Type} [Fintype ι] (X Y) : val (f ι X) - val (f ι Y) = val X - val Y :=
    (dense ι).induction_on₂ closed (by simp [agree, val_sub]) X Y
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] (X) (t : Matrix κ ι O) (Y) :
      f ι (X.infComap (t.mapAlgebraMap K) Y) = (f ι X).infComap (t.map σ) (f κ Y) := by
    refine (dense ι).induction_on X closed fun w => ?_
    refine (dense κ).induction_on Y closed fun w' => ?_
    simp only [← φ_infComap, ← ψ_infComap, agree]
  exact ⟨⟨f _, .of_le_infComap fun X t Y => (exact X t Y).le, val_f⟩, exact, agree _⟩

end

/- Original module New.Foundations.RankModule.GeneratedHom -/
@[expose] public section

/-!
# Rank modules generated by subspaces

A linear map is given by its values on generators, if these satisfy the relations. This file proves
the analogue for functions on subspaces, with dimensions in place of relations. Subspaces `U a` of
`W` *generate* a `RankModule` if every subspace is a limit of *definable* ones, built from the
`U a`, `0` and `W` by `t A + B` and `A ∩ t⁻¹ B`. A *reduction* is a function `r` on subspaces that
keeps dimensions and for which `t A ≤ B` implies `t (r A) ≤ r B`, for integral matrices `t`.

Main result (`exists_reduction`): let `M`, over the fraction field of a domain `O`, be generated by
`U a`, among them `0` and `W`, and let `V a` be subspaces of a rank module `N` over an `O`-algebra.
If the spans `∑ vᵢ U aᵢ` and `∑ vᵢ V aᵢ` have equal dimension for all columns `vᵢ` over `O`, then
`U a ↦ V a` extends to a reduction. Idea: a definable subspace is `p (X ∩ ker k)` for matrices `k`,
`p` and `X = ∏ U aᵢ`, so has the dimension `dim [k; p] X - dim k X`; then pass to limits. In step 4
(`Model.Adelic.Lattices.StepLattice`) the `U a` are the steps of the filtrations of the Gaussian
model, and the subspaces of `N` are sequences of lattices like `A ∩ Oⁿ + 𝔭ᵐ Oⁿ`, `m ∈ ℕ`.
-/

open ValuedModule

namespace RankModule

variable {O K S T : Type} [CommRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] [CommRing S] {σ : O →+* S} {M : RankModule K} {N : RankModule S}
  {U : T → M.Sub Unit}

/-- **Reductions from values on generators.** Let `K` be the field of fractions of `O` and
`σ : O → S` a ring map. Let a set `𝒰` of subspaces generate the rank module `M` over `K`: the
subspaces definable from it are dense. Let its members, `⊥` and `⊤` be among subspaces `U a`, with
labels `a` in `T`, so that definable subspaces are values of formulas (`PPFormula.exists_eval_eq`).
Let `V a` be subspaces of a rank module `N` over `S`. Suppose `dim (∑ σ(vᵢ) V aᵢ) = dim (∑ vᵢ U aᵢ)`
for all matrices `v` over `O` with columns `vᵢ` and all labels `aᵢ` (`dim_span_eq`); such a sum is
the image under `v` of the box `∏ U aᵢ`. Then a `Reduction` `r` sends each `U a` to `V a`: it
preserves dimensions, and `t A ≤ B` implies `σ(t) (r A) ≤ r B` for matrices `t` over `O`. It is
equivariant for any maps `b` of `M` and `c` of `N` that move the labels by one map `f`, taking
`U a` to `U (f a)` and `V a` to `V (f a)`. -/
theorem exists_reduction {𝒰 : Set (M.Sub Unit)}
    (generated : ∀ ι [Fintype ι], Dense {A : M.Sub ι | IsDefinableFrom 𝒰 A})
    (among : 𝒰 ∪ {⊥, ⊤} ⊆ Set.range U) (V : T → N.Sub Unit)
    (dim_span_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix κ ι O) (a : ι → T),
      dim ((Sub.box fun i => V (a i)).map (v.map σ)) =
        dim ((Sub.box fun i => U (a i)).map (v.mapAlgebraMap K))) :
    ∃ r : M.Reduction σ N, (∀ a, r.app (U a) = V a) ∧
      ∀ (f : T → T) {b : M.Hom M} {c : N.Hom N} (_moves_U : ∀ a, U (f a) = b.app (U a))
        (_moves_V : ∀ a, V (f a) = c.app (V a)), r.IsEquivariant b c := by
  -- A positive primitive formula `w` over `O` (`PPFormula`) defines a subspace `φ w` from the `U a`
  -- and a subspace `ψ w` from the `V a`.
  let φ {ι : Type} [Fintype ι] (w : PPFormula O T ι) := w.eval (algebraMap O K) U
  let ψ {ι : Type} [Fintype ι] (w : PPFormula O T ι) := w.eval σ V
  -- Their dimensions are differences of dimensions of sums, so they agree.
  have dim_eq {ι : Type} [Fintype ι] (w : PPFormula O T ι) : dim (ψ w) = dim (φ w) := by
    simp only [φ, ψ, PPFormula.eval, dim_map_infKer, ← Matrix.fromRows_map]
    exact congrArg₂ (· - ·) (dim_span_eq w.rows w.label) (dim_span_eq w.eqn w.label)
  -- The `φ w` include the definable subspaces, so they are dense, and `φ w ↦ ψ w` extends.
  have dense ι [Fintype ι] : DenseRange (φ (ι := ι)) :=
    (generated ι).mono fun _ => PPFormula.exists_eval_eq among
  obtain ⟨r, -, agree⟩ := exists_extension_of_denseRange (ψ := ψ) σ dense
    (PPFormula.eval_infComap · · · _ U) (PPFormula.eval_infComap · · · σ V)
    fun w w' => congrArg₂ (· - ·) (dim_eq w) (dim_eq w')
  have generator (a) : r.app (U a) = V a := by
    simpa [φ, ψ, PPFormula.eval_box] using agree (.box fun _ : Unit => a)
  refine ⟨r, generator, fun f b c hU hV ι _ A => ?_⟩
  -- On both sides the maps move the labels of a formula; then pass to limits.
  have moves (w : PPFormula O T ι) :
      b.app (φ w) = φ (w.relabel f) ∧ c.app (ψ w) = ψ (w.relabel f) := by
    simp only [φ, ψ, Hom.app_eval, ← hU, ← hV]
    exact ⟨rfl, rfl⟩
  refine (dense ι).induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  simp only [moves w, agree]

end RankModule

end

/- Original module New.Model.Gaussian.Model.Basic -/
@[expose] public section

/-!
# Gaussian models

This file defines the object that gives step 3 its name: an analogue in linear algebra of a Gaussian
process, with subspaces for events and dimension for probability. Step 4 puts lattices and heights
on it, and step 5 reduces it modulo `p` to read digits of random residues. In the folder `Model`
read this file, then `Laws` and `Rotation` (properties of all models), then `Steps` and
`OfLogVolume`, the main file, which builds a model (`GaussianLogVolume.model`).
`ConditionalProjection` can wait until step 5.

Over a field `K`, a rank module is a module `W` with a family of subspaces of its finite powers and
a real-valued dimension, `dim W = 1`. A random variable `Y` becomes a decreasing filtration `y_b`,
`b ∈ ℝ`, for the events `{Y ≥ b}`. Filtrations have a norm and a sum `∔` (`RealFiltration`); for
flags in `K ^ N` with jumps `aᵢ`, `bᵢ` in a common basis these are the root mean square of the `aᵢ`
and the flag with jumps `aᵢ + bᵢ`. In Lean `M` is `W`, `M.Sub ι` holds the subspaces of `W ^ ι`,
`val` is `dim`, `M.Filtration` is `RealFiltration (M.Sub Unit)` and `y.step b` is `y_b`.

The variables are indexed by profiles (`Profile.Basic`). The sample space is a product of finite
sets, of sizes `q_n` at the sites `n`. Real coefficients `ξ_n`, almost all zero, give at each level
`t ∈ ℝ` the partition by the symbols at the sites with `t ≤ ξ_n`. For the coefficients `1`, `2` at
`m`, `n` it knows all symbols if `t ≤ 0`, these two up to `t = 1`, that at `n` up to `t = 2`, then
none. A profile `x` is such a family moved by a local permutation of the sample space, one that
involves finitely many sites. It names `∑ ξ_n X_n`, for independent centred Gaussians `X_n` of
variance `log q_n`, the entropy of the symbol at `n`. A `GaussianModel` has a filtration `F(x)` for
each `x`; in the example it is `F(e_m) ∔ 2 F(e_n)`, where `e_m` has the coefficient one at `m` and
zero elsewhere.
-/

open Discrete Discrete.PartitionProfile
open scoped NNReal CatZeroCone

noncomputable section

variable (K : Type) [Field K]

/-- A Gaussian model over `K`: a rank module `W`, of dimension one, with a filtration `F(x)` for
each profile `x`. It imitates an isonormal Gaussian process `x ↦ X`, with `F(x)_b` for the event
`{X ≥ b}` and dimension for probability: `F` is positively homogeneous and additive in the
coefficients, and equivariant for an action of the monoid `Symmetry`, generated by the local
permutations and the rotations `X ↦ a X + b X'` (`X'` an independent copy, `a, b ≥ 0`,
`a² + b² = 1`): the sites split into two copies of all sites, and a rotation puts `a x` on one and
`b x` on the other.

The law of `F(x)` is never computed. No field says that `dim F(x)_b` equals `P (X ≥ b)`; only the
model that `OfLogVolume` builds is shown to have thin tails. The rotations replace the Gaussian law:
they make the filtrations of independent variables orthogonal (`inner_copy_filtration`). From step 5
on a model is used through these fields and those that step 4 adds (`AdelicModel`). The zero
filtration satisfies all fields but the last.

The hard demand is equivariance for local permutations, and true independent Gaussians fail it. Take
two sites with bits `a`, `b`, put `c = a xor b`, and let `F_a`, `F_b`, `F_c` be the filtrations of
the profiles with the coefficient one on that bit. The permutation `(a, b) ↦ (a, c)` fixes the
profiles of `X_a` and of `X_a + X_b`, and takes that of `b` to that of `c`. So
`F_a ∔ F_b = F_a ∔ F_c`. For random variables this gives `X_c = X_b`, likewise `X_c = X_a`, and so
`X_a = X_b`. For filtrations `∔` has no cancellation. Let `A`, `B`, `C` be three lines in a plane
`P`, and let `1_A` have the jump `1` on `A` and `0` on `P / A`. Then `1_A ∔ 1_B = 1_P = 1_A ∔ 1_C`,
although `B ≠ C`. Negative coefficients do not restore cancellation. Additivity gives
`(F_a ∔ F_b) ∔ F(-e_a) = F_b`, but `∔` is not associative, so the equal point
`(F_a ∔ F_c) ∔ F(-e_a)` need not be `F_c`. The permutation moves the profile `-e_a`, which at the
levels in `(-1, 0]` knows `b` and not `a`, and it is the image of `F(-e_a)` that takes the sum to
`F_c`. So `F_a` has two opposites, like `1_A`: the flag with the jumps `0` on `B` and `-1` on
`P / B`, and the same for `C`. The head of `Gaussian.Main` says how the demand is met. -/
structure GaussianModel where
  /-- The underlying rank module. -/
  M : RankModule K
  /-- The action of the symmetries on the subspaces of all powers of `W`, by maps of valued modules
  (`ValuedModule.Hom`: isometric embeddings that commute with `t A + B` and `A ∩ t⁻¹ B`). It need
  not come from an action on `W`. -/
  action : Symmetry →* M.Hom M
  /-- The filtration `F(x)` of a profile `x`. -/
  filtration : PartitionProfile → M.Filtration
  /-- Equivariance: `F(g x) = g F(x)`. -/
  filtration_smul : ∀ (g : Symmetry) (x : PartitionProfile),
    filtration (g • x) = (filtration x).map (action g).subspaceHom
  /-- Homogeneity: `F(c x) = c F(x)` for `c ≥ 0`. -/
  filtration_nnreal_smul : ∀ (c : ℝ≥0) (x : PartitionProfile), filtration (c • x) = c • filtration x
  /-- Additivity in the vector of coefficients: `F(ξ + η) = F(ξ) ∔ F(η)`. -/
  filtration_ofCoeffs_add ξ η : filtration (ofCoeffs (ξ + η)) =
    filtration (ofCoeffs ξ) ∔ filtration (ofCoeffs η)
  /-- The model is not zero, and its scale is fixed: the profile with the coefficient `1` at the
  site `(q, l) = (2, 0)`, which has two symbols, and `0` elsewhere has a filtration of squared norm
  `log 2`, the variance of its Gaussian variable. No other axiom ties norms to variances. In step 5,
  modulo `p`, squared norms are shown to be entropies (`ModP.norm_info_sq`). -/
  norm_sq_eq : ‖filtration (block 1 {(2, 0)})‖ ^ 2 = Real.log 2

namespace GaussianModel

variable {K} (G : GaussianModel K)

/-- The steps of the model: the members `F(x)_b` of its filtrations, for all profiles `x` and real
`b`. They play the events `{X ≥ b}`. The subspaces built from them by sums, intersections, images
and preimages under matrices over `K` (`IsDefinableFrom G.steps`) are called *definable*; they play
the algebra of events generated by the process. -/
abbrev steps : Set (G.M.Sub Unit) :=
  .range fun p : PartitionProfile × ℝ => (G.filtration p.1).step p.2

end GaussianModel

end
end

/- Original module New.Model.Gaussian.Model.ConditionalProjection -/
@[expose] public section

/-!
# Conditional projections in a CAT(0) cone

This file sets up an analogue of conditional expectation, the tool by which step 5 (digits modulo
`p`, hence the namespace `ModP`) and the later steps condition filtrations on random variables. No
prime and no Gaussian model occur in it, and no result of step 3 uses it, so it can wait until step
5. In use `X` is a cone of filtrations of a model.

The sample space is a product of rings `ZMod q`, one at each site, with the uniform measure. Local
permutations (`LocalPerm`) involve only finitely many sites. They act, by isometries that commute
with scaling, on a CAT(0) cone `X` (`CatZeroCone`): `‖x‖` is the distance to the apex, `⟪x, y⟫` is
given by the law of cosines, and `x ∔ y` is twice the midpoint. Examples are a Hilbert space and
three rays glued at `0`. Only `⟪x, y⟫ + ⟪x, z⟫ ≤ ⟪x, y ∔ z⟫` holds, so some identities of `L²`
become inequalities. A point depends only on a variable `Z` (`DependsOnVar`) if the local
permutations that fix `Z` fix it, and `P_Z = condProj Z` is the nearest-point projection onto such
points, a closed convex set (Bridson–Haefliger II.2.4). Example: in `L²` of the sample space, for
bits `a`, `b` at two sites and `Z = a`, it takes `f(a, b)` to `𝔼[f | a] = (f(a, 0) + f(a, 1)) / 2`.

Main results. Independent variables are averaged out (`condProj_eq_of_independent`). The Efron–Stein
inequality `d(y, P_E y)² ≤ ∑ d(y, pᵢ)²` (`dist_condProj_sq_le_sum`) imitates
`Var f ≤ ∑ 𝔼 (f - fᵢ)²`; `ModP.norm_info_sq` uses it to bound squared norms by entropies.

Notation for random variables (`Lib.Probability`): `g • Z = Z ∘ g⁻¹`; `pair Z Z'` is the joint
variable; `pattern I` restricts an outcome to the finite set `I` of sites. `DependsOnFinite Z`: `Z`
depends on finitely many sites. `Uniform E`: moreover it takes all values with equal probability.
`Independent Z Z'`: they are functions of the two members of a uniform pair, so both are local. The
letter `E` is a variable, and `𝔼` is expectation.
-/

open Function Filter Topology Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] {α β γ : Type} {I J : Finset Site}

/-- The point `y` depends only on the random variable `Z`: it is fixed by every local permutation
that leaves `Z` unchanged. This imitates measurability with respect to `Z`, as for the action on
`L²` of the sample space. -/
def DependsOnVar (y : X) (Z : SampleSpace → α) : Prop := ∀ g : LocalPerm, g • Z = Z → g • y = y

/-- The point `y` is finitely supported: for some finite set `I` of sites it is fixed by every
local permutation that leaves unchanged the restriction `pattern I` of an outcome to `I`. This
imitates a cylinder function. -/
def IsFinitelySupported (y : X) : Prop := ∃ I, DependsOnVar y (pattern I)

/-! ### Fixed points -/

section Fixed

omit [CatZeroCone X]

variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {y : X} {g : LocalPerm}

/-- If `Z` is a function of `Z'`, a point that depends only on `Z` depends only on `Z'`. -/
theorem DependsOnVar.mono (h : DependsOnVar y Z) (hZ : Z.FactorsThrough Z') : DependsOnVar y Z' :=
  fun g hg => h g (smul_eq_self_of_factorsThrough hZ hg)

/-- A point that depends only on `Z` depends only on the pair `(Z, Z')`. -/
theorem DependsOnVar.pair_left (h : DependsOnVar y Z) (Z' : SampleSpace → β) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_left Z Z')

/-- A point that depends only on `Z'` depends only on the pair `(Z, Z')`. -/
theorem DependsOnVar.pair_right (h : DependsOnVar y Z') (Z : SampleSpace → α) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_right Z Z')

/-- If `y` depends only on `Z` and two local permutations move `Z` to the same variable, they move
`y` to the same point. -/
theorem DependsOnVar.smul_eq_smul (h : DependsOnVar y Z) {g' : LocalPerm}
    (hg : g • Z = g' • Z) : g • y = g' • y := by
  have fixes : (g'⁻¹ * g) • Z = Z := by rw [mul_smul, hg, inv_smul_smul]
  rw [← inv_smul_eq_iff, ← mul_smul, h _ fixes]

/-- If `y` depends only on `Z`, then `g • y` depends only on the moved variable `Z ∘ g⁻¹`. -/
theorem DependsOnVar.smul (h : DependsOnVar y Z) (g : LocalPerm) :
    DependsOnVar (g • y) (g • Z) := fun k hk =>
  (mul_smul k g y).symm.trans (h.smul_eq_smul hk)

/-- An equivariant map takes points that depend only on `Z` to points that depend only on `Z`. -/
theorem DependsOnVar.map {X' : Type*} [MulAction LocalPerm X'] {f : X → X'} (h : DependsOnVar y Z)
    (hsmul : ∀ (g : LocalPerm) x, f (g • x) = g • f x) : DependsOnVar (f y) Z :=
  fun g hg => by rw [← hsmul, h g hg]

/-- A point that depends only on a variable of finitely many sites is finitely supported. -/
theorem DependsOnVar.isFinitelySupported (h : DependsOnVar y Z) (hZ : DependsOnFinite Z) :
    IsFinitelySupported y := by
  obtain ⟨I, hI⟩ := hZ
  exact ⟨I, h.mono hI⟩

end Fixed

variable [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X]
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x y u : X} {g : LocalPerm}

/-! ### The points that depend on one variable form a closed subcone -/

/-- The points that depend only on `Z` form a subcone: the set is closed, contains the apex and is
stable under nonnegative multiples and `∔`. -/
theorem isSubcone_dependsOnVar (Z : SampleSpace → α) : IsSubcone {y : X | DependsOnVar y Z} where
  isClosed := by
    simp only [DependsOnVar, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id
  zero_mem g _ := group_smul_zero g
  smul_mem a x hx g hg := by rw [smul_comm, hx g hg]
  coneAdd_mem x hx y hy g hg := by rw [group_smul_coneAdd, hx g hg, hy g hg]

theorem DependsOnVar.zero (Z : SampleSpace → α) : DependsOnVar (0 : X) Z :=
  (isSubcone_dependsOnVar _).zero_mem

theorem DependsOnVar.nnreal_smul (h : DependsOnVar x Z) (c : ℝ≥0) : DependsOnVar (c • x) Z :=
  (isSubcone_dependsOnVar _).smul_mem c x h

theorem DependsOnVar.coneAdd (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) :
    DependsOnVar (x ∔ y) Z :=
  (isSubcone_dependsOnVar _).coneAdd_mem x hx y hy

/-! ### Projections -/

variable (Z u)

/-- The points that depend only on `Z` form a CAT(0) cone. -/
instance : CatZeroCone {y : X // DependsOnVar y Z} := (isSubcone_dependsOnVar Z).catZeroCone

/-- The inclusion of the points that depend only on `Z` preserves inner products, hence distances,
multiples and sums (`IsConeEmbedding`). -/
theorem isConeEmbedding_val : IsConeEmbedding (Subtype.val : {y // DependsOnVar y Z} → X) :=
  ⟨fun _ _ => rfl⟩

/-- The conditional projection `P_Z u` given `Z`: the point nearest to `u` among those that depend
only on `Z`. It imitates the conditional expectation `𝔼[u | Z]`, the orthogonal projection in
`L²`. -/
noncomputable def condProj : X := (isConeEmbedding_val Z).nearest u

/-- The conditional projection given `Z` depends only on `Z`. -/
theorem dependsOnVar_condProj : DependsOnVar (condProj Z u) Z :=
  ((isConeEmbedding_val Z).nearest u).2

/-- `⟪u, P_Z u⟫ = ‖P_Z u‖²`, as for an orthogonal projection. -/
theorem inner_condProj_self : ⟪u, condProj Z u⟫ = ‖condProj Z u‖ ^ 2 :=
  (isConeEmbedding_val Z).inner_apply_nearest u

/-- The conditional projection does not increase distances. -/
theorem dist_condProj_condProj_le (u' : X) : dist (condProj Z u) (condProj Z u') ≤ dist u u' :=
  (isConeEmbedding_val Z).dist_nearest_le u u'

theorem lipschitzWith_condProj : LipschitzWith 1 (condProj Z : X → X) :=
  .mk_one (dist_condProj_condProj_le Z)

variable {Z u}

namespace DependsOnVar

variable (h : DependsOnVar y Z)
include h

/-- The conditional projection given `Z` fixes the points that depend only on `Z`. -/
theorem condProj_eq_self : condProj Z y = y :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_apply ⟨y, h⟩)

/-- If `y` depends only on `Z`, projecting `u` given `Z` does not decrease its inner product with
`y`. In a Hilbert space the two are equal. -/
theorem inner_le_inner_condProj (u : X) : ⟪u, y⟫ ≤ ⟪condProj Z u, y⟫ :=
  (isConeEmbedding_val Z).inner_le_inner_nearest u ⟨y, h⟩

/-- Pythagoras' inequality: if `y` depends only on `Z`, the angle at `P_Z u` between `u` and `y` is
at least a right angle. -/
theorem dist_condProj_sq_add_le (u : X) :
    dist u (condProj Z u) ^ 2 + dist (condProj Z u) y ^ 2 ≤ dist u y ^ 2 :=
  (isConeEmbedding_val Z).dist_sq_add_le u ⟨y, h⟩

/-- The projection of `u` given `Z` is as near to `u` as any point that depends only on `Z`. -/
theorem dist_condProj_le (u : X) : dist u (condProj Z u) ≤ dist u y :=
  (isConeEmbedding_val Z).dist_apply_nearest_le u ⟨y, h⟩

/-- A point that depends only on `Z` and is as near to `u` as the projection is the projection. -/
theorem eq_condProj_of_dist_le (near : dist u y ≤ dist u (condProj Z u)) : y = condProj Z u :=
  congrArg Subtype.val ((isConeEmbedding_val Z).eq_nearest_of_dist_le (y := ⟨y, h⟩) near)

/-- Let `y` depend only on `Z`. If projecting `u` given `Z` does not increase its inner product with
`y`, then `P_Z (u ∔ y) = P_Z u ∔ y`, as `𝔼[u + y | Z] = 𝔼[u | Z] + y`. -/
theorem condProj_coneAdd (le : ⟪y, condProj Z u⟫ ≤ ⟪y, u⟫) :
    condProj Z (u ∔ y) = condProj Z u ∔ y :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_coneAdd (y := ⟨y, h⟩) le)

/-- A point `y` passes through the projection if `⟪y, ·⟫` has a negative `⟪y', ·⟫` and both points
depend only on `Z`. An example is a constant `c` with `-c`. -/
theorem condProj_coneAdd_of_inner_eq_neg {y'} (h' : DependsOnVar y' Z)
    (neg : ∀ w, ⟪w, y'⟫ = -⟪w, y⟫) : condProj Z (u ∔ y) = condProj Z u ∔ y :=
  h.condProj_coneAdd <| by simpa [neg, inner_comm y] using h'.inner_le_inner_condProj u

end DependsOnVar

/-- Equivariance: `g` takes the projection of `u` given `Z` to the projection of `g • u` given
`Z ∘ g⁻¹`, as it maps the points on `Z` onto those on `Z ∘ g⁻¹`. -/
theorem smul_condProj (g : LocalPerm) (Z : SampleSpace → α) (u : X) :
    g • condProj Z u = condProj (g • Z) (g • u) := by
  -- `g • P_Z u` depends only on `g • Z`. It is as near to `g • u` as the projection `w`, since
  -- `P_Z u` is as near to `u` as `g⁻¹ • w`.
  refine ((dependsOnVar_condProj Z u).smul g).eq_condProj_of_dist_le ?_
  set w := condProj (g • Z) (g • u)
  have back : DependsOnVar (g⁻¹ • w) Z := by
    simpa using (dependsOnVar_condProj (g • Z) _).smul g⁻¹
  rw [← smul_inv_smul g w, dist_smul, dist_smul]
  exact back.dist_condProj_le u

attribute [irreducible] condProj

/-- The projection of `u` given `Z` is the only point `y` depending only on `Z` with `‖y‖² ≤ ⟪u, y⟫`
and `⟪u, w⟫ ≤ ⟪y, w⟫` for all `w` that depend only on `Z`. These three conditions are the fields of
`IsGradientOn`. -/
theorem condProj_eq_of_isGradientOn
    (h : IsGradientOn {w | DependsOnVar w Z} (⟪u, ·⟫) y) : condProj Z u = y :=
  h.unique ⟨dependsOnVar_condProj Z u, fun _ hw => DependsOnVar.inner_le_inner_condProj hw u,
    (inner_condProj_self Z u).ge⟩

/-- Projections to nested convex sets need not compose. They do if the result `y` has
`‖y‖² ≤ ⟪u, y⟫`: for a function `Z` of `Z'`, neither projection lowers the inner product with a
point on `Z`. This imitates the tower law `𝔼[𝔼[u | Z'] | Z] = 𝔼[u | Z]`. -/
theorem condProj_eq_of_condProj_condProj_eq (hZ : Z.FactorsThrough Z')
    (twice : condProj Z (condProj Z' u) = y) (full : ‖y‖ ^ 2 ≤ ⟪u, y⟫) : condProj Z u = y := by
  subst twice
  refine condProj_eq_of_isGradientOn
    ⟨dependsOnVar_condProj Z _, fun w (hw : DependsOnVar w Z) => ?_, full⟩
  exact ((hw.mono hZ).inner_le_inner_condProj u).trans (hw.inner_le_inner_condProj _)

/-- If `g` leaves `Z` unchanged, `u` and `g • u` have the same projection given `Z`. -/
theorem condProj_smul (hg : g • Z = Z) (u : X) : condProj Z (g • u) = condProj Z u := by
  rw [← dependsOnVar_condProj Z u g hg, smul_condProj, hg]

/-! ### Invariant convex sets -/

/-- A closed convex set that the stabilizer of `Z` keeps contains, with a point, its projection
given `Z`, as in the mean ergodic theorem of Alaoglu and Birkhoff for Hilbert spaces. -/
theorem condProj_mem {K : Set X} (convex : IsConvex K) (closed : IsClosed K)
    (stable : ∀ g : LocalPerm, g • Z = Z → ∀ w ∈ K, g • w ∈ K) (hy : y ∈ K) :
    condProj Z y ∈ K := by
  -- The point `q` of `K` nearest to the projection `p` is fixed too, as its translates are as near.
  set p := condProj Z y
  obtain ⟨q, mem, nearest⟩ := convex.exists_nearest closed ⟨y, hy⟩ p
  have on_Z : DependsOnVar q Z := fun g hg => by
    have same : dist p (g • q) = dist p q := by
      rw [← dist_smul g p q, dependsOnVar_condProj Z y g hg]
    simpa [same, eq_comm] using nearest _ (stable g hg q mem)
  -- It is no farther from `y` than `p` is, so it is `p`.
  have nearer : dist q y ≤ dist p y :=
    le_of_sq_le_sq (by linarith [nearest y hy, sq_nonneg (dist p q)]) dist_nonneg
  have same : q = p := on_Z.eq_condProj_of_dist_le (by simpa only [dist_comm y] using nearer)
  rwa [← same]

/-! ### Equivariant embeddings -/

section Embedding

variable {X' : Type*} [CatZeroCone X'] [MulAction LocalPerm X'] [IsIsometricSMul LocalPerm X']
  {f : X → X'} (hf : IsConeEmbedding f) (hsmul : ∀ (g : LocalPerm) x, f (g • x) = g • f x)
include hsmul

omit [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X] in
/-- Let `f` be an equivariant embedding of CAT(0) cones. If `p` depends only on `Z`, so does the
point whose image is nearest to `p`, as the nearest-point map is equivariant too. -/
theorem DependsOnVar.nearest {p : X'} (hp : DependsOnVar p Z) : DependsOnVar (hf.nearest p) Z :=
  hp.map fun g p => hf.nearest_map p hf (isometry_smul _ g) (MulAction.surjective g) (hsmul g)

end Embedding

/-! ### Conditioning and independent variables -/

section Independent

variable {E : SampleSpace → γ}

variable (h : Independent Z' Z) (hEZ : E.FactorsThrough Z)
include h hEZ

open Ultralimit in
/-- **Lower bounds for far translates pass to the projection.** Let `Z'` be independent of `Z`, `E`
a function of `Z`, and let `u` depend only on `(E, Z')`. Suppose that `c ≤ ⟪σ • u, y⟫` for all local
permutations `σ` that fix `Z` and move `Z'` to a finite set of sites off `I`. Then `c ≤ ⟪P_E u, y⟫`.
The picture in `L²`: if `u = φ(E, Z')` and `Z'` is replaced by copies on ever more distant sites,
the translates tend weakly to `𝔼[u | E]`. -/
theorem DependsOnVar.le_inner_condProj (hu : DependsOnVar u (pair E Z')) {c : ℝ} (I)
    (far : ∀ σ : LocalPerm, σ • Z = Z → ∀ J, Disjoint I J →
      (σ • Z').FactorsThrough (pattern J) → c ≤ ⟪σ • u, y⟫) : c ≤ ⟪condProj E u, y⟫ := by
  -- Let `σ A` fix `Z` and move `Z'` to sites `J A` off the finite set `A`. In an ultrapower the
  -- translates `σ A • u` have a limit `v`, which depends on `E` only.
  choose σ fixes J apart off using h.symm.exists_fixing_factorsThrough
  have keeps (A) : σ A • E = E := smul_eq_self_of_factorsThrough hEZ (fixes A)
  have late {g : LocalPerm} (hg : g • E = E) : ∀ᶠ A in atTop, g • σ A • u = σ A • u := by
    filter_upwards [g.eventually_mem_localPermsOn] with A mem
    rw [← keeps A] at hg
    exact hu.smul (σ A) g (congrArg₂ pair hg (smul_eq_self_of_disjoint (off A) (apart A) mem))
  let 𝒰 : Ultrafilter (Finset Site) := .of atTop
  let v := ofFamily 𝒰 (σ · • u)
  have limit : Represents (σ · • u) v :=
    ⟨isBoundedUnder_of ⟨‖u‖, by simp [norm_group_smul]⟩, rfl⟩
  have limit_on_E : DependsOnVar v E := fun g hg =>
    ((limit.group_smul g).congr (Ultrafilter.of_le _ (late hg))).ofFamily_eq.symm
  have same {w} (hw : DependsOnVar w E) : dist u w = dist v (ofConst 𝒰 w) := by
    have stages (A) : dist (σ A • u) w = dist u w := by
      rw [← dist_smul (σ A) u, hw _ (keeps A)]
    simpa [stages] using limit.tendsto_dist (.const w)
  -- So does the point `q` nearest to `v`. It is nearest to `u` among the points on `E`.
  have j := isConeEmbedding_ofConst (𝒰 := 𝒰) (Z := X)
  have on_E : DependsOnVar (j.nearest v) E := limit_on_E.nearest j fun _ _ => ofConst_group_smul ..
  have projection : j.nearest v = condProj E u := on_E.eq_condProj_of_dist_le <| by
    grw [same on_E, same (dependsOnVar_condProj E u), j.dist_apply_nearest_le]
  have bound : ∀ᶠ A in atTop, c ≤ ⟪σ A • u, y⟫ := (eventually_ge_atTop I).mono fun A le =>
    far _ (fixes A) _ ((apart A).mono_left le) (off A)
  calc c ≤ ⟪v, ofConst 𝒰 y⟫ :=
        ge_of_tendsto (limit.tendsto_inner (.const y)) (Ultrafilter.of_le _ bound)
    _ ≤ _ := projection ▸ j.inner_le_inner_nearest v y

/-- Let `Z'` be independent of `Z` and `E` a function of `Z`. If `u` depends only on `(E, Z')` and
`y` only on `Z`, then `⟪u, y⟫` is at most the inner product of `y` with the projection of `u` given
`E`. -/
theorem DependsOnVar.inner_le_of_independent (hu : DependsOnVar u (pair E Z'))
    (hy : DependsOnVar y Z) :
    ⟪u, y⟫ ≤ ⟪condProj E u, y⟫ :=
  hu.le_inner_condProj h hEZ ∅ fun σ fixes _ _ _ => by
    rw [← inner_group_smul σ, hy σ fixes]

/-- **Independent variables are averaged out.** Let `Z'` be independent of `Z` and `E` a function of
`Z`. If `u` depends only on `(E, Z')`, its projections given `Z` and given `E` are equal. -/
theorem condProj_eq_of_independent (hu : DependsOnVar u (pair E Z')) :
    condProj Z u = condProj E u :=
  condProj_eq_of_isGradientOn
    ⟨(dependsOnVar_condProj E u).mono hEZ, fun _ => hu.inner_le_of_independent h hEZ,
      (inner_condProj_self ..).ge⟩

/-- The Efron–Stein inequality for two variables. Let `Z'` be independent of `Z` and `E` a function
of `Z`. If `p` depends only on `Z` and `q` only on `(E, Z')`, then
`d(y, P_E y)² ≤ d(y, p)² + d(y, q)²`. -/
theorem dist_condProj_sq_le_add {p q : X} (hp : DependsOnVar p Z)
    (hq : DependsOnVar q (pair E Z')) :
    dist y (condProj E y) ^ 2 ≤ dist y p ^ 2 + dist y q ^ 2 := by
  -- The point `r = P_E q` on `E` is near enough to `y`. In the quadrilateral `y p r q` the
  -- diagonals are bounded by the sides, and the two sides at `r` are bounded by the diagonal `q p`.
  let r := condProj E q
  have diagonals : dist y r ^ 2 + dist q p ^ 2 ≤
      dist y p ^ 2 + dist y q ^ 2 + (dist q r ^ 2 + dist r p ^ 2) := by
    have sums := (sq_nonneg _).trans (dist_coneAdd_coneAdd_sq_le_add y r p q)
    simp only [inner_def, dist_comm p, dist_comm r q] at sums
    linarith
  have pythagoras : dist q r ^ 2 + dist r p ^ 2 ≤ dist q p ^ 2 := by
    -- The point `r` is also the projection of `q` given `Z`, on which `p` depends.
    simpa only [condProj_eq_of_independent h hEZ hq] using hp.dist_condProj_sq_add_le q
  calc _ ≤ dist y r ^ 2 := by grw [(dependsOnVar_condProj E q).dist_condProj_le y]
    _ ≤ _ := by linarith [diagonals, pythagoras]

/-- Let `Z'` be independent of `Z` and `E` a function of `Z`. If `y` depends only on `Z`, its
projections given `(E, Z')` and given `E` are equal: by the case `p = y` of the last inequality, no
point on `(E, Z')` is nearer to `y` than `P_E y`. -/
theorem condProj_pair_eq_of_independent (hy : DependsOnVar y Z) :
    condProj (pair E Z') y = condProj E y := by
  have near : dist y (condProj E y) ≤ dist y (condProj (pair E Z') y) := by
    simpa [sq_le_sq₀] using dist_condProj_sq_le_add (y := y) h hEZ hy (dependsOnVar_condProj _ y)
  exact (((dependsOnVar_condProj E y).pair_left Z').eq_condProj_of_dist_le near).symm

end Independent

/-! ### The Efron–Stein inequality -/

/-- **The Efron–Stein inequality.** Let `E` and the coordinates `Rᵢ` of `R` be independent uniform
variables (the pair is uniform), and let the point `y` depend only on them. If `p i` depends only on
`E` and the `Rⱼ` with `j ≠ i`, then `d(y, P_E y)² ≤ ∑ d(y, p i)²`. In `L²` and for trivial `E` this
is the classical bound `Var f ≤ ∑ 𝔼 (f - fᵢ)²`, for a function `f` of the `Rᵢ` and functions `fᵢ`
that do not depend on `Rᵢ`. -/
theorem dist_condProj_sq_le_sum {ι : Type} [Fintype ι] {β : ι → Type} {E : SampleSpace → γ}
    {R : SampleSpace → ∀ i, β i} (h : Uniform (pair E R)) {y : X} {p : ι → X}
    (hy : DependsOnVar y (pair E R))
    (hp : ∀ i, DependsOnVar (p i) (pair E fun ω (j : {j // j ≠ i}) => R ω j)) :
    dist y (condProj E y) ^ 2 ≤ ∑ i, dist y (p i) ^ 2 := by
  -- Forget the `Rᵢ` one after the other. Let `W s` consist of `E` and the `Rⱼ` with `j ∉ s`.
  classical
  let W (s : Finset ι) := pair E fun ω (j : {j // j ∉ s}) => R ω j
  have forget (s : Finset ι) : dist y (condProj (W s) y) ^ 2 ≤ ∑ i ∈ s, dist y (p i) ^ 2 := by
    induction s using Finset.induction with
    | empty =>
      rw [(hy.mono (by simp +contextual [FactorsThrough, funext_iff, W])).condProj_eq_self]
      simp
    | insert i s hi ih =>
      -- The variables other than `Rᵢ` are independent of `Rᵢ`.
      have apart : Independent (R · i) (pair E fun ω (j : {j // j ≠ i}) => R ω j) :=
        (h.snd.splitAt i).independent_pair (h.independent.symm.comp_left (Equiv.piSplitAt i β))
      have split : (W s).FactorsThrough (pair (W (insert i s)) (R · i)) := fun _ _ => by
        -- An index outside `s` is `i` or lies outside `insert i s`.
        simp only [W, Prod.mk.injEq, funext_iff, Subtype.forall]
        grind
      grw [Finset.sum_insert hi, ← ih]
      exact dist_condProj_sq_le_add apart (by simp +contextual [FactorsThrough, funext_iff, W])
        (hp i) ((dependsOnVar_condProj _ y).mono split)
  have on_E : DependsOnVar (condProj (W .univ) y) E :=
    (dependsOnVar_condProj _ y).mono (by simp +contextual [FactorsThrough, funext_iff, W])
  grw [on_E.dist_condProj_le y, forget]

end ModP

end

/- Original module Lib.CatZero.Flat -/
@[expose] public section

/-!
# Flat subsets of a CAT(0) cone

This file treats sets of points of a CAT(0) cone that add like vectors. A CAT(0) cone `X`
(`CatZeroCone`) is a complete CAT(0) space with an apex `0`, multiples `t • x` for `t ≥ 0`, an inner
product given by the law of cosines, and a sum `x ∔ y`, twice the midpoint. Examples are Hilbert
spaces and the real filtrations of a finite-dimensional vector space. In general only
`⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫` is true. A set that contains the apex and is closed under sums
is *flat* (`IsFlat`) if this is an equality (`Splits x y z`) for all its members, as for the
filtrations adapted to one basis.

Flat sets arise from families `P a` whose inner product is additive in the parameter
(`isFlat_range`), and by adjoining to a flat set a point whose inner product is additive on it
(`IsFlat.adjoin`). So three points on which the inner product is additive lie in a flat set
(`Splits.exists_isFlat`). Main result (`IsFlat.exists_maximal`): a flat set lies in a maximal
one, which holds all such points, as a maximal commutative algebra of operators holds all that
commute with it. `New.Foundations.Filtration.Split` deduces that the subspaces of the members of a
flat set of filtrations lie in a distributive lattice.

Reference: cf. Bridson–Haefliger, Metric Spaces of Non-Positive Curvature, 1999.
-/

open Set
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {K : Set X}

variable (K) in
/-- A subset of a CAT(0) cone is *flat* if it contains the apex, is closed under sums, and the inner
product is additive on it, as on a convex cone in a Hilbert space. Closure under multiples is not
asked. The filtrations of a vector space that are adapted to one basis form a flat set. -/
structure IsFlat : Prop where
  zero_mem : 0 ∈ K
  coneAdd_mem ⦃x y⦄ : x ∈ K → y ∈ K → x ∔ y ∈ K
  /-- The inner product with each member is additive on `K`. -/
  additive ⦃z x y⦄ : z ∈ K → x ∈ K → y ∈ K → Splits x y z

/-- **Adjoining a point.** If `⟪z, ·⟫` is additive on a flat set `K`, the points `x ∔ c • z` with
`x ∈ K` and `c ≥ 0` form a flat set. -/
theorem IsFlat.adjoin (hK : IsFlat K) {z : X} (hz : ∀ x ∈ K, ∀ y ∈ K, Splits x y z) :
    IsFlat {x ∔ c • z | (x ∈ K) (c : ℝ≥0)} where
  zero_mem := ⟨0, hK.zero_mem, 0, by simp [zero_smul]⟩
  coneAdd_mem := by
    rintro _ _ ⟨x, hx, s, rfl⟩ ⟨y, hy, t, rfl⟩
    rw [coneAdd_smul_coneAdd_coneAdd_smul (hz x hx y hy)]
    exact ⟨_, hK.coneAdd_mem hx hy, _, rfl⟩
  additive := by
    -- Regroup the sum, and multiply out the three inner products.
    rintro _ _ _ ⟨w, hw, r, rfl⟩ ⟨x, hx, s, rfl⟩ ⟨y, hy, t, rfl⟩
    simp only [Splits, coneAdd_smul_coneAdd_coneAdd_smul (hz x hx y hy),
      inner_coneAdd_smul_coneAdd_smul (hz w hw _ _), hx, hy, hK.coneAdd_mem, hK.additive hw hx hy,
      hz x hx y hy, NNReal.coe_add]
    ring

/-- The points `x ∔ c • z` with `x ∈ K` and `c ≥ 0` include `z` and the points of `K`. -/
theorem IsFlat.insert_subset_adjoin (hK : IsFlat K) (z : X) :
    insert z K ⊆ {x ∔ c • z | (x ∈ K) (c : ℝ≥0)} :=
  insert_subset ⟨0, hK.zero_mem, 1, by simp⟩ fun x hx => ⟨x, hx, 0, by simp⟩

/-- **Maximal flat sets.** A flat set `K` lies in a flat set `M` that consists of all points `z`
with `⟪z, ·⟫` additive on `M`. For filtrations of a finite-dimensional space, `M` is the set of
those that are adapted to one basis. -/
theorem IsFlat.exists_maximal (hK : IsFlat K) :
    ∃ M ⊇ K, IsFlat M ∧ ∀ z, z ∈ M ↔ ∀ x ∈ M, ∀ y ∈ M, Splits x y z := by
  -- By Zorn's lemma `K` lies in a maximal flat set `M`: the union of a chain of flat sets is flat,
  -- as any three of its points lie in one of them.
  obtain ⟨M, sub, max⟩ : ∃ M ⊇ K, Maximal IsFlat M := by
    refine zorn_subset_nonempty {M | IsFlat M}
      (fun c flat chain ne => ⟨⋃₀ c, ?_, fun _ => subset_sUnion_of_mem⟩) K hK
    refine ⟨ne.imp fun M hM => ⟨hM, (flat hM).zero_mem⟩, ?_, ?_⟩
    · rintro x y ⟨A, hA, hx⟩ ⟨B, hB, hy⟩
      obtain ⟨M, hM, subA, subB⟩ := chain.directedOn A hA B hB
      exact ⟨M, hM, (flat hM).coneAdd_mem (subA hx) (subB hy)⟩
    · rintro z x y ⟨A, hA, hz⟩ ⟨B, hB, hx⟩ ⟨C, hC, hy⟩
      obtain ⟨M, hM, subA, subB, subC⟩ := chain.exists3 hA hB hC
      exact (flat hM).additive (subA hz) (subB hx) (subC hy)
  -- Adjoining `z` does not enlarge `M`.
  have flat : IsFlat M := max.prop
  refine ⟨M, sub, flat, fun z => ⟨fun hz _ hx _ hy => flat.additive hz hx hy, fun hz => ?_⟩⟩
  obtain ⟨mem, larger⟩ := insert_subset_iff.1 (flat.insert_subset_adjoin z)
  exact max.eq_of_subset (flat.adjoin hz) larger ▸ mem

/-- **Flat families.** Let the apex be one of the points `P a`. If the inner product `⟪P a, P b⟫` is
additive in `b` for some operation `add` on the parameters, the points `P a` form a flat set. -/
theorem isFlat_range {A : Type*} {P : A → X} (zero_mem : 0 ∈ range P) (add : A → A → A)
    (additive : ∀ a b c, ⟪P a, P (add b c)⟫ = ⟪P a, P b⟫ + ⟪P a, P c⟫) : IsFlat (range P) := by
  have sum (b c) : P b ∔ P c = P (add b c) :=
    (eq_coneAdd_of_inner_eq_add (additive ..) (additive ..) (additive ..)).symm
  -- So the set is closed under sums, and `additive` is the law for `P b ∔ P c`.
  exact ⟨zero_mem, by grind, by grind⟩

/-- **Three points.** If `x, y` split `z`, then `x`, `y`, `z` lie in a flat set. -/
theorem Splits.exists_isFlat {x y z : X} (h : Splits x y z) :
    ∃ K, IsFlat K ∧ x ∈ K ∧ y ∈ K ∧ z ∈ K := by
  -- Every inner product is additive on the ray `R` through `x`. So `R` is flat; adjoin `y` to it.
  let R := range fun a : ℝ≥0 => a • x
  have on_ray (w) (a a' : ℝ≥0) : Splits (a • x) (a' • x) w := by
    simp [Splits, smul_coneAdd_smul, inner_smul_right, add_mul]
  have ray : IsFlat R := isFlat_range ⟨0, by simp⟩ (· + ·) (by simp [← smul_coneAdd_smul, on_ray])
  let K := {r ∔ b • y | (r ∈ R) (b : ℝ≥0)}
  have plane : IsFlat K := ray.adjoin (by simp [R, Splits, on_ray])
  -- All multiples of `x` and `y` split `z`. So `⟪z, ·⟫` is additive on `K`, where coefficients add,
  -- and `z` can be adjoined.
  have on_plane : ∀ u ∈ K, ∀ v ∈ K, Splits u v z := by
    rintro _ ⟨_, ⟨a, rfl⟩, b, rfl⟩ _ ⟨_, ⟨a', rfl⟩, b', rfl⟩
    simp only [Splits, coneAdd_smul_coneAdd_coneAdd_smul (on_ray ..), smul_coneAdd_smul,
      h.smul_pair, inner_smul_right, NNReal.coe_add]
    ring
  have mem : x ∈ R := ⟨1, by simp⟩
  have both : insert y R ⊆ K := ray.insert_subset_adjoin y
  exact ⟨_, plane.adjoin on_plane, by grind [plane.insert_subset_adjoin z]⟩

end CatZeroCone

end

/- Original module New.Foundations.Filtration.Split -/
@[expose] public section

/-!
# Opposite filtrations and the filtrations that they split

The plan of the folder is in `BusemannPairing`; this file is first needed in `RankModule.Levels`,
`Sections` and the laws of Gaussian models. A real filtration is a flag with a real number, its
*jump*, on each graded piece; it is treated as a random variable, with dimension as probability.
Filtrations are defined in `Lib.ValuedLattice.RealFiltration.Basic`, their inner product in `Lovasz`
and their sum `∔` in `Sum` of that folder.

**This file** describes a real grading by its two filtrations alone, so that the notion survives
when dimensions are real and there are no bases. The model: `V = ⨁ V_b`, `b ∈ ℝ`, and the *grading*
`X` is the variable that is `b` on `V_b`. Then `X` and `-X` give filtrations `x`, `x'` with the
steps `{X ≥ a} = ⨁_{b ≥ a} V_b` and `{-X ≥ a}`. Two flags have a common adapted basis; in it `∔`
adds the jumps and `⟪·, ·⟫` is their dot product. So `x ∔ x' = 0`. Three flags need not have one,
and in general only `⟪z, x⟫ + ⟪z, x'⟫ ≤ ⟪z, x ∔ x'⟫ = 0`. The pair *splits* `z` if equality holds.
In the file an order lattice `L` with a real dimension `val` replaces the subspaces
(`CompleteMetricLattice`).

Main result (`Splits.step_le_inf_sup_inf`): each step `S` of a split filtration is graded, that is
`S = S ⊓ {X ≥ a} ⊔ S ⊓ {X < a}` for all `a`. For additivity of inner products passes to the
indicators `1_S`, where it is a distributive law (`inf_step_coneAdd_le`). `RankModule.Levels` builds
the projections of step 5 (digits) on it. The same law puts the steps of a flat set of filtrations
into a distributive lattice (`IsFlat.exists_isDistributive`).

## Glossary

* *step*, *jump*: a filtration `x` is a decreasing left-continuous family of steps `x_a ∈ L`,
  `a ∈ ℝ`, with finite second moment, like `{X ≥ a}`; its jumps are the values of `X`. `x.StepsIn D`
  says that all steps lie in `D`.
* *indicator* `1_S` (`indicator`): the filtration with steps `⊤, S, ⊥` and jumps `0, 1`.
* *sum* `x ∔ y`: its step at `c` is `⨅ a, x_a ⊔ y_(c - a)`, and it contains all `x_a ⊓ y_(c - a)`.
  So `1_S ∔ 1_T` has the steps `⊤, S ⊔ T, S ⊓ T, ⊥` and the jumps `0, 1, 2`. It is not associative.
* *flat* (`IsFlat`): a set that holds `0`, is closed under `∔` and has
  `⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫` for its members, like the flags adapted to one basis.
* `Splitting`: an *opposite* pair `up`, `down`, one with sum `0`; its steps are `{X ≥ a}`,
  `{-X ≥ a}`.
* `Splits`: `⟪z, up ∔ down⟫ = ⟪z, up⟫ + ⟪z, down⟫`, that is, the right side is `0`.
* `below a`: the part `{X < a}` of a splitting.
-/

open Filter Set MetricLattice CatZeroCone
open scoped RealInnerProductSpace

variable {L : Type*} [CompleteMetricLattice L] {x y z : RealFiltration L}

/-- A sublattice on which meets distribute over joins, like an algebra of events. -/
def Sublattice.IsDistributive {L : Type*} [Lattice L] (D : Sublattice L) : Prop :=
  ∀ A ∈ D, ∀ B ∈ D, ∀ C ∈ D, A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C

open RealFiltration in
/-- **Steps as events.** Let `K` be a flat set of filtrations: it holds `0`, is closed under `∔`,
and the inner product is additive on it, as for the flags adapted to one basis. Then the steps of
its members lie in one distributive sublattice `D`, and the filtrations with all steps in `D` form
a flat set. -/
theorem CatZeroCone.IsFlat.exists_isDistributive {K : Set (RealFiltration L)} (hK : IsFlat K) :
    ∃ D : Sublattice L, D.IsDistributive ∧ IsFlat {x : RealFiltration L | x.StepsIn D} ∧
      ∀ x ∈ K, x.StepsIn D := by
  -- Let `M` be a maximal flat set above `K`. It consists of the `x` with `⟪x, ·⟫` additive on `M`.
  -- This can be read on the steps, so `x` lies in `M` if and only if the indicators of its steps
  -- do.
  obtain ⟨M, sub, flat, mem_iff⟩ := hK.exists_maximal
  have steps {x} : x ∈ M ↔ ∀ a, indicator (x.step a) ∈ M := by
    simp only [mem_iff x, mem_iff (indicator _), splits_iff_forall_step (x := x)]
    grind -- the quantifier over `a` moves to the front
  -- Joins and meets are steps of sums of indicators.
  have sum (S T : L) : (indicator S ∔ indicator T).step 1 = S ⊔ T ∧
      (indicator S ∔ indicator T).step 2 = S ⊓ T := by
    norm_num [indicator_coneAdd_indicator, step_sup, step_smul two_ne_zero, step_indicator]
  let D : Sublattice L :=
    { carrier := {S | indicator S ∈ M}
      supClosed' S hS T hT := (sum S T).1 ▸ steps.1 (flat.coneAdd_mem hS hT) _
      infClosed' S hS T hT := (sum S T).2 ▸ steps.1 (flat.coneAdd_mem hS hT) _ }
  have eq : {x | x.StepsIn D} = M := Set.ext fun _ => steps.symm
  refine ⟨D, fun S hS T hT U hU => ?_, by rwa [eq], fun x hx => steps.1 (sub hx)⟩
  -- The product with `1_S` is additive on `1_T` and `1_U`. Read the sum at `1 = 1 / 2 + 1 / 2`.
  have law := inf_step_coneAdd_le (flat.additive hS hT hU) (1 / 2) (1 / 2)
  norm_num [sum, step_indicator] at law
  exact law.antisymm le_inf_sup

/-! ### Splittings -/

namespace RealFiltration

variable (L) in
/-- A splitting: a pair of filtrations with sum `0`, like `X` and `-X` for a random variable `X`. In
finite dimension these are the two filtrations `⨁_{b ≥ a} V_b` and `⨁_{b ≤ -a} V_b` of a real
grading `⨁_b V_b`. The grading `X` is only a manner of speaking, not an object of the file.

Example: in a plane let `X` be `0` on `e₀` and `1` on `e₁`. The one proper step of `up` is the line
of `e₁`, at `0 < a ≤ 1`, and that of `down` is the line of `e₀`, at `-1 < a ≤ 0`. The part `{X < a}`
(`below a`) is `⊥` for `a ≤ 0`, the line of `e₀` for `0 < a ≤ 1`, and `⊤` for `a > 1`. -/
@[ext] structure Splitting where
  /-- The upper filtration, with steps `{X ≥ a}`. -/
  up : RealFiltration L
  /-- The lower filtration, with steps `{-X ≥ a}`. -/
  down : RealFiltration L
  /-- The sum `up ∔ down` is `0`. -/
  isOpposite : IsOpposite up down

namespace Splitting

variable (n : Splitting L)

/-- The splitting `n` splits `z` if the pair `n.up`, `n.down` does (`CatZeroCone.Splits`); as their
sum is `0`, this is `⟪z, n.up⟫ + ⟪z, n.down⟫ = 0`. For a grading of finite dimension it says that
every step of `z` is a graded subspace. Example: let `X` be `0` on `e₀` and `1` on `e₁`, and let
`z = 1_S` for a line `S`. For `S` spanned by `e₁` the two products are `1` and `-1`; for `e₀ + e₁`
they are `0` and `-1`. -/
abbrev Splits (z : RealFiltration L) : Prop := CatZeroCone.Splits n.up n.down z

/-- The part `{X < a}`: the join of the steps `{-X ≥ b}` of the lower filtration for `b > -a`. It is
a complement of the step `{X ≥ a}` of the upper filtration: the meet is `⊥` (`disjoint_step_below`),
and the join is `⊤` (`Splits.step_le_inf_sup_inf` for `z = 0`). -/
noncomputable def below (a : ℝ) : L := ⨆ b ∈ Ioi (-a), n.down.step b

theorem below_mono : Monotone n.below := fun _ _ le => biSup_mono (Ioi_subset_Ioi (neg_le_neg le))

/-- The parts `{X ≥ a}` and `{X < a}` have meet `⊥`. -/
theorem disjoint_step_below (a : ℝ) : Disjoint (n.up.step a) (n.below a) := by
  refine disjoint_iff_inf_le.2 <|
    le_of_tendsto (tendsto_const_nhds.inf_nhds (n.down.tendsto_step_nhdsGT (-a))) ?_
  filter_upwards [self_mem_nhdsWithin] with b (lt : -a < b)
  have le := n.up.step_inf_step_le_step_coneAdd n.down a b
  rwa [n.isOpposite, step_zero, ite_eq_right (by linarith)] at le

/-- The *shift* of a splitting by `c`: the splitting of the grading `X + c`. -/
def shift (c : ℝ) : Splitting L where
  up := n.up.shift c
  down := n.down.shift (-c)
  isOpposite := by
    rw [IsOpposite, shift_coneAdd_shift, n.isOpposite, add_neg_cancel, shift_zero]

variable {n}

/-- Adding a constant to the grading does not change what a splitting splits. -/
theorem shift_splits_iff {c : ℝ} : (n.shift c).Splits x ↔ n.Splits x := by
  simp [Splitting.Splits, CatZeroCone.Splits, shift, shift_coneAdd_shift,
    inner_shift, add_add_add_comm]

/-- **Split filtrations have graded steps.** Let `n` be a pair of filtrations with sum `0`, like
those of a grading `X` and of `-X`, and let the inner products of `z` with the two add up to `0`.
Then each step of `z` is the join of its meets with `{X ≥ a} = n.up.step a` and
`{X < a} = n.below a`, for every `a`. The statement gives `≤`, as `≥` is clear. -/
theorem Splits.step_le_inf_sup_inf (h : n.Splits z) (c a : ℝ) :
    z.step c ≤ z.step c ⊓ n.up.step a ⊔ z.step c ⊓ n.below a := by
  -- The pair splits `1_S`. As `up ∔ down = 0`, the step `S` is spanned by its meets with `{X ≥ t}`
  -- and `{-X ≥ -t}`. Let `t` increase to `a`.
  set S := z.step c
  have sum : n.up ∔ n.down = 0 := n.isOpposite
  have le (t) (lt : t < a) : S ≤ S ⊓ n.up.step t ⊔ S ⊓ n.below a :=
    calc S ≤ S ⊓ n.up.step t ⊔ S ⊓ n.down.step (-t) := by
          simpa [sum, step_zero] using
            inf_step_coneAdd_le (splits_iff_forall_step.1 h c) t (-t)
      _ ≤ _ := by grw [below, ← le_biSup n.down.step (show -t ∈ Ioi (-a) by simpa)]
  exact ge_of_tendsto ((tendsto_const_nhds.inf_nhds (n.up.continuousWithinAt_step a)).sup_nhds
    tendsto_const_nhds) (eventually_nhdsWithin_of_forall le)

/-- A shift of a split filtration is split, as it has the same steps. -/
theorem Splits.shift (h : n.Splits x) (c : ℝ) : n.Splits (x.shift c) :=
  splits_iff_forall_step.2 fun _ => splits_iff_forall_step.1 h _

end Splitting

end RealFiltration


end

/- Original module New.Model.Gaussian.Model.Laws -/
@[expose] public section

/-!
# First properties of a Gaussian model

This file belongs to step 3 of the overview (Gaussian model) and collects the formal properties of a
model `G` that later files read. In `G` (`Model.Basic`) a profile `x`, which names a Gaussian
variable `X`, has a decreasing filtration `F(x)` by subspaces `F(x)_b` of the module `W`, for the
events `{X ≥ b}`, and `G.steps` is the set of all `F(x)_b`. The symmetries, and among them the local
permutations of the sample space, act on the subspaces of the powers of `W` and so by isometries on
filtrations, with `g F(x) = F(g x)` (the axiom `filtration_smul`; `smul_filtration` for local
permutations). They keep the steps, and local permutations keep the definable subspaces, those built
from the steps by matrices (`isDefinableFrom_smul`). Read by `Model.Rotation`, `Model.OfLogVolume`
and `Adelic.Lattices.Defs`.
-/

open Discrete Discrete.PartitionProfile ValuedModule RealFiltration
open scoped NNReal

noncomputable section

variable {K : Type} [Field K]

namespace GaussianModel

variable (G : GaussianModel K) {ι : Type} [Fintype ι]

/-- The symmetries act on the subspaces `G.M.Sub ι` of `W^ι`, for the module `W = G.M` of the model,
by the field `G.action`. -/
instance : MulAction Symmetry (G.M.Sub ι) where
  smul g := (G.action g).app
  one_smul A := show (G.action 1).app A = A by simp
  mul_smul g h A := congr(($(map_mul G.action g h)).app A)

/-- The symmetries act on filtrations step by step. This is a push-forward (`RealFiltration.map`),
so the lemmas on that apply. The symbol `•` has two uses: `g • x` is this action, and `t • x`
multiplies the jumps by `t ≥ 0`. -/
instance : MulAction Symmetry G.M.Filtration where
  smul g x := x.map (G.action g).subspaceHom
  one_smul x := ext fun a => one_smul Symmetry (x.step a)
  mul_smul g h x := ext fun a => mul_smul g h (x.step a)

/-- The symmetries act on filtrations by isometries, since they preserve intersections. -/
instance : IsIsometricSMul Symmetry G.M.Filtration :=
  ⟨fun g => (isConeEmbedding_map _ (G.action g).app_inf).isometry⟩

instance : SMulCommClass Symmetry ℝ≥0 G.M.Filtration := ⟨fun _ => RealFiltration.map_smul _⟩

/-- A local permutation keeps the dimensions of the steps of a filtration. -/
theorem dim_step_smul (g : LocalPerm) (x : G.M.Filtration) (a : ℝ) :
    G.M.dim ((g • x).step a) = G.M.dim (x.step a) :=
  (G.action _).dim_app _

variable {G} in
/-- Equivariance of the filtrations under a local permutation `g`: `g F(x) = F(g x)`. -/
theorem smul_filtration (g : LocalPerm) (x : PartitionProfile) :
    g • G.filtration x = G.filtration (g • x) :=
  (G.filtration_smul _ x).symm

/-- The zero profile has the zero filtration, with a single jump at `0`. -/
theorem filtration_zero : G.filtration 0 = 0 := by
  simpa only [zero_smul] using G.filtration_nnreal_smul 0 0

/-! ### Definable subspaces -/

/-- The zero subspace and the whole space are steps: `F(0)_1 = 0` and `F(0)_0 = W`. -/
theorem steps_union_bot_top : G.steps ∪ {⊥, ⊤} = G.steps := by
  refine Set.union_eq_left.2 (Set.pair_subset ⟨(0, 1), ?_⟩ ⟨(0, 0), ?_⟩) <;>
    simp [filtration_zero, step_zero]

/-- A symmetry takes steps to steps: `g F(x)_b = F(g x)_b`. -/
theorem smul_mem_steps (g : Symmetry) : ∀ U ∈ G.steps, g • U ∈ G.steps :=
  Set.forall_mem_range.2 fun ⟨x, b⟩ => ⟨(g • x, b), congrArg (·.step b) (G.filtration_smul g x)⟩

variable {G} in
/-- A local permutation takes definable subspaces to definable subspaces. -/
theorem isDefinableFrom_smul {S : G.M.Sub ι} (g : LocalPerm)
    (hS : IsDefinableFrom G.steps S) : IsDefinableFrom G.steps (g • S) :=
  hS.app _ (G.smul_mem_steps _)

end GaussianModel

end
end

/- Original module New.Model.Adelic.Lattices.Defs -/
@[expose] public section

/-!
# Lattices at the primes of a number field and the global index

This is the first file of step 4 (*Adelic model*); the plan and the glossary of the folder are in
the head of `Adelic.Main`. In `Lattices` read `Defs`, `BuiltFrom`, `StepLattice`, `Hadamard`.

This file defines the finite part of the slope inequality. `K` is a number field, and `W` is a
`K`-module whose subspaces `S ⊆ W ^ ι` have a real dimension with rank–nullity and `dim W = 1` (the
rank module of a Gaussian model `G`). The picture is `W = K ^ N` with dimensions and lengths divided
by `N`; at a prime `𝔭` with uniformiser `π`, `o` is the lattice of integral points of `W`, and
`lat S` is `S ∩ o ^ ι`. The weight of `𝔭` is `w_𝔭 = log N𝔭 / [K : ℚ]`. There are three definitions.
* `LocalLattices`, `GlobalLattices`: lattices `lat S n` in the role of `lat S + π ^ n o ^ ι`.
* `index`: the weighted length of `lat (t S) / t (lat S)` modulo `π ^ n`, for an integral matrix
  `t`.
* `pair`: the change in the degree of `S`, or of the steps of a filtration, if the Rees lattice
  `∑ π ^ (-a) lat x_a` of a filtration `x` of `W` replaces `o` in each coordinate.
-/

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset
  Discrete.PartitionProfile

noncomputable section

variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}

/-- Lattices at the prime `𝔭`, the analogue of an integral model of `W` at `𝔭`. The picture is
`W = K ^ N` with `lat S n = S ∩ o ^ ι + π ^ n o ^ ι`, where `o` is the `N`-th power of a valuation
ring of `K̄` above `𝔭` and `ord_𝔭 π = 1`. The axioms are `π ^ n o ^ ι ≤ lat S n ≤ o ^ ι`,
`val (lat S n) = n (dim S - |ι|)`, compatibility in `n`, and `t (lat S n) ≤ lat T n` for integral
`t` with `t S ≤ T` (`IntegralStructure`). The lattices live in a `PlaceModule` over all algebraic
integers: a module with chosen submodules, their log volume `val` (the length relative to `o ^ ι`),
a base lattice `o` and operators `π ^ s` for integers `s`. All this commutes with the symmetries of
the Gaussian model `G`, whose module is `W`. -/
structure LocalLattices (G : GaussianModel K) (𝔭 : HeightOneSpectrum (𝓞 K))
    extends place : PlaceModule (𝓞 (AlgebraicClosure K)), place.IntegralStructure (𝓞 K) G.M where
  /-- The ideal `𝔭 ^ e` kills `o / π ^ e o`, that is, `𝔭 ^ e o ≤ π ^ e o`. -/
  pow_le_annihilator (e : ℕ) :
    𝔭.asIdeal ^ e ≤ (place.ballInterval e).annihilator.comap (algebraMap (𝓞 K) _)
  /-- The action of the symmetries on the lattices. -/
  placeAction : Symmetry →* place.symmetries
  /-- The map `S ↦ lat S n` commutes with the two actions. A sequence of lattices `lat S n` counts
  as a subspace of the `genericFibre`, as a subspace over the completion is the limit of such
  lattices. -/
  isEquivariant (g : Symmetry) :
    toIntegralStructure.IsEquivariant (G.action g) (place.rayAction (placeAction g))

/-- A factor `u ^ i` makes the values divisible by `π ^ (i e)`, where `e` is the order of `u` at `𝔭`
(`divisor`). Let `E`, `F` be the Rees lattices of `x`, `z` and let `t (S ∩ E ^ ι) ≤ F ^ κ`. Then
`u ^ i t` has its values in `π ^ (i e) F`, the Rees lattice of `z - i e`. -/
theorem LocalLattices.pow_smul_mem_reesHom {𝔭} (L : LocalLattices G 𝔭)
    {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι (𝓞 K)}
    {S x z} (maps : t ∈ L.reesHom S x z) (u : 𝓞 K) (i : ℕ) :
    u ^ i • t ∈ L.reesHom S x (z.shift (-(i * divisor u 𝔭))) := by
  obtain ⟨e, order, mem⟩ := exists_divisor_eq u 𝔭
  have mem_pow : u ^ i ∈ 𝔭.asIdeal ^ (e * i) := by
    simpa only [pow_mul] using Ideal.pow_mem_pow mem i
  simpa [order, mul_comm] using L.smul_mem_reesHom maps (L.pow_le_annihilator _ mem_pow)

/-- A choice of lattices at each prime of the number field. -/
abbrev GlobalLattices (G : GaussianModel K) := ∀ 𝔭, LocalLattices G 𝔭

namespace GlobalLattices

variable (L : GlobalLattices G) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The global index of the integral matrix `t` on `S`, read modulo `π ^ n` at the primes of the
finite set `s`: the sum `∑ w_𝔭 i_𝔭`, where `i_𝔭` (`truncatedIndex t S n`) is the length of
`lat (t S) n` modulo `t (lat S n) + π ^ n o ^ κ`. It imitates `log [lat (t S) : t (lat S)]`. For
`t = (a)`, `a ≠ 0`, and `S = W` the picture has `i_𝔭 = min (ord_𝔭 a) n`. -/
def index (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (t : Matrix κ ι (𝓞 K))
    (S : G.M.Sub ι) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).truncatedIndex t S n

variable {t : Matrix κ ι (𝓞 K)} {S : G.M.Sub ι}

/-- The index grows with the set of primes. -/
theorem index_mono {s s' n} (subset : s ⊆ s') : L.index s n t S ≤ L.index s' n t S :=
  sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
    mul_nonneg 𝔭.normalizedLogNorm_pos.le ((L 𝔭).truncatedIndex_nonneg ..)

omit [NumberField K] in
/-- The index at a prime is invariant under the symmetries. -/
theorem truncatedIndex_app (𝔭) (g : Symmetry) :
    (L 𝔭).truncatedIndex t ((G.action g).app S) = (L 𝔭).truncatedIndex t S := funext fun n => by
  simp only [IntegralStructure.truncatedIndex, ← Hom.app_map, val_app,
    IntegralStructure.lattice_app ((L 𝔭).isEquivariant g)]
  rw [← app_ball ((L 𝔭).placeAction g), ← Hom.app_mapSup, val_app, app_ball]

theorem index_app (g : Symmetry) (s n) : L.index s n t ((G.action g).app S) = L.index s n t S := by
  simp only [index, truncatedIndex_app]

/-! ### Adelic boxes -/

variable (s : Finset (HeightOneSpectrum (𝓞 K))) (y : RealFiltration (G.M.Sub ι))
  (x : HeightOneSpectrum (𝓞 K) → G.M.Filtration)

/-- The sum `∑ w_𝔭 b_𝔭 (y, (x 𝔭) ^ ι)` of the local pairings over the primes of a finite set `s`.
Let the Rees lattice `Λ = ∑ π ^ (-a) lat (x 𝔭)_a` of a filtration `x 𝔭` of `W` take the place of
`o`. For `y = 1_S`, with the jump `1` on `S ⊆ W ^ ι` and `0` on the quotient, `b_𝔭` is the length of
`S ∩ Λ ^ ι` relative to `lat S`, and the sum is the change in the degree of `S`. If `x 𝔭` has the
single jump `a`, then `Λ = π ^ (-a) o` and the length is `a dim S`. In general these changes are
integrated over the steps of `y`, and the sum is the fall in the height of `y`. Example: in
`W = K ^ 2`, lengths divided by `2`, let `y` have the jump `1` on the line through `(1, 0)` and `x`
the jump `e ≥ 0` on that through `(1, c)`, with `0` on the quotients. Then
`b_𝔭 (y, x) = min e (ord_𝔭 c) / 2` for an integer `c ≠ 0`: the pairing measures how close two flags
are at `𝔭`. -/
def pair : ℝ := ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).pairing.pair y ((x 𝔭).pow ι)

/-- Raising the jumps of `y` by `c` adds `c` times the change in the degree of the whole space. -/
theorem pair_shift (c) :
    L.pair s (y.shift c) x = L.pair s y x + c * L.pair s (.indicator (⊤ : G.M.Sub ι)) x := by
  simp only [pair, FiltrationPairing.shift_left, mul_add, mul_sum, mul_left_comm c,
    sum_add_distrib]

/-- Lowering the jumps of `x 𝔭` by `c 𝔭` multiplies the lattice by `π ^ c 𝔭`, and so lowers the
degree by `∑ w_𝔭 c 𝔭` for each dimension. -/
theorem pair_indicator_shift_neg (c : _ → ℝ) (S : G.M.Sub ι) :
    L.pair s (.indicator S) (fun 𝔭 => (x 𝔭).shift (-c 𝔭)) =
      L.pair s (.indicator S) x - (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * c 𝔭) * dim S := by
  simp [pair, Filtration.shift_pow, FiltrationPairing.shift_right,
    RealFiltration.mean_indicator, mul_sub, ← sub_eq_add_neg, sum_mul, mul_assoc]

end GlobalLattices



end
end

/- Original module New.Model.Adelic.Lattices.BuiltFrom -/
@[expose] public section

/-!
# Prices for building subspaces

This file lists the inequalities that a height on subspaces must obey, the first move towards the
degree of the adelic model (step 4). For `S ⊆ ℚ ^ κ`, Schmidt's height `H(S) ≥ 1` is the covolume of
`S ∩ ℤ ^ κ`. If integral forms `pⱼ` map `S ∩ ℤ ^ κ` onto a lattice of index `i` in its saturation,
then `H(S ∩ ker p) ≤ H(S) ∏ (|pⱼ| + 1) / i` by Hadamard's inequality. Here `K` is a number field,
`W` is the module of a Gaussian model `G`, a subspace `S ⊆ W ^ κ` has lattices `lat S` at all primes
(`Lattices.Defs`), `|pⱼ|` sums the houses of the coefficients, and `∑ log (|pⱼ| + 1)` is the *size*
of `p`.

The height is a function on the definable subspaces of all powers of `W` (`Definable`), those
obtained from the steps of the Gaussian model by direct sums, images and kernels. From one such
subspace another is *built* (`Builds`) by adding steps as summands, imposing equations and selecting
coordinates; each move has a price, by which it may raise a logarithmic height. The steps include
`0` and `W`, and prices add up along chains of moves. Main results: prices persist beside a summand
(`directSum`), and local permutations keep them (`smul`). `Lattices.Hadamard` proves, for the
lattices of `Lattices.StepLattice`, that zero is not built from zero at a negative price, and
`Degree.Existence` derives the height from this.
-/

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset Filter
  MetricLattice Discrete
open Tensor (mass mass_nonneg)
open scoped House

noncomputable section

variable {K : Type} [Field K] {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- A definable subspace of some finite power `W ^ ι`, bundled with `ι` so that a height is one
function. -/
structure GaussianModel.Definable (G : GaussianModel K) where
  /-- The set of coordinates. -/
  {ι : Type}
  [fintype : Fintype ι]
  /-- The subspace of `W ^ ι`. -/
  sub : G.M.Sub ι
  mem : IsDefinableFrom G.steps sub

namespace GaussianModel.Definable

attribute [instance] fintype

variable {G : GaussianModel K} (A B : G.Definable) (g : LocalPerm)

/-- Zero, the one subspace of `W ^ ∅`. -/
abbrev zero : G.Definable := ⟨(⊥ : G.M.Sub Empty), .bot⟩

/-- The direct sum `A ⊕ B`. -/
abbrev directSum : G.Definable := ⟨_, A.mem.directSum B.mem⟩

/-- The solutions in `A` of the integral equations `p x = 0`. -/
abbrev infKer (p : Matrix κ A.ι (𝓞 K)) : G.Definable :=
  ⟨_, A.mem.infKer (p.mapAlgebraMap K)⟩

/-- The product `∏ U i ⊆ W ^ κ` (`Sub.box`) of finitely many steps `U i` of the model `G`, that is,
members of its filtrations (`GaussianModel.steps`). -/
abbrev box (U : κ → G.steps) : G.Definable := ⟨.box (U ·), .box fun i => .of_mem (U i).2⟩

/-- Equal subspaces of the same power give equal bundled subspaces. -/
theorem mk_congr {S T : G.M.Sub ι} {hS hT} (eq : S = T) : mk S hS = mk T hT := by simp only [eq]

/-- The group of local permutations, those of the sample space that involve finitely many sites,
acts on definable subspaces through the symmetries of `G`; the set of coordinates is kept. -/
instance : MulAction LocalPerm G.Definable where
  smul g A := ⟨_, G.isDefinableFrom_smul g A.mem⟩
  one_smul A := mk_congr (one_smul _ A.sub)
  mul_smul g h A := mk_congr (mul_smul g h A.sub)

theorem smul_directSum : g • A.directSum B = (g • A).directSum (g • B) :=
  mk_congr ((G.action _).isLax.map_directSum ..)

theorem smul_infKer (p : Matrix κ A.ι (𝓞 K)) : g • A.infKer p = (g • A).infKer p :=
  mk_congr ((G.action _).app_infKer ..)

theorem smul_box (U : κ → G.steps) :
    g • box U = box fun i => ⟨_, G.smul_mem_steps (.ofLocalPerm g) _ (U i).2⟩ :=
  mk_congr ((G.action _).isLax.map_box _)

end GaussianModel.Definable

variable [NumberField K]

namespace GlobalLattices

variable {G : GaussianModel K} {L : GlobalLattices G} {A B : G.Definable} {x : ℝ}

variable (L) in
/-- `Builds L A B x` says that from the definable subspace `A` one *builds* `B` at the *price* `x`:
a chain of one or more of the moves below leads from `A` to `B`, and `x` is the sum of their
prices. Indices are taken for the lattices `L` at the primes. Prices bound the growth of a
logarithmic height: the height `η` to be constructed (`AdelicModel.η`) shall have `η B ≤ η A + x`.
* `B → B ⊕ U₁ ⊕ ⋯ ⊕ Uₖ` with steps `Uᵢ` costs `k log 2`, the size of the `k × k` identity matrix.
* `B → B ∩ ker p` costs the size `∑ log (|pⱼ| + 1)` of `p` less the logarithmic index of
  the image of the integral points of `B` among those of `p B` (`index`).
* `B → {x ∘ f | x ∈ B}` costs nothing.

Example of the second move: on the line `A` in `ℚ ^ 2` through a primitive vector `(a, b)`, `a ≠ 0`,
the row `(1 0)` has size `log 2`, logarithmic index `log |a|` and kernel zero. So from `A` one
builds zero at the price `log 2 - log |a|`, which asks a height `η A ≥ log |a| - log 2`. -/
inductive Builds : G.Definable → G.Definable → ℝ → Prop
  /-- Add the product `∏ U i` of `k` steps, for `k log 2`. -/
  | box {μ : Type} [Fintype μ] {B} (U : μ → G.steps) :
    Builds B (B.directSum (.box U)) (Fintype.card μ * Real.log 2)
  /-- Impose integral equations `p x = 0` on `B`, for the size of `p` less the logarithmic index of
  `p (lat B)` in `lat (p B)`, read modulo the `n`-th power of the uniformiser `π` at the primes of
  the finite set `s`; any `s` and `n` are allowed. -/
  | infKer {ρ : Type} [Fintype ρ] {B} (p : Matrix ρ B.ι (𝓞 K)) (s n) :
    Builds B (B.infKer p) (p.hadamardSize - L.index s n p B.sub)
  /-- Pass to the image of `B` under `x ↦ x ∘ f`, which selects coordinates, for nothing. -/
  | map {B C : G.Definable} (f : C.ι → B.ι) :
    C.sub = B.sub.map (selectionMatrix K f) → Builds B C 0
  /-- Prices add up along a chain of moves. -/
  | trans {A B C x y} : Builds A B x → Builds B C y → Builds A C (y + x)

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix selectionMatrix_map onTuples_mul Sum.elim_eq_iff

open GaussianModel.Definable

/-- The forms `p (x ∘ f)` are no larger than the forms `p y`, as the rows of the matrix of `f` have
mass at most one. -/
theorem _root_.Matrix.hadamardSize_mul_selectionMatrix_le (p : Matrix ρ ι (𝓞 K)) (f : ι → κ) :
    (p * selectionMatrix (𝓞 K) f).hadamardSize ≤ p.hadamardSize := by
  have rows_le (i) : mass (selectionMatrix (𝓞 K) f i) ≤ 1 := by
    simp [mass, selectionMatrix, apply_ite, card_le_one]
  refine sum_le_sum fun j _ => Real.log_le_log (by grind [mass_nonneg]) ?_
  simpa [mass] using p.mass_mul_le rows_le j

omit [NumberField K] in
/-- The equations `p x = 0` on `B` are the equations `(p 0) (x, y) = 0` on `B ⊕ E`. -/
theorem infKer_fromCols_zero (p : Matrix ρ B.ι (𝓞 K)) (E) :
    (B.directSum E).infKer (p.fromCols 0) = (B.infKer p).directSum E :=
  mk_congr (by simp [fromCols_map, onTuples_fromCols, and_right_comm])

/-- The rows `(p 0)` on `B ⊕ E` have the price, size less index, of the rows `p` on `B`. -/
theorem price_fromCols_zero (p : Matrix ρ B.ι (𝓞 K)) (s n) (E : G.Definable) :
    (p.fromCols (0 : Matrix ρ E.ι _)).hadamardSize -
      L.index s n (p.fromCols 0) (B.directSum E).sub = p.hadamardSize - L.index s n p B.sub := by
  -- Zero columns change neither the size nor the index at any prime.
  have size : (p.fromCols (0 : Matrix ρ E.ι _)).hadamardSize = p.hadamardSize := by
    simp [hadamardSize]
  -- For subspaces and for lattices, `(t 0) (X ⊕ Y) + D = t X + D`.
  have image {R} [CommRing R] {M : ValuedModule R} (X : M.Sub B.ι) (Y : M.Sub E.ι)
      (t : Matrix ρ B.ι R) (D) : (X.directSum Y).mapSup (t.fromCols 0) D = X.mapSup t D := by
    simpa [Sub.mem_mapSup, onTuples_fromCols, and_right_comm]
      using fun _ _ _ _ _ _ => ⟨0, zero_mem _⟩
  -- The lattice of `B ⊕ E` is the sum of the lattices, so the images agree in both terms.
  have at_prime (𝔭) : (L 𝔭).truncatedIndex (p.fromCols 0) (B.sub.directSum E.sub) n =
      (L 𝔭).truncatedIndex p B.sub n := by
    simp [IntegralStructure.truncatedIndex, ((L 𝔭).isLax_lattice n).map_directSum, Sub.map,
      fromCols_map, image]
  simp only [size, index, at_prime]

omit [NumberField K] in
/-- If `C` is the image of `B` under `x ↦ x ∘ f`, then `C ⊕ E` is the image of `B ⊕ E` under the map
that also keeps the coordinates of `E`. -/
theorem directSum_eq_map {C : G.Definable} {f : C.ι → B.ι}
    (eq : C.sub = B.sub.map (selectionMatrix K f)) (E : G.Definable) :
    (C.directSum E).sub = (B.directSum E).sub.map (selectionMatrix K (Sum.map f id)) := by
  simp [eq, Sum.elim_comp_map, and_right_comm (b := _ ∈ E.sub)]

omit [NumberField K] in
/-- The subspace `0 ⊕ B` is `B` with its coordinates relabelled. -/
theorem zero_directSum_eq_map (B : G.Definable) :
    (zero.directSum B).sub = B.sub.map (selectionMatrix K (Sum.elim Empty.elim id)) := by
  simp [Sum.comp_elim, eq_iff_true_of_subsingleton]

namespace Builds

/-- Two summands may be exchanged for nothing. -/
theorem swap {D E} : L.Builds ((B.directSum D).directSum E) ((B.directSum E).directSum D) 0 :=
  map (Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr))
    (by simp [Sum.comp_elim, Sum.elim_comp_map, ← Function.comp_assoc, and_right_comm])

/-- What builds `B` from `A` builds `B ⊕ E` from `A ⊕ E`, at the same price. -/
theorem directSum (h : L.Builds A B x) (E) : L.Builds (A.directSum E) (B.directSum E) x := by
  induction h with
  | box U => simpa using (box U).trans swap
  | infKer p s n =>
    rw [← infKer_fromCols_zero, ← price_fromCols_zero p s n E]
    exact infKer ..
  | map f eq => exact map _ (directSum_eq_map eq E)
  | trans _ _ first second => exact first.trans second

/-- A local permutation keeps prices, as it moves steps to steps, commutes with the moves and keeps
indices. -/
theorem smul (h : L.Builds A B x) (g : LocalPerm) : L.Builds (g • A) (g • B) x := by
  induction h with
  | box U =>
    rw [smul_directSum, smul_box]
    exact box _
  | @infKer _ _ B p s n =>
    rw [smul_infKer, ← L.index_app (.ofLocalPerm g)]
    exact infKer (B := g • B) p s n
  | @map B C f eq =>
    exact map (B := g • B) (C := g • C) f ((congrArg (g • ·) eq).trans (Hom.app_map ..))
  | trans _ _ first second => exact first.trans second

end Builds

end GlobalLattices

end
end

/- Original module New.Model.Gaussian.Model.Rotation -/
@[expose] public section

/-!
# Rotations and independent copies

This file belongs to step 3 of the overview (Gaussian model). It proves that in a Gaussian model `G`
over a field `K` (`Model.Basic`) the filtrations `F(x)` of profiles on different copies of the sites
are orthogonal, as `E (X Y) = 0` for independent centred variables. Filtrations have a sum `∔` and
an inner product, which in a common adapted basis add the weights and take the mean of `aᵢ bᵢ`; in
general `⟪u, w⟫ + ⟪v, w⟫ ≤ ⟪u ∔ v, w⟫`. The profile `c₀ x ⊕ c₁ x` (`rotation c • x`) has `c₀ x` on
the sites with even index and `c₁ x` on the others: the coefficient `1` at `(q, 0)` becomes `c₀` at
`(q, 0)` and `c₁` at `(q, 1)`. For `c₀, c₁ ≥ 0` with `c₀² + c₁² = 1` this map `ψ` is a symmetry, as
are the copies `ι₀ x = x ⊕ 0`, `ι₁ x = 0 ⊕ x`. Symmetries act by isometries, and
`g • F(x) = F(g x)`.

Main result (`inner_copy_filtration`): `B(x, y) = ⟪F(ι₀ x), F(ι₁ y)⟫` vanishes. As
`F(ψ x) = c₀ F(ι₀ x) ∔ c₁ F(ι₁ x)` (`isSelfSimilar_ray`) and `ψ` keeps inner products,
`B(x, y) + B(y, x) ≤ 0` (`IsSelfSimilar.inner_copy_add_inner_copy_nonpos`), as in the expansion of
`E (c₀ X + c₁ X') (c₀ Y + c₁ Y')`. `B` is symmetric, as a local permutation exchanges the two
copies. So `B ≤ 0`. `B` is also invariant under separate local permutations of `x` and `y`, so
let `x`, `y` be the profiles of coefficient vectors `ξ`, `η`. The copies of `η` and
`-η` have opposite coefficients, so `B(ξ, η) + B(ξ, -η) = 0` (`splits_map_neg`), and both terms
vanish. For models mod `p`, step 5 extends the result, by the same bound for cross terms, to the
centered points that depend on independent random variables (`New.ModP.CenteredPoint.Main`). Also
imported by `Adelic.Defs`.
-/

open Discrete Discrete.PartitionProfile CatZeroCone ValuedModule ModP
open Symmetry (rotation)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace GaussianModel

variable {K : Type} [Field K] {G : GaussianModel K}

/-- Equivariance of the filtrations under a symmetry `φ`: `φ F(x) = F(φ x)`. -/
theorem symmetry_smul_filtration (φ : Symmetry) (x) :
    φ • G.filtration x = G.filtration (φ • x) :=
  (G.filtration_smul _ x).symm

/-! In this file `ι i` is the `i`-th copy as a symmetry, `i = 0, 1`; it is not an index type. -/

local notation "ι" => Symmetry.copy

/-- A path `c ↦ x c` of filtrations is self-similar if it scales as `c Y` does for a centred
Gaussian variable `Y`. For `a² + b² = 1` this has the law of `a c Y + b c Y'`, with `Y'` an
independent copy, and its variance is `c²` times that of `Y`. -/
structure IsSelfSimilar (x : ℝ≥0 → G.M.Filtration) : Prop where
  /-- The rotation takes `x c` to the sum of the first copy of `x (a c)` and the second copy of
  `x (b c)`; in the code `a`, `b` are `a 0`, `a 1`. -/
  rotation_smul (a : UnitPair) c : rotation a • x c = ι 0 • x (a 0 * c) ∔ ι 1 • x (a 1 * c)
  /-- The squared norm scales by `c²`. -/
  norm_sq_eq c : ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2

variable (G) in
/-- The rays `c ↦ c F(x)` are self-similar: `F(a x ⊕ b x)` is the sum of the first copy of `F(a x)`
and the second copy of `F(b x)`. -/
theorem isSelfSimilar_ray (x) : IsSelfSimilar (· • G.filtration x) where
  rotation_smul a c := by
    -- After one local permutation `k` all three are profiles of coefficients, on which `F` adds.
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨k, moved⟩ := exists_smul_rotate g
    have coeffs (b : UnitPair) (s : ℝ≥0) : rotation b • s • G.filtration (g • ofCoeffs ξ) =
        k • G.filtration (ofCoeffs (rotateCoeffs b (s • ξ))) := by
      rw [← G.filtration_nnreal_smul, symmetry_smul_filtration, nnreal_smul_smul_ofCoeffs, ← moved,
        rotate_ofCoeffs, smul_filtration]
    simp only [coeffs]
    simp [rotateCoeffs, G.filtration_ofCoeffs_add, group_smul_coneAdd, mul_smul]
  norm_sq_eq c := by simp [CatZeroCone.norm_smul, mul_pow]

/-- **The sum of the cross terms is not positive.** Let `x`, `y` be self-similar paths
(`IsSelfSimilar`) whose inner product scales by `c²`, and put `u = x 1`, `v = y 1`. For the two
copies `ι 0`, `ι 1` we have `⟪ι 0 • u, ι 1 • v⟫ + ⟪ι 0 • v, ι 1 • u⟫ ≤ 0`. -/
theorem IsSelfSimilar.inner_copy_add_inner_copy_nonpos {x y : ℝ≥0 → G.M.Filtration}
    (hx : IsSelfSimilar x) (hy : IsSelfSimilar y) (scaled : ∀ c, ⟪x c, y c⟫ = c ^ 2 * ⟪x 1, y 1⟫) :
    ⟪ι 0 • x 1, ι 1 • y 1⟫ + ⟪ι 0 • y 1, ι 1 • x 1⟫ ≤ 0 := by
  -- A rotation takes `x √2` and `y √2` to the sums of the two copies of `u` and of `v`, so these
  -- sums have the product `2 ⟪u, v⟫`. The terms on equal copies give this value already.
  obtain ⟨a, left, right⟩ := UnitPair.exists_mul_sqrt_eq 1 1
  have product : ⟪ι 0 • x 1 ∔ ι 1 • x 1, ι 0 • y 1 ∔ ι 1 • y 1⟫ = (1 + 1) * ⟪x 1, y 1⟫ := by
    have rotated := (inner_group_smul (rotation a) ..).trans (scaled (.sqrt (1 + 1)))
    simpa [hx.rotation_smul a, hy.rotation_smul a, left, right] using rotated
  have terms := (le_inner_coneAdd_coneAdd ..).trans_eq product
  rw [inner_group_smul, inner_group_smul, inner_comm (ι 1 • x 1)] at terms
  linarith

variable (G) in
/-- **Orthogonality.** A Gaussian model assigns a filtration `F(x)` to each profile `x`, the name of
a centred Gaussian variable; filtrations have an inner product, as vectors of weights do. The
symmetries `ι 0` and `ι 1` move a profile to the sites with even and with odd index. Then
`ι 0 • F(x)` and `ι 1 • F(y)` are orthogonal, as independent centred Gaussian variables are. -/
theorem inner_copy_filtration (x y : PartitionProfile) :
    ⟪ι 0 • G.filtration x, ι 1 • G.filtration y⟫ = 0 := by
  -- The product `B x y` is symmetric, as one local permutation exchanges the two copies.
  let B (x y) := ⟪ι 0 • G.filtration x, ι 1 • G.filtration y⟫
  have symm (x y) : B x y = B y x := by
    obtain ⟨k, left, right⟩ : ∃ k : LocalPerm, k • ι 0 • x = ι 1 • x ∧ k • ι 1 • y = ι 0 • y :=
      (exists_smul_copy_eq_copy_rev ![x, y]).imp fun _ => Fin.forall_fin_two.1
    simp only [B, symmetry_smul_filtration]
    rw [← inner_group_smul k, smul_filtration, smul_filtration, left, right, inner_comm]
  -- The two cross terms for the rays through `F(x)` and `F(y)` are equal, so `B ≤ 0`.
  have nonpos (x y) : B x y ≤ 0 := by
    have cross : B x y + B y x ≤ 0 := by
      simpa using (G.isSelfSimilar_ray x).inner_copy_add_inner_copy_nonpos (G.isSelfSimilar_ray y)
        (by simp [CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_right, sq, mul_assoc])
    linarith [symm x y]
  -- It is invariant under separate local permutations of `x` and of `y`.
  have renamed (g g' : LocalPerm) (x y) : B (g • x) (g' • y) = B x y := by
    obtain ⟨k, moved⟩ := exists_smul_copy ![g, g']
    simpa only [B, symmetry_smul_filtration, smul_filtration, moved] using!
      inner_group_smul k (ι 0 • G.filtration x) (ι 1 • G.filtration y)
  -- So let `x` and `y` be profiles of coefficients. The values at `η` and `-η` cancel.
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  obtain ⟨g', η, rfl⟩ := y.exists_eq
  have cancel : B (ofCoeffs ξ) (ofCoeffs (-η)) = -B (ofCoeffs ξ) (ofCoeffs η) := by
    simpa only [B, symmetry_smul_filtration, rotate_ofCoeffs, map_neg] using!
      (splits_map_neg (G.filtration <| ofCoeffs ·) G.filtration_ofCoeffs_add ..).inner_eq_neg
        (isOpposite_map_neg (G.filtration <| ofCoeffs ·) G.filtration_ofCoeffs_add _)
  linarith [renamed g g' (ofCoeffs ξ) (ofCoeffs η), nonpos (ofCoeffs ξ) (ofCoeffs η),
    nonpos (ofCoeffs ξ) (ofCoeffs (-η))]

end GaussianModel

end
end

/- Original module New.Model.Adelic.Defs -/
@[expose] public section

/-!
# Adelic models

This file defines adelic models, the goal of step 4 and the setting of the height inequalities of
steps 6 to 8: filtrations modulo `p` are lifted to such a model, and its degree bounds their
heights.

A Gaussian model over a field (`GaussianModel`) is a module `W` whose subspaces have a real
dimension, `dim W = 1`, with a filtration `F(x)` for each profile `x` (`PartitionProfile`). The
sample space is a product of finite sets, indexed by *sites* `n`; real *coefficients* `ξₙ`, almost
all zero, give a profile that plays a Gaussian variable `X = ∑ ξₙ Xₙ`, and local permutations
(`LocalPerm`, which involve finitely many sites) move it. The member `F(x)_b`, a *step*, plays the
event `{X ≥ b}`, and dimension plays probability. The definable subspaces are obtained from steps by
direct sums, images and kernels. An adelic model over a number field `K` (`AdelicModel`) adds
lattices at every prime and a height `η` on the definable subspaces, from which a degree `deg S` of
`S ⊆ W` and a height `-∫ deg y_a da` of filtrations `y` are derived (`AdelicModel.boxDeg 0`,
`AdelicModel.height`, in `Degree.SlopeInequality`). Existence is proved in `Adelic.Main`, whose head
has the plan of the folder. Later steps use four facts. Their bounded errors are harmless although
`dim W = 1`: step 6 takes sequences `y k` of filtrations and divides jumps and degrees by `k!`.
* `deg` is bounded above (`bddAbove_boxDeg`), so in the limit heights of filtrations are not
  negative, like heights of points.
* `deg U + deg V ≤ deg (U + V) + deg (U ∩ V) + 1` for definable `U`, `V`, also with local terms: the
  case of the row `r = (1)` with `l = 0`, `b = 0` of `slope_inequality_row` (`Adelic.LocalPairing`).
* The height of a filtration interpolated on `ℙ¹` is bounded (`Pencil.Capacity`, `Pencil.Law`).
* Modulo a prime the `F(x)` form a Gaussian model over `𝔽̄_p` (`Adelic.Reduction`).
-/

open NumberField IsDedekindDomain ValuedModule RankModule Discrete

noncomputable section

variable (K : Type) [Field K] [NumberField K]

/-- A Gaussian model over a number field, with thin tails, equivariant lattices at every prime and
an invariant height on the definable subspaces. It imitates a Hermitian vector bundle over `𝓞 K`
with its Arakelov degree, but no archimedean norm on `W` is part of the data; houses of matrix
entries replace it (`boxDeg`). For `W = K ^ N`, with all quantities divided by `N`, the lattices
would be the `S ∩ 𝓞_𝔭 ^ N` and `η` the logarithm of Schmidt's height; a line through coprime
`(a, b)` in `ℚ ^ 2` has degree `-log (max |a| |b|) / 2` up to a constant. The theorem is that such
data exist on a module that carries the filtrations `F(x)`.

The height that `Degree.Existence` constructs is not negative and at most `log 2` on each step
`F(x)_b` (the price of a step in `Builds`). No field keeps these bounds, as nothing later needs
them. Step 6 divides degrees by `k! → ∞`, so a fixed filtration with definable steps, such as
`F(x)`, has height zero in the limit whatever the finite values of `η` are
(`lipschitzHeight_point`), and so have its conditional projections `𝓘(Z)`, the points of random
variables `Z` (`lipschitzHeight_info`). Upper bounds for heights start there and move by the slope
inequality and `capacity_bound`. Large heights come from matrices whose entries grow with `k`. -/
structure AdelicModel extends GaussianModel K where
  /-- The steps generate the model: the definable subspaces are dense among all subspaces, for the
  distance `dim (S + T) - dim (S ∩ T)`. Properties of steps then extend by continuity. -/
  dense ι [Fintype ι] : Dense {A : M.Sub ι | IsDefinableFrom toGaussianModel.steps A}
  /-- The tails are thin: moving the jumps of `F(x)` outside `[-r, r]` to the nearer end moves
  `F(x)` by an exponentially small distance. The constants are not sharp; they come from Chernoff's
  bound (`GaussianLogVolume.dist_truncate_sq_le`). Step 6(b) uses it to replace filtrations by ones
  with bounded jumps, as the pencil laws need (`dist_info_truncate_le`). -/
  dist_truncate_sq_le x (r : NNReal) : dist (filtration x) ((filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖filtration x‖ ^ 2 + 5 - r)
  /-- The lattices at the primes. -/
  lattices : GlobalLattices toGaussianModel
  /-- Let `ξ`, `η` be finitely supported families of real coefficients (this `η` is not the height),
  and let `V ζ c = lat F(ζ)_c 1` be the lattice of a step modulo `π`. Then
  `V ξ a ∩ V η b ≤ V (ξ + η) (a + b) ≤ V ξ a + V η b`; `Set.uIcc V V'` is the interval from `V ⊓ V'`
  to `V ⊔ V'`. For events, `X ≥ a` and `Y ≥ b` give `X + Y ≥ a + b`, which in turn forces `X ≥ a` or
  `Y ≥ b`. The two inclusions characterise the sum of two filtrations, so the reduction modulo a
  prime is again additive in the coefficients (`AdelicModel.fibre`). -/
  lattice_step_mem_uIcc : ∀ 𝔭 ξ η a b,
    letI V ζ c := (lattices 𝔭).lattice ((filtration (.ofCoeffs ζ)).step c) 1
    V (ξ + η) (a + b) ∈ Set.uIcc (V ξ a) (V η b)
  /-- The height of a definable subspace `A ⊆ W ^ ι`. It imitates the logarithm of Schmidt's height:
  for `W = ℚ` the picture is the log covolume of `A ∩ ℤ ^ ι`. Only the three laws below are kept,
  none on renaming or selecting coordinates, as degrees use `η` only in the differences
  `η (A ∩ ker p) - η A` within one `W ^ ι` (`Presentation.deg`). An element of `Definable`
  (`Lattices.BuiltFrom`) is such an `A` bundled with `ι`; `A.directSum B` is `A ⊕ B`, and
  `A.infKer p` is `A ∩ ker p`. -/
  η : toGaussianModel.Definable → ℝ
  /-- The height adds over direct sums. -/
  η_add : ∀ A B, η (A.directSum B) = η A + η B
  /-- The equations `p x = 0` raise the height by at most the size of `p` less its index, read
  modulo `π ^ n` at the primes of any finite set `s` (`GlobalLattices.index`). This law excludes
  `η = 0`. Over `ℚ` let `A ⊆ W ^ 2` be the image of `W` under a coprime column `(a, b)`, `a ≠ 0`.
  The row `(1 0)` has size `log 2` and kernel zero on `A`, and its values on integral points are
  divisible by `a`. So `η A` is at least the height of `0 ⊆ W ^ 2` plus `log |a| - log 2`. -/
  η_infKer_add_le : ∀ (A : toGaussianModel.Definable) {κ} [Fintype κ] (p : Matrix κ A.ι (𝓞 K)) s n,
    η (A.infKer p) + lattices.index s n p A.sub ≤ η A + p.hadamardSize
  /-- The height is invariant under local permutations. Invariance comes from averaging over the
  finite groups of local permutations on finitely many sites; it is not claimed for rotations, and
  later steps do not need it. Step 6 uses it to show that conditional projections do not raise
  heights (`lipschitzHeight_condProj_le`). -/
  η_smul : ∀ (g : LocalPerm) A, η (g • A) = η A

end
end
