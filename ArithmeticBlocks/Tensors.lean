module
import all Init.Data.Nat.Power2.Basic
public import ArithmeticBlocks.Combinatorics
public import ArithmeticBlocks.Analysis
public import Mathlib
public import ArithmeticBlocks.Arithmetic
public import ArithmeticBlocks.Fields

/- Derived from abc-lean 6b1a33c. Imports grouped and file scopes isolated.
   See LICENSE, NOTICE and the provenance manifest. -/

/- Original module Lib.GeometryOfNumbers.Transference -/
@[expose] public section

/-!
# Kronecker's theorem and transference

This file proves an effective form of Kronecker's approximation theorem. Let `L` be a subgroup, not
necessarily discrete, of a Euclidean space of dimension `m`, and let `ρ > 0`. If every vector of
norm at most `m / ρ` that has integer products with `L` has an integer product with `y`, then `y`
is within `m ^ 2 ρ` of `L` (`AddSubgroup.exists_norm_sub_le`; in coordinates,
`AddSubgroup.exists_pi_norm_sub_le`; for the torus,
`AddSubgroup.exists_norm_sub_le_of_intCast_mem`). It follows that a member orthogonal to all short
vectors of the dual is a sum of short members (`AddMonoidHom.mem_closure_of_dual`).

The group or its dual has a short vector (`AddSubgroup.exists_inner_eq_one_mul_norm_le_one`). The
proof inducts on `m`: it projects `L` along a member to a hyperplane, where the member is short in
the first case and the normal vector in the second. The theorem is applied to lattices over number
fields, to orbits and closed subgroups of tori, and, at the end of this file, to linear congruences
modulo `q` with an error whose bound does not depend on `q` (`exists_abs_sub_le_of_orthogonal`).

Reference: Lagarias, Lenstra, Schnorr, *Korkin-Zolotarev bases and successive minima of a lattice
and its reciprocal lattice*, 1990, Theorem 2.2; for transference Mahler and Banaszczyk, as (1) in
Thiel, *Adelic geometry and polarity*, arXiv 1111.4097; for congruences Cassels, An Introduction to
Diophantine Approximation, 1957, ch. V, Thm XVII, and Kronecker, Näherungsweise ganzzahlige
Auflösung linearer Gleichungen, 1884.
-/

open Finset Module Submodule Matrix
open scoped RealInnerProductSpace

/-- The integers among the real numbers. -/
local notation "𝐙" => AddSubgroup.zmultiples (1 : ℝ)

universe u

theorem Real.inv_two_notMem_zmultiples_one : 2⁻¹ ∉ 𝐙 := fun ⟨k, eq⟩ ↦ by
  have double : 2 * k = 1 := Int.cast_injective (α := ℝ) (by simp_all)
  omega

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : AddSubgroup E)

variable [FiniteDimensional ℝ E] {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ) (hm : finrank ℝ E = m)
include hρ hm

/-- **Transference for the first minima.** Let `L ≠ 0` be a subgroup of a Euclidean space of
dimension `m` whose nonzero members have norm at least `2 m ρ`. Then some vector of norm at most
`1 / ρ` has integer products with `L`, one of which is one. -/
theorem AddSubgroup.exists_inner_eq_one_mul_norm_le_one [NeZero m] [Nontrivial L]
    (long : ∀ z ∈ L, z ≠ 0 → 2 * m * ρ ≤ ‖z‖) :
    ∃ a, ∃ v ∈ L, ⟪a, v⟫ = 1 ∧ ρ * ‖a‖ ≤ 1 ∧ ∀ z ∈ L, ⟪a, z⟫ ∈ 𝐙 := by
  -- The group is discrete, so it has a basis `b`. Let `e` and `f` form its integer and its real
  -- combinations, and let `G` be its Gram matrix.
  have pos : (0 : ℝ) < m := mod_cast NeZero.pos m
  have : DiscreteTopology L.toIntSubmodule :=
    .of_forall_le_norm (by positivity) fun z ne ↦ long z z.2 (Subtype.coe_ne_coe.2 ne)
  let b : Basis _ ℤ L := finBasis ℤ L.toIntSubmodule
  have := b.index_nonempty
  let e := b.equivFun.symm
  let f := Fintype.linearCombination ℝ fun i ↦ (b i : E)
  let G := gram ℝ fun i ↦ (b i : E)
  have inner_eq (x y) : x ⬝ᵥ G *ᵥ y = ⟪f x, f y⟫ := star_dotProduct_gram_mulVec _ x y
  have f_eq (x) : f ((↑) ∘ x) = e x := by
    simp [e, f, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  -- So `G` is large at the integer vectors, and `G⁻¹` is small at a primitive one `x`.
  have large (x : _ → ℤ) (ne : x ≠ 0) : 1 ≤ (2 * m * ρ)⁻¹ ^ 2 * ((↑) ∘ x ⬝ᵥ G *ᵥ (↑) ∘ x) := by
    have le := long _ (e x).2 (by simpa)
    grw [inner_eq, real_inner_self_eq_norm_sq, f_eq, ← le]
    simp [field]
  have posDef : G.PosDef := (posSemidef_gram ℝ _).posDef_of_one_le_mul (by positivity) large
  have rank_le := (linearIndependent_of_posDef_gram posDef).fintype_card_le_finrank.trans_eq hm
  obtain ⟨x, u, one, short : ρ ^ 2 * ((↑) ∘ x ⬝ᵥ G⁻¹ *ᵥ (↑) ∘ x) < 1⟩ :=
    posDef.exists_dotProduct_eq_one_inv_lt (c' := ρ ^ 2) (by positivity) (by positivity)
      (by grw [rank_le, rank_le]; simp [field]) large
  -- Let `a` be the vector whose products with the basis are the entries of `x`.
  let a := f (G⁻¹ *ᵥ (↑) ∘ x)
  have product (y) : ⟪a, f y⟫ = (↑) ∘ x ⬝ᵥ y := by
    rw [real_inner_comm, ← inner_eq]
    simp [posDef.det_pos.ne', dotProduct_comm]
  have integer (y) : ⟪a, e y⟫ = (x ⬝ᵥ y : ℤ) := by simp [← f_eq, product, dotProduct]
  refine ⟨a, e u, (e u).2, by simp [integer, one], ?_, fun z hz ↦ ?_⟩
  · grw [← sq_le_one_iff₀ (by positivity), mul_pow, ← real_inner_self_eq_norm_sq, product, short]
  · exact ⟨x ⬝ᵥ e.symm ⟨z, hz⟩, by simp [← integer]⟩

/-- **Kronecker's theorem**, effective form. Let `L` be a subgroup of a Euclidean space of dimension
`m`, and let each vector of norm at most `m / ρ` that has integer products with `L` have an integer
product with `y`. Then some member of `L` is at distance at most `m² ρ` from `y`. -/
theorem AddSubgroup.exists_norm_sub_le {y : E}
    (hy : ∀ c, ρ * ‖c‖ ≤ m → (∀ z ∈ L, ⟪c, z⟫ ∈ 𝐙) → ⟪c, y⟫ ∈ 𝐙) :
    ∃ z ∈ L, ‖y - z‖ ≤ m ^ 2 * ρ := by
  -- Induct on `m`, projecting to the hyperplane orthogonal to a short vector of `L` or of its dual.
  induction m generalizing E with
  | zero => exact ⟨0, L.zero_mem, by simp [finrank_zero_iff_forall_zero.1 hm y]⟩
  | succ m ih =>
  have : Fact (finrank ℝ E = m + 1) := ⟨hm⟩
  rw [Nat.cast_succ] at hy ⊢
  obtain rfl | _ := L.bot_or_nontrivial
  · -- If `L = 0`, then `y` is short: otherwise a short vector has the product `1 / 2` with it.
    suffices ‖y‖ ≤ ρ from ⟨0, zero_mem _, by grw [sub_zero, this, ← m.cast_nonneg]; simp⟩
    refine le_of_not_gt fun long ↦ Real.inv_two_notMem_zmultiples_one ?_
    have pos : 0 < ‖y‖ := hρ.trans long
    have half : ⟪(2 * ‖y‖ ^ 2)⁻¹ • y, y⟫ = 2⁻¹ := by simp [inner_smul_left, field]
    refine half ▸ hy _ ?_ (by simp)
    grw [long, ← m.cast_nonneg]
    simp [norm_smul, field]
  -- Let `⟪a, v⟫ = 1`. Induct with the projection `p x = x - ⟪a, x⟫ v` along `v` to the hyperplane
  -- orthogonal to `a`. Its adjoint takes `c` to `c - ⟪c, v⟫ a`, so `dual` is the hypothesis for
  -- the projections of `L` and `y`.
  have project {a v} (one : ⟪a, v⟫ = 1)
      (dual : ∀ c, ⟪c, a⟫ = 0 → ρ * ‖c‖ ≤ m →
        (∀ z ∈ L, ⟪c - ⟪c, v⟫ • a, z⟫ ∈ 𝐙) → ⟪c - ⟪c, v⟫ • a, y⟫ ∈ 𝐙) :
      ∃ z ∈ L, ‖y - z - ⟪a, y - z⟫ • v‖ ≤ m ^ 2 * ρ := by
    let p : E →ₗ[ℝ] (ℝ ∙ a)ᗮ := (LinearMap.id - (innerₗ E a).smulRight v).codRestrict _ fun x ↦
      mem_orthogonal_singleton_iff_inner_right.2 (by simp [inner_sub_right, inner_smul_right, one])
    have adjoint (c : (ℝ ∙ a)ᗮ) (x) : ⟪c.1, p x⟫ = ⟪c - ⟪c.1, v⟫ • a, x⟫ := by
      simp [p, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, mul_comm]
    obtain ⟨_, ⟨z, hz, rfl⟩, near⟩ := ih (L.map p.toAddMonoidHom)
      (finrank_orthogonal_span_singleton fun zero ↦ by simp [zero] at one) (y := p y) fun c le ↦ by
        simpa [adjoint] using dual c (mem_orthogonal_singleton_iff_inner_left.1 c.2) le
    exact ⟨z, hz, (congrArg norm (map_sub p y z)).trans_le near⟩
  by_cases! short : ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ < 2 * (m + 1) * ρ
  · -- Project orthogonally along a short member `v`, and round the coefficient `t` of `v`.
    obtain ⟨v, hv, ne, short⟩ := short
    let a := (‖v‖ ^ 2)⁻¹ • v
    obtain ⟨z, hz, near⟩ := project (show ⟪a, v⟫ = 1 by simp [a, inner_smul_left, ne])
      fun c zero le ↦ by
        have orthogonal : ⟪c, v⟫ = 0 := by simpa [a, inner_smul_right, ne] using zero
        simpa [orthogonal] using hy c (le.trans (by simp))
    set t := ⟪a, y - z⟫
    refine ⟨z + round t • v, add_mem hz (zsmul_mem hv _), ?_⟩
    calc _ = ‖y - z - t • v + (t - round t) • v‖ := congrArg norm (by module)
      _ ≤ m ^ 2 * ρ + 1 / 2 * (2 * (m + 1) * ρ) := by
          grw [norm_add_le, near, norm_smul, Real.norm_eq_abs, abs_sub_round, short]
      _ ≤ _ := by linarith [show 0 ≤ m * ρ by positivity]
  -- Otherwise the dual has a short vector `a`, with `⟪a, v⟫ = 1` for a member `v`.
  obtain ⟨a, v, hv, one, a_le, integer⟩ :=
    L.exists_inner_eq_one_mul_norm_le_one hρ hm (mod_cast short)
  have at_y : ⟪a, y⟫ ∈ 𝐙 := hy a (a_le.trans (by simp)) integer
  obtain ⟨z, hz, near⟩ := project one fun c _ le hc ↦ by
    -- Rounding `t = ⟪c, v⟫` gives a short vector, `c - t a` plus an integer multiple of `a`.
    set t := ⟪c, v⟫
    have short : ρ * ‖c - (t - round t) • a‖ ≤ m + 1 := by
      grw [norm_sub_le, norm_smul, Real.norm_eq_abs, abs_sub_round]
      linarith
    have shift {x} (hx : ⟪a, x⟫ ∈ 𝐙) : ⟪c - (t - round t) • a, x⟫ ∈ 𝐙 ↔ ⟪c - t • a, x⟫ ∈ 𝐙 := by
      rw [sub_smul, ← sub_add, inner_add_left, Int.cast_smul_eq_zsmul, inner_smul_left_eq_smul]
      exact AddSubgroup.add_mem_cancel_right _ (zsmul_mem hx _)
    rw [← shift at_y]
    exact hy _ short fun z hz ↦ (shift (integer z hz)).2 (hc z hz)
  -- The coefficient of `v` is an integer `k`.
  obtain ⟨k, hk⟩ := sub_mem at_y (integer z hz)
  refine ⟨z + k • v, add_mem hz (zsmul_mem hv k), ?_⟩
  calc _ = ‖y - z - ⟪a, y - z⟫ • v‖ := by
        simp [inner_sub_right, ← hk, sub_sub, Int.cast_smul_eq_zsmul]
    _ ≤ m ^ 2 * ρ := near
    _ ≤ _ := by gcongr; simp

omit hρ hm in
/-- **Transference.** Let `f` be a homomorphism from a group to a Euclidean space of dimension at
most `D`. Let each vector of norm at most `R` that has integer products with the values of `f`
be orthogonal to `f g`. Then `g` is a sum of elements `h` with `‖f h‖ ≤ 3 D ^ 3 / R`. -/
theorem AddMonoidHom.mem_closure_of_dual {G : Type*} [AddCommGroup G] (f : G →+ E) {D R : ℝ}
    (hD : finrank ℝ E ≤ D) (D_pos : 0 < D) (hR : 0 < R) {g : G}
    (dual : ∀ c, ‖c‖ ≤ R → (∀ h, ⟪c, f h⟫ ∈ 𝐙) → ⟪c, f g⟫ = 0) :
    g ∈ AddSubgroup.closure {h | ‖f h‖ ≤ 3 * (D ^ 3 / R)} := by
  -- By Kronecker's theorem the line through `f g` stays within `D ^ 3 / R` of the values of `f`.
  -- Apply Macbeath's theorem to this line.
  have dense (t : ℝ) : ∃ h, dist (t • f g) (f h) < 3 / 2 * (D ^ 3 / R) := by
    obtain ⟨_, ⟨h, rfl⟩, near⟩ := f.range.exists_norm_sub_le (ρ := D / R) (by positivity) rfl
      (y := t • f g) fun c short integer ↦ by
        have le : ‖c‖ ≤ R := by simpa [field] using short.trans hD
        simp [inner_smul_right, dual c le fun h ↦ integer _ ⟨h, rfl⟩]
    refine ⟨h, ?_⟩
    grw [dist_eq_norm, near, hD]
    exact (lt_mul_left (by positivity) (by norm_num)).trans_eq' (by ring)
  refine AddSubgroup.mem_of_isPreconnected f
    (isPreconnected_range (f := fun t : ℝ ↦ t • f g) (by fun_prop)) (Set.forall_mem_range.2 dense)
    (fun a b lt ↦ AddSubgroup.subset_closure ?_) ⟨0, by simp⟩ ⟨1, by simp⟩
  show ‖f (-a + b)‖ ≤ _
  rw [map_add, map_neg, ← dist_eq_norm_neg_add]
  linarith

end

section

variable {ι : Type} [Fintype ι] {H : AddSubgroup (ι → ℝ)}

variable (H) in
/-- **Kronecker's theorem**, effective form in coordinates. Let `H` be a subgroup of `ℝ ^ n`.
Suppose that every vector with entries at most `R` in absolute value whose dot products with `H` are
integers also has an integer dot product with `y`. Then `y` is within `n ^ 3 / R` of `H`, in the sup
norm. -/
theorem AddSubgroup.exists_pi_norm_sub_le {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ c : ι → ℝ, (∀ i, |c i| ≤ R) → (∀ x ∈ H, c ⬝ᵥ x ∈ 𝐙) → c ⬝ᵥ y ∈ 𝐙) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨0, H.zero_mem, by simp [Subsingleton.elim y 0]⟩
  -- Let `L` be `H` with the Euclidean norm, which bounds the entries, and take `ρ = n / R`.
  let L := H.comap (WithLp.addEquiv 2 _).toAddMonoidHom
  have dual (c) (short : ‖c‖ ≤ R) (integer : ∀ z ∈ L, ⟪c, z⟫ ∈ 𝐙) : ⟪c, .toLp 2 y⟫ ∈ 𝐙 := by
    have value (z) : ⟪c, z⟫ = c ⬝ᵥ z := by simp [PiLp.inner_apply, dotProduct, mul_comm]
    have entry_le (i) : |c i| ≤ ‖c‖ := PiLp.norm_apply_le c i
    simp only [value] at integer ⊢
    exact hy c (fun i ↦ (entry_le i).trans short) fun x ↦ integer (.toLp 2 x)
  obtain ⟨x, hx, near⟩ := L.exists_norm_sub_le (ρ := Fintype.card ι / R) (by positivity)
    finrank_euclideanSpace fun c short ↦ dual c (by simpa [field] using short)
  exact ⟨_, hx, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (PiLp.norm_apply_le _ i).trans (near.trans_eq (by ring))⟩

variable (lattice : ∀ a : ι → ℤ, (↑) ∘ a ∈ H)
include lattice

/-- **Kronecker's theorem** on the torus `ℝ ^ n / ℤ ^ n`, effective form. Let `H` be a subgroup of
`ℝ ^ n` that contains `ℤ ^ n`. Suppose that every integer vector with entries at most `R` in
absolute value whose dot products with `H` are integers also has an integer dot product with `y`.
Then `y` is within `n ^ 3 / R` of `H`, in the sup norm. -/
theorem AddSubgroup.exists_norm_sub_le_of_intCast_mem {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ l : ι → ℤ, (∀ i, |(l i : ℝ)| ≤ R) → (∀ x ∈ H, (↑) ∘ l ⬝ᵥ x ∈ 𝐙) → (↑) ∘ l ⬝ᵥ y ∈ 𝐙) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  -- As `H` has the unit vectors, the vectors with integer products are integral.
  classical
  refine H.exists_pi_norm_sub_le hR fun c short integer ↦ ?_
  choose l hl using fun i ↦ integer _ (lattice (Pi.single i 1))
  obtain rfl : (↑) ∘ l = c := funext fun i ↦ by simpa [dotProduct, Pi.single_apply] using hl i
  exact hy l short integer

/-- **Kronecker's theorem** on the torus. Let `H` be a subgroup of `ℝ ^ n` that contains `ℤ ^ n`. If
every integer vector whose dot products with `H` are integers has an integer dot product with `y`,
then `y` lies in the closure of `H`. -/
theorem AddSubgroup.mem_closure_of_intCast_mem {y : ι → ℝ}
    (hy : ∀ l : ι → ℤ, (∀ x ∈ H, (↑) ∘ l ⬝ᵥ x ∈ 𝐙) → (↑) ∘ l ⬝ᵥ y ∈ 𝐙) :
    y ∈ _root_.closure (H : Set (ι → ℝ)) := by
  refine Metric.mem_closure_iff.2 fun ε pos ↦ ?_
  obtain ⟨ρ, hρ, small⟩ := exists_pos_mul_lt pos (Fintype.card ι ^ 3)
  obtain ⟨x, hx, near⟩ := exists_norm_sub_le_of_intCast_mem lattice (inv_pos.2 hρ) fun l _ ↦ hy l
  rw [div_inv_eq_mul] at near
  exact ⟨x, hx, (dist_eq_norm ..).trans_lt (near.trans_lt small)⟩

end

/-! ### Linear congruences with bounded errors -/

open Fintype (card)

variable {X J : Type} [Fintype X] [Fintype J] {R : J → X → ℤ} {S : X → ℤ} {q : ℕ}
  (hq : 0 < q) (h : ∀ y : X → ℤ, (∀ x, |y x| ≤ q) → (∀ j, y ⬝ᵥ R j = 0) → y ⬝ᵥ S = 0)
include hq h

/-- A congruence that no short vector obstructs is solvable up to a bounded error. Let every integer
vector of supremum norm at most `q` that is orthogonal to the `R j ∈ ℤ ^ n` be orthogonal to `S`.
Then there are integers `k j` and an integer vector `Z` such that the entry of
`S - (∑ k j * R j + q Z)` at `x` is at most `n ^ 3 + ∑ j, |R j x|` in absolute value. -/
theorem exists_abs_sub_le_of_orthogonal : ∃ (k : J → ℤ) (Z : X → ℤ),
    ∀ x, |S x - (∑ j, k j * R j x + Z x * q)| ≤ card X ^ 3 + ∑ j, |R j x| := by
  -- Apply Kronecker's theorem to `S / q` and the group `H` of the real combinations of the `R j`
  -- plus integer vectors.
  classical
  let φ := Fintype.linearCombination ℝ fun j ↦ ((↑) ∘ R j : X → ℝ)
  let H := (φ.toAddMonoidHom.coprod ((Int.castAddHom ℝ).compLeft X)).range
  let s : X → ℝ := (q : ℝ)⁻¹ • (↑) ∘ S
  have value (y u : X → ℤ) : (↑) ∘ y ⬝ᵥ (↑) ∘ u = ((y ⬝ᵥ u : ℤ) : ℝ) := by simp [dotProduct]
  -- A short vector `y` with integer products with `H` is orthogonal to the `R j`, so to `S`.
  have relations (y : X → ℤ) (short : ∀ x, |(y x : ℝ)| ≤ q)
      (integer : ∀ x ∈ H, (↑) ∘ y ⬝ᵥ x ∈ 𝐙) : y ⬝ᵥ S = 0 := by
    refine h y (mod_cast short ·) fun j ↦ ?_
    -- All real multiples of `y ⬝ᵥ R j` are integers. If it is not zero, one of them is `1 / 2`.
    have multiple (c : ℝ) : c * (y ⬝ᵥ R j : ℤ) ∈ 𝐙 := by
      simpa [φ, value] using integer _ ⟨(Pi.single j c, 0), rfl⟩
    by_contra ne
    exact Real.inv_two_notMem_zmultiples_one (by simpa [ne] using multiple (2⁻¹ / (y ⬝ᵥ R j : ℤ)))
  have lattice (Z : X → ℤ) : (↑) ∘ Z ∈ H := ⟨(0, Z), by simp [funext_iff]⟩
  obtain ⟨_, ⟨⟨g, Z⟩, rfl⟩, near⟩ : ∃ x ∈ H, ‖s - x‖ ≤ card X ^ 3 / q :=
    H.exists_norm_sub_le_of_intCast_mem lattice (by positivity) fun y short integer ↦ by
      have orthogonal : (↑) ∘ y ⬝ᵥ s = 0 := by simp [s, value, relations y short integer]
      exact orthogonal ▸ zero_mem _
  -- Multiply the coordinate `x` by `q`, and round the coefficients.
  refine ⟨fun j ↦ round (q * g j), Z, fun x ↦ ?_⟩
  have le : |s x - (φ g x + Z x)| ≤ card X ^ 3 / q := (norm_le_pi_norm _ x).trans near
  rify
  calc _ = |q * (s x - (φ g x + Z x)) + ∑ j, (q * g j - round (q * g j)) * R j x| := by
        congr 1
        simp [s, φ, Fintype.linearCombination_apply, sub_mul, mul_assoc, ← mul_sum, field]
        ring
    _ ≤ q * |s x - (φ g x + Z x)| + ∑ j, |q * g j - round (q * g j)| * |(R j x : ℝ)| := by
      grw [abs_add_le, abs_sum_le_sum_abs]
      simp
    _ ≤ card X ^ 3 + ∑ j, |(R j x : ℝ)| := by
      grw [le, abs_sub_round, one_half_lt_one]
      simp [field]

end

/- Original module New.Seed.Uncrossing.ThinCycles -/
@[expose] public section

/-!
# Crossings and thin cycles

This file is the heart of `Uncrossing` and the only place in step 1 (Seed) where the four-point
inequality is used: two crossing bundles of one-bit *chords* are replaced by chords that do not
cross. Let `𝓞 K` be the ring of integers of a number field, and assume
`¬HasNonTreeFunctional K`: for every functional `F` (a rank-like size of tensors), the distances
given by identity matrices have `d₀₂ + d₁₃ ≤ max (d₀₁ + d₂₃) (d₀₃ + d₁₂)`. The four points are the
corners of a square. A *network* (`IsNetwork`) counts the ways to put bits on the chords that pass a
test at each corner. Let `U` be a network on `n` chords along each diagonal, `n = O(r)`, `r` large.
It is compared with networks `Y i` on *thin cycles*: multigraphs on the sides of the square with at
most `n + r` chords at each corner, where plain routing round the sides needs `2 n`.

1. Duality (`diagonals_isAsympRestriction_sides`). The tensor of two chords has
   `log F = (d + d') log 2`. So if `log F ≤ 1` on both pairs of opposite sides, then also on the
   diagonals. As this holds for all `F`, the diagonals lie below the sides for asymptotic
   restriction `≼`. The log bound `1` is a counter: a product of pairs of sides with a total log
   bound at most `n + r` has at most `n + r` factors.
2. The same for networks (`eventually_exists_thinCycles`): there are fewer than `2 ^ r` networks
   `Y i` such that each short integer vector orthogonal to them is orthogonal to `U`. This is what
   `≼` says of networks (`IsNetwork.exists_orthogonal_of_imagesInHull`), if `ℤ` is read inside
   `𝓞 K`.
3. Transference gives the main result (`eventually_hasThinApproximation`, used in `PatchLemma`):
   if `b = O(r)` and `U` has `2 ^ O(r)` families of inputs, then modulo `2 ^ b` each multiple of `U`
   is an integer combination of fewer than `2 ^ r` networks on thin cycles, which may depend on the
   multiple, plus an error whose bound does not depend on `b`.
-/

open Finset Filter Real Tensor TensorClass NumberField
open Fintype (card)

namespace PlaneNet

variable {K : Type} [Field K] [NumberField K]

/-! ### Cycles on a square

```
  0 ─── 1      diagonals = {02, 13}
  │  ╳  │      sides 0   = {01, 23}
  3 ─── 2      sides 1   = {03, 12}
```
Each pair of opposite sides is one of the two ways to join the corners in pairs without the
crossing. -/

/-- The two diagonals of a square, as chords of a multigraph on the corners `Fin 4`. -/
abbrev diagonals : Multiset (Sym2 (Fin 4)) := {s(0, 2)} + {s(1, 3)}

/-- The two pairs of opposite sides of a square, as chords of a multigraph on the corners. -/
abbrev sides : Fin 2 → Multiset (Sym2 (Fin 4)) := ![{s(0, 1)} + {s(2, 3)}, {s(0, 3)} + {s(1, 2)}]

/-- The sums of at most `n` pairs of opposite sides of a square: `k 0` chords on each of the sides
`01`, `23` and `k 1` on each of `03`, `12`, where `k 0 + k 1 ≤ n`. So each corner has at most `n`
chords. One of the two numbers may be zero, and then there are just two parallel bundles. To send
`n` bits along each diagonal round the sides, half of them each way, takes `k 0 = k 1 = n`, twice
as many chords; hence *thin*. Below, `thinCycles (n + r)` replaces `n` chords on each diagonal, and
`r` is the slack. -/
def thinCycles (n : ℕ) : Set (Multiset (Sym2 (Fin 4))) :=
  (∑ p, · p • sides p) '' {k : Fin 2 → ℕ | ∑ p, k p ≤ n}

/-! ### Approximating a crossing -/

variable (h : ¬HasNonTreeFunctional K)
include h

/-- **Use of the four-point inequality.** Suppose that every functional over `𝓞 K` gives four points
the distances of a tree (`¬HasNonTreeFunctional K`). Take the tensors (`wires`) that are products of
identity matrices of size two along chords of a square. For `ε > 0` the tensor of the two diagonals,
scaled by `exp (-1 - ε)`, lies, for `≼`, below the products of the tensors of the two pairs
of opposite sides, each scaled by `exp (-1)`. -/
theorem diagonals_isAsympRestriction_sides {ε : ℝ} (hε : 0 < ε) : (wires (𝓞 K) diagonals, 1 + ε) ≼
    AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ))) := by
  set U := AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ)))
  have given (p) : (wires (𝓞 K) (sides p), 1) ∈ U := AddSubmonoid.subset_closure ⟨p, rfl⟩
  -- The four sides form a ring, which shares a bit among all corners. So `U` implies a bound for
  -- each wire, and then for each class.
  have wire_le (p) : wire (𝓞 K) 0 p ≤ wires (𝓞 K) (sides 0) + wires (𝓞 K) (sides 1) :=
    calc _ ≤ push id (ghz Bool) := by grw [wire, push_ghz_le, push_id]
      _ ≤ wires (𝓞 K) (∑ i, {s(i, i + 1)}) := push_ghz_le_wires id
      _ = _ := (congrArg _ (by decide)).trans (map_add ..)
  have finite (a : TensorClass (𝓞 K) (Fin 4)) : ∃ x, (a, x) ≼ U :=
    exists_rel_of_wire_le 0 (fun p => ⟨_, add_mem (given 0) (given 1), wire_le p⟩) a
  -- By the four-point condition a functional with `log F` below the bounds `U` has `log F ≤ 1` on
  -- the two diagonals.
  have diagonals_le (F : Functional (𝓞 K) (Fin 4)) (obeys : U ≤ F.logBounds) :
      F (wires (𝓞 K) diagonals) ≤ exp 1 := by
    have pair (u v u' v') :
        F (wires (𝓞 K) ({s(u, v)} + {s(u', v')})) = exp ((F.dist u v + F.dist u' v') * log 2) := by
      simp [add_mul, exp_add, -Multiset.singleton_add]
    have sides_le (p) : F (wires (𝓞 K) (sides p)) ≤ exp 1 := by
      simpa only [Functional.mem_logBounds] using obeys (given p)
    have tree : F.dist 0 2 + F.dist 1 3 ≤ max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) :=
      le_of_not_gt fun lt => h ⟨F, lt⟩
    calc F (wires (𝓞 K) diagonals)
      _ ≤ max (F (wires (𝓞 K) ({s(0, 1)} + {s(2, 3)})))
          (F (wires (𝓞 K) ({s(0, 3)} + {s(1, 2)}))) := by
        simp only [pair]
        grw [tree, max_mul_of_nonneg _ _ (by positivity), exp_monotone.map_max]
      _ ≤ exp 1 := max_le (sides_le 0) (sides_le 1)
  exact rel_of_forall_lt finite fun F obeys => (diagonals_le F obeys).trans_lt (by simpa)

omit h in
/-- A network lies in the span of few networks on cheap multigraphs, as far as short integer vectors
can tell. Here a tensor is paired with a real price (its *log bound*), and `hull` says that the
images of the tensor of `m`, at the price `t`, lie in the span of at most `exp e` images of members
of `B`; for linear forms with coefficients of total size `exp c` only the members with a price of at
most `t + e + δ c` are needed (`ImagesInHull`). Let these cheap members be tensors of multigraphs in
`M`. Then for each network `U` on `m` there are at most `exp e` networks `Y i` on multigraphs in
`M`, such that an integer vector `y` of mass `∑ |y x| ≤ 2 ^ c` that is orthogonal to them is
orthogonal to `U`. -/
theorem IsNetwork.exists_orthogonal_of_imagesInHull {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] {m : Multiset (Sym2 V)} {U : (V → A) → ℤ} (network : IsNetwork m U)
    {δ e t : ℝ} {B : Set (TensorClass (𝓞 K) V × ℝ)} (hull : ImagesInHull δ e (wires (𝓞 K) m, t) B)
    {c : ℕ} {M : Set (Multiset (Sym2 V))}
    (cheap : ∀ q ∈ B, q.2 ≤ t + e + δ * c → ∃ m' ∈ M, q.1 = wires (𝓞 K) m') :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _), card ι ≤ exp e ∧
      (∀ i, ∃ m' ∈ M, IsNetwork m' (Y i)) ∧
        ∀ y : (V → A) → ℤ, mass y ≤ 2 ^ c → (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := by
  -- Read in `𝓞 K`, the network `U` is an image of the tensor of `m`. So it is bounded by images
  -- `R j` of members `q j` of `B`. As `abv` is trivial, this says that a form of small mass
  -- vanishes on `U` if it vanishes on the `R j` with a small log bound.
  have U_mem : (↑) ∘ U ∈ (wires (𝓞 K) m).images (knowing Function.eval) :=
    mem_images_wires_iff.2 ⟨U, network, rfl⟩
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := hull id _ _ (by simpa using U_mem)
  let ι := {j // (q j).2 ≤ t + e + δ * c}
  have span (φ) (light : mass φ ≤ exp c) (kills : ∀ j : ι, φ ⬝ᵥ R j = 0) :
      φ ⬝ᵥ (↑) ∘ U = 0 :=
    forall_abv_lt_exp_iff.1 (bound φ c light) fun j small => kills ⟨j, small⟩
  -- These `R j` are images of tensors of multigraphs in `M`, that is, networks `Y j`.
  choose m' m'_mem wires_eq using fun j : ι => cheap (q j) (mem j) j.2
  have counts (j : ι) : ∃ Y, IsNetwork (m' j) Y ∧ (↑) ∘ Y = R j :=
    mem_images_wires_iff.1 (by simpa only [push_id, wires_eq] using image j)
  choose Y networks value_eq using counts
  refine ⟨ι, inferInstance, Y, by grw [Fintype.card_subtype_le, few],
    fun j => ⟨m' j, m'_mem j, networks j⟩, fun y short orthogonal => ?_⟩
  -- Read `y` as a form `φ` over `𝓞 K`. Its log mass is at most `c`, as an integer `a` has the house
  -- `|a|`.
  let φ : _ → 𝓞 K := (↑) ∘ y
  have vanishes_iff (T : _ → ℤ) : φ ⬝ᵥ (↑) ∘ T = 0 ↔ y ⬝ᵥ T = 0 := by
    simp [← Int.cast_eq_zero (α := 𝓞 K), φ, dotProduct]
  have entry (x) : ‖φ x‖ ≤ ‖y x‖ := by simp [φ, Int.norm_eq_abs]
  have light := calc mass φ
    _ ≤ mass y := sum_le_sum fun x _ => entry x
    _ ≤ 2 ^ c := short
    _ ≤ exp c := by grw [← exp_one_pow, ← add_one_le_exp, one_add_one_eq_two]
  have kills (j : ι) : φ ⬝ᵥ R j = 0 := by rw [← value_eq, vanishes_iff, orthogonal]
  exact (vanishes_iff U).1 (span φ light kills)

open scoped Pointwise in
/-- Counts on two crossing bundles of chords lie in the span of few counts without the crossing, as
far as short integer vectors can tell. Suppose that every functional over `𝓞 K` gives four points
the distances of a tree (`¬HasNonTreeFunctional K`), fix `C`, let `r` be large and `n ≤ C r`. Let
`U` be a network (`IsNetwork`) on `n` chords along each diagonal of a square. There are fewer than
`2 ^ r` networks `Y i` on thin cycles with at most `n + r` chords at each corner, such that an
integer vector `y` of mass `∑ |y x| ≤ 2 ^ (C r)` that is orthogonal to them is orthogonal to
`U`. -/
theorem eventually_exists_thinCycles (C : ℕ) : ∀ᶠ r in atTop, ∀ n ≤ C * r,
    ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ}, IsNetwork (n • diagonals) U →
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _), card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
          ∀ y : (Fin 4 → A) → ℤ, mass y ≤ 2 ^ (C * r) → (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := by
  -- Use duality with a rate `ε < 1 / (4 C)`. It gives a constant `D`, and for large `r` the terms
  -- `ε n`, `ε C r` and `D` are at most `r / 4` each.
  obtain ⟨ε, ε_pos, small⟩ : ∃ ε > 0, C * ε < (1 / 4 : ℝ) := exists_pos_mul_lt (by norm_num) _
  obtain ⟨D, hull⟩ := (diagonals_isAsympRestriction_sides h ε_pos).exists_forall_imagesInHull ε_pos
  filter_upwards [(eventually_gt_atTop (4 * D)).natCast_atTop] with r large n hn A _ U network
  have quarter : ε * (C * r : ℕ) ≤ r / 4 := by
    grw [Nat.cast_mul, ← mul_assoc, mul_comm ε, small, mul_comm, mul_one_div]
  have share : ε * n ≤ r / 4 := by grw [hn, quarter]
  -- The `n`-th power of the diagonals lies in the hull of products of pairs of sides.
  set S := AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ)))
  have power : ImagesInHull ε (ε * n + D) (wires (𝓞 K) (n • diagonals), n + ε * n) (n • S) := by
    simpa [mul_add, mul_comm] using hull n _ (Set.nsmul_mem_nsmul rfl)
  -- The log bound of a product is the number of its factors. So those that count are thin cycles.
  have thin (q) (mem : q ∈ n • (S : Set (TensorClass (𝓞 K) _ × ℝ)))
      (cheap : q.2 ≤ n + ε * n + (ε * n + D) + ε * (C * r : ℕ)) :
      ∃ m ∈ thinCycles (n + r), q.1 = wires (𝓞 K) m := by
    obtain ⟨k, factors⟩ : ∃ k : Fin 2 → ℕ, q = ∑ p, k p • (wires (𝓞 K) (sides p), 1) :=
      AddSubmonoid.mem_closure_range_iff_of_fintype.1 (AddSubmonoid.nsmul_subset le_rfl mem)
    have number := calc ((∑ p, k p : ℕ) : ℝ)
      _ = q.2 := by simp [factors]
      _ ≤ n + r := by linarith only [cheap, quarter, share, large]
    refine ⟨∑ p, k p • sides p, ⟨k, mod_cast number, rfl⟩, ?_⟩
    simp [factors, -Multiset.singleton_add]
  obtain ⟨ι, _, Y, few, networks, span⟩ := network.exists_orthogonal_of_imagesInHull power thin
  refine ⟨ι, inferInstance, Y, ?_, networks, span⟩
  -- There are fewer than `2 ^ r` of them, as `1 / 2 < log 2`.
  exact_mod_cast calc (card ι : ℝ)
    _ ≤ exp (ε * n + D) := few
    _ < exp (r * log 2) := exp_lt_exp.2 (by nlinarith [log_two_gt_d9, r.cast_nonneg (α := ℝ)])
    _ = 2 ^ r := by rw [exp_nat_mul, exp_log two_pos]

/-! ### Multiples of a crossing -/

/-- The rule by which crossings are removed. Take a network `U` on `n` chords along each diagonal of
a square, with an input from `A` at each corner and at most `2 ^ k` possible families of inputs.
For each integer `μ` there are fewer than `2 ^ r` networks `Y i` on thin cycles with at most `n + r`
chords at each corner, and integers `μ' i`, with `μ U = X + ∑ i, μ' i Y i + 2 ^ b Z` for some `Z`,
where the error `X` has absolute values at most `2 ^ (3 k + 1)`. This bound does not depend on `b`,
and the rule has content when `2 ^ b` is much larger: in `PatchLemma`, for data of `N` to `3 N` bits
(`N` is `n` there), the bound is at most `2 ^ (61 N)`, while `b / N` may be any constant. Multiples
are needed as the `μ' i` are arbitrary and the rule is applied again to the `μ' i Y i`. -/
def HasThinApproximation (n r k b : ℕ) : Prop :=
  ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ},
    IsNetwork (n • diagonals) U → card (Fin 4 → A) ≤ 2 ^ k → ∀ μ : ℤ,
      -- Networks `Y i`, their coefficients `μ' i`, the error `X` and the quotient `Z` by `2 ^ b`:
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → (Fin 4 → A) → ℤ) (μ' : ι → ℤ)
        (X Z : (Fin 4 → A) → ℤ),
        card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
        (∀ x, |X x| ≤ 2 ^ (3 * k + 1)) ∧
        μ • U = X + ∑ i, μ' i • Y i + 2 ^ b • Z

/-- **Crossing.** Suppose that every functional over `𝓞 K` gives four points the distances of a tree
(`¬HasNonTreeFunctional K`). Fix `C`, let `r` be large, and let `n + r ≤ k` and `k + b ≤ C r`.
Modulo `2 ^ b`, each multiple of a network on `n` chords along each diagonal of a square, with at
most `2 ^ k` possible families of inputs, is a combination of fewer than `2 ^ r` networks on thin
cycles plus an error with absolute values at most `2 ^ (3 k + 1)` (`HasThinApproximation`). The
condition `n + r ≤ k` bounds the number and the values of these networks in terms of `k`, and
`k + b ≤ C r` keeps the integer vectors to be tested within the range of
`eventually_exists_thinCycles`. -/
theorem eventually_hasThinApproximation (C : ℕ) : ∀ᶠ r in atTop, ∀ n k b : ℕ,
    n + r ≤ k → k + b ≤ C * r → HasThinApproximation n r k b := by
  -- Let `I` be the set of inputs, and `H ⊆ ℝ ^ I` the sum of the lattice `2 ^ b ℤ ^ I` and the real
  -- span of the networks `Y i`. Its dual group consists of the `y / 2 ^ b` with `y ∈ ℤ ^ I`
  -- orthogonal to all `Y i`. Those with entries at most `1` have `∑ |y x| ≤ 2 ^ (k + b)`, so they
  -- are orthogonal to `μ U`. By transference `μ U` is within `(card I) ^ 3 ≤ 2 ^ (3 k)` of `H`, and
  -- rounding the real coefficients adds at most `∑ |Y i x| ≤ 2 ^ k 2 ^ (2 k)`.
  filter_upwards [eventually_exists_thinCycles h C]
    with r cycles n k b hk bits A _ U network inputs μ
  let I := Fin 4 → A
  obtain ⟨ι, _, Y, few, thin, orthogonal⟩ := cycles n (by omega) network
  -- Apply transference to the multiple `μ • U`.
  have relations (y : I → ℤ) (hy : ∀ x, |y x| ≤ (2 ^ b : ℕ)) (zero : ∀ i, y ⬝ᵥ Y i = 0) :
      y ⬝ᵥ μ • U = 0 := by
    have short := calc mass y
      _ = (∑ x, |y x| : ℤ) := by simp [mass, Int.norm_eq_abs]
      _ ≤ (card I * 2 ^ b : ℕ) := by grw [hy]; simp
      _ ≤ (2 ^ (C * r) : ℕ) := by grw [inputs, ← pow_add, bits]
    rw [dotProduct_smul, orthogonal y (mod_cast short) zero, smul_zero]
  obtain ⟨μ', Z, small⟩ := exists_abs_sub_le_of_orthogonal b.two_pow_pos relations
  -- There are fewer than `2 ^ k` networks, with at most `2 k` chords each.
  have value (i x) : |Y i x| ≤ 2 ^ (2 * k) := by
    obtain ⟨_, ⟨κ, le, rfl⟩, network⟩ := thin i
    exact (network.abs_le x).trans (pow_le_pow_right₀ one_le_two (by simp at le ⊢; omega))
  let X (x) := μ * U x - (∑ i, μ' i * Y i x + Z x * (2 ^ b : ℕ))
  have error (x) := calc |X x|
    _ ≤ card I ^ 3 + ∑ i, |Y i x| := small x
    _ ≤ (2 ^ k) ^ 3 + 2 ^ k * 2 ^ (2 * k) := by
      grw [value, sum_const, card_univ, nsmul_eq_mul, inputs, few, show r ≤ k by omega]
      simp
    _ = 2 ^ (3 * k + 1) := by ring
  exact ⟨ι, inferInstance, Y, μ', X, Z, few, thin, error, funext fun x => by simp [X]; ring⟩

end PlaneNet

end

/- Original module New.Seed.Uncrossing.NonCrossing -/
@[expose] public section

/-!
# Networks without crossings need few vertices

In step 1 (Seed) this file is used once all crossings of a network are removed
(`New.Seed.Uncrossing.PatchLemma`). A *network* (`IsNetwork`) counts the ways to put bits on the
*chords* of a multigraph that pass a test at each *party*; the word *vertex* is kept for plane
graphs. Put the parties in a row, with at most `w` chords at each, and let the first `q ≥ 1` of them
read one datum each, from a set with at least `2 ^ w` data.

Main result (`IsNetwork.isPlanarContraction_of_isNonCrossing`): if no chords cross, the network is a
*planar contraction* (`IsPlanarContraction`, a sum on a plane graph of degree at most four) with at
most `q` vertices, however many parties there are. Its entries are arbitrary integers; their
digits in the base `-2` give the main terms of the patch lemma. The plane graph built in the proof
is a tree.

Idea: of three or more parties, one has chords only to itself and its two neighbours in the row
(`IsNonCrossing.exists_ear`), and together with one of them it has at most `w` chords to the
others. Merge the two into one party.
If both had a datum, one vertex replaces the two data by a single one, which tells the bits on these
chords (`IsNetwork.exists_eq_sum_mul`). This is the known contraction of a tensor network along a
tree of small cuts (Markov, Shi 2008).
-/

open Finset Function Classical
open Fintype (card)

/-- The map `j.predAbove` merges `j` and `j + 1` and closes the gap. -/
theorem Fin.val_predAbove {P : ℕ} (j : Fin P) (v : Fin (P + 1)) :
    (j.predAbove v).1 = if v.1 ≤ j then v.1 else v - 1 := by
  grind [Fin.predAbove, Fin.coe_castPred]

namespace PlaneNet

/-! ### Merging parties -/

section Merge
variable {V V' X X' S : Type} [DecidableEq V] {m : Multiset (Sym2 V)} {w : ℕ}
  {T : (V → X) → ℤ}

/-- **Merging parties.** A network stays one if the parties with the same image under `f` are
merged. Chords between them become loops, and each old party `v` gets its input by a function `g v`
from that of the new one. -/
theorem IsNetwork.merge [Fintype V] [Fintype V'] [DecidableEq V'] (h : IsNetwork m T)
    (f : V → V') (g : V → X' → X) : IsNetwork (mapEnds f m) fun x => T fun v => g v (x (f v)) := by
  -- A new party sees all that its old ones saw, and runs all their tests.
  obtain ⟨test, rfl⟩ := h
  let ends (e) := (endsOf m e).map f
  have sees (v z) : bitsAt (endsOf m) v (bitsAt ends (f v) z) = bitsAt (endsOf m) v z :=
    (codesBits_bitsAt ..).2 fun e mem => by grind [bitsAt, Sym2.mem_map]
  rw [isNetwork_iff (ends := ends) codesBits_bitsAt (sum_map_endsOf f m)]
  refine ⟨fun u a z => ∀ v, f v = u → test v (g v a) (bitsAt (endsOf m) v z), funext fun x => ?_⟩
  simp [acceptedCount, forall_comm (α := V'), sees]

/-- The number of chords with one end in the set `S` of parties and the other end outside. For a
single party this is its degree without the loops. -/
noncomputable def cutSize (S : Set V) : Multiset (Sym2 V) →+ ℕ :=
  Multiset.countPAddMonoidHom fun e => ¬(e.map (· ∈ S)).IsDiag

omit [DecidableEq V] in
@[simp] theorem cutSize_singleton (S : Set V) (u v : V) :
    cutSize S {s(u, v)} = if u ∈ S ↔ v ∈ S then 0 else 1 := by
  simp [cutSize, ← Multiset.cons_zero, Multiset.countP_cons]

omit [DecidableEq V] in
/-- After a merger of parties, the chords that leave a set are those that left its preimage. -/
theorem cutSize_mapEnds (f : V → V') (S : Set V') :
    cutSize S (mapEnds f m) = cutSize (f ⁻¹' S) m := by
  simp [cutSize, Sym2.map_map, Multiset.countP_eq_card_filter, Multiset.filter_map]

omit [DecidableEq V] in
/-- An inequality between additive functions of multigraphs may be checked chord by chord. -/
theorem apply_le_of_chords {Φ Ψ : Multiset (Sym2 V) →+ ℕ}
    (le : ∀ u v, s(u, v) ∈ m → Φ {s(u, v)} ≤ Ψ {s(u, v)}) : Φ m ≤ Ψ m := by
  rw [← m.sum_map_singleton, map_multiset_sum, map_multiset_sum, m.map_map, m.map_map]
  exact Multiset.sum_map_le_sum_map _ _ (Sym2.ind le)

theorem cutSize_le_degree (v : V) : cutSize {v} m ≤ degree v m :=
  apply_le_of_chords (by simp; grind)

/-- **A narrow cut.** If at most `w` chords join the party `v` to the others, a network factors
at `v` through the *states* in any set `S` with at least `2 ^ w` elements. That is, the
network is an integer matrix `N`, from the inputs of `v` to states, times a network `U` on the
same chords, in which the input of `v` is a state. Inputs are lists of states, as after merging
parties, and a state `s` is put in as the list `[s]`. -/
theorem IsNetwork.exists_eq_sum_mul [Fintype V] [Fintype S] {T : (V → List S) → ℤ}
    (h : IsNetwork m T) (hS : 2 ^ w ≤ card S) {v : V} (few : cutSize {v} m ≤ w) :
    ∃ (N : List S → S → ℤ) (U : _), IsNetwork m U ∧
      ∀ x, T x = ∑ s, N (x v) s * U (update x v [s]) := by
  -- The loops at `v` are a multigraph `m₀` on one party. Move the bits `z` on the other chords `m'`
  -- into the input: what is left is a network `N` on `m₀` times tests at the other parties.
  obtain ⟨m', m₀, rfl, narrow⟩ :
      ∃ m' m₀, m = mapEnds (fun _ : Unit => v) m₀ + m' ∧ degree v m' ≤ w := by
    -- Take one loop on the single party for each copy of `s(v, v)` in `m`.
    let m' := m.filter (· ≠ s(v, v))
    have loopless : cutSize {v} m = degree v m' :=
      (Multiset.countP_congr rfl (Sym2.ind (by simp; grind))).trans (m.countP_filter ..).symm
    refine ⟨m', .replicate (m.count s(v, v)) s((), ()), ?_, loopless.ge.trans few⟩
    simpa [Multiset.filter_eq'] using (m.filter_add_not (· = s(v, v))).symm
  -- The party `v` sees a state that codes its bits of `z`, and the others see their bits.
  obtain ⟨state, knows⟩ := exists_state hS narrow
  let see (u z) := if u = v then Sum.inl (state z) else .inr (bitsAt (endsOf m') u z)
  have coded : CodesBits (endsOf m') see := by grind [codesBits_bitsAt]
  have alone : Injective fun _ : Unit => v := injective_of_subsingleton _
  let View := S ⊕ (m' → Bool)
  obtain ⟨outer, N, T_eq⟩ : ∃ (outer : V → List S × View → Prop) (N : List S → S → ℤ), ∀ x, T x =
      ∑ z, if ∀ u ≠ v, outer u (x u, see u z) then N (x v) (state z) else 0 := by
    obtain ⟨_, placed, rfl⟩ := (isNetwork_add_iff coded).1 h
    obtain ⟨outer, N, -, rfl⟩ := (isNetwork_mapEnds_iff alone).1 placed
    exact ⟨outer, fun a s => N fun _ => (a, .inl s), by simp [see, comp_def, eq_comm]⟩
  -- To get `U`, replace `N` by the test that the input of `v` is its state, and undo both steps.
  let U (y : V → List S) : ℤ :=
    ∑ z, if y v = [state z] ∧ ∀ u ≠ v, outer u (y u, see u z) then 1 else 0
  have network : IsNetwork (mapEnds (fun _ => v) m₀ + m') U := by
    have test := isNetwork_ite (m := m₀) fun _ ((a, y) : List S × View) => a.map Sum.inl = [y]
    have placed := (isNetwork_mapEnds_iff alone).2 ⟨outer, _, test, rfl⟩
    exact (isNetwork_add_iff coded).2 ⟨_, placed, by simp [U, see, ← ite_and, and_comm]⟩
  refine ⟨N, U, network, fun x => ?_⟩
  -- In the term of `z`, only the state `s = state z` passes.
  have term (z) : (if ∀ u ≠ v, outer u (x u, see u z) then N (x v) (state z) else 0) =
      ∑ s, N (x v) s * if s = state z ∧ ∀ u ≠ v, outer u (x u, see u z) then 1 else 0 := by
    simp [ite_and]
  simp +contextual only [T_eq, term, U, mul_sum, sum_comm (γ := S), update_self, update_of_ne,
    List.cons.injEq, and_true, ne_eq, not_false_eq_true]

end Merge

/-! ### Multigraphs without crossings -/

variable {P q w : ℕ}

/-- No two chords of a multigraph on parties in a row cross, that is, have interlaced ends. So it
can be drawn in a half-plane with the parties on the boundary: a one-page book embedding, which
exactly the outerplanar graphs have (Bernhart, Kainen 1979). -/
def IsNonCrossing (m : Multiset (Sym2 (Fin P))) : Prop :=
  ∀ u v u' v', u < v → v < u' → u' < v' → s(u, u') ∈ m → s(v, v') ∉ m

namespace IsNonCrossing
variable {m : Multiset (Sym2 (Fin (P + 1)))} (planar : IsNonCrossing m)
include planar

/-- Merging neighbours in the row (`f` is monotone) makes no crossing. -/
protected theorem mapEnds {f : Fin (P + 1) → Fin P} (hf : Monotone f) :
    IsNonCrossing (mapEnds f m) := by
  have lift {u v} (mem : s(u, v) ∈ mapEnds f m) :
      ∃ a b, s(a, b) ∈ m ∧ f a = u ∧ f b = v := by
    obtain ⟨⟨a, b⟩, mem, eq⟩ := Multiset.mem_map.1 mem
    grind [Sym2.eq_swap, Sym2.map_mk]
  intro u v u' v' _ _ _ mem mem'
  obtain ⟨a, a', first, rfl, rfl⟩ := lift mem
  obtain ⟨b, b', second, rfl, rfl⟩ := lift mem'
  refine planar a b a' b' ?_ ?_ ?_ first second <;> exact hf.reflect_lt ‹_›

/-- **Ears.** Take a multigraph `m` on `P + 1 ≥ 3` vertices (parties) `0, …, P` in a row, whose
edges (chords) do not cross. It has an *ear*: three neighbours `i`, `i + 1 = j`, `j + 1` such that
all chords at the middle one end among them. In `Fin (P + 1)` the three are `i.castSucc`,
`i.succ = j.castSucc` and `j.succ`. -/
theorem exists_ear (hP : 2 ≤ P) : ∃ i j : Fin P, i.succ = j.castSucc ∧
    ∀ v, s(i.succ, v) ∈ m → v ∈ Set.Icc i.castSucc j.succ := by
  -- Add a chord from the first party to the last. Take a shortest chord, from `a` to `b`, among
  -- those that pass over a party.
  let length : Fin (P + 1) × Fin (P + 1) → ℕ := fun (a, b) => b - a
  let long := {e | 2 ≤ length e ∧ (s(e.1, e.2) ∈ m ∨ e = (0, .last P))}
  obtain ⟨⟨a, b⟩, chord, least⟩ : ∃ e ∈ long, ∀ e' ∈ long, length e ≤ length e' :=
    long.exists_min_image length long.toFinite ⟨(0, .last P), hP, .inr rfl⟩
  let i : Fin P := ⟨a, by grind⟩
  refine ⟨i, ⟨a + 1, by grind⟩, rfl, fun v mem => ?_⟩
  -- A chord from `a + 1` to `v` would cross this one if `v < a` or `b < v`.
  have left : a ≤ v := by grind [planar v a i.succ b, Sym2.eq_swap]
  have right : v ≤ b := by grind [planar a i.succ b v]
  -- So it is shorter, and passes over no party.
  have short : v.1 ≤ a + 2 := by grind [least (i.succ, v)]
  exact ⟨left, short⟩

/-- Take a multigraph `m` on at least three parties in a row, whose chords do not cross (`planar`),
and let each party have at most `w` chords to the others. Then some neighbours `j` and `j + 1`
together have at most `w` chords to the others. -/
theorem exists_cutSize_pair_le (hP : 2 ≤ P) (few : ∀ v, cutSize {v} m ≤ w) :
    ∃ j : Fin P, cutSize {j.castSucc, j.succ} m ≤ w := by
  -- Pair the middle of an ear with either neighbour. A chord from it to one neighbour leaves only
  -- the other pair. So the two pairs together have as many chords as the two neighbours.
  obtain ⟨i, j, middle, ear⟩ := planar.exists_ear hP
  have count : (cutSize {i.castSucc, i.succ} + cutSize {j.castSucc, j.succ} :) m ≤
      (cutSize {i.castSucc} + cutSize {j.succ} :) m := apply_le_of_chords fun a b mem => by
    simp
    grind [ear a, ear b, Sym2.eq_swap]
  -- This is at most `2 w`, so one of the pairs has at most `w`.
  grind [AddMonoidHom.add_apply, few i.castSucc, few j.succ]

/-- Take `P + 1 ≥ 3` parties in a row without crossings, each with at most `w` chords to the others
(`cutSize`). Then some neighbours `j` and `j + 1` can be merged so that each of the `P` parties left
has at most `w` chords to the others. The map `j.predAbove : Fin (P + 1) → Fin P` merges them. -/
theorem exists_merge (hP : 2 ≤ P) (few : ∀ v, cutSize {v} m ≤ w) :
    ∃ j : Fin P, ∀ v, cutSize {v} (mapEnds j.predAbove m) ≤ w := by
  obtain ⟨j, pair⟩ := planar.exists_cutSize_pair_le hP few
  refine ⟨j, fun v => ?_⟩
  -- A new party is the pair or a single old party.
  have fibre : j.predAbove ⁻¹' {v} =
      if v = j then {j.castSucc, j.succ} else {j.succ.succAbove v} := by
    grind [Fin.val_predAbove, Fin.succAbove]
  rw [cutSize_mapEnds, fibre]
  split_ifs
  · exact pair
  · exact few _

end IsNonCrossing

/-- **Networks without crossings need no more vertices than legs.** Take a network `T` on `P`
parties in a row, each with at most `w` chords to the others. Read it as a function of `q` data in
`D`, `1 ≤ q ≤ P`, `2 ^ w ≤ card D`: the first `q` parties get a datum each and the others `none`
(`legInputs`). If no two chords have interlaced ends, it is the contraction of tables with arbitrary
integer entries (`.univ`) on a connected plane graph with `q` legs, in order, and at most `q`
vertices of degree at most four (`IsPlanarContraction`). -/
theorem IsNetwork.isPlanarContraction_of_isNonCrossing {D : Type} [Fintype D]
    {m : Multiset (Sym2 (Fin P))} {T : (Fin P → Option D) → ℤ} (h : IsNetwork m T)
    (planar : IsNonCrossing m) (few : ∀ v, cutSize {v} m ≤ w) (hD : 2 ^ w ≤ card D)
    (hq : q ∈ Set.Ioc 0 P) : IsPlanarContraction .univ q q (T ∘ legInputs P) := by
  -- Induct on the number of parties. With at most two of them the network is a single table.
  change IsPlanarContraction _ q q ((fun x : List D => T (x[·.1]?)) ∘ .ofFn)
  induction P generalizing q with | zero => simp at hq | succ P ih =>
  obtain ⟨q_pos, q_le⟩ := hq
  obtain hP | hP := lt_or_ge P 2
  · exact (IsPlanarContraction.single (by omega) fun _ => trivial).mono q_pos
  -- Merge the parties `j` and `j + 1`. An input is now a list, of which `j + 1` reads the second
  -- entry and each other party the first.
  obtain ⟨j, few⟩ := planar.exists_merge hP few
  let read (y : Fin P → List D) (v : Fin (P + 1)) : Option D :=
    if v = j.succ then (y (j.predAbove v))[1]? else (y (j.predAbove v))[0]?
  have merged : IsNetwork (mapEnds j.predAbove m) fun y => T (read y) :=
    h.merge j.predAbove fun v a => if v = j.succ then a[1]? else a[0]?
  -- By induction the claim holds for networks on the merged chords with one datum at a party.
  have tree {U} (network : IsNetwork (mapEnds j.predAbove m) U) {q} (hq : q ∈ Set.Ioc 0 P) :
      IsPlanarContraction .univ q q ((fun y : List D => U (y[·.1]?.toList)) ∘ .ofFn) :=
    ih (network.comp fun _ => Option.toList) (planar.mapEnds j.predAbove_right_monotone) few hq
  obtain short | long := le_or_gt q (j + 1)
  · -- The party `j + 1` has no datum, and nothing is drawn.
    have same (x : List D) (hx : x.length = q) : (x[·.1]?) = read (x[·.1]?.toList) :=
      funext <| by grind [Fin.val_predAbove]
    convert tree merged ⟨q_pos, by omega⟩ using 1
    exact funext fun x => congrArg T (same _ List.length_ofFn)
  · -- Both have a datum. A new vertex with the table `N` joins their legs, and its third edge
    -- carries the state of the merged party.
    obtain ⟨l, rfl⟩ : ∃ l, q = j + 2 + l := ⟨q - (j + 2), by omega⟩
    obtain ⟨N, U, network,
        factor : ∀ y, T (read y) = ∑ d, N (y j) d * U (update y j [d])⟩ :=
      merged.exists_eq_sum_mul hD (few j)
    have joined (x a z : List D) (hx : x.length = j) (ha : a.length = 2) :
        T ((x ++ a ++ z)[·.1]?) = ∑ d, N a d * U ((x ++ d :: z)[·.1]?.toList) := by
      -- The merged parties get the inputs `y`: the pair `a` at `j`, and single data elsewhere,
      -- which after `j` move one place down. Both lists are compared at `v < j`, `j` and `v > j`.
      let y := update (fun v : Fin P => (x ++ a.tail ++ z)[v.1]?.toList) j a
      have before : ((x ++ a ++ z)[·.1]?) = read y := funext <| by grind [Fin.val_predAbove]
      have pair : y j = a := update_self ..
      have after (d) : update y j [d] = ((x ++ d :: z)[·.1]?.toList) := funext <| by grind
      simp only [before, factor, pair, after]
    have rest : IsPlanarContraction .univ (j + 1 + l) (j + 1 + l)
        ((fun y : List D => U (y[·.1]?.toList)) ∘ .ofFn) := tree network ⟨by omega, by omega⟩
    -- The table reads the state as a list `d` with one entry.
    let table (a d : List D) := (d.map (N a)).sum
    have vertex (x a z : List D) (hx : x.length = j) (ha : a.length = 2) :
        T ((x ++ a ++ z)[·.1]?) =
          ∑ d : Fin 1 → D, table a (.ofFn d) * U ((x ++ .ofFn d ++ z)[·.1]?.toList) := by
      simp only [joined x a z hx ha]
      simp [← (Equiv.funUnique (Fin 1) D).symm.sum_comp, table]
    exact (rest.step (by omega) (by simp) fun x a z hx ha _ => vertex x a z hx ha).mono (by omega)

end PlaneNet

end

/- Original module New.Seed.Uncrossing.PatchLemma -/
@[expose] public section

/-!
# The patch lemma: networks of bounded size are sums of small planar counts

This is the main file of `Uncrossing`, the part of step 1 (Seed) that draws a consequence from
`¬HasNonTreeFunctional K`, the assumption that every functional gives four points the distances of a
tree. The input is a *network* (`IsSmallNetwork`): `P` *parties* test bits on the *chords*
of any multigraph, at most `n` at each, and the first `q` parties read one *datum* each. The
output terms are *planar counts* (`IsPlanarCount`): contractions of 0–1 tensors on plane graphs
with `q` *legs* (open edges) that carry these data.

Main result (`eventually_isSumOfPlanarCounts`): for large `n`, `q ≥ 1` data of `n` to `3 n` bits and
`b = O(n)`, each multiple of the network is modulo `2 ^ b` a sum of at most `2 ^ (100 n)` terms
`(-2) ^ e g`, *main terms* with at most `q` vertices and *error terms* with at most `(2 P + 1) ^ 2`
vertices and `e ≤ 1`. The use: in `VertexReduction.PatchReplacement` the network counts the fillings
of a bounded piece (*patch*) of a plane graph, with on average far fewer legs than vertices. Its
multiples by powers of `-2` give its digits in the base `-2` as exact sums
(`IsPlanarCount.exists_digits`), and in these the error terms are tiny.

Idea: put the parties in a row. Two thick bundles of chords with interlaced ends are the diagonals
of a square; `HasThinApproximation`, where the assumption enters, replaces them by chords on the
sides and an error. This lowers the `potential`. Without crossings `q` vertices suffice
(`NonCrossing`). Read `PlanarContraction` (with the glossary), `Grid`, `Network`, `NonCrossing`,
`ThinCycles` and this file.
-/

open Finset
open Fintype (card)

/-- Expansion in the base `-2`: modulo `2 ^ b` every integer has an expansion with `b` digits, each
`0` or `1`. -/
theorem Int.exists_modEq_sum_neg_two_pow (b : ℕ) (a : ℤ) : ∃ digit : Fin b → ℤ,
    (∀ i, digit i ∈ ({0, 1} : Set ℤ)) ∧ a ≡ ∑ d : Fin b, (-2) ^ d.1 * digit d [ZMOD 2 ^ b] := by
  -- Split off the last digit.
  induction b generalizing a with
  | zero => simp [Int.modEq_one]
  | succ b ih =>
    obtain ⟨digit, mem, rest⟩ := ih (-(a / 2))
    refine ⟨Fin.cons (a % 2) digit, Fin.cases a.emod_two_eq_zero_or_one mem, ?_⟩
    calc a = a % 2 - 2 * -(a / 2) := by omega
      _ ≡ a % 2 - 2 * ∑ d : Fin b, (-2) ^ d.1 * digit d [ZMOD 2 ^ (b + 1)] :=
          pow_succ' (2 : ℤ) b ▸ rest.mul_left'.sub_left _
      _ = _ := by simp [Fin.sum_univ_succ, pow_succ', mul_sum, mul_assoc, sub_eq_add_neg]

/-- A family of types with at most `n` elements each has at most `n` times as many elements as it
has members. -/
theorem Fintype.card_sigma_le {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    {n : ℕ} (h : ∀ a, card (β a) ≤ n) : card (Sigma β) ≤ card α * n :=
  Fintype.card_sigma.trans_le (sum_le_card_nsmul _ _ _ fun a _ => h a)

namespace PlaneNet

variable {P a n q r : ℕ}

/-! ### Counting chords

A multigraph is a multiset of unordered pairs, `degree v` counts the chords at `v`, and `mapEnds c`
places the corners `0, 1, 2, 3` of a square at parties `c 0 < c 1 < c 2 < c 3` in the row.
```
  ┌─────┐                         ┌────────┐
  │  ┌──┼──┐      ┌──┐  ┌──┐      │  ┌──┐  │
  0  1  2  3      0  1  2  3      0  1  2  3
  diagonals       sides 0         sides 1
```
A *thin cycle* (`thinCycles n`) is a sum of at most `n` copies of `sides 0` and `sides 1`. -/

/-- The potential of a multigraph on parties in a row: for each interval of parties count the chords
that leave it (`cutSize`), and add up. The potential drops when the diagonals of a square are
replaced by two opposite sides, which bounds the number of such steps. For `P = 4` it is `12` for
`diagonals`, `8` for `sides 0` and `10` for `sides 1`. -/
noncomputable def potential : Multiset (Sym2 (Fin P)) →+ ℕ :=
  ∑ I : Fin P × Fin P, cutSize (.Icc I.1 I.2)

/-- A multigraph on `P` parties whose chords have multiplicity at most `w` has at most
`(P + 1) ^ 2 w` chords, as there are `(P + 1).choose 2` unordered pairs of parties. -/
theorem card_le_of_count_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (rare : ∀ e, m.count e ≤ w) :
    m.card ≤ (P + 1) ^ 2 * w := by
  grw [← Multiset.sum_count_eq_card fun e _ => mem_univ e, rare, sum_const, card_univ, Sym2.card,
    Nat.choose_le_pow, Fintype.card_fin, smul_eq_mul]

/-- If all degrees are at most `w`, the potential is at most `P ^ 3 w`. -/
theorem potential_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (few : ∀ v, degree v m ≤ w) :
    potential m ≤ P ^ 3 * w := by
  -- There are `P ^ 2` intervals, and a chord that leaves one ends at one of the `P` parties.
  have leave (S) : cutSize S m ≤ (∑ v, degree v) m := apply_le_of_chords fun u v _ => by
    grw [AddMonoidHom.finsetSum_apply, ← single_le_sum (by simp) (mem_univ u)]
    simp
    grind
  simp only [potential, AddMonoidHom.finsetSum_apply] at leave ⊢
  grw [leave, few]
  simp [pow_succ, mul_assoc]

section Cycle
variable {m₀ : Multiset (Sym2 (Fin 4))} (thin : m₀ ∈ thinCycles n) {c : Fin 4 → Fin P}
  (hc : StrictMono c)
include thin

/-- Let `Φ` be an additive function of multigraphs on the corners of a square whose value on the
diagonals exceeds that on each pair of opposite sides by at least `δ`. Then its value on `n` copies
of the diagonals exceeds that on a sum `m₀` of at most `n` such pairs (`thin`) by at least
`n δ`. -/
theorem apply_add_le_of_mem_thinCycles (Φ : Multiset (Sym2 (Fin 4)) →+ ℕ) {δ : ℕ}
    (gap : ∀ p, Φ (sides p) + δ ≤ Φ diagonals) : Φ m₀ + n * δ ≤ Φ (n • diagonals) := by
  -- Each of the pairs of sides has a value at most `t`, where `Φ diagonals = δ + t`.
  obtain ⟨κ, few : ∑ p, κ p ≤ n, rfl⟩ := thin
  obtain ⟨t, ht⟩ := exists_add_of_le (le_of_add_le_right (gap 0))
  have side (p) : Φ (sides p) ≤ t := by linarith [gap p]
  simp only [map_sum, map_nsmul, smul_eq_mul]
  grw [side, ← sum_mul, few, ht, mul_add, add_comm]

include hc

/-- For corners `c` in increasing order (`hc`), a sum `m₀` of at most `n` pairs of opposite sides
(`thin`) in place of `n` copies of the diagonals does not raise the degree of a party. -/
theorem degree_cycle_le (v) : degree v (mapEnds c m₀) ≤ degree v (mapEnds c (n • diagonals)) := by
  -- Each corner lies on one diagonal and on one of two opposite sides.
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  have side (p) : degree v (mapEnds c (sides p)) ≤ degree v (mapEnds c diagonals) := by
    fin_cases p <;> simp [-Multiset.singleton_add] <;> grind
  exact apply_add_le_of_mem_thinCycles (δ := 0) thin ((degree v).comp (mapEnds c)) side

/-- Place the corners of a square at parties `c 0 < c 1 < c 2 < c 3` (`hc`), and replace `n` copies
of the diagonals by a sum `m₀` of at most `n` pairs of opposite sides (`thin`). The potential falls
by at least `n`. -/
theorem potential_cycle_add_le :
    potential (mapEnds c m₀) + n ≤ potential (mapEnds c (n • diagonals)) := by
  -- It suffices that each pair `p` of opposite sides has a smaller potential than the diagonals.
  -- No interval is left by more of these sides than diagonals. The interval from the corner `p` to
  -- the corner `p + 1` is left by both diagonals and by neither side.
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  have le (p u v) :
      cutSize (.Icc u v) (mapEnds c (sides p)) ≤ cutSize (.Icc u v) (mapEnds c diagonals) := by
    fin_cases p <;> simp [-Multiset.singleton_add] <;> grind
  have gap (p : Fin 2) : potential (mapEnds c (sides p)) < potential (mapEnds c diagonals) := by
    simp only [potential, AddMonoidHom.finsetSum_apply]
    let I := (c p.castSucc.castSucc, c p.succ.castSucc)
    refine sum_lt_sum (fun _ _ => le ..) ⟨I, mem_univ _, ?_⟩
    fin_cases p <;> simp [I, hc.le_iff_le, -Multiset.singleton_add]
  simpa only [mul_one] using!
    apply_add_le_of_mem_thinCycles (δ := 1) thin (potential.comp (mapEnds c)) gap

end Cycle

/-- A multigraph on `P` parties in a row has `n` copies of the diagonals of a square whose corners
`c` are in increasing order, or else its chords do not cross (`IsNonCrossing`), except for at most
`(P + 1) ^ 2 n` of them. -/
theorem exists_diagonals_or_isNonCrossing (n : ℕ) (m : Multiset (Sym2 (Fin P))) :
    (∃ c, StrictMono c ∧ ∃ m', m = mapEnds c (n • diagonals) + m') ∨
      ∃ m₁ m₂, m = m₁ + m₂ ∧ IsNonCrossing m₁ ∧ m₂.card ≤ (P + 1) ^ 2 * n := by
  by_cases planar : IsNonCrossing (m.filter (n ≤ m.count ·))
  · -- No two bundles (chords of multiplicity at least `n`) cross, and the other chords are few.
    exact .inr ⟨_, _, (m.filter_add_not _).symm, planar,
      card_le_of_count_le (by grind [Multiset.count_filter])⟩
  -- Two bundles cross. They are the diagonals.
  obtain ⟨u, v, u', v', _, _, _, first, second⟩ : ∃ u v u' v', u < v ∧ v < u' ∧ u' < v' ∧
      n ≤ m.count s(u, u') ∧ n ≤ m.count s(v, v') := by
    grind [IsNonCrossing, Multiset.mem_filter]
  have contained : n • ({s(u, u')} + {s(v, v')}) ≤ m := Multiset.le_iff_count.2 fun e => by
    simp [Multiset.count_singleton, -Multiset.singleton_add]
    grind
  exact .inl ⟨![u, v, u', v'], by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, *],
    le_iff_exists_add.1 (by simpa [Multiset.map_nsmul] using contained)⟩

/-! ### Sums of planar counts -/

variable {D : Type} [Fintype D] {Q : ℤ} {N N' M b k t : ℕ} {F G g : (Fin q → D) → ℤ}

/-- `F` is a short sum of planar counts, each with few vertices or a small coefficient: the function
`F` of `q` data is modulo `Q` (so exactly, if `Q = 0`) a sum of at most `2 ^ N` terms `(-2) ^ e g`.
Here `g` is a planar count with `q` legs (`IsPlanarCount`), and either `e < b` and `g` has at most
`q` vertices (a *main term*), or `e ≤ 1` and `g` has at most `M` (an *error term*: the sum will be
divided by `2 ^ b` and read modulo one, and then its coefficient is tiny). The content lies
in this restriction to two kinds, as `M` is much larger than `q` in use. For `1 ≤ q ≤ 4`,
`Q = 2 ^ b` and `b ≤ 2 ^ N` every `F` has the property: its `b` digits in the base `-2` are 0–1
tables, each at a single vertex. -/
def IsSumOfPlanarCounts (Q : ℤ) (b N M q : ℕ) (F : (Fin q → D) → ℤ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J → ℕ) (g : J → (Fin q → D) → ℤ), card J ≤ 2 ^ N ∧
    (∀ ν, e ν < b ∧ IsPlanarCount q q (g ν) ∨ e ν ≤ 1 ∧ IsPlanarCount M q (g ν)) ∧
      ∀ x, F x ≡ ∑ ν, (-2) ^ e ν * g ν x [ZMOD Q]

/-- If `G` is modulo `Q` a sum of at most `2 ^ k` functions, each a sum of `2 ^ N` planar counts,
then it is a sum of `2 ^ (k + N)`. -/
theorem IsSumOfPlanarCounts.sum {ι : Type} [Fintype ι] {F : ι → _}
    (h : ∀ i, IsSumOfPlanarCounts Q b N M q (F i)) (few : card ι ≤ 2 ^ k) (le : k + N ≤ N')
    (eq : ∀ x, G x ≡ ∑ i, F i x [ZMOD Q]) : IsSumOfPlanarCounts Q b N' M q G := by
  choose J _ e g (card_le : ∀ i, card (J i) ≤ 2 ^ N) fills sum_eq using h
  refine ⟨Sigma J, inferInstance, _, _, ?_, fun ν => fills ν.1 ν.2,
    fun x => by grw [eq, sum_eq, Fintype.sum_sigma]⟩
  grw [Fintype.card_sigma_le card_le, few, ← le, pow_add]

/-- A small multiple of a planar count is a short sum of planar counts. Let `g` have at most `M`
vertices. For `|μ| ≤ 2 ^ k` the multiple `μ g` is a sum of at most `2 ^ (k + 2)` error terms `g` and
`-2 g`, modulo any `Q`. -/
theorem IsPlanarCount.isSumOfPlanarCounts (h : IsPlanarCount M q g) {μ : ℤ} (small : |μ| ≤ 2 ^ k)
    (le : k + 2 ≤ N) : IsSumOfPlanarCounts Q b N M q (μ * g ·) := by
  -- Write `μ = a - 2 * 2 ^ k` with `0 ≤ a ≤ 3 * 2 ^ k`. Take `a` terms `g` and `2 ^ k` terms
  -- `-2 g`.
  obtain ⟨a, a_le, rfl⟩ : ∃ a : ℕ, a ≤ 3 * 2 ^ k ∧ μ = a + 2 ^ k * -2 :=
    ⟨(μ + 2 ^ k * 2).toNat, by zify; grind, by grind⟩
  have few : a + 2 ^ k ≤ 2 ^ N := by
    grw [← le]
    grind
  let e : Fin a ⊕ Fin (2 ^ k) → ℕ := Sum.elim 0 1
  have le_one (ν) : e ν ≤ 1 := by cases ν <;> simp [e]
  refine ⟨_, inferInstance, e, fun _ => g, by simpa, (.inr ⟨le_one ·, h⟩), fun x => ?_⟩
  simp [e, add_mul, mul_assoc]

open Classical in
/-- **Digits.** Let `F` be a planar contraction with `q` legs, at most `q` vertices and any integer
entries (`.univ`), and let `b ≤ 2 ^ t`. Expand each entry modulo `2 ^ b` in the base `-2` and
multiply out. So modulo `2 ^ b`, `F` is a sum of at most `2 ^ (t q)` terms `(-2) ^ e g`, as in
`IsSumOfPlanarCounts`, for any bound `M` on the vertices of error terms. The proof gives only main
terms: `e < b`, and `g` is a contraction on the graph of `F` with entries `0` and `1`. -/
theorem IsPlanarContraction.isSumOfPlanarCounts (h : IsPlanarContraction .univ q q F)
    (hb : b ≤ 2 ^ t) : IsSumOfPlanarCounts (2 ^ b) b (t * q) M q F := by
  -- Choose a digit `d u` of the table at each vertex `u`, and let `g d` be the new value.
  obtain ⟨Γ, T, vertices, -, rfl⟩ := h
  choose digit mem expand using Int.exists_modEq_sum_neg_two_pow b
  let T' (d : Γ.Vertex → Fin b) (u l) := digit (T u l) (d u)
  let g (d) := Γ.signature (T' d)
  have filled (d) : IsPlanarCount q q (g d) := ⟨Γ, T' d, vertices, fun _ _ => mem .., rfl⟩
  let e (d : Γ.Vertex → Fin b) := ∑ u, (d u).1
  have few : card {d // e d < b} ≤ 2 ^ (t * q) := by
    grw [Fintype.card_subtype_le, Fintype.card_fun, Fintype.card_fin, hb, vertices, pow_mul]
  refine ⟨_, _, (e ·.1), (g ·.1), few, fun d => .inl ⟨d.2, filled d⟩, fun x => ?_⟩
  -- Multiply out. The terms with `e d ≥ b` vanish modulo `2 ^ b`.
  have vanishes (d : {d // ¬e d < b}) : 2 ^ b ∣ (-2) ^ e d * g d x :=
    .mul_right (pow_dvd_pow_of_dvd_of_le (by simp) (not_lt.1 d.2)) _
  calc Γ.signature T x
    _ ≡ Γ.signature (fun u l => ∑ i : Fin b, (-2) ^ i.1 * digit (T u l) i) x [ZMOD 2 ^ b] :=
        .sum fun _ _ => .prod fun _ _ => expand _
    _ = ∑ d, (-2) ^ e d * g d x := by
        simp [g, T', e, PlaneGraph.signature, prod_univ_sum, prod_mul_distrib, mul_sum,
          prod_pow_eq_pow_sum, sum_comm (γ := Γ.Edge → D)]
    _ ≡ _ [ZMOD 2 ^ b] := by
        grw [← Fintype.sum_subtype_add_sum_subtype (e · < b),
          (dvd_sum fun d _ => vanishes d).modEq_zero_int, add_zero]

/-- A sum of planar counts modulo `Q` is an exact one after adding a multiple of any divisor `Q'`
of `Q`. -/
theorem IsSumOfPlanarCounts.exists_add_mul {Q' : ℤ} (h : IsSumOfPlanarCounts Q b N M q G)
    (dvd : Q' ∣ Q) (le : N ≤ N') :
    ∃ y : _ → ℤ, IsSumOfPlanarCounts 0 b N' M q fun x => Q' * y x + G x := by
  obtain ⟨J, _, e, g, few, kinds, congruent⟩ := h
  choose y (eq : ∀ x, ∑ ν, (-2) ^ e ν * g ν x - G x = Q' * y x) using
    fun x => dvd.trans (congruent x).dvd
  exact ⟨y, J, _, e, g, by grw [few, le], kinds, fun x => by simp [← eq]⟩

/-- **From congruences to digits.** Let `b > 0`.
Let `F` be a planar count with at most `M` vertices, and let
each multiple of `F` be modulo `2 ^ b` a sum of `2 ^ N` planar counts (`IsSumOfPlanarCounts`). Then
`F` has an expansion `∑ j < b, (-2) ^ j z j` with integer functions `z j`, its *digits*, such that
each `(-2) ^ b z j` is exactly a sum of `2 ^ (N + 4)` planar counts. The congruence for the multiple
`-(-2) ^ (b - j) F` gives an integer `y j` such that `(-2) ^ b (y j - F / (-2) ^ j)` is such a sum,
with `y 0 = F` and `y b = 0`, and `z j = y j + 2 y (j + 1)`, in which `F` cancels. So the digits
need not be `0` or `1`. Unlike congruences modulo one, exact expansions can be multiplied over many
patches; the head of `VertexReduction.Defs` has an example. -/
theorem IsPlanarCount.exists_digits (grid : IsPlanarCount M q F) (hb : 0 < b)
    (sums : ∀ μ, IsSumOfPlanarCounts (2 ^ b) b N M q (μ * F ·)) :
    ∃ z : ℕ → _ → ℤ, (∀ j < b, IsSumOfPlanarCounts 0 b (N + 4) M q ((-2) ^ b * z j ·)) ∧
      ∀ x, F x = ∑ j ∈ range b, (-2) ^ j * z j x := by
  -- Round `F / (-2) ^ j` to an integer `y j` such that `(-2) ^ b` times the error is such a sum,
  -- with `y 0 = F` and `y b = 0`; there the sums are `0` and `-F`.
  have round (j : ℕ) : ∃ y : _ → ℤ, (j = 0 → y = F) ∧ (j = b → y = 0) ∧
      IsSumOfPlanarCounts 0 b (N + 2) M q fun x => (-2) ^ b * y x + -(-2) ^ (b - j) * F x := by
    have small (μ) (le : |μ| ≤ 2 ^ 0) : IsSumOfPlanarCounts 0 b (N + 2) M q (μ * F ·) :=
      grid.isSumOfPlanarCounts le le_add_self
    obtain rfl | first := eq_or_ne j 0
    · exact ⟨F, by simpa [hb.ne] using small 0⟩
    obtain rfl | last := eq_or_ne j b
    · exact ⟨0, by simpa [first] using small (-1)⟩
    -- In between use the congruence; the sign of the modulus does not matter.
    obtain ⟨y, exact⟩ := (sums (-(-2) ^ (b - j))).exists_add_mul (Q' := (-2) ^ b)
      (pow_dvd_pow_of_dvd (by simp) b) (N.le_add_right 2)
    exact ⟨y, by omega, by omega, exact⟩
  choose y first last short using round
  let error (j x) := (-2) ^ b * y j x + -(-2) ^ (b - j) * F x
  -- As for the usual digits, take `y j - (-2) y (j + 1)`.
  let z (j x) := y j x + 2 * y (j + 1) x
  refine ⟨z, fun j lt => ?_, fun x => ?_⟩
  · -- The multiples of `F` cancel, which leaves three errors.
    have three (x) : (-2) ^ b * z j x = error j x + error (j + 1) x + error (j + 1) x := by
      simp only [z, error, show b - j = b - (j + 1) + 1 by omega]
      ring
    exact .sum (k := 2) (fun s => short (![j, j + 1, j + 1] s)) (by simp) (by omega)
      fun x => by simp [three, error, Fin.sum_univ_three]
  · -- The sum telescopes.
    calc F x = ∑ j ∈ range b, ((-2) ^ j * y j x - (-2) ^ (j + 1) * y (j + 1) x) := by
          simp [sum_range_sub' fun j : ℕ => (-2) ^ j * y j x, first, last]
      _ = _ := sum_congr rfl fun j _ => by ring

/-! ### Uncrossing

The parameters and standing hypotheses, with their values in the main theorem, where `P` is fixed
first, `n` is large and `L = (P + 1) ^ 2 (P ^ 3 + 1)`.

* `P` parties stand in a row, with at most `n` chords at each. The first `q`, `1 ≤ q ≤ P`
  (`hq`), read a datum and the others `none` (`legInputs`), so inputs lie in `Option D`.
* `wide`: data have at least `n` bits, so a datum holds the bits at a party.
* `inputs`: four corners, each with a datum and `n` bits, have at most `2 ^ k` families of inputs;
  `k = 20 n`, as data have at most `3 n` bits.
* `crossing`: crossings can be removed. Modulo `2 ^ b` and up to an error, `a` chords along each
  diagonal give way to at most `a + r` pairs of sides; `r = n / L` and `a = P ^ 3 r`.
* A *bundle* has `a + r` chords. So that no degree grows, the bits on `r` of them are fixed, which
  deletes them, and only `a` are exchanged.
* `narrow`: bundles are so thin that there are at most `k` chords outside bundles, as they number
  at most `(P + 1) ^ 2 (a + r)`. So the `2 r q` bits for the choice of digits are at most `k` too.
* `J` bounds the number of removals. The potential is at most `P ^ 3 n < (a + r) 2 L`, which is
  the reason for the size of `a`, so `J = 2 L`.
* `2 ^ N` bounds the number of terms. A removal costs `3 r` in `N`, and `3 r J ≤ 6 n`; the errors
  need `4 k + 3`, so the round bound `100 n` suffices. -/

section Uncrossing
variable {m m' : Multiset (Sym2 (Fin P))}

variable (D) in
/-- Modulo `2 ^ b`, every multiple of every network on the multigraph `m`, read as a function of `q`
data at the first parties (`legInputs`), is a sum of at most `2 ^ N` terms `(-2) ^ e g` with planar
counts `g` (`IsSumOfPlanarCounts`). Either `g` has at most `q` vertices and `e < b`, or it has at
most `(2 P + 1) ^ 2`, enough for a grid on `P` parties (`IsSmallNetwork.isPlanarCount`), and
`e ≤ 1`. All multiples are needed, as the removal of a crossing brings in arbitrary coefficients. -/
def NetworksAreSumsOfPlanarCounts (b N q : ℕ) (m : Multiset (Sym2 (Fin P))) : Prop :=
  ∀ T : (Fin P → Option D) → ℤ, IsNetwork m T → ∀ μ : ℤ,
    IsSumOfPlanarCounts (2 ^ b) b N ((2 * P + 1) ^ 2) q fun x => μ * T (legInputs P x)

/-- **Fixing bits.** If the multiples of all networks on `m` are sums of `2 ^ N` planar counts
(`NetworksAreSumsOfPlanarCounts`), those on `m + m'` are sums of `2 ^ (m'.card + N)`: fix the bits
on `m'`. -/
theorem NetworksAreSumsOfPlanarCounts.add (splits : NetworksAreSumsOfPlanarCounts D b N q m)
    (le : m'.card + N ≤ N') :
    NetworksAreSumsOfPlanarCounts D b N' q (m + m') := by
  classical
  intro T h μ
  obtain ⟨U, network, rfl⟩ := (isNetwork_add_iff codesBits_bitsAt).1 h
  -- The network is the sum, over the `2 ^ m'.card` choices `z` of bits on `m'`, of networks on `m`.
  have fixed (z) : IsNetwork m fun x => U fun v => (x v, bitsAt (endsOf m') v z) :=
    network.comp fun v a => (a, bitsAt (endsOf m') v z)
  exact .sum (fun z => splits _ (fixed z) μ) (few := by simp) le (by simp [mul_sum])

variable (hq : q ∈ Set.Ioc 0 P) (wide : 2 ^ n ≤ card D)
  (inputs : card (Fin 4 → Option D × Fin (2 ^ n)) ≤ 2 ^ k) (crossing : HasThinApproximation a r k b)
include hq wide inputs crossing

/-- **Removing one crossing.** The first `q` of `P` parties, `0 < q ≤ P`, read data of at least `n`
bits (`hq`, `wide`). Four corners, each with an input and `n` bits, have at most `2 ^ k` families of
inputs (`inputs`). Modulo `2 ^ b` and up to an error, `a` chords along each diagonal give way to at
most `a + r` pairs of sides (`crossing`). Let a multigraph have `a + r` chords along each diagonal
of a square whose corners `c` are four different parties, in any order, and other chords `m`, at
most `n` at each party. Suppose that whenever the diagonals are replaced by a *thin cycle*, at most
`a + r` pairs of opposite sides (`thinCycles`), all multiples of networks are sums of `2 ^ N` planar
counts (`NetworksAreSumsOfPlanarCounts`). Let `4 k + 3 ≤ N`, as the error has up to `2 ^ k` entries
that take up to `2 ^ (3 k + 3)` terms each. Then on the given multigraph they are sums of `2 ^ N'`
for `N' ≥ 3 r + N`. -/
theorem networksAreSumsOfPlanarCounts_of_thinCycles {c : Fin 4 → Fin P} (hc : c.Injective)
    (few : ∀ v, degree v m ≤ n) (many : 4 * k + 3 ≤ N) (le : 3 * r + N ≤ N')
    (cycles : ∀ m₀ ∈ thinCycles (a + r), NetworksAreSumsOfPlanarCounts D b N q
      (mapEnds c m₀ + m)) :
    NetworksAreSumsOfPlanarCounts D b N' q (mapEnds c ((a + r) • diagonals) + m) := by
  -- Fix the bits on `r` chords of each diagonal, so that `a` remain.
  rw [add_nsmul, map_add, add_right_comm]
  refine .add (N := r + N) ?_ (by simp; lia)
  -- The diagonals carry a network `U` whose input is a datum and `n` bits at each corner. By
  -- `crossing`, its multiple is a combination of fewer than `2 ^ r` networks on thin cycles plus an
  -- error `X`; together these are at most `2 ^ r` summands.
  classical
  intro T h μ
  obtain ⟨Φ, U, crossed, rfl : T = Φ U, plug⟩ := h.exists_exchange few hc
  obtain ⟨ι, _, Y, μ', X, Z, count, thin, small, eq⟩ := crossing crossed inputs μ
  let term : Option ι → (Fin q → D) → ℤ
    | none, x => Φ X (legInputs P x)
    | some i, x => μ' i * Φ (Y i) (legInputs P x)
  -- The error has at most `2 ^ k` entries, each at most `2 ^ (3 k + 1)`. An entry multiplies the
  -- test for one family of inputs, which with the chords `m` is drawn on a grid.
  have rest (y) : IsSmallNetwork P n q (Φ (if y = · then 1 else 0) ∘ legInputs P) :=
    ⟨hq, m, few, _, by simpa [← funext_iff] using plug 0 _ (isNetwork_ite (y · = ·)), rfl⟩
  let M := (2 * P + 1) ^ 2
  have grid (y) : IsPlanarCount M q _ := (rest y).isPlanarCount wide
  have expand : Φ X = ∑ y, X y • Φ (if y = · then 1 else 0) :=
    Φ.toIntLinearMap.pi_apply_eq_sum_univ X
  have error : IsSumOfPlanarCounts (2 ^ b) b N M q (term none) :=
    .sum (fun y => (grid y).isSumOfPlanarCounts (small y) le_rfl) inputs (by lia)
      (by simp [term, expand])
  have cycle (i) : IsSumOfPlanarCounts (2 ^ b) b N M q (term (some i)) := by
    obtain ⟨m₀, thin, network⟩ := thin i
    exact cycles m₀ thin _ (plug m₀ (Y i) network) (μ' i)
  refine .sum (F := term) (k := r) (Option.rec error cycle) (by simpa using count) le_rfl
    fun x => ?_
  -- Apply the additive map `Φ` to the identity for `μ U`.
  have mapped : μ * Φ U (legInputs P x) = ∑ s, term s x + 2 ^ b * Φ Z (legInputs P x) := by
    simpa [term, -zsmul_eq_mul, -nsmul_eq_mul] using congr(Φ $eq (legInputs P x))
  simp [mapped]

/-- **Uncrossing.** Let `q`, `n`, `k`, `a`, `r`, `b` be as in
`networksAreSumsOfPlanarCounts_of_thinCycles` (`hq`, `wide`, `inputs`, `crossing`): `q` data of at
least `n` bits, at most `2 ^ k` families of inputs at four corners, and a rule modulo `2 ^ b` that
replaces `a` chords along each diagonal by at most `a + r` pairs of sides. Let `b ≤ 2 ^ (2 r)`, so
that `2 r` bits name the place of a digit, and `(P + 1) ^ 2 (a + r) ≤ k`, so that at most `k` chords
have a multiplicity below `a + r`. Take a multigraph on `P` parties in a row with at most `n` chords
at each and a `potential` below `(a + r) J`. If `3 r J + 4 k + 3 ≤ N`, then modulo `2 ^ b` each
multiple of a network on it is a sum of `2 ^ N` planar counts (`NetworksAreSumsOfPlanarCounts`).
Each removal of a crossing lowers the potential by `a + r` and costs `3 r` in `N`; the errors of the
rule need `4 k + 3`. -/
theorem networksAreSumsOfPlanarCounts_of_potential_lt (hb : b ≤ 2 ^ (r * 2))
    (narrow : (P + 1) ^ 2 * (a + r) ≤ k) (few : ∀ v, degree v m ≤ n) {J : ℕ}
    (low : potential m < (a + r) * J) (many : 3 * r * J + (4 * k + 3) ≤ N) :
    NetworksAreSumsOfPlanarCounts D b N q m := by
  -- Induct on the number `J` of removals.
  induction J generalizing m N with
  | zero => simp at low
  | succ J ih =>
  obtain ⟨c, hc, m₁, rfl⟩ | ⟨m₁, m₂, rfl, planar, rare⟩ :=
    exists_diagonals_or_isNonCrossing (a + r) m
  · -- Two bundles of `a + r` chords cross, and `m₁` has the other chords. A thin cycle `m₀` in
    -- their place raises no degree and lowers the potential by `a + r`, so induction applies.
    have cycles (m₀) (thin : m₀ ∈ thinCycles (a + r)) :
        NetworksAreSumsOfPlanarCounts D b (3 * r * J + (4 * k + 3)) q (mapEnds c m₀ + m₁) :=
      ih (fun v => by grw [map_add, degree_cycle_le thin hc, ← map_add, few])
        (by grind [potential_cycle_add_le thin hc]) le_rfl
    have others (v) : degree v m₁ ≤ n := by grw [← few v, map_add, ← le_add_self]
    -- This removal costs `3 r` bits.
    exact networksAreSumsOfPlanarCounts_of_thinCycles hq wide inputs crossing hc.injective others
      le_add_self (by lia) cycles
  · -- The chords of `m₁` do not cross. Scale the tree and take the digits of the entries,
    -- each chosen by `2 r` bits (`hb`) at one of `q` vertices. Fix the few bits on `m₂`.
    have leaving (v) : cutSize {v} m₁ ≤ n := by
      grw [cutSize_le_degree, ← few v, map_add, ← le_self_add]
    have trees : NetworksAreSumsOfPlanarCounts D b (r * 2 * q) q m₁ := fun T h μ =>
      have tree := h.isPlanarContraction_of_isNonCrossing planar leaving wide hq
      (tree.const_mul μ).isSumOfPlanarCounts hb
    -- The digits and the chords of `m₂` cost at most `k` bits each (`narrow`).
    have digits : r * 2 * q ≤ k := by
      grw [hq.2, ← narrow]
      lia
    exact trees.add (by lia : m₂.card + r * 2 * q ≤ N)

end Uncrossing

/-- **Patch lemma.** Suppose that every functional over `𝓞 K` gives four points the distances of a
tree (`¬HasNonTreeFunctional K`). Fix `P` and `C`, and let `n` be large. Let `f` be a network with
`P` parties and at most `n` chords at each (`IsSmallNetwork`), as a function of `q ≥ 1` data of
`n` to `3 n` bits. Let `b ≤ C n`. Then modulo `2 ^ b` each multiple of `f` is a sum of at most
`2 ^ (100 n)` terms `(-2) ^ e g`, where `g` is a planar count with `q` legs. Either `g` has at most
`q` vertices and `e < b`, or it has at most `(2 P + 1) ^ 2` vertices and
`e ≤ 1` (`IsSumOfPlanarCounts`). In `PatchReplacement` the network counts the ways to fill a
bounded piece (*patch*) of a plane graph, and a datum, the content of an edge, has at most `2 n + 1`
bits. -/
theorem eventually_isSumOfPlanarCounts {K : Type} [Field K] [NumberField K]
    (h : ¬Tensor.HasNonTreeFunctional K) (P C : ℕ) :
    ∀ᶠ n in Filter.atTop, ∀ (D : Type) [Fintype D],
      card D ∈ Set.Icc (2 ^ n) (2 ^ (3 * n)) → ∀ q (f : (Fin q → D) → ℤ),
        IsSmallNetwork P n q f → ∀ b ≤ C * n, ∀ μ : ℤ,
          IsSumOfPlanarCounts (2 ^ b) b (100 * n) ((2 * P + 1) ^ 2) q (μ * f ·) := by
  -- Uncross bundles of `(P ^ 3 + 1) r` chords, where `r` is the largest number with `L r ≤ n` for
  -- `L = (P + 1) ^ 2 (P ^ 3 + 1)`.
  let L := (P + 1) ^ 2 * (P ^ 3 + 1)
  have L_pos : 0 < L := by positivity
  filter_upwards [(Nat.tendsto_div_const_atTop L_pos.ne').eventually
    ((eventually_hasThinApproximation h ((20 + C) * (2 * L))).and
      (Filter.eventually_gt_atTop (C * (2 * L))))]
    with n ⟨crossings, large⟩
  rintro D _ ⟨wide, short⟩ q f ⟨hq, m, few, T, network, rfl⟩ b hb
  set r := n / L
  have le_n : L * r ≤ n := n.mul_div_le L
  replace large : C * (2 * L) < r := large
  -- So `n` lies between `L r`, the bound for the chords outside bundles, and `2 L r`.
  have narrow : (P + 1) ^ 2 * (P ^ 3 * r + r) ≤ 20 * n := by lia
  have n_le : n ≤ 2 * L * r := by
    grw [show n < L * (r + 1) from Nat.lt_mul_div_succ n L_pos, show r + 1 ≤ 2 * r by omega]
    lia
  -- Four corners, each with a datum and `n` bits, have at most `2 ^ (16 n + 4)` families of inputs.
  have n_pos : 0 < n := (Nat.mul_pos L_pos large.pos).trans_le le_n
  have inputs : card (Fin 4 → Option D × Fin (2 ^ n)) ≤ 2 ^ (20 * n) := by
    simp only [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    log_bound
  -- Inputs and modulus have `O(r)` bits, so crossings can be removed.
  have bits : 20 * n + b ≤ (20 + C) * (2 * L) * r := by grw [hb, mul_assoc, ← n_le, add_mul]
  have crossing : HasThinApproximation (P ^ 3 * r) r (20 * n) b := crossings _ _ _ (by lia) bits
  -- There are at most `r ^ 2` digits. The potential is at most `P ^ 3 n`, so `2 L` removals
  -- suffice.
  have digits := calc b ≤ C * (2 * L) * r := by grw [hb, n_le, mul_assoc C]
    _ ≤ 2 ^ (r * 2) := by grw [large, pow_mul, ← r.lt_two_pow_self, sq]
  have low := calc potential m ≤ P ^ 3 * (2 * L * r) := by grw [potential_le few, n_le]
    _ < (P ^ 3 * r + r) * (2 * L) := by linarith [Nat.mul_pos L_pos large.pos]
  -- The removals cost at most `6 n` bits and the errors `80 n + 3`.
  have many : 3 * r * (2 * L) + (4 * (20 * n) + 3) ≤ 100 * n := by linarith
  exact networksAreSumsOfPlanarCounts_of_potential_lt hq wide inputs crossing digits narrow few low
    many T network

end PlaneNet


end

/- Original module New.Seed.VertexReduction.PatchReplacement -/
@[expose] public section

/-!
# Replacing patches by smaller plane graphs

This file is the middle part of a reduction step in step 1 (Seed): it applies the patch lemma, and
so the assumption `¬HasNonTreeFunctional K`, to the patches (bounded pieces) of a disc model
(`DiscModel`). Summing over the inside of a patch with `ℓ ≥ 1` ports gives an integer tensor `f` on
the ports, times `(-2) ^ (-q)`. It is a planar count on a grid with `M` vertices, and the aim is to
use only `ℓ`. A vertex of the new model has the *price* `h = 2 (16 t) ^ 4`. Take `b > h M`. By the
patch lemma `f = ∑ j < b, (-2) ^ j z j`, where each *digit* `z j` takes integer values and is a sum
of terms `g / (-2) ^ p` with planar counts `g` (`IsPlanarCount.exists_digits`). These are *main
terms*, with `ℓ` vertices and `p > 0`, and *error terms*, with `M` vertices and `p ≥ b - 1`. So the
new exponents `q' = q - j + p` and `χ' = h ℓ - (q - j)` add up to at least `h` for each vertex, as a
disc model requires.

Main result: `DiscModel.eventually_exists_rewrite`, at the end, for `VertexReduction.Main`. The
route: the entry of a patch is a network times a monomial (`PatchNetwork`); it is
rewritten to planar counts times terms (`IsPlanarCount.exists_isSumOfPlanarTerms`); their graphs are
put in place of the patches, and certificates of planarity serve as short new names of edges
(`FormsDiscs.exists_discModel`). This last stage comes first in the file. It does not use the
assumption, and `Diagonalization.NodeSurface` imports the file for it. In the last part of the file
`g` is no planar count but the exponent of the gain `2 ^ g` of `Patches`.
-/

open Finset Circuit AddMonoidAlgebra
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

open Weight

variable {A D : Type} {c e n m t h N V X Y M ℓ : ℕ}

/-! ## Naming the edges by certificates

After substitution the names of edges have `O(t ^ 4)` bits, but a disc model of size `16 t` allows
`16 t`. Certificates of planarity are short, and the lists still form discs with them as names. In
this section and the next a *label* is such a certificate, and `e + 1` is the number of legs. -/

/-- The dart of a letter, with the label in place of the name if the edge is inner. So labels of few
bits can serve as the names of the edges. -/
abbrev labelAsName {Λ A D L : Type} : Dart (Λ ⊕ A) × D × L → Dart (Λ ⊕ L) :=
  fun (d, _, l) => renameEdges (fun _ => l) d

/-- The certificate of planarity of an edge with numbers below `N`: a state (face, age) for each of
its two darts. It has `O(log N)` bits, as in proof labelling schemes for planarity. -/
abbrev EdgeCertificate (N : ℕ) := Bool → Fin N × Fin N

section
open VertexModel

open Classical in
/-- **Certification.** Certificates of planarity can serve as names of edges. Let the sites of `𝒮`
have degree at most four and form discs (`FormsDiscs`). Let `N` exceed the number of legs plus four
times the number of sites of any configuration. Label the inner edges by certificates of planarity
with numbers below `N` (`EdgeCertificate`).
There is a test `Valid` of labelled sites such that those that pass form discs even if each inner
edge is renamed to its label (`labelAsName`), and have the partition function of `𝒮`. -/
theorem FormsDiscs.exists_certified [NeZero N]
    {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} (discs : FormsDiscs 𝒮.darts)
    (small : ∀ x m, 𝒮.IsConfiguration x m → 4 * m.card + e + 1 < N)
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) {R : Type} [CommRing R] (entry : 𝒮.Site → R) :
    ∃ Valid : 𝒮.LabelledSite (EdgeCertificate N) Unit → Prop,
      FormsDiscs (fun u : Subtype Valid => u.1.letters.1.map labelAsName) ∧
      ∀ x, (𝒮.labelled _ Unit).partitionFunction (fun u => if Valid u then entry u.site else 0)
        (labelledLegs x) = 𝒮.partitionFunction entry x := by
  -- The test is that of planarity, with the states read off the labels.
  let read (d : Dart (EdgeCertificate N)) : ℕ × ℕ := (d.1 d.2).map (↑) (↑)
  let Valid (u : 𝒮.LabelledSite (EdgeCertificate N) Unit) :=
    PassesPlanarityTest read (u.letters.1.map labelAsName)
  refine ⟨Valid, formsDiscs_of_passes Subtype.prop, fun x => ?_⟩
  -- A configuration `K` is a disc, so certificates `w K` pass at its vertices, and no others do.
  let Passes (K : Finset 𝒮.Site) (w : A → EdgeCertificate N) :=
    ∀ m ∈ K.1.map 𝒮.darts, PassesPlanarityTest (read ∘ Prod.map w id) m
  have certified (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : ∃ w, ∀ w', Passes K w' ↔
      AgreeOn (dartsOf (K.1.map 𝒮.darts)) (certifiedState (read ∘ Prod.map w' id))
        (certifiedState (read ∘ Prod.map w id)) := by
    -- The states have times below `N`, so they can be written as labels `w`.
    obtain ⟨c, le, passes⟩ := discs.exists_passes_iff hK.closesInside
    have lt (d) : time (c d) < N := by
      grw [le, card_dartsOf_le (by simpa [darts]), small _ _ hK]
    let w (a) : EdgeCertificate N := fun b =>
      (⟨(c (a, b)).1, by grind⟩, ⟨(c (a, b)).2, by grind⟩)
    exact ⟨w, fun _ => passes _⟩
  choose! w passes using certified
  have valid_iff {K : Finset 𝒮.Site} (y : K → Unit) (w) :
      (∀ u ∈ univ.map (labelling deg y w), Valid u) ↔ Passes K w := by
    have renamed (s : K) : (labelling deg y w s).letters.1.map labelAsName =
        (𝒮.darts s).map (renameEdges w) := by simp [labelling, ShortList.map, darts]
    simp only [forall_mem_map, mem_univ, forall_const, Valid, renamed, passes_map, Passes,
      Multiset.forall_mem_map_iff]
    exact Subtype.forall
  have unique (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) (y' : K → Unit) (w')
      (valid : ∀ u ∈ univ.map (labelling deg y' w'), Valid u) :
      labelling deg y' w' = labelling deg default (w K) := by
    -- The states agree on both darts of each edge `a` of `K`, and they determine its label.
    refine labelling_congr deg _ fun s a b mem => funext fun b' => ?_
    have states : read (w' a, b') = read (w K a, b') :=
      (passes K hK w').1 ((valid_iff ..).1 valid) (.inr a, b) (by simpa using ⟨s, s.2, mem⟩) b'
    exact Fin.val_injective.prodMap Fin.val_injective states
  -- Adding these labels is a bijection onto the valid configurations, which keeps the products.
  have bij := discs.formsMaps.bijOn_labelling deg (Θ := (∀ u ∈ ·, Valid u))
    (fun K hK => (valid_iff ..).2 ((passes K hK _).2 fun _ _ _ => rfl)) unique
  calc _ = ∑ J : Finset _ with (𝒮.labelled _ Unit).IsConfiguration (labelledLegs x) J.1 ∧
          ∀ u ∈ J, Valid u, ∏ u ∈ J, entry u.site := by
        simp only [partitionFunction, prod_ite_zero, ← sum_filter, filter_filter]
    _ = 𝒮.partitionFunction entry x := .symm <| bij.sum_filter_eq fun K _ => by
        rw [prod_map, ← prod_coe_sort K]
        rfl

/-- A site with labels in `L` on its darts is a site together with a list of at most four labels. -/
theorem card_labelledSite_le {L : Type} [Fintype L] (𝒮 : VertexModel (Fin (e + 1) ⊕ A) D) :
    card (𝒮.LabelledSite L Unit) ≤ card 𝒮.Site * (card L + 1) ^ 4 :=
  calc _ ≤ card (𝒮.Site × ShortList L) :=
        Fintype.card_le_of_injective (fun u => (u.site, u.letters.map (·.2.2))) fun _ _ eq =>
          LabelledSite.eq_of_labels_eq (congrArg Prod.fst eq) rfl (congrArg Prod.snd eq)
    _ ≤ _ := by grw [Fintype.card_prod, card_subtype_length_le]

/-- **Short names.** A vertex model on small discs is a disc model, however long the names of its
edges are, if the data have room for them. Let the sites of `𝒮` have degree at most four and form
discs, and let `N` exceed the number of legs plus four times the number of sites of any
configuration. There are `N ^ 4` certificates of planarity (`EdgeCertificate N`). Let the size `t`
have room for them as names of edges (`names`), for the triples (old name or none, datum,
certificate) as data (`data`), and for the sites with up to four certificates (`sites`). Let the
entry of `s` be `a s = 0` or `1` times a term whose exponents `σ s` are as in a `DiscModel`, and let
`bit` embed the bits in the data. Then the value of some disc model of size `t` is the partition
function of `𝒮`, for all bits on the legs. -/
theorem FormsDiscs.exists_discModel_of_card_le [NeZero N] [Fintype A] [Fintype D]
    {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} (discs : FormsDiscs 𝒮.darts)
    (small : ∀ x m, 𝒮.IsConfiguration x m → 4 * m.card + e + 1 < N)
    (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (names : e + 1 + N ^ 4 ≤ 2 ^ t)
    (data : (card A + 1) * (card D * N ^ 4) ≤ 2 ^ (t ^ 4 + 1))
    (sites : card 𝒮.Site * (N ^ 4 + 1) ^ 4 ≤ 2 ^ (t ^ 4 / 4))
    {a : 𝒮.Site → ℤ} (ha : ∀ s, a s ∈ ({0, 1} : Set ℤ)) {σ : 𝒮.Site → Exponent (c + 2)}
    (abs_le : ∀ s i, |σ s i| ≤ (2 ^ t : ℕ))
    (paid : ∀ s, (2 * t ^ 4 : ℕ) ≤ σ s 0 + σ s 1) (bit : Bool ↪ D) :
    ∃ 𝒟 : DiscModel e t c, ∀ x,
      𝒟.value x = 𝒮.partitionFunction (fun s => a s • term (σ s)) (bit ∘ x) := by
  -- Label the edges by the certificate. Write old names, data and labels as strings, bits as
  -- constant strings.
  classical
  let L := EdgeCertificate N
  have labels : card L = N ^ 4 := by simp [L, ← sq, ← pow_mul]
  let entry (s) := a s • term (σ s)
  obtain ⟨Valid, certified, value_eq⟩ := discs.exists_certified small deg entry
  let 𝒯 := 𝒮.labelled L Unit
  obtain ⟨write, bit_eq⟩ : ∃ write : Option A × D × L ↪ Bits (t ^ 4 + 1),
      ∀ b, write (none, bit b, Classical.arbitrary L) = constantString b := by
    obtain ⟨f⟩ : Nonempty (Option A × D × L ↪ Bits (t ^ 4 + 1)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [labels])
    -- Permute the strings so that the bits get their constant strings.
    let old (b) := f (none, bit b, Classical.arbitrary L)
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm _, ∀ b, π (old b) = constantString b :=
      Equiv.Perm.exists_extending_pair old _ (fun _ => by simp [old]) constantString.injective
    exact ⟨f.trans π.toEmbedding, hπ⟩
  -- The labels become the names, and the old names move into the data.
  let f := fun ((d, a) : Dart (Fin (e + 1) ⊕ A) × D × L) =>
    (labelAsName (d, a), write (d.1.getRight?, a))
  have injective : f.Injective := by
    rintro ⟨⟨_ | _, _⟩, _⟩ ⟨⟨_ | _, _⟩, _⟩ <;> simp +contextual [f, labelAsName]
  -- Keep the valid sites whose entry is not zero.
  let 𝒰 : VertexModel _ _ :=
    { Site := {s : 𝒯.Site // Valid s ∧ a s.site = 1}
      lettersAt s := (𝒯.lettersAt s).map f }
  let 𝒟 : DiscModel e t c :=
    { Name := L, vertexModel := 𝒰
      card_edge := by rwa [labels]
      card_site := by grw [Fintype.card_subtype_le, card_labelledSite_le, labels, sites]
      formsDiscs := certified.comp (.map id fun _ => And.left) fun _ => List.map_map
      length_le s := by simpa [𝒰, 𝒯] using s.1.letters.length_le
      exponent s := σ s.1.site
      abs_le _ := abs_le _
      cost_le _ := mod_cast paid _ }
  -- The sites that are kept keep their entry, and those that are dropped have the entry zero.
  let entry' (u : 𝒯.Site) := if Valid u then entry u.site else 0
  have same (s : 𝒰.Site) : 𝒟.table s = entry' s.1 := by simp [𝒟, entry', entry, s.2]
  have kept (u) (ne : entry' u ≠ 0) : Valid u ∧ a u.site = 1 :=
    (ite_ne_right_iff.1 ne).imp_right fun ne => (ha _).resolve_left (left_ne_zero_of_smul ne)
  refine ⟨𝒟, fun x => ?_⟩
  calc 𝒟.value x
    _ = 𝒯.partitionFunction entry' (labelledLegs (bit ∘ x)) :=
        -- The letters of `𝒰` are those of `𝒯` renamed by `f`, which commutes with flips.
        discs.formsMaps.labelled.partitionFunction_eq_of_injective Subtype.val injective
          (comm := fun _ => rfl) (legs := by simp [f, labelAsName, labelledLegs, bit_eq])
          (letters := fun _ => rfl) Subtype.val_injective same
          (dropped := fun _ _ u _ ne => ⟨⟨u, kept u ne⟩, rfl⟩)
    _ = 𝒮.partitionFunction entry (bit ∘ x) := value_eq _

end

/-! ## Sums of planar terms as disc models

The bounds are crude ones, met by both uses: the patches below and the circuits of
`Diagonalization.NodeSurface`. A site of size `16 t` has the price `2 (16 t) ^ 4`. In bits, that is,
as exponents of `2`:

* `t` for the vertices of a planar count, and `15 t` for an exponent of a term;
* `2 t + 7` for the darts of a disc: `4 · 2 ^ t` new ones for each of `2 ^ (t + 1)` old ones;
* `8 t + 28 < 16 t` for a certificate, which has four numbers below `2 ^ (2 t + 7)`;
* `3 t ^ 4` for a datum: `t ^ 4 + 1` bits and the cluster labels of the two ends;
* `121 t ^ 4` for the planar counts: `t ^ 4` for the patch, `15 t` for the digit and `100 t ^ 4 + 4`
  for the summand in it;
* `(16 t) ^ 4 / 4 = 16384 t ^ 4` for the new sites: a vertex of a planar count with four data and
  four certificates. -/

section Contractions
variable [Fintype D]

open Classical in
/-- Exponents can be shared out among the vertices `u` of a graph so that each vertex is paid for.
Let there be a vertex, and let the first two entries of `τ` add up to at least `h` for each vertex.
Then `τ` is a sum of vectors `σ u` whose first two entries add up to at least `h`, and a bound `Y`
for the entries at most doubles. -/
theorem Exponent.exists_sum_eq {U : Type} [Fintype U] [Nonempty U] {τ : Exponent (c + 2)}
    (paid : h * card U ≤ τ 0 + τ 1) (bounded : ∀ i, |τ i| ≤ Y) :
    ∃ σ : U → Exponent (c + 2), ∑ u, σ u = τ ∧ ∀ u, (∀ i, |σ u i| ≤ 2 * Y) ∧ h ≤ σ u 0 + σ u 1 := by
  -- Each vertex gets `h` in the second entry, and one vertex `u₀` the rest as well.
  let u₀ := Classical.arbitrary U
  refine ⟨fun u => Pi.single 1 ↑h + if u = u₀ then τ - Pi.single 1 (card U * h : ℤ) else 0, ?_,
    fun u => ?_⟩
  · simp [sum_add_distrib, ← Pi.single_smul']
  · have one : h ≤ h * card U := Nat.le_mul_of_pos_right h Fintype.card_pos
    simp only [Pi.add_apply, ite_apply, Pi.sub_apply, Pi.zero_apply]
    grind [bounded 0, bounded 1, show (0 : Fin (c + 2)) ≠ 1 from Fin.zero_ne_one]

variable (h N V Y) in
/-- The tensor `F`, whose entries `F δ` are Laurent polynomials that depend on `ℓ` data `δ`, can be
drawn by small plane graphs: it is a sum of at most `2 ^ N` *planar terms*, planar counts `g`
(`IsPlanarCount`) with at most `V` vertices times terms (`term`). The first two exponents of the
term add up to at least the *price* `h` for each vertex of `g`, and all exponents are at most `Y`
in absolute value.
For example, a 0–1 table on at most four data times `-X₀ X₁ / 2` is one planar term for `h = 2`,
with a single vertex. -/
def IsSumOfPlanarTerms (F : (Fin ℓ → D) → Weight (c + 2)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : J → (Fin ℓ → D) → ℤ) (τ : J → Exponent (c + 2)),
    card J ≤ 2 ^ N ∧
      (∀ ν, ∃ i ≤ V, IsPlanarCount i ℓ (g ν) ∧ h * i ≤ τ ν 0 + τ ν 1 ∧ ∀ j, |τ ν j| ≤ Y) ∧
      ∀ δ, F δ = ∑ ν, g ν δ • term (τ ν)

open VertexModel in
/-- **Drawing.** Vertices whose tensors are sums of planar terms can be replaced by plane graphs.
Let all graphs glued from at most `2 ^ t ^ 4` lists of half-edges `shape p` be discs, and let `F`
give an entry to each shape with data on its edges. Let the tensor at each shape be a sum of at most
`2 ^ (120 t ^ 4)` planar counts with at most `2 ^ t` vertices, times terms that pay the price
`2 (16 t) ^ 4` for each vertex and have exponents at most `2 ^ (15 t)` in absolute value
(`IsSumOfPlanarTerms`). Let
`bit` embed the bits in the data. Let `t ≥ 8`, and let there be at most `2 ^ (3 t ^ 4)` data and
`2 ^ t` names of edges, legs included. Then the value of some disc model `𝒟` of size `16 t` is the
partition function for `F`, for all bits on the legs. -/
theorem FormsDiscs.exists_discModel [Fintype A] (ht : 8 ≤ t) (hD : card D ≤ 2 ^ (3 * t ^ 4))
    {H : Type} [Fintype H] {shape : H → List (Dart (Fin (e + 1) ⊕ A))} (discs : FormsDiscs shape)
    {F : (ofShapes D shape).Site → Weight (c + 2)}
    (draws : ∀ p, IsSumOfPlanarTerms (2 * (16 * t) ^ 4) (120 * t ^ 4) (2 ^ t) (2 ^ (15 * t))
      (F ⟨p, ·⟩))
    (shapes : card H ≤ 2 ^ t ^ 4) (edges : e + 1 + card A ≤ 2 ^ t) (bit : Bool ↪ D) :
    ∃ 𝒟 : DiscModel e (16 * t) c, ∀ x,
      𝒟.value x = (ofShapes D shape).partitionFunction F (bit ∘ x) := by
  -- The tensor at `p` has summands indexed by `T p`. Put the graph `Γ ν` of each summand in place
  -- of a copy of its shape. In the resulting model `𝒮` a new name is an edge of a graph, and a site
  -- is a vertex of a graph with up to four data. It remains to see that `𝒮` is small.
  classical
  have := Nonempty.intro (bit true)
  choose T _ g τ (summands : ∀ p, card (T p) ≤ 2 ^ (120 * t ^ 4)) drawn sum_eq using draws
  choose i i_le counts cost bounded using fun ν : Sigma T => drawn ν.1 ν.2
  choose Γ table vertices_le mem count_eq using counts
  have paid (ν) : (2 * (16 * t) ^ 4 : ℕ) * card (Γ ν).Vertex ≤ τ ν.1 ν.2 0 + τ ν.1 ν.2 1 := by
    grw [vertices_le, cost]
  have card_le (ν) : card (Γ ν).Vertex ≤ 2 ^ t := (vertices_le ν).trans (i_le ν)
  have terms : card (Sigma T) ≤ 2 ^ (121 * t ^ 4) :=
    (Fintype.card_sigma_le summands).trans (by log_bound)
  -- Share out the exponents among the vertices, of which there is at least one.
  choose σ total abs_le shares using fun ν => Exponent.exists_sum_eq (paid ν) (bounded ν)
  have room : 2 * 2 ^ (15 * t) ≤ 2 ^ (16 * t) := by log_bound
  let weighted (ν v l) := table ν v l • term (σ ν v)
  have value (ν : Sigma T) (δ) :
      (Γ ν).signature (weighted ν) δ = g ν.1 ν.2 δ • term (τ ν.1 ν.2) := by
    rw [PlaneGraph.signature_smul, prod_term, total, count_eq]
  have copies : FormsDiscs fun ν : Sigma T => shape ν.1 := discs.comp _ fun _ => rfl
  let 𝒮 := ofShapes D (PlaneNet.substitute Γ)
  let entry (s : 𝒮.Site) := weighted s.1.1 s.1.2 (.ofFn s.2)
  have plane : FormsDiscs 𝒮.darts := (copies.substitute Γ).ofShapes
  have legs : e + 1 ≤ 2 ^ t := le_of_add_le_left edges
  have old_names : card A ≤ 2 ^ t := le_of_add_le_right edges
  have short : t ≤ t ^ 4 := Nat.le_self_pow four_ne_zero t
  -- A disc repeats no old dart, so it has fewer than `N` darts and outer ends.
  let N := 2 ^ (2 * t + 7)
  have old : card (Dart (Fin (e + 1) ⊕ A)) ≤ 2 ^ (t + 1) := by simpa [pow_succ]
  have few (x m) (hm : 𝒮.IsConfiguration x m) : 4 * m.card + (e + 1) + 1 ≤ N := by
    have closes : ClosesInside ((m.map (·.1)).map (PlaneNet.substitute Γ)) := by
      simpa [𝒮] using hm.closesInside
    grw [← m.card_map (·.1), copies.card_le_of_substitute Γ card_le closes]
    log_bound
  -- A certificate has `4 (2 t + 7) < 16 t` bits, so the size `16 t` has room for names, data and
  -- sites.
  have names : e + 1 + N ^ 4 ≤ 2 ^ (16 * t) := by log_bound
  have card_edge (ν) : card (Γ ν).Edge ≤ 2 * 2 ^ t := by grw [(Γ ν).card_edge_le, card_le]
  have data : (card (A ⊕ Σ ν, (Γ ν).Edge) + 1) * (card D * N ^ 4) ≤ 2 ^ ((16 * t) ^ 4 + 1) := by
    grw [Fintype.card_sum, Fintype.card_sigma_le card_edge]
    log_bound
  have fillings (v) : card (Fin (PlaneNet.substitute Γ v).length → D) ≤ card D ^ 4 := by
    grw [Fintype.card_pi_const, List.length_map, PlaneGraph.length_le]
  have sites : card 𝒮.Site * (N ^ 4 + 1) ^ 4 ≤ 2 ^ ((16 * t) ^ 4 / 4) := by
    grw [Fintype.card_sigma_le fillings, Fintype.card_sigma_le card_le]
    log_bound
  have deg (s) : (𝒮.lettersAt s).length ≤ 4 := by simp [𝒮, PlaneGraph.length_le]
  obtain ⟨𝒟, value_eq⟩ : ∃ 𝒟 : DiscModel e (16 * t) c, ∀ x,
      𝒟.value x = 𝒮.partitionFunction entry (bit ∘ x) :=
    plane.exists_discModel_of_card_le few deg names data sites (fun _ => mem ..)
      (σ := fun s => σ s.1.1 s.1.2) (fun _ j => (abs_le _ _ j).trans (mod_cast room))
      (fun _ => shares _ _) bit
  refine ⟨𝒟, fun x => (value_eq x).trans ?_⟩
  simpa only [value, ← sum_eq] using discs.partitionFunction_substitute weighted (bit ∘ x)

/-! ## The coefficients of a sum of planar counts

Here `ℓ` is the degree of the vertex (the number of ports), `δ` is the family of data on its edges,
`g` is a planar count and `e` the exponent in a coefficient `(-2) ^ e`. Recall from
`VertexReduction.Weight` that `dyadic p τ` is the monomial with the exponents `τ` and the
coefficient `(-2) ^ (-p)`, that `term τ` is `dyadic (τ 0) τ`, and that `forget` puts the first
variable to `1`. The old exponents are `τ`, so the power `q` of the head is `τ 0`, and
`portTerm π τ` is the term `τ` with the price `π = h ℓ` of the ports in front. -/

/-- **Rewriting the entry of a patch.** Summing over the inside of a patch with `ℓ` ports gives a
planar count `f` times `portTerm (h ℓ) τ`, the term `τ` with a further exponent `π = h ℓ` in front.
The aim is to draw this at the price `h` for each vertex, although `π` pays for `ℓ` vertices only
and `f` has up to `M`. The result is a short sum `F` of planar terms (`IsSumOfPlanarTerms`) with two
more exponents in front, the new power `q'` of `-1 / 2` and the new credit `χ'`, which pay together.
Dropping both (`forget`) gives the product back. If only `q'` is dropped, the coefficients are
multiples of `2 ^ (χ' - π)` (`twoAdic`).

By `sums`, modulo `2 ^ b` each multiple of `f` is a sum of at most `2 ^ N` summands `(-2) ^ e g`,
where `g` is a planar count with at most `ℓ` vertices and `e < b`, or with at most `M` vertices and
`e ≤ 1`. By `hb` a denominator `2 ^ (b - 1)` pays for `M` vertices. There are `b` digits with at
most `2 ^ (N + 4)` summands each (`few`), and `Y`, `V` bound the new exponents and the vertices. -/
theorem IsPlanarCount.exists_isSumOfPlanarTerms {f : (Fin ℓ → D) → ℤ} {b N' : ℕ}
    (grid : IsPlanarCount M ℓ f) (sums : ∀ μ, IsSumOfPlanarCounts (2 ^ b) b N M ℓ (μ * f ·))
    (hb : h * M < b) (few : b * 2 ^ (N + 4) ≤ 2 ^ N') {τ : Exponent (c + 1)}
    (hτ : ∀ i, |τ i| ≤ X) (hY : X + b + h * ℓ ≤ Y) (hV : M + ℓ ≤ V) :
    ∃ F, IsSumOfPlanarTerms h N' V Y F ∧
      ∀ δ, forget (F δ) ∈ twoAdic ∧ forget (forget (F δ)) = f δ • portTerm (h * ℓ) τ := by
  -- Expand `f` into digits `z j`, and `(-2) ^ b z j` into summands `(-2) ^ e g`.
  obtain ⟨z, digits, f_eq⟩ := grid.exists_digits hb.pos sums
  choose J _ e g card_le kinds sum_eq using fun j : Fin b => digits j j.2
  -- The digit `j` has the denominator `(-2) ^ (τ 0 - j)`, which gives its credit. A summand has the
  -- further denominator `(-2) ^ (b - e)`.
  let credit (j : ℕ) : Exponent (c + 3) := vecCons (h * ℓ - (τ 0 - j)) (vecCons ↑(h * ℓ) τ)
  let σ (ν : Sigma J) : Exponent (c + 4) := vecCons (τ 0 - ν.1 + b - e ν.1 ν.2) (credit ν.1)
  -- Once `q'` is dropped, the summands for `j` add up to `(-2) ^ b z j` over
  -- `(-2) ^ (τ 0 - j + b)`.
  have total (δ) : forget (∑ ν : Sigma J, g ν.1 ν.2 δ • term (σ ν)) =
      ∑ j ∈ range b, z j δ • dyadic (τ 0 - j) (credit j) :=
    calc _ = ∑ j, (∑ ν, (-2) ^ e j ν * g j ν δ) • dyadic (τ 0 - j + b) (credit j) := by
          simp [σ, Fintype.sum_sigma, sum_smul, neg_two_pow_mul_smul_dyadic, -zsmul_eq_mul]
      _ = _ := by
          simp [← Int.modEq_zero_iff.1 (sum_eq _ δ), neg_two_pow_mul_smul_dyadic, sum_range,
            -zsmul_eq_mul]
  refine ⟨_, ⟨Sigma J, inferInstance, fun ν => g ν.1 ν.2, σ, ?_, ?_, fun _ => rfl⟩,
    fun δ => ⟨?_, ?_⟩⟩
  · grw [Fintype.card_sigma_le card_le, Fintype.card_fin, few]
  · -- The first two exponents add up to `h ℓ + (b - e)`, and all are small, as `j, e ≤ b`.
    rintro ⟨j, ν⟩
    have paid : σ ⟨j, ν⟩ 0 + σ ⟨j, ν⟩ 1 = h * ℓ + (b - e j ν) := by
      simp [σ, credit]
      ring
    have small (low : e j ν ≤ b) : ∀ i, |σ ⟨j, ν⟩ i| ≤ Y := by
      simp only [σ, credit, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
      grind [hτ 0]
    -- The ports pay for a main term, and `b - e` pays for an error term.
    obtain ⟨low, main⟩ | ⟨low, error⟩ := kinds j ν
    · exact ⟨ℓ, by lia, main, by lia, small low.le⟩
    · exact ⟨M, by lia, error, by lia, small (by lia)⟩
  · -- The digits are integers.
    rw [total]
    refine sum_mem fun j _ => zsmul_mem (S := Subring _) (Subring.subset_closure ?_) _
    exact ⟨credit j, by simp [credit]⟩
  · -- Without the credit the digits add up to `f`.
    rw [total, f_eq]
    simp [credit, sum_smul, neg_two_pow_mul_smul_dyadic, -zsmul_eq_mul]

end Contractions

/-! ## Rewriting the patches of a disc model

From here on the division into patches has the gain `2 ^ g`, `B` bounds the number of darts of a
patch, and labels are lists of names of clusters, that is, of vertices. Recall from `Patches` that
`Patch` is the type of patches, `Patch.ports` lists the darts that leave one, `EndLabels` holds the
labels of the two ends of an edge, and in `DiscModel.patchValue` a site is a patch with a datum and
end labels on each port. -/

open VertexModel

variable {g : ℕ} (𝒟 : DiscModel e t c)

local notation "B" => massBound g

open Classical in
/-- Labels and patches are numbered by few bits, so they fit into the data and the sites of the
rewritten model. Graphs are cut into patches by merging sets of vertices (clusters) `192 g` times;
the label of a vertex lists the name of its cluster after each merging (`VertexLabel`). For `c < t`
and `t ≥ 32` a name has at most `t ^ 3` bits, and a label has `192 g + 1` times as many. If
`32 (B + 1) (192 g + 1) ≤ t`, there are at most `2 ^ t ^ 4` pairs of labels for the ends of an edge
and at most `2 ^ t ^ 4` patches. -/
theorem DiscModel.card_endLabels_and_patch_le (hc : c < t)
    (large : 32 * (B + 1) * (192 * g + 1) ≤ t) :
    card (EndLabels 𝒟.VertexName g) ≤ 2 ^ t ^ 4 ∧ card (Patch g 𝒟.vertexName) ≤ 2 ^ t ^ 4 := by
  -- A name has four darts of `t + 2` bits and `c + 2` exponents of `t + 2` bits.
  let Λ := Fin (e + 1)
  let N := 𝒟.VertexName
  have ht : 32 ≤ t := by lia
  have darts : card (Dart (Λ ⊕ 𝒟.Name)) ≤ 2 ^ (t + 1) := by simpa [Λ, pow_succ] using 𝒟.card_edge
  have bits : (t + 2) * (t + 5) ≤ t ^ 3 := by nlinarith [Nat.mul_le_mul_right (t * t) ht]
  have values : 2 * 2 ^ t + 1 ≤ 2 ^ (t + 2) := by grind
  have exponents : c + 2 ≤ t + 1 := by lia
  have names : card N ≤ 2 ^ t ^ 3 := by
    grw [Fintype.card_prod, card_subtype_length_le, Fintype.card_coe, Exponent.card_Icc, exponents]
    log_bound
  let u := (192 * g + 1) * t ^ 3
  have room : 32 * (B + 1) * u ≤ t ^ 4 := by grw [← mul_assoc, large, ← pow_succ']
  have labels : card (VertexLabel N g) ≤ 2 ^ u := by
    rw [Fintype.card_pi_const]
    log_bound
  have ends : card (EndLabels N g) ≤ 2 ^ (2 * u) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    log_bound
  -- A member has a label and four darts with two labels each.
  have long : t + 2 ≤ u := by lia
  have members : card (LabelledVertex Λ 𝒟.Name N g) + 1 ≤ 2 ^ (32 * u) := by
    grw [Fintype.card_prod, card_subtype_length_le, Fintype.card_prod (Dart _)]
    log_bound
  -- A patch can be written as a list of at most `B` members.
  have short (P : Patch g 𝒟.vertexName) : P.vertices.toList.length ≤ B := by simpa using P.card_le
  refine ⟨by log_bound, ?_⟩
  calc _ ≤ card {l : List (LabelledVertex Λ 𝒟.Name N g) // l.length ≤ B} :=
        Fintype.card_le_of_injective (fun P => ⟨_, short P⟩) fun P P' same => Patch.ext <| by
          rw [← toList_toFinset P.vertices, Subtype.mk.inj same, toList_toFinset]
    _ ≤ _ := by
        grw [card_subtype_length_le, members]
        log_bound

variable (g) in
/-- **Redrawing the patches.** Suppose that no functional (a rank-like size of tensors over the ring
`𝓞 K`) breaks the four-point condition of tree metrics, so that the patch lemma holds. Fix the gain
`2 ^ g` of the division into patches. For large `t` take a disc model `𝒟` of size `t` with `c < t`
exponents besides the first two, and compute its value patch by patch, with a new exponent `π` in
front that is `2 (16 t) ^ 4` for each port (`patchValue`). There is a disc model `𝒟'` of size `16 t`
whose exponents are its power `q'` of `-1 / 2`, its credit `χ'`, then `π` and those of `𝒟`. Dropping
`q'` and `χ'` from its value (`forget`) gives that value of `𝒟`. If only `q'` is dropped, the
coefficients are multiples of `2 ^ (χ' - π)` (`twoAdic`). -/
theorem DiscModel.eventually_exists_rewrite {K : Type} [Field K] [NumberField K]
    (tree : ¬Tensor.HasNonTreeFunctional K) : ∀ᶠ t in Filter.atTop,
      ∀ {c e : ℕ} (𝒟 : DiscModel e t c), c < t → ∃ 𝒟' : DiscModel e (16 * t) (c + 3), ∀ x,
        forget (𝒟'.value x) ∈ twoAdic ∧
          forget (forget (𝒟'.value x)) = 𝒟.patchValue g (2 * (16 * t) ^ 4) x := by
  -- The number `M` bounds the vertices of a grid for a patch. The modulus will have `b = C t ^ 4`
  -- bits, the price of `M + 1` vertices.
  classical
  let M := (2 * (B + B ^ 2) + 1) ^ 2
  let C := 2 * 16 ^ 4 * (M + 1)
  filter_upwards [(Filter.tendsto_pow_atTop four_ne_zero).eventually
    (eventually_isSumOfPlanarCounts tree (B + B ^ 2) C),
    Filter.eventually_ge_atTop (32 * (B + 1) * (192 * g + 1))] with t splits large c e 𝒟 hc
  -- There are few labels and few patches.
  let n := t ^ 4
  have mass : 32 * (B + 1) ≤ t := by lia
  have short : t ≤ n := Nat.le_self_pow four_ne_zero t
  obtain ⟨ends, few⟩ : card (EndLabels 𝒟.VertexName g) ≤ 2 ^ n ∧
      card (Patch g 𝒟.vertexName) ≤ 2 ^ n := 𝒟.card_endLabels_and_patch_le hc large
  -- Data with labels have between `n` and `3 n` bits.
  let D := Bits (n + 1) × EndLabels 𝒟.VertexName g
  have wide : 2 ^ n ≤ card D :=
    .trans (by simp [pow_succ]) (Fintype.card_le_of_surjective _ Prod.fst_surjective)
  have data : card D ≤ 2 ^ (3 * n) := by
    grw [Fintype.card_prod, ends, Fintype.card_pi_const, Fintype.card_bool]
    log_bound
  -- A vertex has the price `h`. As `b = h (M + 1)`, it pays for a grid. It gives few terms.
  let h := 2 * (16 * t) ^ 4
  let b := C * n
  have pays : h * M < b := by grind
  have few_terms : b * 2 ^ (100 * n + 4) ≤ 2 ^ (120 * n) := by log_bound
  -- It suffices to rewrite the entry of each patch `P` to few planar terms. Draw these; both
  -- properties pass to sums of products. A bit is a constant string with a fixed label.
  let bit : Bool ↪ D := constantString.trans (.sectL _ (Classical.arbitrary _))
  let τ (P : Patch g 𝒟.vertexName) : Exponent (c + 2) := ∑ v ∈ P.vertices, (v.1 0).2
  let f (P : Patch g 𝒟.vertexName) (δ : _ → D) : ℤ := card (PatchConfiguration P δ)
  suffices ∀ P, ∃ F, IsSumOfPlanarTerms h (120 * n) (2 ^ t) (2 ^ (15 * t)) F ∧ ∀ δ,
      forget (F δ) ∈ twoAdic ∧
        forget (forget (F δ)) = f P δ • portTerm (h * P.ports.length) (τ P) by
    choose F drawn counted forget_eq using this
    obtain ⟨𝒟', value_eq⟩ : ∃ 𝒟' : DiscModel e (16 * t) (c + 3), ∀ x, 𝒟'.value x =
        (ofShapes D Patch.ports).partitionFunction (fun r => F r.1 r.2) (bit ∘ x) :=
      (formsDiscs_ports 𝒟.formsDiscs).exists_discModel (by omega) data drawn few 𝒟.card_edge bit
    refine ⟨𝒟', fun x => ?_⟩
    simp only [value_eq, patchValue, partitionFunction, map_sum, map_prod, forget_eq]
    exact ⟨sum_mem fun _ _ => prod_mem fun _ _ => counted _ _, rfl⟩
  intro P
  -- That entry is a monomial with the exponents `h ℓ, τ P` times a small network `f P`.
  let ℓ := P.ports.length
  have ports : 0 < ℓ := List.length_pos_iff.2 ((formsDiscs_ports 𝒟.formsDiscs).ne_nil P)
  have bounded (i) : |τ P i| ≤ (B * 2 ^ t : ℕ) := by
    simp only [τ, Finset.sum_apply]
    grw [abs_sum_le_sum_abs, Exponent.mem_Icc.1 (Subtype.prop _), sum_const, P.card_le]
    simp
  have network : IsSmallNetwork (B + B ^ 2) n ℓ (f P) := P.isSmallNetwork 𝒟.card_site ports
  -- It is a planar count on a grid. By the patch lemma, its multiples are sums of planar counts
  -- modulo `2 ^ b`.
  have grid : IsPlanarCount M ℓ (f P) := network.isPlanarCount wide
  have sums (μ) : IsSumOfPlanarCounts (2 ^ b) b (100 * n) M ℓ (μ * f P ·) :=
    splits D ⟨wide, data⟩ ℓ _ network b le_rfl μ
  -- The new exponents and the numbers of vertices are small.
  have few_ports : ℓ ≤ B := P.length_le
  have exponents : B * 2 ^ t + b + h * ℓ ≤ 2 ^ (15 * t) := by log_bound
  have vertices : M + ℓ ≤ 2 ^ t := by log_bound
  exact grid.exists_isSumOfPlanarTerms sums pays few_terms bounded exponents vertices

end PlaneNet

end

/- Original module New.Seed.VertexReduction.Truncation -/
@[expose] public section

/-!
# Truncation: dropping the tiny terms

This file is the last part of a reduction step in step 1 (Seed): after the pieces of the graphs are
replaced, the power of `1 / 2` is capped, and the error modulo one is bounded. A *weight* is a real
Laurent polynomial, and its *reading* (`Weight.read`) adds modulo one the coefficients at exponents
within given *caps*; norms are distances to the nearest integer. Take fewer than `V` copies of a
disc model (`DiscModel`) of size `t ≥ 2`, and put `n = t ^ 4`. An entry has the coefficient
`(-2) ^ (-q)` and the first exponents `q, χ`, with `q + χ ≥ 2 n`.

Main result (`DiscModel.norm_valueModOne_sub_le`, for `VertexReduction.Main`): if `χ` has the cap
`n V`, the same cap on `q` changes the reading by at most `2 ^ (-V - 1)`. Idea: a product of `k`
entries that is dropped has `χ ≤ n V < q`, so `q > n k` too. Its coefficient is then far below
`δ ^ k / 8 ^ V` for `δ = 2 ^ (-n / 4)`. With `1 / δ` sites, `δ ^ k` sums to at most `4` over the
sets of sites of one copy (`sum_pow_card_le`).
-/

open Finset Circuit
open Fintype (card piFinset)
open Matrix (vecCons vecTail)

namespace PlaneNet

open Weight

variable {I e c t V : ℕ}

/-- **Sum over all subsets.** Let `S` have at most `N` elements. The sum of `N ^ (-#K)` over all
subsets `K` of `S` is at most `4`. It is used for the set of sites, with `N = 2 ^ (t ^ 4 / 4)`. -/
theorem sum_pow_card_le {S : Type} [Fintype S] {N : ℕ} (h : card S ≤ N) :
    ∑ K : Finset S, (N : ℝ)⁻¹ ^ #K ≤ 4 :=
  calc _ = ((N : ℝ)⁻¹ + 1) ^ card S := by simp [← Fintype.sum_pow_mul_eq_add_pow]
    _ ≤ 4 := by
        grw [h, add_comm, Real.one_add_inv_pow_le_exp, Real.exp_one_lt_three]
        · norm_num
        · simp

/-- **Truncation.** Let `𝒟` have a size `t ≥ 2`, and take `I < V` copies, with the bits `x i` on the
legs of the copy `i`. Read the product of their values modulo one (`read`) with the caps `t ^ 4 V`
on the credit `χ` and `cap` on the `c` further exponents, in two ways: with the cap `t ^ 4 V` on the
power `q` of `-1 / 2` too (`valueModOne`), and with no cap on `q`, its variable put to `1`
(`forget`). The difference is within `2 ^ (-V - 1)` of an integer. -/
theorem DiscModel.norm_valueModOne_sub_le (𝒟 : DiscModel e t c) (ht : 2 ≤ t)
    (copies : I < V) (cap : Fin c → ℕ) (x : Fin I → _) :
    ‖𝒟.valueModOne cap V x - read (vecCons (t ^ 4 * V) cap) (forget (∏ i, 𝒟.value (x i)))‖ ≤
      (2 ^ (V + 1))⁻¹ := by
  -- The product has a term for each family `K` of configurations, with the exponents `τ K`.
  classical
  let τ (K : Fin I → _) := ∑ s ∈ univ.sigma K, 𝒟.exponent s.2
  let n := t ^ 4
  let cap' := vecCons (n * V) cap
  -- The cap changes the reading of a family of `k` sites by at most `2 ^ (-m)`, where
  -- `m = n k / 4 + 2 I + V + 1`.
  let δ : ℝ := (2 ^ (n / 4) : ℕ)⁻¹
  let ε : ℝ := (2 ^ (2 * I + (V + 1)))⁻¹
  have tiny (K) : ‖read (vecCons (n * V) cap') (term (τ K)) - read cap' (forget (term (τ K)))‖ ≤
      (∏ i, δ ^ #(K i)) * ε := by
    rw [forget_dyadic]
    by_cases! kept : (∀ i, vecTail (τ K) i ≤ cap' i) → τ K 0 ≤ ↑(n * V)
    · rw [read_cons_dyadic kept, sub_self, norm_zero]
      positivity
    -- A term that is dropped has `χ ≤ n V < q`. As `2 n k ≤ q + χ`, also `n k < q`.
    obtain ⟨within, high⟩ := kept
    let k := #(univ.sigma K)
    have credit : τ K 1 ≤ ↑(n * V) := within 0
    have sites : 2 * n * k ≤ τ K 0 + τ K 1 := mod_cast 𝒟.mul_card_le_sum_exponent ..
    let m := n / 4 * k + (2 * I + (V + 1))
    have room : m ≤ τ K 0 := by
      have few : 4 * (n / 4 * k) ≤ n * k := by grw [← mul_assoc, Nat.mul_div_le]
      have wide : 2 ^ 4 * V ≤ n * V := by grw [ht]
      lia
    calc _ ≤ ‖(((-2) ^ (-τ K 0) : ℝ) : UnitAddCircle)‖ := by
          simp only [read_dyadic]
          split_ifs <;> simp
      _ ≤ (2 ^ τ K 0)⁻¹ := QuotientAddGroup.norm_mk_le_norm.trans_eq (by simp)
      _ ≤ (2 ^ m)⁻¹ := by
          grw [← room, zpow_natCast]
          exact one_le_two
      _ = _ := by simp [δ, ε, m, k, pow_add, pow_mul, mul_comm, prod_pow_eq_pow_sum]
  -- The sum over all families is a product over the copies. Bound each factor by `4`.
  calc _ ≤ ∑ K ∈ piFinset (𝒟.configurations <| x ·), (∏ i, δ ^ #(K i)) * ε := by
        simp only [valueModOne, 𝒟.prod_value, map_sum, ← sum_sub_distrib]
        exact norm_sum_le_of_le _ fun K _ => tiny K
    _ = (∏ i, ∑ K ∈ 𝒟.configurations (x i), δ ^ #K) * ε := by rw [← sum_mul, prod_univ_sum]
    _ ≤ (∏ _ : Fin I, 4) * ε := by
        gcongr
        grw [subset_univ (𝒟.configurations _), sum_pow_card_le 𝒟.card_site]
    _ = _ := by norm_num [ε, pow_add, pow_mul, field]

end PlaneNet

end

/- Original module New.Seed.VertexReduction.Main -/
@[expose] public section

/-!
# One reduction step: dividing the number of vertices by a constant

This is the main file of `VertexReduction`, the half of step 1 (Seed) that draws the consequence of
the assumption to be refuted. A *functional* is a rank-like size of tensors over `𝓞 K`,
the integers of a number field; it takes the value `m ^ d` on an `m × m` identity matrix between two
points, for a distance `d`. The assumption `¬HasNonTreeFunctional K` is that all these distances
have `d₀₂ + d₁₃ ≤ max (d₀₁ + d₂₃) (d₀₃ + d₁₂)`, as in a tree.

`ReducesVertices g₀ t₀ t` says: for each `V`, copies of a disc model (`DiscModel`, a weighted count
of plane graphs) of size `t₀`, with only two exponents and fewer than `V / 4` legs in all,
counted up to `g₀ V` vertices, have within `2 ^ (-V)` modulo one the value of copies of a model of
size `t`, counted up to `V` vertices. The size is the bit length of names of edges. Main result
(`eventually_reducesVertices_mul`): under the assumption this implies
`ReducesVertices (g₀ g) t₀ (16 t)`, for each `g ≥ 2` and large `t`.
`New.Seed.Main` iterates this from the trivial case `g₀ = 1`, `t₀ = t`. Here
`g` is the factor of the reduction and `G = 2 ^ r` the gain of the division into patches. Idea:
graphs have at most `g V` vertices and `V / 4` legs. Cut them into bounded *patches* with at most
`8 g V / G + V / 4 ≤ V / 2` *ports* (half-edges that leave a patch, legs included), for a *gain*
`G ≥ 32 g`, and redraw these (`PatchReplacement`). Three new exponents get the same cap. That on the
ports drops nothing (`DiscModel.read_patchValue_eq`), that on the new credit drops integers
(`read_cons_of_mem_twoAdic`), and that on the new power of `1 / 2` drops tiny terms (`Truncation`).
-/

open Finset Circuit
open Matrix (vecCons)

namespace PlaneNet

open Weight Tensor VertexModel

variable {I e c t g V : ℕ}

/-- **The cap on the ports drops nothing.** Take `I` copies of `𝒟`, of size `t > 0`, with at most
`V / 4` legs in all, and their value with `g V` sites.
Cut the graphs into patches with a gain `2 ^ r ≥ 32 g`, so that a
graph with `i` vertices has at most `8 i / 2 ^ r` half-edges that lead to another patch (`Patches`
writes `g` for `r`). These and the legs are the *ports*, at most `V / 2` in all. So if each adds
`2 n` to a new first exponent (`patchValue`), the cap `n V` on it does not change the reading. -/
theorem DiscModel.read_patchValue_eq {r n : ℕ} (𝒟 : DiscModel e t c) (ht : 0 < t)
    (gain : 32 * g ≤ 2 ^ r) (legs : 4 * (I * (e + 1)) ≤ V) (cap) (x : Fin I → _) :
    read (vecCons (n * V) (caps t (g * V) cap)) (∏ i, 𝒟.patchValue r (2 * n) (x i)) =
      𝒟.valueModOne cap (g * V) x := by
  classical
  -- A configuration `K` of the copy `i` has `cut i K` ports.
  choose cut (cut_le : ∀ i, ∀ K ∈ 𝒟.configurations (x i),
    2 ^ r * cut i K ≤ 8 * #K + 2 ^ r * (e + 1)) divided using
    fun i => 𝒟.exists_patchValue_eq r (2 * n) (x i)
  -- Multiply out: each family `K` of configurations gives one term, as in the product of values.
  have expand : ∏ i, 𝒟.patchValue r (2 * n) (x i) =
      ∑ K ∈ Fintype.piFinset (𝒟.configurations <| x ·),
        portTerm (2 * n * ∑ i, cut i (K i)) (∑ s ∈ univ.sigma K, 𝒟.exponent s.2) := by
    simp only [divided, prod_univ_sum, prod_portTerm, sum_sigma', ← mul_sum]
  rw [expand, valueModOne, 𝒟.prod_value, map_sum, map_sum]
  refine sum_congr rfl fun K hK => ?_
  -- The readings of the two terms of `K` agree if the new exponent `2 n ℓ` is within its cap
  -- whenever the old exponents are `within` theirs.
  set ℓ := ∑ i, cut i (K i)
  refine read_cons_dyadic fun within => Int.ofNat_le.2 (?_ : 2 * n * ℓ ≤ n * V)
  -- Then the family has few sites, and sites and legs give at most `V / 4` ports each.
  have few_sites : #(univ.sigma K) ≤ g * V := 𝒟.card_le_of_le_caps ht within
  have ports := calc 2 ^ r * (4 * ℓ)
    _ ≤ 4 * ∑ i, (8 * #(K i) + 2 ^ r * (e + 1)) := by
        grw [← sum_le_sum fun i _ => cut_le i _ (Fintype.mem_piFinset.1 hK i), ← mul_sum,
          mul_left_comm]
    _ = 32 * #(univ.sigma K) + 2 ^ r * (4 * (I * (e + 1))) := by
        simp [sum_add_distrib, ← mul_sum]
        ring
    _ ≤ 2 ^ r * (V + V) := by grw [few_sites, ← mul_assoc 32, gain, legs, mul_add]
  have few_ports : 4 * ℓ ≤ V + V := le_of_mul_le_mul_left ports r.two_pow_pos
  linarith [Nat.mul_le_mul_left n few_ports]

/-- **Reduction step.** Suppose that no functional over `𝓞 K` breaks the four-point condition of
tree metrics, and let `g ≥ 2`. For all large `t`, `ReducesVertices g₀ t₀ t` implies
`ReducesVertices (g₀ g) t₀ (16 t)`. The hypothesis says: for each `V` there are caps on fewer than
`t` further exponents such that for any copies of a disc model of size `t₀` with only two exponents,
and with fewer than `V / 4` legs in all, the value with `g₀ V` sites is, modulo one, within
`2 ^ (-V)` of the value with `V` sites of copies of a model of size `t`, for all bits on the legs.
The factor `16` is room for old names, data and labels in the new data (`DiscModel`). -/
theorem eventually_reducesVertices_mul {K : Type} [Field K] [NumberField K]
    (h : ¬HasNonTreeFunctional K) (hg : 2 ≤ g) : ∀ᶠ t in Filter.atTop, ∀ {g₀ t₀ : ℕ},
      ReducesVertices g₀ t₀ t → ReducesVertices (g₀ * g) t₀ (16 * t) := by
  -- The tolerance does not grow. Apply the hypothesis with `g V` in place of `V`; as `g V ≥ V + 1`,
  -- the old error is at most `2 ^ (-V - 1)`, and so is the new one.
  -- Divide into patches with a gain of at least `32 g`, and redraw these.
  filter_upwards [DiscModel.eventually_exists_rewrite (32 * g) h] with t rewrite g₀ t₀ old V
  obtain ⟨c, hc, cap, old⟩ := old (g * V)
  -- The three new exponents have the same cap `a`.
  let a := (16 * t) ^ 4 * V
  let cap' := vecCons a (DiscModel.caps t (g * V) cap)
  refine ⟨c + 3, by omega, cap', fun I e 𝒟₀ legs => ?_⟩
  have fewer : V < g * V := lt_mul_of_one_lt_left legs.pos hg
  obtain ⟨𝒟, near⟩ := old I 𝒟₀ (by omega)
  obtain ⟨𝒟', redrawn⟩ := rewrite 𝒟 hc
  refine ⟨𝒟', fun x => ?_⟩
  -- The cap on the credit drops integers, and the cap on the ports drops nothing.
  have same := calc read (vecCons a cap') (forget (∏ i, 𝒟'.value (x i)))
    _ = read cap' (forget (forget (∏ i, 𝒟'.value (x i)))) :=
        read_cons_of_mem_twoAdic (cap := cap') (by simp [prod_mem, redrawn])
    _ = read cap' (∏ i, 𝒟.patchValue (32 * g) (2 * (16 * t) ^ 4) (x i)) := by
        simp only [map_prod, redrawn]
    _ = 𝒟.valueModOne cap (g * V) x :=
        𝒟.read_patchValue_eq (by omega) Nat.lt_two_pow_self.le legs.le cap x
  -- The cap on the power of `1 / 2` drops at most `ε`.
  let ε : ℝ := (2 ^ (V + 1))⁻¹
  have new_error : ‖𝒟'.valueModOne cap' V x - 𝒟.valueModOne cap (g * V) x‖ ≤ ε := by
    rw [← same]
    exact 𝒟'.norm_valueModOne_sub_le (by omega) (by nlinarith only [legs]) cap' x
  -- The old model is used with more sites, which halves its error bound.
  have old_error : ‖𝒟.valueModOne cap (g * V) x - 𝒟₀.valueModOne ![] (g₀ * g * V) x‖ ≤ ε := by
    rw [mul_assoc]
    exact (near x).trans (inv_pow_le_inv_pow_of_le one_le_two fewer)
  calc _ ≤ ε + ε := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add new_error old_error)
    _ = (2 ^ V)⁻¹ := by ring

end PlaneNet

end

/- Original module Lib.Growth.Exponential -/
@[expose] public section

/-!
# The exponential of a scale

This file makes the rules for growth scales apply to multiplicative heights, norms and indices, that
is, to quantities whose logarithm is bounded by a scale. A scale `σ` (`GrowthScale`) has dimensions
`σ.dim s`, which bound exponents, and sizes `σ s`; going from the level `s` to `s + 1` allows
doubling a dimension and raising a size to the power of a dimension. Two scales are made from `σ`:
* `σ.exp b` has dimension `σ s` and size `b ^ σ s`, for a base `b ≥ 2`;
* `σ.expSameDim` has the size `2 ^ σ s`, but keeps the dimension `σ.dim s`.

So the rules for numbers at most `2 ^ σ s` are the usual rules, read in `σ.exp 2`. For example,
`GrowthScale.mul_le` on `σ.exp 2` says that a product of two numbers, each at most `2 ^ σ s`, is
at most `2 ^ σ (s + 1)`. With the base `X + 2` the sizes are polynomial in the natural number `X`.
The scale `σ.polySameDim X` (`Lib.Growth.Scale`) also has sizes polynomial in `X`, but allows
exponents only up to `σ.dim s`. These scales are used, for example, in the bounds for Shimura
varieties and in the effective Shafarevich theorems.
-/

namespace GrowthScale

section Scales

variable (σ : GrowthScale) (s : ℕ)

/-- The scale with sizes `b ^ σ s` and dimensions `σ s`, for a base `b ≥ 2`. The base `2` bounds
the numbers whose binary logarithm is at most `σ s`, and lets them be raised to powers up to `σ s`.
The base `X + 2` expresses bounds that are polynomial in the natural number `X`, of degree `σ s`. -/
def exp (b : ℕ) [b.AtLeastTwo] : GrowthScale where
  dim := σ.size
  size s := b ^ σ s
  two_le_dim := σ.two_le
  dim_le_size _ := (Nat.lt_pow_self Nat.AtLeastTwo.one_lt).le
  two_mul_dim_le s := mul_le (σ.two_le s) le_rfl
  size_pow_dim_le s :=
    (pow_mul ..).ge.trans (Nat.pow_le_pow_right (NeZero.pos b) (σ.mul_self_le s))

@[simp] theorem dim_exp : (σ.exp 2).dim s = σ s := rfl

@[simp] theorem size_exp : σ.exp 2 s = 2 ^ σ s := rfl

/-- In `σ.exp (X + 2)`, the size `σ s` may serve as an exponent at level `s`. -/
theorem le_dim_pow (X : ℕ) : σ s ≤ (σ.exp (X + 2)).dim s := le_rfl

/-- The number `X + 2` has every level in the scale `σ.exp (X + 2)`. -/
theorem add_two_le_pow (X : ℕ) : X + 2 ≤ σ.exp (X + 2) s :=
  Nat.le_self_pow (Nat.ne_zero_of_lt (σ.two_le s)) _

/-- The number `X` has every level in the scale `σ.exp (X + 2)`. -/
theorem le_pow (X : ℕ) : X ≤ σ.exp (X + 2) s := le_self_add.trans (σ.add_two_le_pow s X)

/-- For `X > 0` the size `(X + 2) ^ σ s` is at most a power of `2 X`. -/
theorem pow_le_two_mul_pow {X : ℕ} (pos : 0 < X) : σ.exp (X + 2) s ≤ (2 * X) ^ σ (s + 1) :=
  calc (X + 2) ^ σ s ≤ ((2 * X) ^ 2) ^ σ s := Nat.pow_le_pow_left (by nlinarith) _
    _ = (2 * X) ^ (2 * σ s) := (pow_mul ..).symm
    _ ≤ (2 * X) ^ σ (s + 1) := Nat.pow_le_pow_right (by omega) (mul_le (σ.two_le s) le_rfl)

/-- If `x ≤ σ s` implies `f x ≤ σ.dim (s + 1)`, then applying `f` to a dimension of `σ.exp (X + 2)`
costs one level. -/
theorem Absorbs.dimAbsorbs_pow {σ : GrowthScale} {f : ℕ → ℕ} (hσ : σ.Absorbs f) (X : ℕ) :
    (σ.exp (X + 2)).DimAbsorbs f :=
  fun s x hx => (hσ s x hx).trans (σ.dim_le_size _)

/-- The scale with sizes `2 ^ σ s` and the unchanged dimensions `σ.dim s`. It bounds the quantities
whose binary logarithm is at most `σ s`. -/
def expSameDim : GrowthScale where
  dim := σ.dim
  size s := 2 ^ σ s
  two_le_dim := σ.two_le_dim
  dim_le_size s := le_two_pow_of_le (σ.dim_le_size s)
  two_mul_dim_le := σ.two_mul_dim_le
  size_pow_dim_le s := (σ.exp 2).pow_le_size_succ_of_le_dim le_rfl (σ.dim_le_size s)

@[simp] theorem dim_expSameDim : σ.expSameDim.dim s = σ.dim s := rfl

@[simp] theorem size_expSameDim : σ.expSameDim s = 2 ^ σ s := rfl

end Scales

/-! ### Numbers at most `2 ^ σ s`

These are the rules for `σ.exp 2`, in the form in which the tactic `small` applies them. -/

variable {σ : GrowthScale} {s t a b : ℕ}

/-- A bound by `2 ^ σ s` persists at higher levels. -/
theorem le_two_pow_of_le_two_pow (ha : a ≤ 2 ^ σ s) (hst : s ≤ t) : a ≤ 2 ^ σ t :=
  (σ.exp 2).le_size_of_level_le ha hst

/-- The sum of two numbers at most `2 ^ σ s` is at most `2 ^ σ (s + 1)`. -/
theorem add_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a + b ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).add_le ha hb

/-- The product of two numbers at most `2 ^ σ s` is at most `2 ^ σ (s + 1)`. -/
theorem mul_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a * b ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).mul_le ha hb

/-- A number at most `2 ^ σ s`, raised to an exponent of level `s`, is at most `2 ^ σ (s + 1)`. -/
theorem pow_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ σ s) : a ^ b ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).pow_le_size_succ_of_le_dim ha hb

/-- The factorial of a number of level `s` is at most `2 ^ σ (s + 1)`. -/
theorem factorial_le_two_pow (ha : a ≤ σ s) : a.factorial ≤ 2 ^ σ (s + 1) :=
  (σ.exp 2).factorial_le ha

end GrowthScale

end

/- Original module Lib.Circuit.Logic -/
@[expose] public section

/-!
# Circuits for connectives, quantifiers and case distinctions

The tests that the processors run in the diagonal argument of step 1 (Seed) are written as logical
formulas; this file gives the rules that turn such a formula into a circuit. Values are written as
bit strings (`HasCode`), of length `size α` for the type `α`. A map `f` has a circuit of *level* `s`
(`HasCircuitOfLevel ℓ σ s f`) if at most `σ s` gates of `ℓ + 8` bits each compute it, where `σ` is
a `GrowthScale`, a sequence of bounds with `σ s ^ 2 ≤ σ (s + 1)`.

The level rises by a constant under connectives, quantifiers over at most `σ s` indices (`any`), and
tests of equality (`eq`) and case distinctions (`ite`, `optionElim`) with values of at most `σ s`
bits; operations on multisets are rewritten as operations on arrays. Only the constancy of the
increments `+ 10`, `+ 15`, … matters. The output is built bit by bit, and a quantifier is a loop
over its range. The tactic `first_order` applies the rules along a formula, as in `optionElim`; it
and its rewriting lemmas come first and may be skipped.
-/

open Finset
open Fintype (card)

namespace Circuit

/-! ### The tactics

The lemmas here give the normal forms for `first_order`: `→`, `∨` and `∀` are written with `¬`, `∧`
and `∃`, a quantifier over the entries of an array runs over its places, and functions on optional
values and disjoint unions are written with `Option.elim`. -/

theorem exists_mem_iff_elim {α : Type} {o : Option α} {p} : (∃ a ∈ o, p a) ↔ o.elim False p := by
  cases o <;> simp

theorem exists_entry_iff {α J : Type} {x : J → Option α} {p : α → Prop} :
    (∃ a, (∃ j, x j = some a) ∧ p a) ↔ ∃ j, ∃ a ∈ x j, p a := by aesop

section
variable {α β δ : Type} [HasCode β] (f : α → δ) (g : β → δ)

theorem optionMap_eq_elim (o : Option α) : o.map f = o.elim none (some ∘ f) := by cases o <;> rfl

theorem sumElim_eq_elim : Sum.elim f g =
    fun e => e.getLeft?.elim (g (e.getRight?.getD (Classical.arbitrary β))) f :=
  funext (Sum.rec (fun _ => rfl) fun _ => rfl)

end

/-- Proves the side conditions of the closure rules: that one level is at most another, or that the
length of a code or the cardinality of a type is at most `σ s`. Sums and products are bounded term
by term, at one level each; numerals and exponents are bounded by `σ.dim s ≥ s + 2`, the bound for
exponents of the scale. -/
macro "level" : tactic => `(tactic| repeat' first
  | with_reducible first
    | (apply GrowthScale.le_size_of_level_le
       first | assumption | exact le_rfl
       first | decide | omega)
    | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro
    | refine GrowthScale.pow_le_size_succ_of_le_dim ?_
        (GrowthScale.le_dim_of_le_add_two (by first | decide | omega))
  | rw [size_prod] | rw [size_pi] | rw [size_option] | rw [size_sum] | rw [size_shortList]
  | rw [size_fin_two_pow]
  | simp only [size_bool, size_prop, card_bitIndex, card_univ, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_sum]
  | with_reducible first
    | exact GrowthScale.le_size_of_le_dim
        (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl
    | decide | omega)

/-- Proves a goal `HasCircuitOfLevel ℓ σ s f` by writing derived operations in terms of basic ones
and applying the closure rules along the expression for `f`. Circuits given in brackets may be used
at their own level and at all higher ones. The universe in `not_exists_not` restricts it to
quantifiers over types, so that implications keep their own rule. -/
macro (name := firstOrder) "first_order" : tactic => `(tactic| (
  try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq,
    not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim,
    optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def,
    Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items,
    map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items,
    items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]
  fun_prop (disch := level)))

@[inherit_doc firstOrder]
macro "first_order" " [" hs:term,* "]" : tactic => `(tactic| (
  $[have := ($hs).mono]*
  first_order))

variable {α β γ J : Type} [HasCode α] [HasCode β] [HasCode γ] [Fintype J] {ℓ s : ℕ}
  {σ : GrowthScale}

namespace HasCircuitOfLevel

/-! ### Connectives and quantifiers -/

/-- Negation is one gate. -/
@[fun_prop] theorem not : HasCircuitOfLevel ℓ σ s Not := table _

/-- Conjunction is one gate. -/
@[fun_prop] theorem and : HasCircuitOfLevel ℓ σ s fun z : Prop × Prop => z.1 ∧ z.2 := table _

/-- A circuit of level `s + 10` decides whether one of at most `σ s` conditions holds (`∃ j`). With
`not` this gives `∀ j`. -/
@[fun_prop] theorem any (few : card J ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 10) fun r : J → Prop => ∃ j, r j := by
  have loop : HasCircuitOfLevel ℓ σ (s + 10) fun r : J → Prop =>
      univ.toList.foldr (r · ∨ ·) False :=
    foldr (fun j => by first_order) _ _ (by rw [length_toList]; level)
  have value (r : J → Prop) (l : List J) : l.foldr (r · ∨ ·) False ↔ ∃ j ∈ l, r j := by
    induction l <;> simp [*]
  simpa [value] using loop

/-! ### Equations and cases -/

/-- Each bit of the code of a value costs no more than the value. -/
@[fun_prop] theorem bit {f : γ → α} (hf : HasCircuitOfLevel ℓ σ s f) (i) :
    HasCircuitOfLevel ℓ σ s fun x => code (f x) i := hf.copy fun _ => i

/-- Equality of two values of at most `σ s` bits is decided by a circuit of level `s + 15`: all
bits agree. -/
@[fun_prop] theorem eq (short : size α ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 15) fun z : α × α => z.1 = z.2 := by
  -- One gate compares two bits.
  have same : HasCircuitOfLevel ℓ σ s fun z : Bool × Bool => z.1 = z.2 := table _
  simp only [← code_injective.eq_iff (α := α), funext_iff]
  first_order [same]

/-- If a condition and two values of at most `σ s` bits have circuits of level `s`, then the value
selected by the condition has a circuit of level `s + 4`. -/
@[fun_prop] theorem ite {p : γ → Prop} {_ : DecidablePred p} {f g : γ → α}
    (hp : HasCircuitOfLevel ℓ σ s p) (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) (short : size α ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 4) fun x => if p x then f x else g x := by
  classical
  refine of_bits (fun i => ?_) (by level)
  have reads := (hp.mono s.le_succ).prodMk ((hf.bit i).prodMk (hg.bit i))
  exact ((table fun (a, b, c) => if a then b else c).comp reads).congr fun x => by
    split_ifs with h <;> simp [h]

/-! ### Optional values, disjoint unions and short lists

The maps into `Option α` and `α ⊕ β` add constant bits to a codeword, and the maps out of them copy
some of its bits. So each costs at most two levels. -/

@[fun_prop] theorem some : HasCircuitOfLevel ℓ σ (s + 1) (some : α → Option α) :=
  (const true).prodMk id

@[fun_prop] theorem isSome : HasCircuitOfLevel ℓ σ s (Option.isSome : Option α → Bool) :=
  id.copy Sum.inl

@[fun_prop] theorem getD :
    HasCircuitOfLevel ℓ σ s fun o : Option α => o.getD (Classical.arbitrary α) := id.copy Sum.inr

/-- A case distinction on an optional value `o x`, with the result `d x` if it is absent and `f x a`
if it is `a`, costs 20 levels, if the results have at most `σ s` bits. -/
@[fun_prop] theorem optionElim {o : γ → Option α} {d : γ → β} {f : γ → α → β}
    (ho : HasCircuitOfLevel ℓ σ s o) (hd : HasCircuitOfLevel ℓ σ s d)
    (hf : HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 z.2) (short : size β ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 20) fun x => (o x).elim (d x) (f x) := by
  have cases : HasCircuitOfLevel ℓ σ (s + 20) fun x =>
      if (o x).isSome then f x ((o x).getD (Classical.arbitrary α)) else d x := by
    first_order [ho, hd, hf]
  exact cases.congr fun x => by cases o x <;> rfl

@[fun_prop] theorem inl : HasCircuitOfLevel ℓ σ (s + 2) (Sum.inl : α → α ⊕ β) :=
  some.prodMk (const none)

@[fun_prop] theorem inr : HasCircuitOfLevel ℓ σ (s + 2) (Sum.inr : β → α ⊕ β) :=
  (const none).prodMk some

@[fun_prop] theorem getLeft? : HasCircuitOfLevel ℓ σ s (Sum.getLeft? : α ⊕ β → _) := id.copy Sum.inl

@[fun_prop] theorem getRight? : HasCircuitOfLevel ℓ σ s (Sum.getRight? : α ⊕ β → _) :=
  id.copy Sum.inr

/-- The entry at one of the `Q` positions of a short list costs no more than the list. -/
@[fun_prop] theorem getElem? {Q i : ℕ} {l : γ → ShortList α Q} (hl : HasCircuitOfLevel ℓ σ s l)
    (low : i < Q) : HasCircuitOfLevel ℓ σ s fun x => (l x).1[i]? := hl.copy (⟨i, low⟩, ·)

variable {l : γ → ShortList α}

/-- Applying a map `f x` to each entry of a list `l x` of at most four values costs 25 levels, if
the images have at most `σ s` bits. -/
@[fun_prop] theorem shortList_map {f : γ → α → β} (hl : HasCircuitOfLevel ℓ σ s l)
    (hf : HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 z.2)
    (short : size β ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 25) fun x => (l x).map (f x) := by
  change HasCircuitOfLevel ℓ σ _ fun x (i : Fin 4) => ((l x).1.map (f x))[i.1]?
  simp only [List.getElem?_map]
  first_order [hl, hf]

end HasCircuitOfLevel

end Circuit

end

/- Original module Lib.Circuit.Arithmetic -/
@[expose] public section

/-!
# Addition and comparison by Boolean circuits

The tests of step 1 (Seed) count the elements of multisets, add up exponents and sort; this file
gives circuits for that. Numbers below `2 ^ t` are written by their `t` binary digits. A circuit *of
level* `s` has at most `σ s` gates of `ℓ + 8` bits each (`HasCircuitOfLevel`), where the bounds
`σ s` (`GrowthScale`) are each at least the square of the one before.

Let `t ≤ σ s`. Then the sum modulo `2 ^ t` of two such numbers `a`, `b` has a circuit whose level
exceeds `s` by a constant (`HasCircuitOfLevel.add`): compute the carries one after the other. So has
the test `a < b` (`lt`), since it holds exactly when `(2 ^ t - 1 - a) + b` overflows. Codewords are
compared as numbers (`codeOrder_lt`). All this is used in `Lib.Circuit.FirstOrder`, to compare
cardinalities, in `Lib.Circuit.Sort` and in `New.Seed.Diagonalization`.
-/

namespace Circuit

variable {γ : Type} [HasCode γ] {ℓ s t : ℕ} {σ : GrowthScale} {a : γ → Fin (2 ^ t)}

namespace HasCircuitOfLevel

/-- If a number has a circuit of level `s`, then so has each of its binary digits. -/
@[fun_prop] theorem testBit (ha : HasCircuitOfLevel ℓ σ s a) (i : ℕ) :
    HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i := by
  obtain low | high := lt_or_ge i t
  · exact ha.bit ⟨i, low⟩
  · exact (const false).congr fun x => Nat.testBit_lt_two_pow ((a x).2.trans_le (by gcongr))

/-- If a number has at most `σ s` binary digits, each with a circuit of level `s`, then it has a
circuit of level `s + 1`. -/
theorem of_testBit (h : ∀ i < t, HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i)
    (short : t ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) a :=
  of_bits (fun p => h p.1 p.2) (by simpa)

/-- The carry into the digit `i ≤ σ s` of the sum of two numbers `a`, `b` has a circuit of level
`s + 4`. This carry says whether `2 ^ i ≤ a % 2 ^ i + b % 2 ^ i`. -/
theorem carry {i} (le : i ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 4)
    fun ((a, b) : Fin (2 ^ t) × Fin (2 ^ t)) => BitVec.carry i (.ofFin a) (.ofFin b) false := by
  -- A carry is the majority of two digits and the carry before it.
  let next (a b : Fin (2 ^ t)) (j) := Bool.atLeastTwo (a.1.testBit j) (b.1.testBit j)
  have value (i a b) : BitVec.carry i (.ofFin a) (.ofFin b) false =
      (List.range i).reverse.foldr (next a b) false := by
    induction i <;> simp_all [next, List.range_succ, BitVec.carry_succ]
  have step (j) : HasCircuitOfLevel ℓ σ (s + 3) fun ((a, b), c) => next a b j c :=
    (table fun ((u, v), c) => Bool.atLeastTwo u v c).comp
      (((id.fst.fst.testBit j).prodMk (id.fst.snd.testBit j)).prodMk id.snd)
  simp only [value]
  exact foldr step _ _ (by rw [List.length_reverse, List.length_range]; level)

/-- **Addition.** The sum modulo `2 ^ t` of two numbers with `t ≤ σ s` binary digits has a circuit
of level `s + 9`. -/
@[fun_prop] theorem add (short : t ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 9) fun z : Fin (2 ^ t) × Fin (2 ^ t) => z.1 + z.2 := by
  -- Each digit of the sum is the parity of two digits and a carry.
  refine of_testBit (fun i low => ?_) (by level)
  have parity : HasCircuitOfLevel ℓ σ s fun (u, v) => u ^^ v := table _
  have digit (a b : Fin (2 ^ t)) : (a + b).1.testBit i =
      (a.1.testBit i ^^ (b.1.testBit i ^^ BitVec.carry i (.ofFin a) (.ofFin b) false)) :=
    BitVec.getLsbD_add low (.ofFin a) (.ofFin b)
  simp only [digit]
  first_order [parity, carry (ℓ := ℓ) (t := t) (low.le.trans short)]

/-- **Comparison.** A circuit of level `s + 6` compares two numbers with `t ≤ σ s` binary digits. -/
@[fun_prop] theorem lt (short : t ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 6) fun z : Fin (2 ^ t) × Fin (2 ^ t) => z.1 < z.2 := by
  -- Negating the digits of `a` gives `2 ^ t - 1 - a`. Adding this to `b` overflows if and only if
  -- `a < b`.
  have complement : HasCircuitOfLevel ℓ σ (s + 2) (Fin.rev : Fin (2 ^ t) → _) :=
    of_testBit (fun i low => ((table (!·)).comp (id.testBit i)).congr fun a => by
      simp [Nat.testBit_two_pow_sub_succ, low]) (by level)
  have lt_iff (a b : Fin (2 ^ t)) : a < b ↔ BitVec.carry t (.ofFin a.rev) (.ofFin b) false := by
    simp [BitVec.carry_width]
    omega
  simpa only [lt_iff] using
    (table (· = true)).comp ((carry short).comp ((complement.comp id.fst).prodMk id.snd))

/-- The sum, entry by entry, of two vectors of at most `σ s` numbers with `t ≤ σ s` binary digits
has a circuit of level `s + 12`. -/
@[fun_prop] theorem add_pi {J : Type} [Fintype J] (short : t ≤ σ s) (few : Fintype.card J ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 12) fun z : (J → Fin (2 ^ t)) × (J → Fin (2 ^ t)) => z.1 + z.2 := by
  simp only [Pi.add_def]
  first_order

/-- If codes have at most `σ s` bits, then a circuit of level `s + 7` compares two codewords: read
them as numbers. -/
theorem codeOrder_lt (short : size γ ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 7) fun z : γ × γ => (codeOrder γ).lt z.1 z.2 := by
  have number {r} : HasCircuitOfLevel ℓ σ r fun x : γ =>
      Fin.ofBits (Circuit.paddedCode (size γ) x) := paddedCode.copy (·, ()) (by simp [code])
  exact (lt short).comp ((number.comp id.fst).prodMk (number.comp id.snd))

end HasCircuitOfLevel

end Circuit

end

/- Original module Lib.Circuit.Local -/
@[expose] public section

/-!
# Local computations on a ring of processors

The diagonal argument of step 1 (Seed) runs one circuit at many processors that exchange few
messages; one circuit could not read the exponentially long table that describes the whole. When
plane graphs that draw the copies are glued along the messages, each message adds at most one
handle, so few messages keep the genus small (`New.Seed.Diagonalization.NodeSurface`).

There are `2 ^ k` processors (*nodes*), numbered modulo `2 ^ k`, each with its own data. They work
in rounds: each node holds a value, a *word* of at most `w` bits, and computes a new one from the
words at some fixed distances (`IsLocal`). So they can add up their words (`IsLocal.sum`). A
circuit *of level* `s` has at most `σ s` gates of `ℓ + 8` bits (`HasCircuitOfLevel`), and `size W`
is the number of bits of a value in `W`. Main result (`IsLocal.exists_channels`): one circuit at
each node serves for all rounds, if each word that it reads has its own channel. Used in
`Lib.Circuit.Sort` and `New.Seed.Diagonalization`.

Reference: Leighton, Introduction to Parallel Algorithms and Architectures, 1992, Chapter 3.
-/

open Finset
open Fintype (card)

namespace Circuit

/-- The processors (*nodes*) of a ring of length `2 ^ k`, numbered modulo `2 ^ k`. -/
abbrev Node (k : ℕ) := Fin (2 ^ k)

variable {α β M : Type} [HasCode α] [HasCode β] [HasCode M] {ℓ : ℕ} {σ : GrowthScale}
  {k s w P : ℕ}

variable (ℓ σ s w) in
/-- `IsLocal ℓ σ s w P F` says that the map `F` is *local*: when the nodes hold the data `x`, the
node `j` finds the value `F x j` by circuits of level `s`, in rounds in which it reads at most `P`
words in all, each of at most `w` bits. For example, the test `x j = x (j + 1)` takes one word: a
node starts with its data and reads the word at the distance `1`. -/
inductive IsLocal : ℕ → ∀ {β : Type} [HasCode β], ((Node k → α) → Node k → β) → Prop
  /-- A node computes its first value from its number and data. -/
  | start {P : ℕ} {β : Type} [HasCode β] {f : _ → β} (easy : HasCircuitOfLevel ℓ σ s f) :
      IsLocal P fun x j => f (j, x j)
  /-- If the values fit into words, a node computes a new value from its number, its data and the
  old values at `n` fixed distances `δ d`. It finds its own old value at the distance `0`. -/
  | round {P n : ℕ} {W β : Type} [HasCode W] [HasCode β] {F : _ → _ → W} {step : _ → β}
      (before : IsLocal P F) (short : size W ≤ w) (δ : Fin n → Node k)
      (easy : HasCircuitOfLevel ℓ σ s step) :
      IsLocal (P + n) fun x j => step ((j, x j), fun d => F x (j + δ d))

variable {F : (Node k → α) → Node k → β}

/-- More words may be allowed. -/
theorem IsLocal.mono (hF : IsLocal ℓ σ s w P F) {Q} (le : P ≤ Q) : IsLocal ℓ σ s w Q F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
  induction hF with
  | start easy => exact .start easy
  | round _ short δ easy ih => exact add_assoc d .. ▸ (ih le_add_self).round short δ easy

open scoped Fin.CommRing in
/-- **Sums.** Let each node have found a pair of values that fits into a word. In `k` more rounds,
with two words each, it finds the sum of the second values of all nodes and keeps its first, if
addition has a small circuit. -/
theorem IsLocal.sum [AddCommMonoid M] {G : (Node k → α) → Node k → M}
    (before : IsLocal ℓ σ (s + 10) w P fun x j => (F x j, G x j)) (short : size (β × M) ≤ w)
    (add : HasCircuitOfLevel ℓ σ s fun z : M × M => z.1 + z.2) :
    IsLocal ℓ σ (s + 10) w (P + 2 * k) fun x j => (F x j, ∑ i, G x i) := by
  -- In a round a node adds the second value of a later node to its own.
  let step := fun ((_, y) : (Node k × α) × (Fin 2 → β × M)) => ((y 0).1, (y 0).2 + (y 1).2)
  have adds : HasCircuitOfLevel ℓ σ (s + 10) step := by first_order [add]
  -- After the distances `1, 2, …, 2 ^ (n - 1)` it has the sum over the next `2 ^ n` nodes.
  have sums (n) : IsLocal ℓ σ (s + 10) w (P + 2 * n)
      fun x j => (F x j, ∑ i ∈ range (2 ^ n), G x (j + i)) := by
    induction n with
    | zero => simpa using before
    | succ n ih =>
      simpa [step, pow_succ, mul_two, sum_range_add, add_assoc] using!
        ih.round short ![0, 2 ^ n] adds
  have all (x j) : ∑ i ∈ range (2 ^ k), G x (j + i) = ∑ i, G x i := by
    simpa [sum_range] using Equiv.sum_comp (.addLeft j) (G x)
  simpa only [all] using sums k

variable (ℓ σ s w P F) in
/-- A way to compute `F` with one circuit at each node, on `P` *channels* that each carry one word
to every node. A node holds a state, from which small circuits find its data, words and result. The
data admit exactly one family of states that agrees on all channels, and its results are the values
of `F`. -/
structure ChannelProtocol where
  /-- What a node holds. -/
  State : Type
  [code : HasCode State]
  /-- On the channel `c` the node `j` receives a word from the node `j + δ c`. -/
  δ : Fin P → Node k
  /-- The number and data of a node. -/
  own : State → Node k × α
  /-- The word that a node sends (`false`) or receives (`true`) on a channel. -/
  word : Fin P → Bool → State → Bits w
  /-- The result of a node. -/
  out : State → β
  /-- The states of the nodes for given data. -/
  run : (Node k → α) → Node k → State
  size_le : size State ≤ size (Node k × α) + P * w
  owns : HasCircuitOfLevel ℓ σ s own
  /-- The result is a step of level `s` applied to `own` and the received values; constant room
  (here `10`) suffices. -/
  outs : HasCircuitOfLevel ℓ σ (s + 10) out
  /-- A word pads a result or a received value, which takes another constant of room. -/
  words (c b) : HasCircuitOfLevel ℓ σ (s + 20) (word c b)
  /-- Exactly one family of states has the data `x` and agrees on all channels. -/
  unique (x t) : ((∀ j, own (t j) = (j, x j)) ∧
    ∀ j c, word c true (t j) = word c false (t (j + δ c))) ↔ t = run x
  out_run (x j) : out (run x j) = F x j

attribute [instance] ChannelProtocol.code

/-- **All rounds at once.** A local map that reads `P` words runs on `P` channels. -/
theorem IsLocal.exists_channels (hF : IsLocal ℓ σ s w P F) :
    Nonempty (ChannelProtocol ℓ σ s w P F) := by
  induction hF with
  | @start _ _ _ f easy =>
    -- All channels are idle, and the state is the pair of number and data.
    exact ⟨{
      State := Node k × α, δ := 0, own := id, word := default, out := f, run x j := (j, x j)
      size_le := by simp
      owns := .id
      outs := easy.mono (by omega)
      words _ _ := .const _
      unique := by simp [funext_iff]
      out_run _ _ := rfl }⟩
  | @round _ n W _ _ _ _ step _ short δ' easy ih =>
    -- On the new channels a node sends its old result. It adds the values `y` that it receives to
    -- its state.
    obtain ⟨C⟩ := ih
    let new (d : Fin n) : Bool → C.State × (Fin n → W) → Bits w
      | false => fun (t, _) => paddedCode w (C.out t)
      | true => fun (_, y) => paddedCode w (y d)
    let run (x j) := (C.run x j, fun d => C.out (C.run x (j + δ' d)))
    let word := Fin.append (fun c b (t, _) => C.word c b t) new
    refine ⟨{
      State := C.State × (Fin n → W), δ := Fin.append C.δ δ', own := fun (t, _) => C.own t
      out := fun (t, y) => step (C.own t, y), word, run
      size_le := by grw [size_prod, C.size_le, size_pi, short, Fintype.card_fin, add_mul, add_assoc]
      owns := C.owns.comp_fst
      outs := by first_order [easy, C.owns]
      words := ?words
      unique x t := ?unique
      out_run x j := by simp [run, C.out_run, ((C.unique x _).2 rfl).1 j] }⟩
    case words =>
      simp only [word, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
      exact ⟨fun c b => (C.words c b).comp_fst, fun d b => by cases b <;> first_order [C.outs]⟩
    -- The old channels fix the old states `t`, and then the new channels fix `y`.
    obtain ⟨t, y, rfl⟩ : ∃ t' y, t = Function.prod t' y := ⟨_, _, rfl⟩
    calc _ ↔ ((∀ j, C.own (t j) = (j, x j)) ∧
              ∀ j c, C.word c true (t j) = C.word c false (t (j + C.δ c))) ∧
            ∀ j d, paddedCode w (y j d) = paddedCode w (C.out (t (j + δ' d))) := by
          simp [word, new, Fin.forall_fin_add, forall_and, and_assoc]
      _ ↔ t = C.run x ∧ ∀ j d, y j d = C.out (t (j + δ' d)) := by
          simp only [C.unique, (paddedCode_injective short).eq_iff]
      _ ↔ Function.prod t y = run x := by simp +contextual [run, funext_iff, forall_and]

end Circuit

end

/- Original module New.Seed.Diagonalization.Defs -/
@[expose] public section

/-!
# Surfaces, local values and the reading of a global exponent

This is the first file of the folder `Diagonalization`, the end of step 1 (Seed), and has its
glossary. The plan of the folder, the reason for a ring of `2 ^ k` nodes and a table of the levels
`σ s` are in `NoVertexReduction`, whose head is best read first. This file defines the two objects
of the folder, surfaces (`PeriodicVertexModel.IsSurface`) and local values (`IsLocalValue`). Then it
does the arithmetic for `Listing`, where the nodes guess a graph and must give it the right weight.

Each node `j` guesses `ω j` and computes the exponents `t (ω j)` of a term. The product
of these terms counts only if the *total* exponents lie within given caps, and then it counts as
`(-2) ^ (-q)`, where `q` is the first total. A local value, however, is a sum of products of small
powers of `-1/2`, one at each node. So the nodes add up their exponents
(`IsLocal.sum`), find `q` (`TermCode.exists_read_eq`) and share it evenly
(`exists_sum_share_eq`). For two nodes with the exponents `(4, 1)` and `(1, 2)` the total is
`(5, 3)`. With the caps `(6, 3)` it reads `-1/32`, and the shares are `2` and `3`; with the caps
`(6, 2)` it reads `0`, and the nodes take `q = 0`, as `1 = 0` modulo one. Main result
(`isLocalValue_read_add_quarter`): for short guesses and a first cap of at most `2 ^ k` times a
small number, the sum of the readings over the guesses that pass a local test, plus `1/4`, is a
local value. Guesses with the total `0` add integers only; one of them is used again with `q = 2`,
which adds `1/4`.

## Glossary

* *node*: one of `2 ^ k` processors, numbered modulo `2 ^ k`, which all run the same circuit.
* *word*: a string of bits that a node sends to the nodes at given distances.
* *level*, *small*: bounds `σ 0 ≤ σ 1 ≤ ⋯` (`GrowthScale`), in the end polynomial in `k`; a product
  of two numbers up to `σ s` is at most `σ (s + 1)`. Small means at most `σ s` for a fixed `s`. A
  small circuit has so many gates of `ℓ + 8` bits (`HasCircuitOfLevel`).
* *local map*, *local test* (`IsLocal`): computed by small circuits at the nodes, which exchange
  words in a few rounds.
* *local value* (`IsLocalValue`): `Φ x = ∑ ω, ∏ j, (-2) ^ (-a j)` modulo one, for data `x j` at the
  nodes, over the guesses `ω` that pass a local test with `x`; the exponents `a j` are small and
  local in `x` and `ω`.
* *letter*, *site*, *configuration*: a dart (half-edge) with a datum; a possible vertex, which shows
  letters; a set of sites whose letters pair up along edges.
* *term*, *caps*: `(-2) ^ (-q)` times a monomial with the first exponent `q` (`term`); natural
  numbers that bound the exponents from above. A term outside the caps counts as `0`
  (`Weight.read`).
* *code*, *reading* (`TermCode`, `TermCode.read`): the exponents of a term as residues modulo
  `2 ^ (4 k + 2)` (`Residue k`; not the bit strings of `HasCode`). Lift them to the residues of
  least absolute value; the reading is `(-2) ^ (-q)` if these are within the caps, and else `0`. For
  at most `2 ^ (2 k)` terms with exponents of absolute value at most `2 ^ k`, the reading of the sum
  of the codes is that of the product of the terms (`read_prod_eq`).
* *ordered model*, *block* (`OrderedVertexModel`): a model whose sites have a partial order, and
  whose configurations are chains; the part of the sorted list of a configuration that one node
  holds.
* *tile*, *row*, *record*: a site up to translation of the nodes; its letters with the code of its
  term (`TileRow`); the number of a row with its content.
* *periodic model*, *surface* (`PeriodicVertexModel`, `IsSurface`): a table of tiles, each placed at
  every node; such a table whose graphs have small genus and count only if they have few sites.
* *cluster*, *mass*, *label*: a set of vertices merged up to some stage; `4` for each of its
  vertices plus `G` for each dart to another cluster, at most `massBound`; the list of the
  names of the clusters of a vertex at all stages (`VertexLabel`).
* *patch*, *port*, *gain*: a cluster of the last stage; a dart on a leg or between two patches; the
  number `G`, a power of two. A graph with `n` vertices has at most `8 n / G` ports besides the
  legs, up to a term for the genus.
-/

open Finset Circuit

namespace PlaneNet

/-! ### Codes of terms

The nodes compute the reading of a product of terms from the sums of the exponents modulo
`2 ^ (4 k + 2)`. These sums are at most `2 ^ (3 k)` in absolute value, below half the modulus, so
each is the representative of least absolute value of its residue. -/

open scoped Fin.CommRing Fin.IntCast

variable {k ρ n c : ℕ} {cap : Fin (c + 1) → ℕ}

/-- Residues modulo a number far above all sums of exponents on `2 ^ k` nodes. -/
abbrev Residue (k : ℕ) := Fin (2 ^ (4 * k + 2))

/-- Codes of terms in `c + 1` variables: a residue for each exponent. -/
abbrev TermCode (k c : ℕ) := Fin (c + 1) → Residue k

variable (k) in
/-- The form in which circuits add exponent vectors: their residues modulo `2 ^ (4 k + 2)`. -/
def Exponent.code (τ : Exponent (c + 1)) : TermCode k c := fun v => τ v

variable (cap) in
/-- The reading of a code `m`: lift each residue to its representative of least absolute value
(two's complement, `BitVec.toInt`), and read the term with these exponents with the caps `cap`
(`Weight.read`). This is how the nodes evaluate a product of terms when they know only the sum of
the codes (`read_prod_eq`). -/
noncomputable def TermCode.read (m : TermCode k c) : UnitAddCircle :=
  Weight.read cap (term fun v => (BitVec.ofFin (m v)).toInt)

/-- **Reading from residues.** Take at most `2 ^ (2 k)` terms (`term`) with exponents of absolute
value at most `2 ^ k`. The reading of their product (`Weight.read`) is found from the residues of
the exponents (`Exponent.code`): it is the reading of the sum of these codes (`TermCode.read`). -/
theorem read_prod_eq {I : Type} {K : Finset I} (few : #K ≤ 2 ^ (2 * k)) {u : I → Exponent (c + 1)}
    (bounded : ∀ i v, |u i v| ≤ (2 ^ k : ℕ)) :
    Weight.read cap (∏ i ∈ K, term (u i)) = TermCode.read cap (∑ i ∈ K, (u i).code k) := by
  -- The sums `T` of the exponents are below half the modulus, so they are the least
  -- representatives of their residues.
  set T := ∑ i ∈ K, u i with hT
  have small (v) : |T v| ≤ (2 ^ (4 * k) : ℕ) := by
    grw [hT, Finset.sum_apply, abs_sum_le_sum_abs, bounded, sum_const, nsmul_eq_mul]
    norm_cast
    log_bound
  have cast (v) : (∑ i ∈ K, (u i).code k) v = T v := by simp [Exponent.code, hT]
  rw [prod_term, ← hT, TermCode.read]
  congr 2 with v
  rw [cast, BitVec.ofFin_intCast]
  exact .symm (BitVec.toInt_ofInt_eq_self (by omega) (by grind [small v]) (by grind [small v]))

/-! ### Periodic vertex models -/

/-- An edge of a periodic model: either a leg `(j, i)`, the input bit `i < ρ` of the node `j`, or an
inner edge `(j, a)`, named by a node `j` and a number `a < 2 ^ k`. The number has the type `Node k`
but is not moved by translations. -/
abbrev PeriodicEdge (k ρ : ℕ) := Node k × Fin ρ ⊕ Node k × Node k

/-- A letter of a periodic model: a dart (an end of an edge) with a string of `n + 1` bits as its
datum. -/
abbrev PeriodicLetter (k ρ n : ℕ) := Dart (PeriodicEdge k ρ) × Bits (n + 1)

/-- Translation of edges: add `j`, modulo `2 ^ k`, to the node in the name of the edge. -/
abbrev PeriodicEdge.translate {k ρ : ℕ} (j : Node k) : PeriodicEdge k ρ → PeriodicEdge k ρ :=
  Sum.map (Prod.map (· + j) id) (Prod.map (· + j) id)

/-- The description of a *tile*, a kind of vertex which may be translated to any of the `2 ^ k`
nodes. It lists at most four half-edges, named as seen from the node `0`, each with `n + 1` bits of
data. It gives its entry, a term in `c + 1` variables, by the residues of the exponents modulo
`2 ^ (4 k + 2)` (`TermCode`). This crude modulus is enough: at most `2 ^ (2 k)` exponents of
absolute value at most `2 ^ k` have a sum far below half of it (`read_prod_eq`). A node has `ρ`
legs. A row with no half-edge is called *blank* and stands for no tile. -/
abbrev TileRow (k ρ n c : ℕ) := ShortList (PeriodicLetter k ρ n) × TermCode k c

/-- A vertex model that is invariant under translation of the `2 ^ k` nodes, like a lattice model on
a ring. It is a table with `2 ^ n` rows, numbered by `Node n`, each a tile (site up to translation)
or blank, and every tile is placed at every node. For example, let `ρ = 1`, and take one tile with
the leg of the node `0`, the end `false` of the edge `(0, a)` and the end `true` of the edge
`(1, a)`, all with the same constant datum. Its translates form a cycle through all nodes with a leg
at each. In use `n = t ^ 4` for a size `t` (`DiscModel`), so rows are about as many as data. For
`n = k` the table can be the input of the nodes, a row for each. -/
abbrev PeriodicVertexModel (k ρ n c : ℕ) := Node n → TileRow k ρ n c

variable {α : Type} [HasCode α]

/-- The bits on the legs for the data `x` of the nodes: the `ρ` legs of the node `j` spell the
codeword of the pair `(j, x j)`, filled up with zeros. The number `j` is part of it, since a
periodic model cannot tell the nodes apart otherwise. -/
noncomputable def inputBits (x : Node k → α) (leg : Node k × Fin ρ) : Bool :=
  paddedCode ρ (leg.1, x leg.1) leg.2

/-- The half-edges with data of a tile, translated to the node `j`. -/
abbrev TileRow.lettersAt (r : TileRow k ρ n c) (j : Node k) : ShortList (PeriodicLetter k ρ n) :=
  r.1.map (.map (.map (PeriodicEdge.translate j) id) id)

namespace PeriodicVertexModel
variable (𝒬 : PeriodicVertexModel k ρ n c)

/-- The tiles of the table, each given by the index of its row: the rows that are not blank. -/
abbrev Tile := {τ : Node n // (𝒬 τ).1.val ≠ []}

/-- A site is a tile placed at a node. -/
abbrev Site := Σ _ : Node k, 𝒬.Tile

/-- The vertex model of a table of tiles: the letters of a site are those of its tile, translated
to its node. -/
noncomputable abbrev vertexModel : VertexModel (PeriodicEdge k ρ) (Bits (n + 1)) where
  Site := 𝒬.Site
  lettersAt s := (𝒬 s.2).lettersAt s.1

/-- The set `K` of sites is a configuration for the data `x` of the nodes: its letters pair up, with
the bits that spell `x` (`inputBits`) on the legs. -/
abbrev IsConfiguration (x : Node k → α) (K : Finset 𝒬.Site) : Prop :=
  𝒬.vertexModel.IsConfiguration (constantString ∘ inputBits x) K.1

variable (cap)

/-- The reading of the product of the entries of the sites `K`: its coefficient as a point of
`ℝ / ℤ` (not a `Weight`), or zero if one of its exponents exceeds its cap. It is
computed from the sum of the codes (`TermCode.read`), which tells the exponents if they are small
(`read_prod_eq`). -/
noncomputable abbrev weight (K : Finset 𝒬.Site) : UnitAddCircle :=
  TermCode.read cap (∑ s ∈ K, (𝒬 s.2).2)

open Classical in
/-- The value modulo one for the data `x` of the nodes: the sum of the weights of all configurations
whose legs spell `x`. -/
noncomputable def valueModOne (x : Node k → α) : UnitAddCircle :=
  ∑ K with 𝒬.IsConfiguration x K, 𝒬.weight cap K

/-- A periodic model is a *surface* if all graphs glued from its sites embed in surfaces of small
genus, and sets of many sites contribute zero under the caps `cap`. The bounds `ρ` (genus) and
`v` (number of sites) are per node, so they are multiplied by `2 ^ k`. The number `ρ` of legs of a
node serves for the genus too, as a node reads at most `ρ` words and each costs one handle. These
two conditions let the nodes compute the value modulo one: small genus lets each graph be cut into
small pieces with few edges between them, which are shared out among the nodes
(`Diagonalization.PatchEvaluation`). -/
structure IsSurface (v : ℕ) : Prop where
  /-- Every site has a dart, and every configuration, with any data on the legs, is a
  combinatorial map (a graph with cyclic orders at the vertices) of genus at most `2 ^ k * ρ`. -/
  formsMaps : 𝒬.vertexModel.FormsMaps (2 ^ k * ρ)
  /-- A set of sites that does not contribute zero modulo one has at most `2 ^ k * v` members. -/
  capped (K) : 𝒬.weight cap K ≠ 0 → #K ≤ 2 ^ k * v

end PeriodicVertexModel

/-! ### Local values -/

open Classical in
/-- A *local value* is a weighted count of accepted guesses, modelled on the class #P: modulo one,
`Φ x = ∑ ω, ∏ j, (-2) ^ (-a j)`. The node `j` has the data `x j` and guesses `ω j` in a finite set
`Ω`, coded by `size Ω` bits. From the family `z = Function.prod x ω` of the pairs `(x j, ω j)` the
node `j` finds its verdict `Accepts z j` and its exponent `a z j < 2 ^ n` by a local map, and the
sum is over the `ω` that all nodes accept. Each node reads at most `σ 40` words of `w` bits
(`IsLocal`), and the gates of their circuits read `ℓ + 8` bits (`HasCircuitOfLevel`). For example,
let data and guesses be bits, let `j` accept if `ω j = x j = x (j + 1)`, and let `a` be `1` at the
node `0` and `0` elsewhere. Then `Φ x` is `1 / 2` for constant `x` and `0` otherwise. In use `Φ` is
the value of a surface plus `1 / 4` (`PeriodicVertexModel.isLocalValue`).

Read each bound `σ s` as "polynomial in `k`", of a degree that grows with the level `s`; in general
`σ s ^ 2 ≤ σ (s + 1)` (`GrowthScale`). The main levels are tabulated in
`Diagonalization.NoVertexReduction`; here they bound
* `σ 40`: the words that a node reads. This one is tight: each adds at most one to the genus after
  gluing;
* `σ 71`: the exponents `a`; `σ 900`: the bits of a guess; `σ 1000`: the gates of a circuit. These
  leave room. -/
def IsLocalValue (ℓ : ℕ) (σ : GrowthScale) (w : ℕ) (Φ : (Node k → α) → UnitAddCircle) : Prop :=
  ∃ (Ω : Type) (_ : HasCode Ω) (n : ℕ) (Accepts : (Node k → α × Ω) → Node k → Prop)
    (a : (Node k → α × Ω) → Node k → Fin (2 ^ n)),
    size Ω ≤ σ 900 ∧ 2 ^ n ≤ σ 71 ∧
    IsLocal ℓ σ 1000 w (σ 40) (fun z j => (Accepts z j, a z j)) ∧
    ∀ x, Φ x = (∑ ω with ∀ j, Accepts (Function.prod x ω) j,
      ∏ j, ((-2) ^ (a (Function.prod x ω) j : ℕ))⁻¹ : ℝ)

/-! ### Sharing the exponent -/

variable {ℓ w : ℕ} {σ : GrowthScale} {Ω : Type} [HasCode Ω] (hk : k ≤ σ 0)
include hk

/-- Let `k ≤ σ 0`, and let a small circuit compute a number `q ω ≤ 2 ^ k σ 70`. Then `2 ^ k ≥ σ 70`
nodes `j` that know `ω` can compute shares that add up to `q ω` and lie below some power of two
`2 ^ n ≤ σ 71`. For two nodes and `q = 5` the shares are `2` and `3`. The level `71` is that of
`IsLocalValue`; the levels of the circuits are crude. -/
theorem exists_sum_share_eq (nodes : σ 70 ≤ 2 ^ k) {q : Ω → Residue k}
    (easy : HasCircuitOfLevel ℓ σ 900 q) (bounded : ∀ ω, (q ω).1 ≤ 2 ^ k * σ 70) :
    ∃ (n : ℕ) (share : Node k × Ω → Fin (2 ^ n)),
      2 ^ n ≤ σ 71 ∧ HasCircuitOfLevel ℓ σ 950 share ∧ ∀ ω, ∑ j, (share (j, ω)).1 = q ω := by
  -- The node `j` adds its number to `q`. The sum stays below the modulus.
  let number : Node k → Residue k := .castLE (by log_bound)
  have copies : HasCircuitOfLevel ℓ σ 900 number :=
    .of_testBit (fun i _ => .testBit .id i) (by level)
  let total := fun ((j, ω) : Node k × Ω) => q ω + number j
  have adds : HasCircuitOfLevel ℓ σ 949 total := by
    clear_value number
    first_order [easy, copies]
  have total_eq (j ω) : (total (j, ω)).1 = q ω + j := Fin.val_add_eq_of_add_lt <| by
    grw [bounded, Fin.val_castLE, j.2]
    log_bound
  -- It takes the high digits `(q + j) / 2 ^ k ≤ σ 70`.
  obtain ⟨n, lt, le⟩ := σ.exists_lt_two_pow_le 70
  have digits : n ≤ σ 71 := n.lt_two_pow_self.le.trans le
  have room (j ω) : (total (j, ω)).1 / 2 ^ k < 2 ^ n :=
    Nat.div_lt_of_lt_mul (by grw [total_eq, bounded, j.2, ← mul_add_one, Nat.add_one_le_of_lt lt])
  refine ⟨n, fun (j, ω) => ⟨_, room j ω⟩, le, .of_testBit (fun i _ => ?_) (by level), fun ω => ?_⟩
  · simpa only [Nat.testBit_div_two_pow] using adds.testBit (i + k)
  -- By Hermite's identity the numbers `(q + j) / 2 ^ k` for `j < 2 ^ k` add up to `q`.
  zify [total_eq]
  simpa [sum_range] using Int.sum_range_add_ediv (q ω) k.two_pow_pos

open Classical in
/-- For `k, c ≤ σ 0`, a small circuit finds the reading of a code `m` as a power `(-2) ^ (-q m)`,
where `q m` is within the first cap. A residue below half the modulus is its own least
representative, and any other stands for a negative number, which is within every cap. If all
representatives are within their caps and the first is not negative, then `q m = m 0` serves.
Otherwise the reading is zero, and `q m = 0` serves, as `1 = 0` modulo one. -/
theorem TermCode.exists_read_eq (hc : c ≤ σ 0) (cap : Fin (c + 1) → ℕ) :
    ∃ q : TermCode k c → Residue k, HasCircuitOfLevel ℓ σ 800 q ∧
      ∀ m, (q m).1 ≤ cap 0 ∧ m.read cap = (((-2) ^ (q m).1)⁻¹ : ℝ) := by
  -- The test compares the residues with constants.
  let half : Residue k := ⟨2 ^ (4 * k + 1), by grind⟩
  let top (v) : Residue k := ⟨min (cap v) half, by grind⟩
  let Within (m : TermCode k c) := ∀ v, m v < half → ¬top v < m v
  refine ⟨fun m => if Within m ∧ m 0 < half then m 0 else 0, by first_order,
    fun m => ⟨by grind, ?_⟩⟩
  -- The representatives `τ` lie within the caps exactly if the test holds.
  let τ (v) := (BitVec.ofFin (m v)).toInt
  have sign (v) : if m v < half then τ v = (m v).1 else τ v < 0 := by
    grind [BitVec.toInt_eq_toNat_cond]
  have caps : (∀ v, τ v ≤ cap v) ↔ Within m := forall_congr' fun v => by grind [sign v]
  change Weight.read cap (term τ) = _
  by_cases first : m 0 < half
  · -- The term reads as `(-2) ^ (-m 0)` within the caps, and else as `0 = 1`.
    have same : τ 0 = (m 0).1 := by grind
    by_cases within : Within m <;> simp [first, same, caps, within, AddCircle.coe_period]
  · -- The power of `-1 / 2` is negative, so the coefficient is an integer.
    have negative : 0 ≤ -τ 0 := by grind
    simp [first, Weight.coe_neg_two_zpow_eq_zero negative, AddCircle.coe_period, -zpow_neg]

open Classical in
/-- **Weights that depend on a global sum, plus a quarter.** Each of `2 ^ k` nodes has data `x j`
and guesses `ω j`. In a few rounds it finds the verdict of a test `T` and a vector `t (ω j)` of
`c + 1` residues modulo `2 ^ (4 k + 2)`. Let `r ω` be the reading of `∑ j, t (ω j)` with the caps
`cap` (`TermCode.read`). Then `x ↦ ∑ ω, r ω + 1/4`, with the sum over the `ω` that pass `T` at all
nodes, is a local value with words of `w` bits (`IsLocalValue`). Some guess `ω₀` has the vector `0`;
it carries the quarter.

We need `k, c ≤ σ 0` and guesses of at most `σ 900` bits. The test reads `P` words, and by `words`
the `2 k + 1` more that are needed here are within the `σ 40` of a local value. By `fits` a word has
room for a verdict and a vector. By `halves` and `nodes` each node takes a share up to `σ 70` of the
power of `-1/2`. -/
theorem isLocalValue_read_add_quarter (short : size Ω ≤ σ 900) {T : (Node k → α × Ω) → _ → Prop}
    {t : Ω → TermCode k c} {P} (test : IsLocal ℓ σ 1000 w P fun z j => (T z j, t (z j).2))
    (words : P + 2 * k + 1 ≤ σ 40) (fits : size (Prop × TermCode k c) ≤ w)
    {ω₀} (zero : t ω₀ = 0) (hc : c ≤ σ 0)
    (halves : cap 0 ≤ 2 ^ k * σ 70) (nodes : σ 70 ≤ 2 ^ k) :
    IsLocalValue ℓ σ w fun x => ∑ ω with ∀ j, T (Function.prod x ω) j,
      TermCode.read cap (∑ j, t (ω j)) + (1 / 4 : ℝ) := by
  -- Guesses with the total `0` read as integers. So they may be dropped, and one of them, with `ω₀`
  -- at all nodes, may be used again with the exponent `q = 2`.
  have null : TermCode.read cap (0 : TermCode k c) = 0 := by
    simp [TermCode.read, AddCircle.coe_period]
  obtain ⟨power, finds, reads⟩ := TermCode.exists_read_eq (ℓ := ℓ) hk hc cap
  let q (m : TermCode k c) : Residue k :=
    if m = 0 then ⟨2, by grind [Nat.one_le_two_pow]⟩ else power m
  have easy : HasCircuitOfLevel ℓ σ 900 q := by first_order [finds]
  have bounded (m) : (q m).1 ≤ 2 ^ k * σ 70 := by
    grind [le_mul_of_one_le_of_le k.two_pow_pos (σ.two_le 70)]
  obtain ⟨n, share, small, takes, shares : ∀ m, ∑ j, (share (j, m)).1 = q m⟩ :=
    exists_sum_share_eq hk nodes easy bounded
  -- The nodes find the total `m` of the codes, give their verdicts and take their shares of `q m`.
  let W := Prop × TermCode k c
  have total : IsLocal ℓ σ 1000 w (P + 2 * k) fun z j => (T z j, ∑ i, t (z i).2) :=
    test.sum fits (by first_order)
  -- In one more round the node `j` reads only its guess `ω` and its own word `y 0`, which holds
  -- the old verdict and `m`.
  let step := fun (((j, _, ω), y) : (Node k × α × Ω) × (Fin 1 → W)) =>
    (if (y 0).2 = 0 then ω = ω₀ else (y 0).1, share (j, (y 0).2))
  have decides : HasCircuitOfLevel ℓ σ 1000 step := by first_order [takes]
  refine ⟨Ω, _, n, _, _, short, small, (total.round fits 0 decides).mono words, fun x => ?_⟩
  -- The new weight of a guess is the old one, plus a quarter for the guess that is used again.
  let m (ω : Node k → Ω) := ∑ j, t (ω j)
  let Accepted (ω) := ∀ j, if m ω = 0 then ω j = ω₀ else T (Function.prod x ω) j
  let weight (ω) : UnitAddCircle := (((-2) ^ (q (m ω)).1)⁻¹ : ℝ)
  have weight_eq (ω) : (if Accepted ω then weight ω else 0) =
      (if ∀ j, T (Function.prod x ω) j then (m ω).read cap else 0) +
        if ω = fun _ => ω₀ then ↑(1 / 4 : ℝ) else 0 := by
    by_cases vanishes : m ω = 0
    · norm_num [Accepted, weight, q, vanishes, null, funext_iff]
    · have other : ω ≠ fun _ => ω₀ := fun eq => vanishes (by simp [m, eq, zero])
      simp [Accepted, weight, q, vanishes, reads, other]
  calc _ = ∑ ω with Accepted ω, weight ω := by
        simp only [sum_filter, weight_eq, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, m]
    -- The shares add up to the exponent.
    _ = (∑ ω with Accepted ω, ∏ j, ((-2) ^ (share (j, m ω)).1)⁻¹ : ℝ) := by
        simp only [weight, QuotientAddGroup.mk_sum, prod_inv_distrib, prod_pow_eq_pow_sum, shares]
    -- These are the verdicts and exponents that `step` finds.
    _ = _ := by simp [Accepted, m]

end PlaneNet

end

/- Original module New.Seed.VertexModels.Gluing -/
@[expose] public section

/-!
# Gluing discs along wires

This file joins copies of a vertex model on plane graphs to one on a surface of bounded genus. In
the diagonal argument of step 1 (Seed) each copy is the computation of one processor, the joining
edges carry the bits of messages, and small genus lets the glued graphs be cut into small pieces
again (`Diagonalization.NodeSurface`, which bounds the genus by `exists_ribbons`).

Put a copy of the model `𝒟`, with the legs (open edges) `0, …, e` and inner edges named in `I`, at
each *node* `j` of a finite abelian group `J`. The leg `i` carries the bit `ε i` of the node
(`NodeBit`): one of `ρ` own bits, which stay legs, or a bit of a word that the node sends or
receives on one of `ρ` channels. On the channel `c` the node `j` receives from `j + δ c`, and each
bit of the word is a joining edge, here called a *wire* (an edge, not the tensor `wire`). A wire or
inner edge is named by a node and a number in `N`. Bits are written as data by `bit : Bool ↪ D`,
while inner edges carry longer data. With two nodes, `ρ = 1`, `δ = 1` and words of one bit, the
value is `∑ y₀ y₁, Z (x₀, y₀, y₁) * Z (x₁, y₁, y₀)`, where `Z` is the partition function of `𝒟` at
the own, sent and received bit.

Let `𝒟` form discs (`FormsDiscs`): each nonempty family of sites in which the inner edges pair up
and the leg `0` occurs at most once is a plane graph with all legs on the rim in their order. Let
the leg `0` carry an own bit. Main
results: the glued graphs have at most the genus of the graph of nodes and wires
(`VertexModel.formsMaps_glued`), and, if all sites have bits on their legs, the partition
function is the sum, over the bits at all nodes that agree along the wires, of the product of those
of the copies (`VertexModel.partitionFunction_glued`).
-/

open Finset Classical

namespace PlaneNet

variable {J N I : Type} [AddCommGroup J] {ρ w e γ : ℕ}

/-- The bits on the legs of the copy at a node: `ρ` bits of its own, and for each of `ρ` channels
the bits of a word of `w` bits that it sends (`false`) and of one that it receives (`true`). -/
abbrev NodeBit (ρ w : ℕ) := Fin ρ ⊕ (Fin ρ × Fin w) × Bool

variable {δ : Fin ρ → J} {ε : Fin (e + 1) ≃ NodeBit ρ w} {number : Fin ρ × Fin w ⊕ I ↪ N}

variable (δ) in
/-- The graph of nodes and wires, given by the dart at the node `j` for each of its bits. An own bit
`r` is the leg `(j, r)`. The bit `a = (c, l)` of a word on the channel `c` is a wire, named by the
sender and the number `wire a`, with the end `false` at the sender and the end `true` at the
receiver; the node `j` receives from `j + δ c`. For two nodes, one channel with `δ c = 1` and words
of two bits, two wires run from the node `0` to `1` and two back. -/
def nodeDart (wire : Fin ρ × Fin w → N) (j : J) : NodeBit ρ w → Dart (J × Fin ρ ⊕ J × N)
  | .inl r => (.inl (j, r), false)
  | .inr (a, b) => (.inr (j + if b then δ a.1 else 0, wire a), b)

variable (δ) in
/-- The bits `u j` at the nodes `j` extend the bits `x` on the legs and agree along the wires. -/
structure AgreesOnWires (x : J × Fin ρ → Bool) (u : J → NodeBit ρ w → Bool) : Prop where
  /-- The own bits are given by `x`. -/
  own (j r) : u j (.inl r) = x (j, r)
  /-- A node receives what another sends. -/
  received (j a) : u j (.inr (a, true)) = u (j + δ a.1) (.inr (a, false))

variable (δ ε number) in
/-- Rename the edges of the copy at the node `j` so that two joined legs become one edge. Each node
has a graph with the legs `Fin (e + 1)` and inner edges named in `I`, and `number` gives different
numbers to the wires that a node sends and to its inner edges. The inner edge `a` gets the name
`(j, number (inr a))`. The inner end `(inl i, false)` of a leg goes to the dart for the bit `ε i`
(`nodeDart`), and the outer end goes to the other dart of that edge. The map `graft` of
`PlaneGraphs.Substitution` lays a graph with legs into a larger one in this way. -/
def glue (j : J) : Dart (Fin (e + 1) ⊕ I) → Dart (J × Fin ρ ⊕ J × N) :=
  graft (nodeDart δ (number ∘ .inl) j ∘ ε) fun a => .inr (j, number (.inr a))

/-- Gluing takes the partner of a dart (the other dart of its edge) to the partner of the image. -/
theorem semiconj_glue (j) : (glue δ ε number j).Semiconj Dart.flip Dart.flip :=
  semiconj_graft _ _

/-- If two darts have the same image under gluing, then they are the same dart at the same node, or
both lie on legs, one at its vertex and the other at the free end, and the first leg is on a
wire. -/
theorem eq_or_wire_of_glue_eq {j j' d d'} (same : glue δ ε number j d = glue δ ε number j' d') :
    j = j' ∧ d = d' ∨ ∃ i i' b, d = (.inl i, b) ∧ d' = (.inl i', !b) ∧ (ε i).isRight := by
  -- A leg does not get the name of an inner edge.
  have apart (j i b j' a) : (glue δ ε number j (.inl i, b)).1 ≠ .inr (j', number (.inr a)) := by
    cases h : ε i <;> simp [glue, nodeDart, h]
  obtain ⟨⟨i | a, b⟩, i' | a', b'⟩ := d, d'
  case inl.inr => exact absurd congr($same.1) (apart _ _ _ _ _)
  case inr.inl => exact absurd congr($same.1).symm (apart _ _ _ _ _)
  case inr.inr => simp_all [glue, graft]
  -- Two legs, with the bits `ε i` and `ε i'`.
  let dart := nodeDart δ (number ∘ .inl)
  obtain rfl | rfl := Bool.eq_or_eq_not b' b
  · -- The same ends: the bits have the same dart, which tells the node and the bit.
    have eq : dart j (ε i) = dart j' (ε i') := by simpa [glue, graft, Prod.ext_iff] using same
    have tells (c c') : dart j c = dart j' c' → j = j' ∧ c = c' := by
      obtain ⟨_ | _, _ | _⟩ := c, c' <;> grind [nodeDart, number.injective.eq_iff]
    exact .inl (by simpa using tells _ _ eq)
  · -- Opposite ends: the darts of the bits are partners. No bit has the free end of a leg.
    have eq : dart j (ε i) = (dart j' (ε i')).flip := by
      cases b <;> simpa [glue, graft, Prod.ext_iff, Dart.flip] using same
    have wire (c c') : dart j c = (dart j' c').flip → c.isRight := by
      obtain ⟨_ | _, _ | _⟩ := c, c' <;> simp [dart, nodeDart, Dart.flip]
    exact .inr ⟨i, i', b, rfl, rfl, wire _ _ eq⟩

variable [Fintype J]

namespace VertexModel

variable {D R : Type} [CommRing R] {bit : Bool ↪ D} {𝒟 : VertexModel (Fin (e + 1) ⊕ I) D}

variable (bit) in
/-- All data that the site `s` has on the inner darts of legs are bits, written by `bit : Bool ↪ D`.
If all sites have this property, the wires of the glued model carry bits. -/
def HasLegDataIn (s : 𝒟.Site) : Prop :=
  ∀ i a, ((.inl i, false), a) ∈ 𝒟.lettersAt s → a ∈ Set.range bit

variable (δ ε number 𝒟) in
/-- The vertex model with a copy of `𝒟` at each node `j : J`, in which legs of the copies are joined
along wires. A site is a node with a site of `𝒟`, and its darts are the images under `glue`. It is
the analogue of a tensor network with the partition function of `𝒟` as the tensor at each node
(`partitionFunction_glued`). -/
noncomputable abbrev glued : VertexModel (J × Fin ρ ⊕ J × N) D where
  Site := Σ _ : J, 𝒟.Site
  lettersAt s := (𝒟.lettersAt s.2).map (.map (glue δ ε number s.1) id)

/-- The list of darts at a glued site is the image under `glue` of that at the site of `𝒟`. -/
theorem darts_glued (s) : (glued δ ε number 𝒟).darts s =
    (𝒟.darts s.2).map (glue δ ε number s.1) := by
  simp [darts]

variable {φ : J → Multiset 𝒟.Site}

/-- The darts of glued sites are the images of the pairs of a node and a dart of a site there. -/
theorem dartsOf_glued : dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts) =
    (univ.1.sigma fun j => dartsOf ((φ j).map 𝒟.darts)).map fun p => glue δ ε number p.1 p.2 := by
  simp [Multiset.sigma, Multiset.bind_map, Multiset.bind_assoc, Multiset.map_bind, darts_glued,
    Function.comp_def]

/-- If the sites `φ j` at each node `j` form a disc, then no dart occurs twice after gluing. -/
theorem nodup_dartsOf_glued (disc : ∀ j, IsDisc ((φ j).map 𝒟.darts)) :
    (dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts)).Nodup := by
  -- The pairs of a node and a dart there are different. Of two pairs that are identified one is the
  -- outer end of a leg, and these do not occur.
  have outer (j i) : (.inl i, true) ∉ dartsOf ((φ j).map 𝒟.darts) :=
    (disc j).flip_notMem (List.mem_ofFn.2 ⟨i, rfl⟩)
  rw [dartsOf_glued]
  refine (univ.nodup.sigma fun j => (disc j).nodup).map_on fun ⟨j, d⟩ hd ⟨j', d'⟩ hd' same => ?_
  obtain ⟨rfl, rfl⟩ | ⟨i, i', b, rfl, rfl, -⟩ := eq_or_wire_of_glue_eq same
  · rfl
  · -- One of `b` and `!b` is true.
    cases b <;> grind [Multiset.mem_sigma]

/-- **A disc at each node.** Put the sites `φ j` at the node `j`, and let these be a configuration
of the glued model. Let the sites of `𝒟` form discs, and let the leg `0` of each node be a leg of
the glued graph, not an end of a wire (`input`). Then the sites at each node form a disc. By `input`
the leg `0` occurs exactly once at each node, which is enough for `FormsDiscs`; on a wire the darts
only have to pair up. -/
theorem IsConfiguration.isDisc_at_node {x}
    (hφ : (glued δ ε number 𝒟).IsConfiguration x (univ.1.sigma φ))
    (input : (ε 0).isLeft) (discs : FormsDiscs 𝒟.darts) (j) :
    IsDisc ((φ j).map 𝒟.darts) := by
  obtain ⟨r, input⟩ : ∃ r, ε 0 = .inl r := Sum.isLeft_iff.1 input
  -- A dart that is not on a wire occurs at the node as often as its image occurs at all.
  let here := dartsOf ((φ j).map 𝒟.darts)
  let all := dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts)
  have count (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      here.count d = all.count (glue δ ε number j d) := by
    -- The image comes from the pair `⟨j, d⟩` only.
    have only (p : Σ _, _) : glue δ ε number j d = glue δ ε number p.1 p.2 ↔ ⟨j, d⟩ = p := by
      grind [eq_or_wire_of_glue_eq]
    simp only [all, dartsOf_glued, Multiset.count_map, only]
    simp [here, ← Multiset.count_eq_card_filter_eq, Multiset.count_sigma]
  -- So it has the excess of its image.
  have same (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      excess Dart.flip here d = excess Dart.flip all (glue δ ε number j d) := by
    rw [excess_flip, excess_flip, count d hd, count d.flip hd, semiconj_glue]
  -- An inner edge stays an inner edge, and the leg `0` becomes the leg `(j, r)`. So the inner darts
  -- pair up and the leg `0` is counted once (`ClosesInside`).
  refine discs _ (closesInside_of_eq_one
    (fun a b => (same _ (by simp)).trans ?_) ((same _ (by simp)).trans ?_))
  · exact hφ.excess_inr_and_inl.1 _ b
  · simpa [glue, graft, input, nodeDart] using hφ.excess_inr_and_inl.2 (j, r)

variable {x : J × Fin ρ → Bool}

/-- A configuration is a set of sites whose darts pair up with equal data, but for the legs. Let
the bits `u` extend `x` and agree along the wires, and let `φ j` be a configuration of `𝒟` with the
bits `u j` on its legs. Then the union of the `φ j` is a configuration of the glued model with
the bits `x` on its legs. -/
theorem isConfiguration_glued {u} (agrees : AgreesOnWires δ x u)
    (hφ : ∀ j, 𝒟.IsConfiguration (bit ∘ u j ∘ ε) (φ j)) :
    (glued δ ε number 𝒟).IsConfiguration (bit ∘ x) (univ.1.sigma φ) := by
  -- The sites at each node pair up with the letters on its legs.
  let letter (j c) := (nodeDart δ (number ∘ .inl) j c, bit (u j c))
  have node (j) : PairsUp ((glued δ ε number 𝒟).lettersOf ((φ j).map (⟨j, ·⟩)))
      (univ.1.map fun i => letter j (ε i)) := by
    let f : _ × D → _ := Prod.map (glue δ ε number j) id
    have comm : f.Semiconj flipLetter flipLetter := fun c => Prod.ext (semiconj_glue j c.1) rfl
    have ends : (legLetters (bit ∘ u j ∘ ε)).map f = univ.1.map fun i => letter j (ε i) := by
      simp [portLetters, letter, f, glue, graft, Prod.map, -Fin.univ_val_map]
    exact excess_bind_map_eq f comm (fun _ => rfl) ends (hφ j)
  -- The letters at the two ends of a wire cancel.
  have wire (a) : ∑ j, excess flipLetter {letter j (.inr (a, true))} =
      ∑ j, -excess flipLetter {letter j (.inr (a, false))} :=
    Fintype.sum_equiv (.addRight (δ a.1)) _ _ fun j => by
      simp [← excess_map_self flipLetter_flipLetter, letter, nodeDart, agrees.received, Dart.flip]
  refine (pairsUp_bind node univ).trans ?_
  simp only [portLetters, ← Multiset.bind_singleton]
  calc excess flipLetter (∑ j, ∑ i, {letter j (ε i)})
    _ = ∑ c, ∑ j, excess flipLetter {letter j c} := by
        simp only [map_sum, ← ε.sum_comp, sum_comm (γ := J)]
    _ = ∑ r, ∑ j, excess flipLetter {letter j (.inl r)} := by
        simp [Fintype.sum_prod_type (α₂ := Bool), wire]
    _ = excess flipLetter (∑ l, {((.inl l, false), bit (x l))}) := by
        simp [Fintype.sum_prod_type_right, letter, nodeDart, agrees.own]

variable (input : (ε 0).isLeft) (discs : FormsDiscs 𝒟.darts)
include input discs

/-- **The genus after gluing.** Let the sites of `𝒟` form discs (`discs`), and let the leg `0` of
each node carry an own bit, so that it is on no wire (`input`). Take the graph of nodes and wires
(`nodeDart`), with the legs `0, …, e` of a node round it in this order. Let it have genus at most
`γ`, with one rim that meets the own bits `(j, r)` in the cyclic order of the list `legs`. Then each
glued site has a dart, and every configuration, repeats allowed, is a map of genus at most `γ`
(`FormsMaps`). -/
theorem formsMaps_glued {legs : List _}
    (genus : GenusLE (univ.1.map fun j => .ofFn (nodeDart δ (number ∘ .inl) j ∘ ε))
      (legs.map (.inl ·, false)) γ) :
    (glued δ ε number 𝒟).FormsMaps γ := by
  refine ⟨fun s => by simpa [darts_glued] using discs.ne_nil s.2, fun {x m} hm => ?_⟩
  -- Sort the family by nodes. The members `φ j` at a node form a disc, so no dart is repeated.
  obtain ⟨φ, rfl⟩ : ∃ φ, m = univ.1.sigma φ := by
    refine ⟨fun j => ∑ s, m.count ⟨j, s⟩ • {s}, Multiset.ext.2 fun ⟨j, s⟩ => ?_⟩
    simp [Multiset.count_sigma, Multiset.count_sum', Multiset.count_singleton]
  have disc (j) : IsDisc ((φ j).map 𝒟.darts) := hm.isDisc_at_node input discs j
  refine ⟨legs.map (.inl ·, false),
    GenusLE.isMapOfGenus ?_ (nodup_dartsOf_glued disc) (by simp [Dart.flip])⟩
  -- The glued list of the legs of a node is the rim of its disc.
  rw [Multiset.sigma, Multiset.map_bind]
  refine genus.bind fun j => ?_
  simpa [Function.comp_def, darts_glued, glue] using
    (disc j).genusLE.map (semiconj_glue (δ := δ) (ε := ε) (number := number) j)

variable (legData : ∀ s : 𝒟.Site, HasLegDataIn bit s)
include legData

/-- A configuration of the glued model comes from configurations at the nodes. Let the leg `0` of
each node not be on a wire, and let the sites of `𝒟` form discs and have bits on their legs. If the
union of sets `φ j` of sites is a configuration with the bits `x`, then each `φ j` is a
configuration of `𝒟` with bits `u j` on its legs, which extend `x` and agree along the wires. -/
theorem exists_agreesOnWires
    (hφ : (glued δ ε number 𝒟).IsConfiguration (bit ∘ x) (univ.1.sigma φ)) :
    ∃ u, AgreesOnWires δ x u ∧ ∀ j, 𝒟.IsConfiguration (bit ∘ u j ∘ ε) (φ j) := by
  -- The sites at a node form a disc.
  have disc (j) : IsDisc ((φ j).map 𝒟.darts) := hφ.isDisc_at_node input discs j
  -- No dart is repeated, so the data are values of a function `η` of the edge, and each disc is a
  -- configuration.
  have := Nonempty.intro ((0 : J), (ε 0).getLeft input)
  obtain ⟨η, inside, outside⟩ := hφ.exists_edge_data (nodup_dartsOf_glued disc)
  let datum (j a) := η (glue δ ε number j (a, false)).1
  have data (j) : 𝒟.HasEdgeData (.inl ·, false) (datum j ∘ .inl) (φ j) := by
    refine ⟨datum j, fun s hs c hc => ?_, fun _ => rfl⟩
    calc c.2 = η (glue δ ε number j c.1).1 :=
          inside ⟨j, s⟩ (by simpa [Multiset.mem_sigma]) _ (List.mem_map_of_mem hc)
      _ = _ := congrArg η (by simp only [glue, fst_graft])
  have paired (j) : 𝒟.IsConfiguration (datum j ∘ .inl) (φ j) :=
    ((data j).hasBoundary (disc j).toIsCombinatorialMap).excess_eq flipLetter_flipLetter
  -- Some site shows the datum of a leg, so it is a bit.
  have bits (j c) : η (nodeDart δ (number ∘ .inl) j c).1 ∈ Set.range bit := by
    obtain ⟨i, rfl⟩ := ε.surjective c
    obtain ⟨s, -, shown⟩ := (paired j).exists_mem_lettersAt_leg i
    exact legData s i _ shown
  choose u hu using bits
  -- These bits depend on the edge only.
  have agrees : AgreesOnWires δ x u :=
    { own j r := bit.injective ((hu ..).trans (outside _))
      received j a := bit.injective (by simp [hu, nodeDart]) }
  have legs (j) : bit ∘ u j ∘ ε = datum j ∘ .inl := funext fun i => hu j (ε i)
  exact ⟨u, agrees, fun j => legs j ▸ paired j⟩

/-- **The partition function after gluing.** Let the leg `0` of each node not be on a wire, and let
the sites of `𝒟` form discs and have bits on their legs. Give each glued site the entry `t` of its
site in `𝒟`. The partition function at `x` is the sum, over the bits `u` that extend `x` and agree
along the wires, of the product over the nodes `j` of the partition function of `𝒟` at `u j`. -/
theorem partitionFunction_glued (t : 𝒟.Site → R) :
    (glued δ ε number 𝒟).partitionFunction (t ·.2) (bit ∘ x) =
      ∑ u with AgreesOnWires δ x u, ∏ j, 𝒟.partitionFunction t (bit ∘ u j ∘ ε) := by
  -- Multiply out, and send bits `u` and configurations `φ j` to the union of these.
  simp only [partitionFunction, prod_univ_sum, sum_sigma']
  refine .symm (sum_bij (fun p _ => univ.sigma p.2) ?maps ?injective ?onto ?terms) <;>
    simp only [mem_sigma, Fintype.mem_piFinset, mem_filter_univ, Sigma.forall, and_imp]
  case terms => simp [prod_sigma]
  case maps => exact fun u φ => isConfiguration_glued
  case onto =>
    -- A configuration is the union of its parts at the nodes.
    intro K hK
    obtain ⟨φ, rfl⟩ : ∃ φ, univ.sigma φ = K := ⟨_, sigma_preimage_mk_of_subset K (subset_univ _)⟩
    obtain ⟨u, hu⟩ := exists_agreesOnWires input discs legData hK
    exact ⟨⟨u, φ⟩, hu, rfl⟩
  -- The union determines the configurations, and these determine the data on their legs.
  rintro u φ - hφ u' φ' - hφ' same
  obtain rfl : φ = φ' := funext fun j => Finset.ext fun s => by simpa using congr(⟨j, s⟩ ∈ $same)
  refine congrArg (Sigma.mk · φ) (funext fun j => funext (ε.surjective.forall.2 fun i => ?_))
  obtain ⟨s, hs, shown⟩ := (hφ j).exists_mem_lettersAt_leg i
  exact bit.injective (discs.formsMaps.eq_of_mem_lettersAt_leg (hφ' j) hs shown)

end VertexModel

end PlaneNet

end

/- Original module New.Seed.Diagonalization.NodeSurface -/
@[expose] public section

/-!
# A local value as the value of a surface

This file applies vertex reduction in the diagonal argument of step 1 (`NoVertexReduction`). Let
`2 ^ k` *nodes*, numbered modulo `2 ^ k`, have input bits and exchange words of `w` bits over fixed
distances, the *channels*. A *local value* `Φ` (`IsLocalValue`) is a sum of powers of `-1/2` over
the guesses, one at each node, that the nodes accept in this way. A *disc model* (`DiscModel`) is a
weighted count of plane graphs with given bits on the legs; its *size* is the number of bits for
names of edges and for exponents. Assume `ReducesVertices g t₀ t`: for copies of a disc model of
size `t₀`, with two exponents and fewer than `V / 4` legs in all,
the value with at most `g V` sites is near the value with at most `V` sites of copies of
one of size `t`. Main result (`exists_isSurface_of_isLocalValue`): for the `g`, the starting size
and the ranges of `k`, `w` and the data of a node that are listed there, `Φ` is within `1 / 8`,
modulo one, of the value of a translation-invariant vertex model of small genus (`IsSurface`). Small
genus lets `PatchEvaluation` cut its graphs into patches; `NoVertexReduction` says why there are
many nodes and tabulates the levels `σ s`.

1. Draw the circuit of a node on a planar grid. So the weighted count of its guesses, given its
   input and the words that it sends and receives, is the value of a disc model `𝒟₀`
   (`exists_discModel_eq_sum`).
2. Then `Φ = ∑ u, ∏ j, 𝒟₀ (u j)`, over the bits `u j` at the nodes such that each receives what
   another sends (`exists_eq_sum_valueModOne`). By assumption the copies of `𝒟₀` reduce to copies of
   some `𝒟`.
3. Join the nodes by *wires*, which in this file are edges, one for each bit of a word. The wires of
   a word are parallel and form a *ribbon*, which needs one handle (`exists_ribbons`).
4. Glue the copies of `𝒟` along the wires (`exists_isSurface_of_discModel`).
-/

open Finset Circuit
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

open Weight

variable {k ρ e w : ℕ} {A : Type} [HasCode A]

/-- The number of bits at a node, as read off an enumeration of them. -/
theorem succ_eq_of_equiv_nodeBit (ε : Fin (e + 1) ≃ NodeBit ρ w) : e + 1 = ρ + ρ * w * 2 := by
  simpa using Fintype.card_congr ε

/-- **Ribbons.** The wires for the bits of one word can be drawn parallel, so the genus grows with
the number of words, not of bits. Each of `2 ^ k` nodes has `ρ > 0` bits of its own, and sends and
receives a word of `w` bits on each of `ρ` channels (`NodeBit`). For some cyclic order `ε` of the
edges at a node, which starts with one of its own bits, and some order `legs` of the own bits of all
nodes, the graph with one vertex for each node (`nodeDart`) has genus at most `2 ^ k * ρ`, whatever
the lengths `δ` of the channels and the numbers of the wires are.
The first bit serves as the leg `0` of a disc (`FormsDiscs`), which must not lie on a wire.

A word is listed upwards at the sender and downwards at the receiver. Let two nodes send each other
the wires `a₁, a₂` and `b₁, b₂`. Without the own bits their lists are `a₁ a₂ b₂⁻¹ b₁⁻¹` and
`b₁ b₂ a₂⁻¹ a₁⁻¹`, that is `A B⁻¹` and `B A⁻¹` for `A = a₁ a₂` and `B = b₁ b₂`. So each word acts as
one edge, and bringing it next to its inverse costs at most one commutator, a handle. -/
theorem exists_ribbons (hρ : 0 < ρ) :
    ∃ (e : ℕ) (ε : Fin (e + 1) ≃ NodeBit ρ w) (legs : List _), (ε 0).isLeft ∧
      ∀ (δ : _ → Node k) (wire : _ → Node k),
        GenusLE (univ.1.map fun j => .ofFn (nodeDart δ wire j ∘ ε)) (legs.map (.inl ·, false))
          (2 ^ k * ρ) := by
  -- List the own bits, then the bits of each word, upwards at the sender and downwards at the
  -- receiver.
  obtain ⟨ρ, rfl⟩ := Nat.exists_eq_add_one.2 hρ
  let bits : List (Fin (ρ + 1)) := 0 :: .ofFn .succ
  let word : _ × Bool → List (NodeBit (ρ + 1) w) := fun (c, s) =>
    (if s then (List.finRange w).reverse else .finRange w).map fun l => .inr ((c, l), s)
  let order := bits.map .inl ++ univ.toList.flatMap word
  -- The list has all bits of a node and the right length, so it enumerates them.
  have length_eq : card (Fin order.length) = card (NodeBit (ρ + 1) w) := by
    simp [order, word, bits, apply_ite List.length]
    ring
  have mem_order (a) : a ∈ order := by
    rcases a with ⟨_ | _, _⟩ | ⟨_, _ | _⟩ <;> simp [order, word, bits, Prod.ext_iff]
  have enumerates : order.get.Bijective := (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun a => List.get_of_mem (mem_order a), length_eq⟩
  refine ⟨_, .ofBijective _ enumerates, univ.toList.flatMap fun j => bits.map (j, ·), rfl,
    fun δ wire G _ f odd => ?_⟩
  -- The product `g j` round a node is the product `own j` of its own bits, times the products
  -- `h j p` along the words that it sends or receives.
  let g (j) := ((List.ofFn (nodeDart δ wire j ∘ order.get)).map f).prod
  let own (j) := ((bits.map .inl).map (f ∘ nodeDart δ wire j)).prod
  let h (j p) := ((word p).map (f ∘ nodeDart δ wire j)).prod
  have g_eq (j) : g j = own j * (univ.toList.map (h j)).prod := by
    simp only [g, ← List.map_ofFn (g := nodeDart δ wire j), List.ofFn_get]
    simp [order, own, h, List.flatMap_def, List.prod_flatten, Function.comp_def]
  have at_node (j) : conjClass (own j) ≤ conjClass (g j) * ∏ p, conjClass (h j p)⁻¹ := by
    grw [eq_mul_inv_of_mul_eq (g_eq j).symm, conjClass_mul_le, List.prod_inv_reverse,
      conjClass_prod_le (.reverse _)]
    simp
  -- The receiver of a word reads the inverse of what the sender reads. This gives one commutator.
  have inverse (j c) : (h j (c, true))⁻¹ = h (j + δ c) (c, false) := by
    simp [h, word, nodeDart, Function.comp_def, List.prod_reverse_noncomm, ← odd.eq, Dart.flip]
  have received (c) : ∏ j, conjClass (h j (c, true))⁻¹ = ∏ j, conjClass (h j (c, false)) :=
    Fintype.prod_equiv (.addRight (δ c)) _ _ fun j => congrArg _ (inverse j c)
  -- The boundary word is the product of the `own j`.
  rw [Multiset.map_map]
  calc _ = conjClass (univ.toList.map own).prod := by
        simp [own, nodeDart, List.flatMap_def, List.prod_flatten, Function.comp_def]
    _ ≤ ∏ j, conjClass (own j) := by simpa using conjClass_prod_le (univ.toList.map own)
    _ ≤ (∏ j, conjClass (g j)) *
          ∏ c, ∏ j, conjClass (h j (c, false)) * conjClass (h j (c, false))⁻¹ := by
        grw [at_node, prod_mul_distrib, prod_comm]
        simp only [Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib, received, le_rfl]
    _ ≤ (∏ j, conjClass (g j)) * commutators G ^ (2 ^ k * (ρ + 1)) := by
        grw [conjClass_mul_conjClass_inv_le]
        simp [pow_mul]

/-- A family of at most `2 ^ n` descriptions `row u` of vertices (`TileRow`), each with at least one
half-edge, is the family of tiles of a periodic model `𝒬`, a table with `2 ^ n` rows: the rows of
`𝒬` that are not blank are in bijection with the indices `u`, and the row for `u` is `row u`. Here
`2 ^ k` is the number of nodes, `ρ` that of the legs of a node and `c + 1` that of exponents. -/
theorem exists_periodicVertexModel {n c : ℕ} {T : Type} [Fintype T] (few : card T ≤ 2 ^ n)
    (row : T → TileRow k ρ n c) (ne : ∀ u, (row u).1.val ≠ []) :
    ∃ (𝒬 : PeriodicVertexModel k ρ n c) (tile : 𝒬.Tile ≃ T), ∀ τ : 𝒬.Tile, 𝒬 τ = row (tile τ) := by
  -- Give each row a number, and leave the other rows blank.
  obtain ⟨key⟩ : Nonempty (T ↪ Node n) := Function.Embedding.nonempty_of_card_le (by simpa)
  let 𝒬 : PeriodicVertexModel k ρ n c := Function.extend key row fun _ => (⟨[], by simp⟩, 0)
  have written (u) : 𝒬 (key u) = row u := key.injective.extend_apply ..
  have numbered (τ) : (𝒬 τ).1.val ≠ [] ↔ τ ∈ Set.range key := by
    refine ⟨fun used => by_contra fun absent => ?_, fun ⟨u, eq⟩ => by simp [← eq, written, ne]⟩
    simp [𝒬, Function.extend_apply' _ _ _ absent] at used
  exact ⟨𝒬, (Equiv.subtypeEquivRight numbered).trans (Equiv.ofInjective _ key.injective).symm,
    by simp [← written, Equiv.apply_ofInjective_symm]⟩

open Classical VertexModel DiscModel in
/-- **Gluing.** Let `2 ^ k` nodes with `ρ > 0` bits of their own exchange words on `ρ` channels. For
some order `ε` of the bits of a node and all lengths `δ` of the channels, copies of any disc model
`𝒟` of a size `t > 0` with `t ^ 4 ≤ k` that have the bit `ε i` on the leg `i` and are joined by
wires (`glued`) form a surface `𝒬` (`IsSurface`), for the caps that allow `v` sites for each copy.
The value of `𝒬` at the data `x`, which the own bits spell, is the sum, over the bits `u` that agree
along the wires, of the values of the copies with this number of sites. -/
theorem exists_isSurface_of_discModel {t c v : ℕ} (hρ : 0 < ρ) (cap : Fin c → ℕ) (pos : 0 < t)
    (ht : t ^ 4 ≤ k) :
    ∃ (e : ℕ) (ε : Fin (e + 1) ≃ NodeBit ρ w), ∀ δ (𝒟 : DiscModel e t c),
      ∃ 𝒬 : PeriodicVertexModel k ρ (t ^ 4) (c + 1), 𝒬.IsSurface (caps t (2 ^ k * v) cap) v ∧
        ∀ x : Node k → A, 𝒬.valueModOne (caps t (2 ^ k * v) cap) x =
          ∑ u with AgreesOnWires δ (inputBits x) u, 𝒟.valueModOne cap (2 ^ k * v) (u · ∘ ε) := by
  -- Order the legs so that the wires of a word form a ribbon.
  obtain ⟨e, ε, _, input, genus⟩ := exists_ribbons (k := k) (w := w) hρ
  refine ⟨e, ε, fun δ 𝒟 => ?_⟩
  -- Number the wires that a node sends and its inner edges.
  have short : t ≤ k := (Nat.le_self_pow four_ne_zero t).trans ht
  have few : ρ * w + card 𝒟.Name ≤ 2 ^ k := by
    grw [← short, ← 𝒟.card_edge, succ_eq_of_equiv_nodeBit ε]
    omega
  obtain ⟨number⟩ : Nonempty (Fin ρ × Fin w ⊕ 𝒟.Name ↪ Node k) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  -- Translation by `j` takes the disc at `0` to the disc at `j`. So the glued discs form a periodic
  -- model, with the sites at the node `0` as tiles.
  have moved (j d) :
      (glue δ ε number 0 d).map (PeriodicEdge.translate j) id = glue δ ε number j d := by
    obtain ⟨i | a, b⟩ := d
    · cases input : ε i <;> simp [glue, graft, nodeDart, input, add_comm]
    · simp [glue, graft]
  -- Write the sites with bits on their legs into a table `𝒬`, so that wires carry bits.
  let row (u : {s : 𝒟.vertexModel.Site // HasLegDataIn constantString s}) :
      TileRow k ρ (t ^ 4) (c + 1) :=
    (⟨(glued δ ε number 𝒟.vertexModel).lettersAt ⟨0, u.1⟩, by simp [𝒟.length_le]⟩,
      (𝒟.exponent u).code k)
  obtain ⟨𝒬, tile, tile_eq : ∀ τ : 𝒬.Tile, 𝒬 τ = row (tile τ)⟩ := exists_periodicVertexModel
    (by grw [Fintype.card_subtype_le, 𝒟.card_site, Nat.div_le_self]) row
    fun u => by simpa [row, darts] using 𝒟.formsDiscs.ne_nil u
  -- The tiles form a model `𝒯` of discs: `𝒟` without the sites that have other data on a leg.
  let 𝒯 : VertexModel _ _ := { Site := 𝒬.Tile, lettersAt τ := 𝒟.vertexModel.lettersAt (tile τ) }
  have discs : FormsDiscs 𝒯.darts := 𝒟.formsDiscs.comp (tile ·) fun _ => rfl
  let entry (τ) := 𝒟.table (tile τ)
  -- It has the value of `𝒟`, as a configuration with bits on the legs uses no dropped site.
  have kept (u) : 𝒯.partitionFunction entry (constantString ∘ u) = 𝒟.value u := by
    have maps : 𝒟.vertexModel.FormsMaps 0 := 𝒟.formsDiscs.formsMaps
    refine maps.partitionFunction_eq_of_injective (tile ·) (f := id) Function.injective_id
      (fun _ => rfl) (fun _ => rfl) (by simp [𝒯]) (Subtype.val_injective.comp tile.injective)
      (fun _ => rfl) fun K hK s hs _ => ?_
    have bits : HasLegDataIn constantString s :=
      fun i a mem => ⟨u i, (maps.eq_of_mem_lettersAt_leg hK hs mem).symm⟩
    exact ⟨tile.symm ⟨s, bits⟩, by simp⟩
  -- Their glued copies are the sites of `𝒬`, as translation moves the disc at `0` to its node.
  have model_eq : 𝒬.vertexModel = glued δ ε number 𝒯 := by
    refine congrArg (VertexModel.mk _) (funext fun s => ?_)
    simp [tile_eq, row, 𝒯, moved, ShortList.map]
  -- The residues of the exponents give the reading, as there are few sites.
  have read_eq (cap K) : 𝒬.weight cap K = read cap (∏ s ∈ K, entry s.2) := by
    have card_le : #K ≤ 2 ^ (2 * k) := by
      grw [card_le_univ, Fintype.card_sigma, Fintype.card_subtype_le, Fintype.card_fin, ht]
      simp [two_mul, pow_add]
    simp only [PeriodicVertexModel.weight, tile_eq]
    exact (read_prod_eq card_le fun s i => by grw [𝒟.abs_le, short]).symm
  set κ := caps t (2 ^ k * v) cap
  have surface : 𝒬.IsSurface κ v :=
    { formsMaps := model_eq ▸ formsMaps_glued input discs (genus ..)
      capped K counts := by
        -- A product of terms that does not read as zero is within the caps.
        rw [read_eq, prod_term, read_dyadic] at counts
        exact 𝒟.card_le_of_le_caps pos (ite_ne_right_iff.1 counts).1 }
  refine ⟨𝒬, surface, fun x => ?_⟩
  -- Once the bits `u` on all legs are fixed, the discs are independent. Here `model_eq` is used.
  let Z := 𝒬.vertexModel.partitionFunction (entry ·.2) (constantString ∘ inputBits x)
  have independent : Z = ∑ u with AgreesOnWires δ (inputBits x) u,
      ∏ j, 𝒯.partitionFunction entry (constantString ∘ u j ∘ ε) := by
    convert! partitionFunction_glued (number := number) input discs (tile · |>.prop) entry
  -- Reading is additive.
  calc 𝒬.valueModOne κ x
    _ = read κ Z := by
        unfold Z
        rw [partitionFunction, map_sum]
        exact sum_congr rfl fun K _ => read_eq κ K
    _ = read κ (∑ u with AgreesOnWires δ (inputBits x) u, ∏ j, 𝒟.value (u j ∘ ε)) := by
        simp only [independent, kept]
    _ = ∑ u with AgreesOnWires δ (inputBits x) u, read κ (∏ j, 𝒟.value (u j ∘ ε)) := map_sum ..

open Classical in
/-- **Weighted counts of guesses are values of disc models.** This draws the circuit of a node as a
plane graph, so that its vertices can be reduced. Let circuits with at most `σ s` gates of
`t ^ 4 + 8` bits find, for a guess `r`, each bit of `shown r`, a verdict `p r` and a number
`a r < 2 ^ n`. Let `σ s` also bound `2 ^ n` and the lengths of `r` and `shown r`. Put
`M = σ (s + 40)`, which leaves room for a grid that draws the circuit, and let `M ≤ 2 ^ t`. There is
a disc model `𝒟` of size `16 t` (`DiscModel`) as follows. Take `I ≤ V` copies, with the bits `u j`
on the legs of the copy `j`. Their value with `M V` sites is the sum of `∏ j, (-2) ^ (-a (r j))`
over the guesses `r j` with `p (r j)` that show the bits `u j`. The factor `16` leaves room to name
the edges by certificates of planarity (`FormsDiscs.exists_discModel`). The model has two exponents
only, so the list `![]` of further caps is empty. -/
theorem exists_discModel_eq_sum {T : Type} [HasCode T] {n s t : ℕ} {σ : GrowthScale}
    {shown : T → Bits (e + 1)} {p : T → Prop} {a : T → Fin (2 ^ n)}
    (shows : ∀ i, HasCircuitOfLevel (t ^ 4) σ s (shown · i))
    (finds : HasCircuitOfLevel (t ^ 4) σ s fun r => (p r, a r))
    (legs : e + 1 ≤ σ s) (short : size T ≤ σ s) (small : 2 ^ n ≤ σ s)
    (m_le : σ (s + 40) ≤ 2 ^ t) :
    ∃ 𝒟 : DiscModel e (16 * t) 0, ∀ {I V : ℕ}, I ≤ V → ∀ u : Fin I → _,
      𝒟.valueModOne ![] (σ (s + 40) * V) u = (∑ r : Fin I → T with
        ∀ j, shown (r j) = u j ∧ p (r j), ∏ j, ((-2) ^ (a (r j)).1)⁻¹ : ℝ) := by
  -- The scale gives `2 ^ 8 ≤ σ (s + 40)`, so `t ≥ 8`.
  have ht : 8 ≤ t := (Nat.pow_le_pow_iff_right one_lt_two).1 (m_le.trans' (by level))
  -- A grid with at most `m` vertices counts the guesses with the exponent `i`.
  have digits : n ≤ σ s := n.lt_two_pow_self.le.trans small
  have tests (i) : HasCircuitOfLevel (t ^ 4) σ (s + 30) fun r => (shown r, p r ∧ a r = i) := by
    first_order [HasCircuitOfLevel.pi shows (by simpa), finds.fst, finds.snd]
  let m := σ (s + 39)
  let G (i) (x : Fin (e + 1) → Bits (t ^ 4 + 8)) : ℤ :=
    #{r | constantString ∘ shown r = x ∧ p r ∧ a r = i}
  have fills (i) : IsPlanarCount m (e + 1) (G i) := by
    convert! (isPlanarCount_of_hasCircuitOfLevel e.succ_pos (tests i)).mono (k := m)
      (by grw [sq]; level)
  -- It gets the exponents `i` and `χ`, of which the second is larger and pays for the vertices.
  let χ := (16 * t) ^ 4 * σ (s + 40)
  let τ (i : Fin (2 ^ n)) : Exponent 2 := ![i, χ]
  let F (x) := ∑ i, G i x • term (τ i)
  have paid : 2 * (16 * t) ^ 4 * m ≤ χ := by
    grw [mul_comm 2, mul_assoc, show 2 * m ≤ σ (s + 40) by level]
  have larger (i : Fin (2 ^ n)) : i ≤ χ :=
    i.2.le.trans (le_mul_of_one_le_of_le (by bound) (by level))
  let Y := 2 ^ (15 * t)
  have χ_le : χ ≤ Y := by log_bound
  have bounded (i : Fin (2 ^ n)) : ∀ j, |τ i j| ≤ Y := by
    simp [τ, (larger i).trans χ_le, χ_le]
  -- There are few data, vertices, legs and grids, in the measure that `exists_discModel` asks.
  have wide : t ≤ t ^ 4 := Nat.le_self_pow four_ne_zero t
  have data : card (Bits (t ^ 4 + 8)) ≤ 2 ^ (3 * t ^ 4) := by
    rw [Fintype.card_pi_const, Fintype.card_bool]
    log_bound
  have vertices : m ≤ 2 ^ t := m_le.trans' (by level)
  have edges : e + 1 ≤ 2 ^ t := m_le.trans' (by level)
  have terms : card (Fin (2 ^ n)) ≤ 2 ^ (120 * t ^ 4) := by
    grw [Fintype.card_fin, show 2 ^ n ≤ σ (s + 40) by level]
    log_bound
  -- So the grids may be put in place of one vertex that holds all legs and has the tensor `F`.
  have draws {ℓ} (degree : e + 1 = ℓ) :
      IsSumOfPlanarTerms (2 * (16 * t) ^ 4) (120 * t ^ 4) (2 ^ t) Y (F <| · ∘ .cast degree) := by
    subst degree
    refine ⟨Fin (2 ^ n), inferInstance, G, τ, terms, fun i => ?_, fun _ => rfl⟩
    -- The term `i` has a grid with `m` vertices, and its exponents pay for them.
    exact ⟨m, vertices, fills i, Int.ofNat_le.2 (le_add_left paid), bounded i⟩
  obtain ⟨𝒟, value_eq⟩ := formsDiscs_legDarts.exists_discModel ht data (F := (F <| ·.2 ∘ _))
    (fun _ => draws List.length_ofFn.symm) Nat.one_le_two_pow edges constantString
  -- One copy has the total weight of the guesses that show its bits.
  have total (u) : 𝒟.value u = ∑ r with shown r = u ∧ p r, term (τ (a r)) :=
    calc 𝒟.value u = F (constantString ∘ u) := (value_eq _).trans (partitionFunction_legDarts ..)
      _ = ∑ i, ∑ r ∈ {r | shown r = u ∧ p r} with a r = i, term (τ i) := by
          simp [F, G, constantString.injective.comp_left.eq_iff, filter_filter, and_assoc]
      _ = ∑ r with shown r = u ∧ p r, term (τ (a r)) := sum_fiberwise' ..
  refine ⟨𝒟, fun {I V} few u => ?_⟩
  -- Multiply out. The caps keep each product of terms, so it reads as its coefficient.
  have within : I * χ ≤ (16 * t) ^ 4 * (σ (s + 40) * V) := by grw [few, mul_comm, mul_assoc]
  simp only [DiscModel.valueModOne, total, prod_univ_sum, map_sum, QuotientAddGroup.mk_sum]
  exact sum_congr (by ext; simp) fun r _ => read_prod_term (fun j => larger (a (r j))) within

open Classical in
/-- **A local value is a sum of values of copies of one disc model.** Let `Φ` be a local value of
`2 ^ k` nodes with words of `w ≤ σ 70` bits and gates of `t₀ ^ 4 + 8` bits
(`IsLocalValue`), let `σ 1100 ≤ 2 ^ t₀`, so that the circuit of a node fits into the disc model, and
let `σ 40` bits suffice to spell the number and data of a node (`inputBits`). Take any order `ε` of
the bits of a node with `σ 40` channels, and any `V ≥ 2 ^ k`. There are lengths `δ` of the channels
and a disc model `𝒟` of size `16 t₀`, such that `Φ` is the sum, over the bits `u` that agree along
the wires (`AgreesOnWires`), of the values with `σ 1100 * V` sites of copies of `𝒟` at the bits
`u j`. -/
theorem exists_eq_sum_valueModOne {t₀ V : ℕ} {σ : GrowthScale} {Φ : (Node k → A) → UnitAddCircle}
    (hΦ : IsLocalValue (t₀ ^ 4) σ w Φ) (hw : w ≤ σ 70) (top : σ 1100 ≤ 2 ^ t₀)
    (hV : 2 ^ k ≤ V) (short : size (Node k × A) ≤ σ 40) (ε : Fin (e + 1) ≃ NodeBit (σ 40) w) :
    ∃ (δ : _) (𝒟 : DiscModel e (16 * t₀) 0), ∀ α, Φ α =
      ∑ u with AgreesOnWires δ (inputBits α) u, 𝒟.valueModOne ![] (σ 1100 * V) (u · ∘ ε) := by
  obtain ⟨Ω, _, n, _, _, coded, small, decided, Φ_eq⟩ := hΦ
  obtain ⟨C⟩ := decided.exists_channels
  have ⟨hk, hA⟩ : k ≤ σ 40 ∧ size A ≤ σ 40 := by grind [size_prod, size_fin_two_pow (n := k)]
  -- The value of `𝒟` sums over the states `t` of a node that are accepted and show the given bits
  -- of input and words.
  let shown (t : C.State) : NodeBit (σ 40) w → Bool
    | .inl i => paddedCode _ ((C.own t).map id Prod.fst) i
    | .inr ((c, l), b) => C.word c b t l
  -- Each shown bit has a circuit, and there are few of them.
  have legs : e + 1 ≤ σ 1060 := (succ_eq_of_equiv_nodeBit ε).trans_le (by level)
  have bit : ∀ b, HasCircuitOfLevel (t₀ ^ 4) σ 1060 (shown · b)
    | .inl i => by first_order [C.owns]
    | .inr ((c, l), b) => by first_order [C.words c b]
  obtain ⟨𝒟, value_eq⟩ := exists_discModel_eq_sum (shown := (shown · ∘ ε)) (bit <| ε ·)
    (C.outs.mono (by omega)) legs (C.size_le.trans (by level)) (by level) top
  refine ⟨C.δ, 𝒟, fun α => ?_⟩
  -- The bits of the states for the guesses `ω` agree along the wires.
  let state (ω : Node k → Ω) := C.run (Function.prod α ω)
  have solves (ω) := (C.unique _ (state ω)).2 rfl
  have agrees (ω) : AgreesOnWires C.δ (inputBits α) fun j => shown (state ω j) := by
    constructor <;> simp [shown, inputBits, solves]
  -- Conversely, states whose bits agree are the solution for the guesses that they hold. For the
  -- own bits tell number and data, and each node receives what another sends.
  let guess (t : Node k → C.State) (j) := (C.own (t j)).2.2
  have guess_state (ω) : guess (state ω) = ω := by simp [guess, solves]
  have state_guess (t) (agrees : AgreesOnWires C.δ (inputBits α) fun j => shown (t j)) :
      state (guess t) = t := by
    have input (j) : (C.own (t j)).map id Prod.fst = (j, α j) :=
      paddedCode_injective short (funext (agrees.own j))
    have received (j c) : C.word c true (t j) = C.word c false (t (j + C.δ c)) :=
      funext fun l => agrees.received j (c, l)
    exact .symm ((C.unique ..).1 ⟨by simpa [Prod.ext_iff, guess] using input, received⟩)
  -- So match the guesses with their states, and sort these by the bits `u` that they show. The
  -- states that show `u` have the total weight that `𝒟` counts (`value_eq`).
  let weight (t : Node k → C.State) : UnitAddCircle :=
    if ∀ j, (C.out (t j)).1 then (∏ j, ((-2) ^ (C.out (t j)).2.1)⁻¹ : ℝ) else 0
  calc Φ α
    _ = ∑ ω, weight (state ω) := by simp [Φ_eq, weight, state, C.out_run, ← sum_filter]
    _ = ∑ t with AgreesOnWires C.δ (inputBits α) fun j => shown (t j), weight t :=
        sum_nbij' state guess (by simp [agrees]) (by simp) (fun ω _ => guess_state ω)
          (by simpa using state_guess) fun _ _ => rfl
    _ = ∑ u with AgreesOnWires C.δ (inputBits α) u,
          ∑ t with (fun j => shown (t j)) = u, weight t := by
        simp [sum_fiberwise_eq_sum_filter]
    _ = _ := by
        simp [value_eq hV, weight, ← sum_filter, filter_filter, forall_and,
          ε.surjective.right_cancellable, funext_iff (α := Node k)]

/-- **A local value is near the value of a surface.** Assume that the number of sites of disc models
can be divided by `σ 1100` while the size goes from `16 t₀` to `t` (`ReducesVertices`). Let
`t ^ 4 ≤ k ≤ σ 0` and `σ 40 < b ≤ σ 60`, where `b` sets the length of the words. Let `Φ` be a local
value of `2 ^ k` nodes with data in `A`, words of `b * σ 40` bits and gates of `t₀ ^ 4 + 8` bits
(`IsLocalValue`), and let `σ 40` bits suffice to spell the number and data of a node. Then at all
data `α` the value `Φ α` is within `1 / 8` modulo one of the value of a surface `𝒬` with `σ 40` legs
at each node, `2 ^ (t ^ 4)` rows and `b * σ 43` sites for each node (`IsSurface`). The entries of
`𝒬` are terms with `c + 1` exponents, and `cap` lists upper bounds for the total exponents;
`cap 0` bounds the power of `-1/2`. Both `c` and `cap` are chosen before `A` and `Φ`, as the
diagonal argument fixes them first.

The numbers: the circuit of a node is drawn with at most `σ 1100 ≤ 2 ^ t₀` vertices, as a disc model
of size `16 t₀`. A node has about `2 b * σ 40 ^ 2` legs at most, and `ReducesVertices` asks for more
than four sites for each leg; hence the level `43`. By `t ^ 4 ≤ k` edges can be named by a node and
a number below `2 ^ k`. By `t ^ 4 ≤ σ 0` and `b ≤ σ 60` the cap on the power of `1/2`, which is
`t ^ 4` for each site, is at most `σ 70` for each node. -/
theorem exists_isSurface_of_isLocalValue {t₀ t b : ℕ} {σ : GrowthScale}
    (shrinks : ReducesVertices (σ 1100) (16 * t₀) t) (top : σ 1100 ≤ 2 ^ t₀)
    (k_mem : k ∈ Set.Icc (t ^ 4) (σ 0)) (b_mem : b ∈ Set.Ioc (σ 40) (σ 60)) :
    ∃ c ≤ t, ∃ cap : Fin (c + 1) → ℕ, cap 0 ≤ 2 ^ k * σ 70 ∧
      ∀ {A : Type} [HasCode A] {Φ : (Node k → A) → UnitAddCircle},
        size (Node k × A) ≤ σ 40 → IsLocalValue (t₀ ^ 4) σ (b * σ 40) Φ →
        ∃ 𝒬 : PeriodicVertexModel k (σ 40) (t ^ 4) c,
          𝒬.IsSurface cap (b * σ 43) ∧
          ∀ α, ‖𝒬.valueModOne cap α - Φ α‖ ≤ 1 / 8 := by
  -- The number `V` of sites fixes the caps.
  classical
  obtain ⟨lt_b, b_le⟩ := b_mem
  let V := 2 ^ k * (b * σ 43)
  obtain ⟨c, hc, cap, discs⟩ := shrinks V
  have halves : t ^ 4 * V ≤ 2 ^ k * σ 70 := by
    grw [mul_left_comm, k_mem.1.trans k_mem.2]
    exact Nat.mul_le_mul_left _ (by level)
  refine ⟨c + 1, hc, DiscModel.caps t V cap, halves, fun {A _ Φ} fits hΦ => ?_⟩
  -- Order the legs of a node so that copies of a disc can be glued.
  obtain ⟨e, ε, glues⟩ :=
    exists_isSurface_of_discModel (w := b * σ 40) (A := A) (σ.one_le 40) cap hc.pos k_mem.1
  -- The copies have `E < V / 4` legs in all, at least one each.
  have legs : 4 * (e + 1) < b * σ 43 :=
    calc _ < b * (8 * σ 40 * σ 40 + 4) := by rw [succ_eq_of_equiv_nodeBit ε]; lia
      _ ≤ _ := Nat.mul_le_mul_left _ (by level)
  let E := 2 ^ k * (e + 1)
  have many : 4 * E < V := by simpa [E, V, mul_left_comm 4]
  have nodes : 2 ^ k ≤ E := Nat.le_mul_of_pos_right _ e.succ_pos
  -- The value is a sum, over the bits that agree along the wires, of values of copies of a disc
  -- `𝒟₀` with `σ 1100 * V` sites. They reduce to discs `𝒟` with `V` sites; glue these.
  obtain ⟨δ, 𝒟₀, Φ_eq⟩ := exists_eq_sum_valueModOne (V := V) hΦ (by level) top (by omega) fits ε
  obtain ⟨𝒟, near⟩ : ∃ 𝒟 : DiscModel e t c, ∀ x : Node k → Bits (e + 1),
      ‖𝒟.valueModOne cap V x - 𝒟₀.valueModOne ![] (σ 1100 * V) x‖ ≤ (2 ^ V)⁻¹ :=
    discs (2 ^ k) 𝒟₀ many
  obtain ⟨𝒬, surface, value_eq⟩ := glues δ 𝒟
  refine ⟨𝒬, surface, fun α => ?_⟩
  -- At most `2 ^ E` errors add up.
  have room : E + 3 ≤ V := by grind [k.two_pow_pos]
  rw [value_eq, Φ_eq, ← sum_sub_distrib]
  calc _ ≤ 2 ^ E * (2 ^ V : ℝ)⁻¹ := by
        grw [norm_sum_le_of_le _ fun u _ => near _, sum_const, card_le_univ]
        simp [E, ← Fintype.card_congr ε, pow_mul']
    _ ≤ 2 ^ E * (2 ^ (E + 3))⁻¹ := by gcongr; exact one_le_two
    _ = 1 / 8 := by field

end PlaneNet

end

/- Original module Lib.Circuit.FirstOrder -/
@[expose] public section

/-!
# Circuits for quantifiers and counting over multisets

The processors in the diagonal argument of step 1 (Seed) test sets of vertices and half-edges: that
every member has some property, or that one multiset has at most as many elements as another. This
file gives circuits for such tests. A circuit *of level* `s` has at most `σ s` gates of `ℓ + 8` bits
(`HasCircuitOfLevel`); as `σ s ^ 2 ≤ σ (s + 1)`, one more level absorbs a product of two sizes.

Circuits hold a multiset as the entries (`items`) of an array, some of whose places may stay empty.
Sums, multiples, images and filters of such multisets are again the entries of explicit arrays, and
a quantifier over the entries runs over the places; the tactic `first_order` applies these equations
(`Lib.Circuit.Code`) along an expression such as `∀ a ∈ m x, a ∈ m' x`. What remains are circuits
for finite sums (`finsetSum`) and for comparing cardinalities (`card_le_card`). They are
used in `New.Seed.Diagonalization`.

Reference: Barrington, Immerman, Straubing, On uniformity within NC¹, JCSS 41, 1990.
-/

open Finset
open Fintype (card)

namespace Circuit

variable {α β γ J K : Type} [HasCode α] [HasCode β] [HasCode γ] [Fintype J] [Fintype K]
  {ℓ : ℕ} {σ : GrowthScale} {s Q : ℕ}

variable (ℓ σ s Q) in
/-- The multiset `m x` is *listed at level* `s` *in* `Q` *places*: a circuit of level `s` writes its
elements into an array with at most `Q` places, some of which may stay empty. For example,
`(some a, none, some a)` lists `{a, a}` in three places (`items` is the multiset of the entries).
Other circuits can then run through the elements. -/
@[fun_prop] def IsListed (m : γ → Multiset α) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : γ → J → Option α),
    card J ≤ Q ∧ HasCircuitOfLevel ℓ σ s g ∧ m = fun x => items (g x)

/-- A multiset that is listed in `Q` places has at most `Q` elements. -/
theorem IsListed.card_le {m : γ → Multiset α} (listed : IsListed ℓ σ s Q m) (x) :
    (m x).card ≤ Q := by
  obtain ⟨_, _, g, places, -, rfl⟩ := listed
  exact (card_items_le (g x)).trans places

namespace HasCircuitOfLevel

omit [Fintype J] [Fintype K] in
/-- Two arrays side by side: a place belongs to one of them. -/
@[fun_prop] theorem sumElim {f : γ → J → α} {g : γ → K → α}
    (hf : ∀ j, HasCircuitOfLevel ℓ σ s (f · j)) (hg : ∀ k, HasCircuitOfLevel ℓ σ s (g · k))
    (p : J ⊕ K) : HasCircuitOfLevel ℓ σ s fun x => Sum.elim (f x) (g x) p :=
  p.rec hf hg

variable {g : γ → J → Option α}

@[fun_prop] theorem isListed (easy : HasCircuitOfLevel ℓ σ s g) (places : card J ≤ Q) :
    IsListed ℓ σ s Q fun x => items (g x) := ⟨J, _, g, places, easy, rfl⟩

/-- If addition has a circuit of level `s`, then a circuit of level `s + 10` adds up at most `σ s`
values (`∑ j`). -/
@[fun_prop] theorem finsetSum [AddCommMonoid α] (few : card J ≤ σ s)
    (add : HasCircuitOfLevel ℓ σ s fun z : α × α => z.1 + z.2) :
    HasCircuitOfLevel ℓ σ (s + 10) fun r : J → α => ∑ j, r j := by
  -- Run through the indices, and add the values to a running sum.
  have loop : HasCircuitOfLevel ℓ σ (s + 10) fun r : J → α => univ.toList.foldr (r · + ·) 0 :=
    foldr (fun j => by first_order [add]) _ _ (by rw [length_toList]; level)
  exact loop.congr fun r => by rw [← sum_map_toList, List.sum_eq_foldr, List.foldr_map]

open scoped Fin.CommRing in
/-- **Comparing cardinalities.** If two arrays with at most `σ s` places have circuits of level `s`,
then a circuit of level `s + 70` decides whether the first has at most as many entries as the
second. -/
@[fun_prop] theorem card_le_card {g' : γ → K → Option β} (easy : HasCircuitOfLevel ℓ σ s g)
    (few : card J ≤ σ s) (easy' : HasCircuitOfLevel ℓ σ s g') (few' : card K ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 70) fun x => (items (g x)).card ≤ (items (g' x)).card := by
  -- Count by adding ones modulo a power of two that exceeds the numbers of places (`finsetSum`),
  -- and compare the two results (`lt`).
  have count {δ : Type} {m : Multiset δ} (le : m.card ≤ σ s) :
      m.card = (m.map fun _ => (1 : Fin (2 ^ σ s))).sum := by
    simp [Fin.val_natCast, Nat.mod_eq_of_lt (le.trans_lt Nat.lt_two_pow_self)]
  suffices HasCircuitOfLevel ℓ σ (s + 70) fun x =>
      ¬((items (g' x)).map fun _ => (1 : Fin (2 ^ σ s))).sum <
        ((items (g x)).map fun _ => 1).sum by
    simpa only [count ((card_items_le _).trans few), count ((card_items_le _).trans few'),
      ← not_lt, ← Fin.lt_def]
  -- A sum over the entries is a sum over the places, to which the empty ones add zero.
  first_order [easy, easy']

/-- A given number `n ≤ σ s` is the number of entries of a constant array, so it may stand for the
second array in `card_le_card`. -/
@[fun_prop] theorem card_le (easy : HasCircuitOfLevel ℓ σ s g) (few : card J ≤ σ s) {n : ℕ}
    (small : n ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 70) fun x => (items (g x)).card ≤ n := by
  simpa [← map_univ_eq_items] using
    easy.card_le_card few (const fun _ : Fin n => Option.some true) (by simpa)

end HasCircuitOfLevel

/-- **Packing.** Let a multiset be listed at level `s` in `σ s` places, and let its elements have
codes of at most `σ s` bits. Then a circuit of level `s + 30` writes it into an array with `b ≤ σ s`
places, whenever it has at most `b` elements. -/
theorem IsListed.pack {m : γ → Multiset α} {b : ℕ} (listed : IsListed ℓ σ s (σ s) m)
    (lines : b ≤ σ s) (short : size α ≤ σ s) :
    ∃ p : γ → Fin b → Option α, HasCircuitOfLevel ℓ σ (s + 30) p ∧
      ∀ x, (m x).card ≤ b → items (p x) = m x := by
  -- Run through the old places. Put each entry in front, and move the earlier ones by one place.
  obtain ⟨J, _, g, few, easy, rfl⟩ := listed
  let step (x j) (y : Fin b → Option α) (i : Fin b) : Option α :=
    (g x j).elim (y i) fun a => if i.1 = 0 then some a else y ⟨i - 1, by omega⟩
  have value (x) (js : List J) :
      js.foldr (step x) (places b []) = places b (js.filterMap (g x)) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      ext1 i
      cases entry : g x j <;> simp [step, ih, entry, List.getElem?_cons]
  refine ⟨_, .foldr (f := step) (fun j => by first_order [easy]) (places b []) univ.toList
    (by rw [length_toList]; level), fun x fits => ?_⟩
  have entries : items (g x) = univ.toList.filterMap (g x) := by
    rw [items, ← coe_toList, Multiset.filterMap_coe]
  simp only [value, entries] at fits ⊢
  exact items_places fits

end Circuit


end

/- Original module Lib.Circuit.Shellsort -/
@[expose] public section

/-!
# Pratt's sorting network

This file proves that Pratt's version of Shellsort sorts. It compares entries at fixed distances
only, all at once, so processors on a ring can check each pass; `Lib.Circuit.Sort` uses this to test
that two multisets are equal, for step 1 (Seed). There are `J` *tables* `y j`, each with `b` *lines*
that hold elements of a linear order. They are read as one long row (`row`), in which the line `i`
of the table `j` has the *place* `j + J * i`; a plain tuple is the case of one line. The row is *in
order at the distance* `g` if no entry exceeds the one `g` places after it (`Ordered`). A *pass* at
the distance `h` compares each entry with its two neighbours at this distance (`pass`).

If `b * J ≤ 2 ^ t`, then a fixed sequence of at most `t ^ 2` passes gives two rows the same result
if and only if they have the same entries (`exists_passes_eq_iff`). The proof shows that it sorts
every row. It takes the distances `2 ^ a * 3 ^ e`, for decreasing `e` and, for each `e`, decreasing
`a`: a pass at `h` destroys no order, and on a row in order at `2 * h` and `3 * h` it swaps disjoint
pairs and makes order at `h`. For example, `(1, 0, 3, 2)` is in order at `2` and `3`, and a pass at
`1` swaps the first two and the last two entries.

Reference: Pratt, Shellsort and Sorting Networks, thesis, Stanford, 1972, chs. 3-4.
-/

open Finset
open scoped Fin.CommRing Fin.IntCast

namespace Shellsort

variable {V : Type} [LinearOrder V] [BoundedOrder V] {J : ℕ} [NeZero J] {b g h n t : ℕ}
  {y : Fin J → Fin b → V}

/-! ### Tables as one row -/

/-- The table `z`, continued by the least element before its first line and by the greatest after
its last, so that its ends need no separate treatment. -/
def extend (z : Fin b → V) (i : ℤ) : V :=
  if i < 0 then ⊥ else if lt : i.toNat < b then z ⟨_, lt⟩ else ⊤

variable (y) in
/-- The tables `y`, interleaved to one row: the entry at the place `u` stands in the table `u`
modulo `J`, in the line `⌊u / J⌋`. With four tables of two lines the places are:
```
table   0 1 2 3
line 0  0 1 2 3
line 1  4 5 6 7
```
The row is `⊥` at all places before these, and `⊤` after them. -/
def row (u : ℤ) : V := extend (y u) (u / J)

/-- The entries `δ` places after those of the table `j` all stand in the table `j + δ`. They stand
`⌊δ / J⌋` lines further down, plus one if there is a carry from adding `j` to the remainder of `δ`,
that is, if the sum modulo `J` is less than `j`. -/
theorem row_add (j : Fin J) (i δ : ℤ) : row y (j.1 + J * i + δ) =
    extend (y (j + δ)) (i + δ / J + if j + δ < j then 1 else 0) := by
  -- As `j < J`, adding `j` to `δ` raises the quotient only by the carry from the remainder of `δ`.
  have quotient : (j.1 + δ) / J = δ / J + if (J : ℤ) ≤ j.1 + δ % J then 1 else 0 := by
    simp [Int.add_ediv_of_pos, NeZero.pos J, ← Int.natCast_ediv, ← Int.natCast_emod,
      Nat.div_eq_of_lt, Nat.mod_eq_of_lt]
  -- There is a carry if and only if the sum modulo `J` wraps around.
  have carry : (J : ℤ) ≤ j.1 + δ % J ↔ j + δ < j := by
    grind [Fin.val_intCast, Fin.val_add_eq_ite]
  simp [row, add_right_comm _ _ δ, Int.add_mul_ediv_left, NeZero.ne, quotient, carry]
  ring_nf

@[simp] theorem row_place (j : Fin J) (i : Fin b) : row y (j.1 + J * i.1) = y j i := by
  simpa [extend, not_lt_of_ge] using row_add (y := y) j i.1 0

theorem row_of_neg {u : ℤ} (neg : u < 0) : row y u = ⊥ := by
  have : u / J < 0 := Int.ediv_neg_of_neg_of_pos neg (mod_cast NeZero.pos J)
  grind [row, extend]

theorem row_of_le {u : ℤ} (le : b * J ≤ u) : row y u = ⊤ := by
  have : b ≤ u / J := Int.le_ediv_of_mul_le (mod_cast NeZero.pos J) le
  grind [row, extend]

/-- The multiset of the entries of all tables. -/
abbrev entries (y : Fin J → Fin b → V) : Multiset V := univ.val.map ↿y

/-- The entries of the row at the places below `b * J` are those of all tables. -/
theorem map_row : univ.val.map (fun u : Fin (b * J) => row y u.1) = entries y := by
  rw [← Multiset.map_univ_val_equiv ((Equiv.prodComm ..).trans finProdFinEquiv), Multiset.map_map]
  exact Multiset.map_congr rfl fun (j, i) _ => row_place j i

/-! ### Passes -/

variable (g y) in
/-- The row of `y` is in order at the distance `g` (`g`-ordered in the sense of Knuth). -/
def Ordered : Prop := ∀ u, row y u ≤ row y (u + g)

/-- Order at the distance `g`, for two places that are `g` apart. -/
theorem Ordered.le (ordered : Ordered g y) {u v : ℤ} (apart : u + g = v) : row y u ≤ row y v :=
  apart ▸ ordered u

/-- A row is in order at all distances from its length on. -/
theorem ordered_of_le (le : b * J ≤ g) : Ordered g y := fun u => by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [row_of_neg neg]
  · simp [row_of_le (show b * J ≤ u + g by lia)]

/-- Let the rows of `x` and `y` be sorted, that is, let no entry exceed the next one. If the two
families of tables have the same multiset of entries, they are equal. -/
theorem Ordered.eq_of_entries_eq {x} (hx : Ordered 1 x) (hy : Ordered 1 y)
    (eq : entries x = entries y) : x = y := by
  let list (z : Fin J → Fin b → V) := List.ofFn fun u : Fin (b * J) => row z u.1
  have sorted {z} (hz : Ordered 1 z) : (list z).SortedLE := Monotone.sortedLE_ofFn fun u v le =>
    monotone_int_of_le_succ hz (Int.ofNat_le.2 le)
  have perm : (list x).Perm (list y) := by
    simp only [list, ← Multiset.coe_eq_coe, ← Fin.univ_val_map, map_row, eq]
  have rows : list x = list y := perm.eq_of_sortedLE (sorted hx) (sorted hy)
  ext j i
  simpa using congrFun (List.ofFn_inj.1 rows) (finProdFinEquiv (i, j))

/-- Two steps of length `g` make one of length `2 * g`. -/
theorem Ordered.two_mul (ordered : Ordered g y) : Ordered (2 * g) y := fun u =>
  (ordered u).trans (ordered.le (by lia))

variable (h y) in
/-- The entry at the place `u` after a pass at the distance `h`. If `y` is in order at the distance
`2 * h`, it is the median of the entries at `u - h`, `u` and `u + h`, and the pass permutes the
entries (`entries_pass`). Otherwise it need not: at `h = 1` it takes `(2, 1, 0)` to `(1, 2, 1)`. -/
def pass (j : Fin J) (i : Fin b) : V :=
  let u : ℤ := j.1 + J * i.1
  max (row y (u - h)) (min (y j i) (row y (u + h)))

/-- The formula for a pass also holds at the places outside the tables. -/
theorem row_pass (u : ℤ) :
    row (pass h y) u = max (row y (u - h)) (min (row y u) (row y (u + h))) := by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [row_of_neg neg, row_of_neg (show u - h < 0 by omega)]
  obtain le | lt := le_or_gt (b * J : ℤ) u
  · simp [row_of_le le, row_of_le (show b * J ≤ u + h by omega)]
  obtain ⟨⟨i, j⟩, eq⟩ := finProdFinEquiv.surjective (⟨u.toNat, by lia⟩ : Fin (b * J))
  obtain rfl : j.1 + J * i.1 = u := by grind [finProdFinEquiv]
  simp [pass]

/-- A row that is in order at the distance `g` is still so after a pass at any distance `h`,
because `max` and `min` are monotone. -/
theorem Ordered.pass (ordered : Ordered g y) : Ordered g (pass h y) := fun u => by
  simp only [row_pass, add_sub_right_comm, add_right_comm u g]
  gcongr <;> apply ordered

theorem Ordered.foldr_pass (ordered : Ordered g y) (l : List ℕ) :
    Ordered g (l.foldr Shellsort.pass y) :=
  l.rec ordered fun _ _ => .pass

/-- **Pratt's lemma.** A row that is in order at the distances `2 * h` and `3 * h` is in order at
the distance `h` after one pass at this distance. -/
theorem ordered_pass_self (two : Ordered (2 * h) y) (three : Ordered (3 * h) y) :
    Ordered h (pass h y) := fun u => by
  have third : row y (u - h) ≤ row y (u + h) := two.le (by lia)
  have fourth : row y (u - h) ≤ row y (u + h + h) := three.le (by lia)
  rw [row_pass, row_pass, add_sub_cancel_right, max_comm]
  exact max_le_max (min_le_left ..) (le_min third fourth)

/-- On a row that is in order at the distance `2 * h`, a pass at the distance `h` keeps the
multiset of the entries. -/
theorem entries_pass (two : Ordered (2 * h) y) : entries (pass h y) = entries y := by
  -- Two entries at the distance `h` that are out of order are partners, and the pass swaps them. No
  -- entry has two partners, as those on its two sides are in order.
  let x := row y
  have apart (u) : x (u - h) ≤ x (u + h) := two.le (by lia)
  let partner (u : ℤ) := if x u < x (u - h) then u - h else if x (u + h) < x u then u + h else u
  have back (u) : partner (partner u) = u := by grind [apart (u - h), apart (u + h), apart u]
  have takes (u) : row (pass h y) u = x (partner u) := by
    have := apart u
    simp only [row_pass, partner]
    split_ifs <;> order
  -- The pass changes no entry outside the tables, so only places inside have partners.
  let inside := univ.image fun u : Fin (b * J) => (u.1 : ℤ)
  have moved (u) (ne : partner u ≠ u) : u ∈ inside := by
    have : 0 ≤ u ∧ u < b * J := by grind [takes u, row_of_neg, row_of_le]
    exact mem_image.2 ⟨⟨u.toNat, by lia⟩, by simpa using this.1⟩
  have total (z : Fin J → Fin b → V) : entries z = ∑ u ∈ inside, {row z u} := by
    rw [sum_image (by simp [Set.InjOn, Fin.ext_iff]), ← map_row]
    exact (Multiset.bind_singleton ..).symm
  simpa only [total, takes] using! (Function.Involutive.toPerm _ back).sum_comp _ ({x ·}) moved

/-- If a row of at most `2 ^ n * h` places is in order at the distance `3 * h`, then the passes at
`2 ^ (n - 1) * h, …, 2 * h, h` put it in order at the distance `h` and permute its entries. -/
theorem ordered_foldr_iterate (far : b * J ≤ 2 ^ n * h) (three : Ordered (3 * h) y) :
    let z := (List.iterate (2 * ·) h n).foldr pass y
    Ordered h z ∧ entries z = entries y := by
  induction n generalizing h with
  | zero => exact ⟨ordered_of_le (by simpa using far), rfl⟩
  | succ n ih =>
    -- The passes before the last make order at `2 * h`, and keep the order at `3 * h`.
    obtain ⟨two, same⟩ := ih (h := 2 * h) (by rwa [← mul_assoc])
      (by simpa only [mul_left_comm] using three.two_mul)
    exact ⟨ordered_pass_self two (three.foldr_pass _), (entries_pass two).trans same⟩

/-- Some sequence of at most `n ^ 2` passes puts every row of at most `2 ^ n * h` places in order at
the distance `h`, and permutes its entries. -/
theorem exists_passes_ordered (far : b * J ≤ 2 ^ n * h) :
    ∃ l : List ℕ, l.length ≤ n ^ 2 ∧ ∀ y : Fin J → Fin b → V,
      Ordered h (l.foldr pass y) ∧ entries (l.foldr pass y) = entries y := by
  induction n generalizing h with
  | zero => exact ⟨[], le_rfl, fun y => ⟨ordered_of_le (by simpa using far), rfl⟩⟩
  | succ n ih =>
    -- Make order at `3 * h` first.
    obtain ⟨l, length, sorts⟩ := ih (h := 3 * h) (far.trans (by nlinarith [pow_succ 2 n]))
    refine ⟨.iterate (2 * ·) h (n + 1) ++ l, by grind [List.length_iterate], fun y => ?_⟩
    obtain ⟨three, same⟩ := sorts y
    rw [List.foldr_append, ← same]
    exact ordered_foldr_iterate far three

/-- **Pratt's network.** For `b * J ≤ 2 ^ t` there is a sequence of at most `t ^ 2` passes that
takes two families of tables to the same family if and only if they have the same entries; the proof
shows that it sorts every row. The list `l` gives the distances, the last pass first. -/
theorem exists_passes_eq_iff (hN : b * J ≤ 2 ^ t) : ∃ l : List ℕ, l.length ≤ t ^ 2 ∧
    ∀ x y : Fin J → Fin b → V,
      l.foldr pass x = l.foldr pass y ↔ entries x = entries y := by
  obtain ⟨l, length, sorts⟩ := exists_passes_ordered (V := V) (hN.trans_eq (mul_one _).symm)
  refine ⟨l, length, fun x y => ?_⟩
  rw [← (sorts x).2, ← (sorts y).2]
  exact ⟨congrArg entries, (sorts x).1.eq_of_entries_eq (sorts y).1⟩

end Shellsort

end

/- Original module Lib.Circuit.Sort -/
@[expose] public section

/-!
# Sorting on a ring of processors

In step 1 (Seed) processors must check that the half-edges spread among them pair up: their multiset
must equal the multiset of their partners. This file shows how to compare two
multisets spread among processors (`exists_isLocal_sum_eq`), used in
`New.Seed.Diagonalization.Listing`. There are `2 ^ k` processors (*nodes*), each with a *table* of
`b` *lines* that hold one *entry* each. In rounds they read bit strings (*words*) from nodes at
fixed distances (`IsLocal`) and run circuits whose size is measured by levels of `σ`
(`HasCircuitOfLevel`).

The line `i` at the node `j` is the *place* `j + 2 ^ k * i` of one long row (`Shellsort.row`). The
entries `δ` places after those of the node `j` all stand at the node `j + δ`, so a pass of Pratt's
sorting network (`Lib.Circuit.Shellsort`) reads two other tables. If `b ≤ 2 ^ k`, the nodes sort
both multisets in at most `4 k ^ 2` passes, one for each round, and the sorted rows can be compared
node by node. A node reads three words in a pass, its own included, and one for the comparison, so
at most `12 k ^ 2 + 1` in all.
-/

open Finset Shellsort
open Fintype (card)
open scoped Fin.CommRing Fin.IntCast

namespace Circuit

variable {α V : Type} {ℓ k b s : ℕ} {σ : GrowthScale}

/-- Reading a fixed line of a table costs nothing: it copies bits, or gives the constant `⊥` before
the first line and `⊤` after the last (`Shellsort.extend`). -/
@[fun_prop] theorem HasCircuitOfLevel.extend [HasCode V] [LinearOrder V] [BoundedOrder V] (i : ℤ) :
    HasCircuitOfLevel ℓ σ s fun y : Fin b → V => extend y i := by
  unfold Shellsort.extend
  split_ifs <;> fun_prop

/-- Two arrays of optional values have the same entries, `none` included, if and only if they have
the same values (`items`). So empty lines may be sorted like any other entry. -/
theorem map_univ_eq_iff {J : Type} [Fintype J] {x y : J → Option V} :
    univ.val.map x = univ.val.map y ↔ items x = items y := by
  refine ⟨fun eq => ?_, fun eq => ?_⟩
  · simpa [items, Multiset.filterMap_map] using congr(($eq).filterMap id)
  -- Adding a blank for each value gives the values and a blank for each place.
  have split (x : J → Option V) : univ.val.map x + (items x).map (fun _ => none) =
      (items x).map some + univ.val.map fun _ : J => none := by
    simp only [map_univ_eq_items, items_eq_sum, Multiset.map_finsetSum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by cases x j <;> simp [add_comm]
  exact add_right_cancel ((split x).trans (by rw [eq, split]))

/-- **Comparing two distributed multisets.** Let circuits of level `s` at each node `j` list two
multisets `m c (j, x j)`, `c` a bit, in at most `σ s` places (`IsListed`). Let `b ≤ 2 ^ k`, let
`k`, `b` and the length of
the code of an element be at most `σ s`, and let a word hold two tables with `b` lines, each with an
element or empty. Then each node reads at most `12 k ^ 2 + 1` words and finds a verdict `T x j`. If
all multisets have at most `b` elements, then all verdicts are true if and only if the sums of the
two families of multisets are equal. The level `s + 300` is a crude bound. -/
theorem exists_isLocal_sum_eq [HasCode α] [HasCode V] {m : Bool → Node k × α → Multiset V}
    (listed : ∀ c, IsListed ℓ σ s (σ s) (m c)) (hk : k ≤ σ s) (few : b ≤ σ s)
    (short : size V ≤ σ s) (lines : b ≤ 2 ^ k) {w} (fits : 2 * (b * (1 + size V)) ≤ w) :
    ∃ T : _ → _ → Prop, IsLocal ℓ σ (s + 300) w (12 * k ^ 2 + 1) T ∧
      ∀ x, (∀ c j, (m c (j, x j)).card ≤ b) →
        ((∀ j, T x j) ↔ ∑ j, m true (j, x j) = ∑ j, m false (j, x j)) := by
  -- A node packs its multisets into the tables `g c`, some of whose lines may stay empty. The nodes
  -- sort both families of tables by the order of the codewords, with the passes `l`.
  choose g writes lists using fun c => (listed c).pack few short
  let := codeOrder (Option V)
  let := Fintype.toBoundedOrder (Option V)
  have places : b * 2 ^ k ≤ 2 ^ (2 * k) := by grw [lines, two_mul, pow_add]
  obtain ⟨l, length, sorts⟩ := exists_passes_eq_iff (V := Option V) places
  let after (l : List ℕ) (x : Node k → α) (j c) := l.foldr pass (fun i => g c (i, x i)) j
  -- In a pass at the distance `h` the node `j` reads the tables `y d` at the distances `-h`, `0`,
  -- `h`. They hold the places `± h` further on in the row: `read d δ` is the entry `δ` places after
  -- the line `i` of `j`, if `y d` are the tables of the node `j + δ` (`row_add`).
  let Tables := Bool → Fin b → Option V
  let step (h : ℕ) := fun (((j, _), y) : (Node k × α) × (Fin 3 → Tables)) c i =>
    let read (d) (δ : ℤ) :=
      extend (y d c) (Fin.val i + δ / (2 ^ k : ℕ) + if j + δ < j then 1 else 0)
    max (read 0 (-h)) (min (y 1 c i) (read 2 h))
  have reads (h l) : after (h :: l) =
      fun x j => step h ((j, x j), fun d => after l x (j + ![-↑h, 0, ↑h] d)) := by
    simp only [after, funext_iff, List.foldr_cons, Shellsort.pass, sub_eq_add_neg, row_add]
    simp [step]
  -- A step has a small circuit, as a first order formula in maps with small circuits: to read an
  -- entry, it compares `j + δ` with `j` and reads one of two fixed lines.
  have entry : size (Option V) ≤ σ (s + 1) := by level
  have steps (h) : HasCircuitOfLevel ℓ σ (s + 300) (step h) := by
    simp only [step, max_def_lt, min_def_lt, add_ite, apply_ite (extend _)]
    first_order [HasCircuitOfLevel.codeOrder_lt (ℓ := ℓ) entry]
  -- So each pass is a round.
  replace fits : size Tables ≤ w := by simpa [Tables]
  have sorting (l) : IsLocal ℓ σ (s + 300) w (3 * l.length) (after l) := by
    induction l with
    | nil => exact .start (.mono (.pi writes (σ.two_le _)) (by omega))
    | cons h l ih => exact reads h l ▸ ih.round fits _ (steps h)
  -- At the end a node compares its two tables.
  have compares : HasCircuitOfLevel ℓ σ (s + 300)
      fun ((_, y) : (Node k × α) × (Fin 1 → Tables)) => y 0 true = y 0 false := by
    first_order
  refine ⟨_, ((sorting l).round fits 0 compares).mono (by lia), fun x small => ?_⟩
  -- The sorted tables agree at all nodes if and only if they have the same entries.
  let table (c j) := g c (j, x j)
  calc _ ↔ entries (table true) = entries (table false) := by
        simp [← sorts, after, table, funext_iff]
    _ ↔ items ↿(table true) = items ↿(table false) := map_univ_eq_iff
    _ ↔ _ := by
        simp only [← fun c j => lists c _ (small c j), items_eq_sum, Fintype.sum_prod_type]
        rfl

end Circuit

end

/- Original module Lib.Circuit.NextFit -/
@[expose] public section

/-!
# Cutting a sorted list into blocks by next fit

This file rewrites a sum over the chains of a partial order as a sum over tuples of short lists. Let
the elements of `T` have weights `w` in `ℕ` and a strict partial order `r`. A *chain*, a finite set
of pairwise comparable elements, has one increasing list. The bin packing rule *next fit* cuts this
list into *blocks* of weight at most `c`: a block ends when the next element would not fit. For
`c = 4` the weights `2, 1, 2, 2, 1` give the blocks `(2, 1)`, `(2, 2)`, `(1)`. The list of blocks,
which may end in empty ones, is a *cut* (`IsCut`).

Main result (`sum_isCut`): if no element weighs more than `a`, a sum over the chains with positive
weights, whose terms vanish on those of total weight above `n a`, is a sum over the cuts into `n`
blocks, for `c = 2 a`. The cut exists
because a block followed by another element weighs more than `a`, and it is unique (`IsCut.eq`).
Each block can be tested given only the first element of the next (`isCut_iff`), so
`New.Seed.Diagonalization.Listing` can divide the choice of a chain among `n` processors.

Reference: D. S. Johnson, Near-optimal bin packing algorithms, Ph.D. thesis, MIT, 1973, §1.2.
-/

open Finset

namespace Circuit

variable {T : Type} {r : T → T → Prop} {w : T → ℕ} {a c n : ℕ} {l l' s s' : List T}

/-! ### One block -/

variable (r w c) in
/-- The test on a block `l` of a list that increases for `r`, given the first element `next` of the
next block, if there is one. The elements have the weights `w`, and a block the capacity `c`. -/
@[mk_iff] structure IsBlock (l : List T) (next : Option T) : Prop where
  /-- All weights are positive. -/
  pos : ∀ u ∈ l, 0 < w u
  /-- The block increases. -/
  increasing : l.Pairwise r
  /-- Each element of the block comes before `next`. -/
  before : ∀ u ∈ l, ∀ v ∈ next, r u v
  /-- The block weighs at most `c`. -/
  fits : (l.map w).sum ≤ c
  /-- With `next` added, the block would weigh more than `c`. -/
  full : ∀ v ∈ next, c < (l.map w).sum + w v

/-- Each increasing list with positive weights splits as `l ++ s'`, where `l`, which may be empty,
is a block of capacity `c` when tested with the first element of `s'`. -/
theorem exists_isBlock (c) (sorted : s.Pairwise r) (pos : ∀ u ∈ s, 0 < w u) :
    ∃ l s', l ++ s' = s ∧ IsBlock r w c l s'.head? := by
  induction s generalizing c with
  | nil => exact ⟨[], [], rfl, by simp [isBlock_iff]⟩
  | cons u s ih =>
    obtain heavy | light := lt_or_ge c (w u)
    · exact ⟨[], u :: s, rfl, by simpa [isBlock_iff]⟩
    -- If `u` fits, go on with the capacity that is left.
    obtain ⟨l, s', rfl, block⟩ := ih (c - w u) sorted.of_cons (by grind)
    exact ⟨u :: l, s', rfl, by grind [isBlock_iff, List.mem_of_mem_head?]⟩

/-- A list has only one first block: if `l ++ s = l' ++ s'`, and `l`, `l'` are blocks when tested
with the first elements of `s`, `s'`, then `l = l'`. -/
theorem IsBlock.eq (h : IsBlock r w c l s.head?) (h' : IsBlock r w c l' s'.head?)
    (eq : l ++ s = l' ++ s') : l = l' := by
  -- One block is the other followed by `extra`, which is empty, or else would not fit.
  obtain ⟨extra, rfl, rfl⟩ | ⟨extra, rfl, rfl⟩ := List.append_eq_append_iff.1 eq <;>
    cases extra <;> grind [isBlock_iff]

/-! ### All blocks -/

variable (r w c) in
/-- A list of blocks is the *cut* of its concatenation by next fit, for the order `r`, the weights
`w` and the capacity `c`: each block passes the test `IsBlock` with the first element after it. -/
def IsCut : List (List T) → Prop
  | [] => True
  | l :: L => IsBlock r w c l L.flatten.head? ∧ IsCut L

variable {L L' : List (List T)}

/-- The blocks of a cut make up an increasing list: each element comes before the next. -/
theorem IsCut.isChain (h : IsCut r w c L) : L.flatten.IsChain r := by
  induction L with
  | nil => exact .nil
  | cons l L ih =>
    exact h.1.increasing.isChain.append (ih h.2)
      fun u last => h.1.before u (List.mem_of_mem_getLast? last)

/-- The elements of a cut have positive weights. -/
theorem IsCut.pos (h : IsCut r w c L) : ∀ u ∈ L.flatten, 0 < w u := by
  induction L with
  | nil => simp
  | cons l L ih => exact List.forall_mem_append.2 ⟨h.1.pos, ih h.2⟩

/-- A list has only one cut into a given number of blocks. -/
theorem IsCut.eq (h : IsCut r w c L) (h' : IsCut r w c L') (length : L.length = L'.length)
    (eq : L.flatten = L'.flatten) : L = L' := by
  induction L generalizing L' with
  | nil => exact (List.eq_nil_of_length_eq_zero length.symm).symm
  | cons l L ih =>
    obtain ⟨l', L', rfl⟩ := List.exists_cons_of_length_eq_add_one length.symm
    obtain rfl : l = l' := h.1.eq h'.1 eq
    rw [ih h.2 h'.2 (Nat.succ_injective length) (List.append_cancel_left eq)]

/-- Let no element weigh more than the capacity, and let `n ≥ 1`. Then `n` lists form a cut if and
only if each satisfies the condition `IsBlock` with the first element of the next list, and the last
one satisfies it with no next element. So being a cut is a condition on neighbouring blocks. -/
theorem isCut_iff [NeZero n] (light : ∀ u, w u ≤ c) {ω : Fin n → List T} :
    IsCut r w c (.ofFn ω) ↔ ∀ j,
      IsBlock r w c (ω j) (if j + 1 = 0 then none else (ω (j + 1)).head?) := by
  -- The first element of a cut is that of its first block, for an empty block is not full, so
  -- nothing follows it.
  have head : ∀ {L}, IsCut r w c L → L.flatten.head? = L.head?.bind List.head?
    | [], _ | (_ :: _) :: _, _ => rfl
    | [] :: _, cut => Option.eq_none_iff_forall_not_mem.2 fun v next =>
        (light v).not_gt (by simpa using cut.1.full v next)
  -- So the first element after a block is the first element of the next block.
  have neighbours {n} (ω : Fin (n + 1) → List T) : IsCut r w c (.ofFn ω) ↔
      (∀ j : Fin n, IsBlock r w c (ω j.castSucc) (ω j.succ).head?) ∧
        IsBlock r w c (ω (.last n)) none := by
    induction n with
    | zero => simp [IsCut]
    | succ n ih =>
      rw [List.ofFn_succ, IsCut, and_congr_left fun cut => by rw [head cut], ih,
        Fin.forall_fin_succ, and_assoc, List.ofFn_succ]
      rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [neighbours]
  simp [Fin.forall_fin_succ']

/-- Let no element weigh more than `a`. Then an increasing list with positive weights of total at
most `n a` has a cut into `n` blocks of weight, hence length, at most `2 a`. -/
theorem exists_isCut (light : ∀ u, w u ≤ a) (sorted : s.Pairwise r) (pos : ∀ u ∈ s, 0 < w u)
    (small : (s.map w).sum ≤ n * a) : ∃ ω : Fin n → ShortList T (2 * a),
      IsCut r w (2 * a) (.ofFn (ω ·)) ∧ (List.ofFn fun j => (ω j).1).flatten = s := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = [] := by cases s <;> grind
    simp [IsCut]
  | succ n ih =>
    obtain ⟨l, s, rfl, block⟩ := exists_isBlock (2 * a) sorted pos
    have short : l.length ≤ 2 * a := by
      grw [← block.fits, ← List.length_le_sum_of_one_le _ (by grind), List.length_map]
    -- If an element `v` is left, the first block weighs more than `2 a - w v ≥ a`.
    have left : (s.map w).sum ≤ n * a := by
      obtain _ | ⟨v, s⟩ := s
      · simp
      · grind [block.full v rfl, light v]
    obtain ⟨ω, cut, rfl⟩ := ih (by grind) (by grind) left
    exact ⟨Fin.cons ⟨l, short⟩ ω, by simp [IsCut, block, cut]⟩

/-! ### Sums over chains -/

variable [IsStrictOrder T r]

/-- The elements of a finite chain of a strict partial order can be sorted into a strictly
increasing list, in which each occurs once. -/
theorem _root_.IsChain.exists_list {M : Finset T} (chain : IsChain r (M : Set T)) :
    ∃ s : List T, s.Pairwise r ∧ (s : Multiset T) = M.1 := by
  classical
  let := partialOrderOfSO r
  let := chain.linearOrder
  refine ⟨_, M.attach.sortedLT_sort.pairwise.map Subtype.val fun _ _ => id, ?_⟩
  rw [← Multiset.map_coe, sort_eq, attach_val, Multiset.attach_map_val]

open Classical in
/-- **A sum over chains is a sum over cuts.** Let `T` have the strict partial order `r` and weights
`w` of at most `a`. Consider the chains `M` for `r` whose elements have positive weights, and let
`f` vanish on those of total weight above `n a` (`small`). Then the sum of `f` over these chains is
its sum over the cuts `ω` into `n` blocks of capacity `2 a` (`IsCut`). Here `f` takes multisets:
`M.1` is that of the elements of `M`, and `∑ j, (ω j).1` is the union of the blocks `ω j`, which
are lists of length at most `2 a`. -/
theorem sum_isCut [Fintype T] {A : Type} [AddCommMonoid A] (light : ∀ u, w u ≤ a)
    (f : Multiset T → A)
    (small : ∀ M : Finset T, IsChain r (SetLike.coe M) → (∀ u ∈ M, 0 < w u) →
      f M.1 ≠ 0 → ∑ u ∈ M, w u ≤ n * a) :
    ∑ ω : Fin n → ShortList T (2 * a) with IsCut r w (2 * a) (.ofFn (ω ·)), f (∑ j, (ω j).1) =
      ∑ M : Finset T with IsChain r (SetLike.coe M) ∧ ∀ u ∈ M, 0 < w u, f M.1 := by
  -- Send a cut of an increasing list to the set of the elements.
  let list (ω : Fin n → ShortList T (2 * a)) := (List.ofFn fun j => (ω j).1).flatten
  have union (ω) : ∑ j, ((ω j).1 : Multiset T) = list ω := by
    simp [list, ← Multiset.coe_join, Multiset.join, List.sum_ofFn]
  simp only [union]
  refine sum_bij_ne_zero
    (fun ω cut _ => ⟨list ω, ((mem_filter_univ ω).1 cut).isChain.pairwise.nodup⟩)
    ?chain ?injective ?onto fun _ _ _ => rfl <;> simp only [mem_filter_univ]
  case chain => exact fun ω cut _ => ⟨cut.isChain.isChain_setOfPred_mem, cut.pos⟩
  case injective =>
    -- Increasing lists with the same elements are equal, and so are their cuts.
    intro ω cut _ ω' cut' _ eq
    have same : list ω = list ω' :=
      cut.isChain.pairwise.eq_of_mem_iff cut'.isChain.pairwise (Finset.ext_iff.1 eq)
    exact Subtype.val_injective.comp_left (List.ofFn_injective (cut.eq cut' (by simp) same))
  case onto =>
    -- A chain with `f ≠ 0` weighs at most `n a`, so its increasing list has a cut.
    rintro ⟨_, nodup⟩ ⟨chain, pos⟩ ne
    have total := small _ chain pos ne
    obtain ⟨s, sorted, rfl⟩ := chain.exists_list
    obtain ⟨ω, cut, rfl⟩ := exists_isCut light sorted pos total
    exact ⟨ω, cut, ne, rfl⟩

end Circuit

end

/- Original module New.Seed.Diagonalization.Listing -/
@[expose] public section

/-!
# Listing configurations in sorted blocks

This file is the common part of the two evaluations in the diagonal argument of step 1 (`Evaluator`,
`PatchEvaluation`): a weighted count of graphs is a local value (`IsLocalValue`), computed by
`2 ^ k` nodes that guess, exchange a few words and run small circuits. The glossary of the folder is
in `Diagonalization.Defs`. A node has `ρ = σ 40` input bits, a word has `a ρ` bits, gates have
`ℓ + 8` bits, and weights are terms in `c + 1` variables.

A possible vertex (*site*) shows at most `a` short letters (darts with data), but may itself be as
long as a word, like a whole patch in `PatchEvaluation`. The sites have a partial order, and only
chains count (`OrderedVertexModel`). The nodes guess the increasing list of the sites of a
configuration, cut by next fit into blocks with at most `2 a` letters (`Lib.Circuit.NextFit`); so
they guess each set with at most `2 ^ k a` letters once. A node tests its block with the first site
of the next one. A word has room for this one site, or for the `O(a)` letters of a block in a
distributed sort, which pairs them up. Main result
(`OrderedVertexModel.IsEasy.exists_isLocalValue`): if small circuits compute the model and the sizes
obey the inequalities `HasEvaluatorSizes`, then one local value gives the value modulo one, plus
`1/4`, of each periodic model whose configurations are those of the model (`Imitates`).
-/

open Finset Circuit Classical

namespace PlaneNet

variable {k ρ n c a ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ} {α S E D : Type}

variable (k c α S E D) in
/-- A vertex model whose sites lie in a partially ordered set `S`; only sites that are comparable
may occur together. In `PatchEvaluation` the order is linear, and in `Evaluator` it excludes two
different guesses for one row of a table. Edges have names in `E` and data in `D`, the `2 ^ k` nodes
have data in `α`, and weights are terms in `c + 1` variables. -/
structure OrderedVertexModel where
  /-- The strict order. -/
  Precedes : S → S → Prop
  [isStrictOrder : IsStrictOrder S Precedes]
  /-- The letters that an element shows. -/
  letters : S → Multiset (Dart E × D)
  /-- The share of a node in the boundary condition, given its number and data; for example, the
  letters on its legs. -/
  boundary : Node k × α → Multiset (Dart E × D)
  /-- The exponents of the term of a site, as residues. -/
  exponent : S → TermCode k c

attribute [instance] OrderedVertexModel.isStrictOrder

variable (k n a σ cap) in
/-- The inequalities on the sizes under which `2 ^ k` nodes can list and test the configurations of
an ordered model (`OrderedVertexModel`) made from a surface (`PeriodicVertexModel.IsSurface`). Edges
of the surface carry `n + 1` bits, weights are terms in `c + 1` variables that count if their
exponents are at most `cap`, a node has `σ 40` input bits and sorts `O(a)` letters, and a word has
`a * σ 40` bits. The bounds `σ 0 ≤ σ 1 ≤ ⋯` (`GrowthScale`) grow so fast that the product of two
numbers up to `σ s` is at most `σ (s + 1)`. The levels `40` and `70` come from `IsLocalValue` and
`exists_isSurface_of_isLocalValue`; the others are crude. -/
structure HasEvaluatorSizes [HasCode (Fin (σ 40))] : Prop where
  /-- The length `k` of the number of a node, and `n` and `c`, are at most the first bound `σ 0`. -/
  short : k ≤ σ 0 ∧ n ≤ σ 0 ∧ c ≤ σ 0
  /-- The numbers of the input bits have a short code. -/
  leg : size (Fin (σ 40)) ≤ σ 0
  /-- The mean number `a` of letters at a node lies above `σ 40`, so that it also bounds the
  boundary letters of a node, and is at most `σ 60`. -/
  items : a ∈ Set.Ioc (σ 40) (σ 60)
  /-- The cap on the power of `1/2` allows `σ 70` for each node. -/
  halves : cap 0 ≤ 2 ^ k * σ 70
  /-- The number of nodes is at least `σ 70`, which bounds all the sizes above; the distributed sort
  needs tables with at most `2 ^ k` places. -/
  nodes : σ 70 ≤ 2 ^ k

/-- A boundary condition on the legs of all nodes is the sum of those at the single nodes. -/
theorem portLetters_prod {N Λ : Type} [Fintype N] [Fintype Λ] (port : N × Λ → Dart E)
    (δ : N × Λ → D) : portLetters port δ = ∑ j, portLetters (port ⟨j, ·⟩) (δ ⟨j, ·⟩) := by
  simpa only [portLetters, ← Multiset.bind_singleton] using! Fintype.sum_prod_type _

namespace OrderedVertexModel
variable (𝓘 : OrderedVertexModel k c α S E D)

/-- The number of letters that an element shows. It is the weight by which lists are cut into
blocks.
-/
abbrev degree (u : S) : ℕ := (𝓘.letters u).card

/-- The *sites* of the model are the elements that show a letter. The others are blank. -/
abbrev IsSite (u : S) : Prop := 0 < 𝓘.degree u

/-- The letters of the family `m` pair up with the boundary condition that the nodes give for their
data `x`. -/
abbrev IsPaired (x : Node k → α) (m : Multiset S) : Prop :=
  PairsUp (m.bind 𝓘.letters) (∑ j, 𝓘.boundary (j, x j))

/-- The set `M` is a configuration for the data `x` of the nodes. -/
@[mk_iff] structure IsConfiguration (x : Node k → α) (M : Finset S) : Prop where
  /-- Any two members are comparable. -/
  chain : IsChain 𝓘.Precedes (SetLike.coe M)
  /-- All members are sites. -/
  valid : ∀ u ∈ M, 𝓘.IsSite u
  /-- The letters pair up. -/
  paired : 𝓘.IsPaired x M.1

variable [HasCode α]

variable (a cap) in
/-- The model *imitates* the periodic model `𝒬` at the data `x`: their configurations correspond,
with the same sums of exponents, and those that count for the caps `cap` (their weight is not zero)
have at most `2 ^ k a` letters. -/
def Imitates (𝒬 : PeriodicVertexModel k ρ n c) (x : Node k → α) : Prop :=
  ∃ lift, Set.BijOn lift {K | 𝒬.IsConfiguration x K} {M | 𝓘.IsConfiguration x M} ∧
    ∀ K, 𝒬.IsConfiguration x K → ∑ u ∈ lift K, 𝓘.exponent u = ∑ s ∈ K, (𝒬 s.2).2 ∧
      (𝒬.weight cap K ≠ 0 → ∑ u ∈ lift K, 𝓘.degree u ≤ 2 ^ k * a)

variable {𝓘} [HasCode S]

/-- **The value of a periodic model as a sum over blocks.** Let a model whose sites have at most `a`
letters imitate the periodic model `𝒬` (`Imitates`). Then the value of `𝒬` modulo one is a sum
over the families of blocks that are cut by next fit (`IsCut`), where a site weighs as much as its
number of letters, and whose letters pair up with the boundary (`IsPaired`). The weight of a
family is read from the sum of its exponents, with the caps `cap` (`TermCode.read`). -/
theorem Imitates.valueModOne_eq {𝒬 : PeriodicVertexModel k ρ n c} {x} (h : 𝓘.Imitates a cap 𝒬 x)
    (light : ∀ u, 𝓘.degree u ≤ a) :
    𝒬.valueModOne cap x = ∑ ω : Node k → ShortList S (2 * a) with
      IsCut 𝓘.Precedes 𝓘.degree (2 * a) (.ofFn (ω ·)) ∧ 𝓘.IsPaired x (∑ j, (ω j).1),
      TermCode.read cap (∑ j, ((Multiset.ofList (ω j).1).map 𝓘.exponent).sum) := by
  obtain ⟨lift, bij, lifts⟩ := h
  let f (m : Multiset S) := if 𝓘.IsPaired x m then TermCode.read cap (m.map 𝓘.exponent).sum else 0
  -- A chain of sites that counts is some `lift K`, where `K` counts too. So it has few letters.
  have small (M : Finset S) (chain : IsChain 𝓘.Precedes (SetLike.coe M))
      (valid : ∀ u ∈ M, 𝓘.IsSite u) (counts : f M.1 ≠ 0) :
      ∑ u ∈ M, 𝓘.degree u ≤ 2 ^ k * a := by
    obtain ⟨paired, ne⟩ := ite_ne_right_iff.1 counts
    obtain ⟨K, hK, rfl⟩ := bij.surjOn ⟨chain, valid, paired⟩
    obtain ⟨exponents, few⟩ := lifts K hK
    exact few (by rwa [PeriodicVertexModel.weight, ← exponents])
  calc 𝒬.valueModOne cap x
    _ = ∑ M with 𝓘.IsConfiguration x M, TermCode.read cap (∑ u ∈ M, 𝓘.exponent u) :=
        bij.sum_filter_eq fun K hK => by rw [(lifts K hK).1]
    _ = ∑ M : Finset S with IsChain 𝓘.Precedes (SetLike.coe M) ∧ ∀ u ∈ M, 𝓘.IsSite u, f M.1 := by
        simp only [f, ← sum_filter, filter_filter, isConfiguration_iff, and_assoc]
        rfl
    _ = _ := by
        rw [← sum_isCut light f small]
        simp only [f, ← sum_filter, filter_filter, Multiset.map_finsetSum, Multiset.sum_sum]

variable [HasCode E] [HasCode D]

variable (a ℓ σ 𝓘) in
/-- Small circuits compute all parts of the model, and letters are short and few. So a word of
`a * σ 40` bits holds a site, or twice the letters of a block and of the boundary. A multiset is
*listed* (`IsListed ℓ σ s Q`) if a circuit of level `s` writes it into an array with at most `Q`
places. The levels of the circuits are crude. -/
structure IsEasy : Prop where
  /-- A small circuit compares two sites. -/
  precedes : HasCircuitOfLevel ℓ σ 300 fun z : S × S => 𝓘.Precedes z.1 z.2
  /-- A small circuit lists the letters of an element in `a` places. So it also tells the sites. -/
  letters : IsListed ℓ σ 600 a 𝓘.letters
  /-- A small circuit lists the boundary letters of a node in `a` places. -/
  boundary : IsListed ℓ σ 300 a 𝓘.boundary
  /-- A small circuit computes the exponents. -/
  exponent : HasCircuitOfLevel ℓ σ 170 𝓘.exponent
  /-- A letter is short. -/
  size_letter_le : size (Dart E × D) ≤ σ 36
  /-- A site is at most as long as about `a` letters. -/
  size_site_le : size S ≤ a * σ 39

/-- A small circuit finds the other dart of an edge. -/
@[fun_prop] theorem _root_.PlaneNet.hasCircuitOfLevel_flip {t} :
    HasCircuitOfLevel ℓ σ (t + 2) (Dart.flip : Dart E → _) :=
  .prodMk (.fst .id) (.comp (.table (!·)) (.snd .id))

/-- Let small circuits compute the model (`IsEasy`), and let `a ≤ σ 60`. Given a list `l` of at most
`2 a` elements and the first element of the next list, a circuit of the crude level `950` tests that
`l` is a block of the cut by next fit (`IsBlock`): its members are sites that increase up to `next`,
it has at most `2 a` letters, and `next` would not fit in. -/
theorem IsEasy.hasCircuitOfLevel_isBlock (easy : 𝓘.IsEasy a ℓ σ) (few : a ≤ σ 60) :
    HasCircuitOfLevel ℓ σ 950 fun ((l, next) : ShortList S (2 * a) × Option S) =>
      IsBlock 𝓘.Precedes 𝓘.degree (2 * a) l next := by
  have letter : size (Dart E × D) ≤ σ 36 := easy.size_letter_le
  have count (l : List S) : (l.map 𝓘.degree).sum = (Multiset.bind l 𝓘.letters).card :=
    (Multiset.card_bind (.ofList l) _).symm
  -- The test compares the sites at any two places, the number of the letters of each member with
  -- `0`, and those of `l` and of `l` with `next` with `2 a`. This is a first-order formula over
  -- short lists.
  simp only [isBlock_iff, ShortList.pairwise_iff, count, degree, ← Multiset.card_add,
    ← not_le (α := ℕ), ← Multiset.mem_coe]
  obtain ⟨_, _, _, places, table, eq⟩ := easy.letters
  grw [few] at places
  simp only [eq]
  first_order [table, easy.precedes]

variable [HasCode (Fin (σ 40))] (easy : 𝓘.IsEasy a ℓ σ) (sizes : HasEvaluatorSizes k n a σ cap)
include easy sizes

/-- **Pairing up is a local test.** Let small circuits compute the model (`IsEasy`), let the sizes
obey `HasEvaluatorSizes`, and let each node hold data and a block. Each node reads `12 k ^ 2 + 1`
words, for a distributed sort, and finds a verdict `T`. If all blocks have at most `2 a` letters,
then all verdicts are true if and only if the letters (darts with data) of all blocks pair up with
the boundary condition that the nodes give (`IsPaired`). Words have `a * σ 40` bits as in `IsEasy`,
and the other levels are crude. -/
theorem IsEasy.exists_isLocal_isPaired :
    ∃ T : (Node k → α × ShortList S (2 * a)) → Node k → Prop,
      IsLocal ℓ σ 1000 (a * σ 40) (12 * k ^ 2 + 1) T ∧
      ∀ x ω, (∀ j, ((ω j).1.map 𝓘.degree).sum ≤ 2 * a) →
        ((∀ j, T (Function.prod x ω) j) ↔ 𝓘.IsPaired x (∑ j, (ω j).1)) := by
  obtain ⟨hk : k ≤ σ 0, -⟩ := sizes.short
  have a_le : a ≤ σ 60 := sizes.items.2
  have letter : size (Dart E × D) ≤ σ 36 := easy.size_letter_le
  -- The letters `own` pair up with the boundary letters `given` if `own` with the flips of `given`
  -- is the same multiset as `given` with the flips of `own`. A node lists its share of both sides.
  let Ω := ShortList S (2 * a)
  let own := fun ((_, _, l) : Node k × α × Ω) => (Multiset.ofList l.1).bind 𝓘.letters
  let given := fun ((j, x, _) : Node k × α × Ω) => 𝓘.boundary (j, x)
  let side : Bool → _
    | true => fun z => own z + (given z).map flipLetter
    | false => fun z => given z + (own z).map flipLetter
  have listed (c) : IsListed ℓ σ 700 (σ 700) (side c) := by
    obtain ⟨_, _, _, places, letters, letters_eq⟩ := easy.letters
    obtain ⟨_, _, _, places', boundary, boundary_eq⟩ := easy.boundary
    grw [a_le] at places places'
    simp only [side, own, given, letters_eq, boundary_eq]
    cases c <;> first_order [letters, boundary]
  -- The nodes compare the two sides by sorting them in tables with `3 a` lines.
  have tables :=
    calc 2 * (3 * a * (1 + size (Dart E × D))) = a * (6 * (1 + size (Dart E × D))) := by ring
      _ ≤ a * σ 40 := Nat.mul_le_mul_left _ (by level)
  obtain ⟨T, sorts, sides⟩ := exists_isLocal_sum_eq listed (by level) (by level) (by level)
    (sizes.nodes.trans' (by level)) tables
  refine ⟨T, sorts, fun x ω fits => (sides _ fun c j => ?small).trans ?paired⟩
  case small =>
    have boundary := easy.boundary.card_le (j, x j)
    have block : (own (j, x j, ω j)).card ≤ 2 * a := by simpa [own] using! fits j
    cases c <;> grind [Multiset.card_add, Multiset.card_map, Function.prod]
  -- The equation adds up over the nodes.
  have blockwise : (∑ j, Multiset.ofList (ω j).1).bind 𝓘.letters = ∑ j, own (j, x j, ω j) :=
    Multiset.bind_assoc
  simp only [IsPaired, PairsUp, blockwise, excess_eq_iff, Multiset.map_finsetSum, ← sum_add_distrib]
  rfl

/-- **Evaluation by listing.** Let small circuits compute all parts of the model `𝓘` (`IsEasy`), and
let the sizes obey the inequalities `HasEvaluatorSizes`. Then there is a local value `Φ` with words
of `a * σ 40` bits (`IsLocalValue`): a sum of powers of `-1/2` over guesses of the nodes, each of
which guesses a block of the increasing list of the sites of a configuration. If at the data `x` the
configurations of `𝓘` correspond to those of a periodic model `𝒬` and those that count have few
letters (`Imitates`), then `Φ x` is the value of `𝒬` modulo one (`valueModOne`) plus `1/4`. The
shift is for the diagonal argument. -/
theorem IsEasy.exists_isLocalValue :
    ∃ Φ, IsLocalValue ℓ σ (a * σ 40) Φ ∧ ∀ (𝒬 : PeriodicVertexModel k (σ 40) n c) x,
      𝓘.Imitates a cap 𝒬 x → Φ x = 𝒬.valueModOne cap x + (1 / 4 : ℝ) := by
  -- A node guesses a block in `Ω` of the sorted list of the sites. The levels below are crude:
  -- `isLocalValue_read_add_quarter` allows `1000`, and each circuit lies some levels above its
  -- parts.
  obtain ⟨hk : k ≤ σ 0, -, hc : c ≤ σ 0⟩ := sizes.short
  obtain ⟨le_a : σ 40 < a, a_le : a ≤ σ 60⟩ := sizes.items
  have short : size S ≤ σ 61 := easy.size_site_le.trans (by level)
  let Ω := ShortList S (2 * a)
  have room : σ 40 ≤ a * σ 40 := Nat.le_mul_of_pos_left _ (by omega)
  -- The nodes test that the letters pair up. Each adds the first site of its block to its verdict.
  obtain ⟨T, pairs, paired⟩ := easy.exists_isLocal_isPaired sizes
  have shows : HasCircuitOfLevel ℓ σ 1000
      fun (((_, _, l), same) : (Node k × α × Ω) × (Fin 1 → Prop)) => (same 0, l.1.head?) := by
    first_order
  let W := Prop × Option S
  have fits : size W ≤ a * σ 40 :=
    calc _ ≤ a * (2 + σ 39) := by grind [size_prod, size_option, size_prop, easy.size_site_le]
      _ ≤ _ := Nat.mul_le_mul_left _ (by level)
  -- Then a node reads the first site of the next block, tests its own and adds its exponents. The
  -- last node has no next block.
  let total (l : Ω) := ((Multiset.ofList l.1).map 𝓘.exponent).sum
  let Passes (l : Ω) := IsBlock 𝓘.Precedes 𝓘.degree (2 * a) l
  have block : HasCircuitOfLevel ℓ σ 950 fun (l, next) => Passes l next :=
    easy.hasCircuitOfLevel_isBlock a_le
  have tests : HasCircuitOfLevel ℓ σ 1000
      fun (((j, _, l), y) : (Node k × α × Ω) × (Fin 2 → W)) =>
        (Passes l (if j + 1 = 0 then none else (y 1).2) ∧ (y 0).1, total l) := by
    clear_value Passes
    first_order [block, easy.exponent]
  have test : IsLocal ℓ σ 1000 (a * σ 40) (12 * k ^ 2 + 1 + 1 + 2) fun z j =>
      (Passes (z j).2 (if j + 1 = 0 then none else (z (j + 1)).2.1.head?) ∧ T z j,
        total (z j).2) := by
    simpa using! (pairs.round (room.trans' (by level)) 0 shows).round fits ![0, 1] tests
  -- So the weighted sum over the accepted guesses, plus `1/4`, is a local value. The empty block
  -- has the exponent `0`, so it can carry the quarter.
  have empty : total ⟨[], by simp⟩ = 0 := rfl
  have words : 12 * k ^ 2 + 1 + 1 + 2 + 2 * k + 1 ≤ σ 40 := by level
  refine ⟨_, isLocalValue_read_add_quarter hk
    (by level) test words (room.trans' (by level)) empty hc
    sizes.halves sizes.nodes, fun 𝒬 x imitates => ?_⟩
  -- The accepted guesses are the cuts in the sum for the value of `𝒬`, as a cut is tested block by
  -- block.
  rw [imitates.valueModOne_eq easy.letters.card_le]
  congr! 4 with ω
  rw [isCut_iff fun u => (easy.letters.card_le u).trans (by omega)]
  exact forall_and.trans (and_congr_right fun passes => paired x ω fun j => (passes j).fits)

end OrderedVertexModel

end PlaneNet

end

/- Original module New.Seed.Diagonalization.Evaluator -/
@[expose] public section

/-!
# One evaluator for all surfaces

The diagonal argument of step 1 (`NoVertexReduction`) needs one function `Φ` that takes the
description of a vertex model and returns its partition function plus `1/4` modulo one. This file
finds it among the local values of `Listing`. The glossary of the folder is in
`Diagonalization.Defs`.

There are `2 ^ k` nodes. A periodic vertex model `α` is a table of kinds of vertices (*tiles*), each
placed at every node. Here the table has `2 ^ k` rows, so the node `τ` can hold the row `α τ` as its
data; thus a node serves both as the number `τ` of a row and as a place `j` for a tile. A *record*
is a pair `r = (τ, row)`. In the universal model (`universal`) the site `(r, some j)` is the tile of
`r` at the node `j`, and the site `(r, none)`, the *head* of `r`, lies on an extra leg named `r`.
The node `τ` puts this leg into the boundary condition, and only if its data are `row`. So each
configuration has the heads of exactly the `2 ^ k` records of `α`, used or not. The sites are
ordered so that different records with the same number are incomparable. Hence the other sites of a
configuration use only these records, and form a configuration of `α` (`bijOn_universalSites`). For
two nodes and the rows `α 0 = A`, `α 1` blank, the tile `A` at the node `1` alone becomes
`((0, A), some 1)`, `((0, A), none)` and `((1, blank), none)`.

Main result (`exists_isLocalValue_add_quarter`): under the inequalities `HasEvaluatorSizes` on the
number of nodes and the caps, one local value `Φ` serves for all surfaces `α` with the given caps,
`σ 40` legs at each node and few sites: `Φ α` is the value of `α` at its own description, plus
`1/4`. That is, the legs of the node `τ` spell its record `(τ, α τ)` (`inputBits`).
-/

open Finset Function Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {k ρ c a v ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ}

variable (k ρ c) in
/-- A *record*: the number `τ` of a row, which is also the node that holds the row, with its
content (`TileRow`). The content is a list of letters, empty if the row is blank, and the code of
the entry of the tile. The letters have data of `k + 1` bits, as a table with `2 ^ n` rows has data
of `n + 1` bits and here `n = k`. The input of the evaluator is a table with one record for each
node. -/
abbrev TileRecord := Node k × TileRow k ρ k c

/-- Under `HasEvaluatorSizes`, a record with `σ 40` legs has a code of at most `σ 19` bits. -/
theorem HasEvaluatorSizes.size_tileRecord_le [HasCode (Fin (σ 40))]
    (sizes : HasEvaluatorSizes k k a σ cap) : size (TileRecord k (σ 40) c) ≤ σ 19 := by
  obtain ⟨⟨hk, -, hc⟩, leg, -⟩ := sizes
  level

/-- Each record `r` names an extra leg (open edge), which ties a record guessed for a site to the
input of the nodes. This is the letter of that leg that lies at a site, with the datum zero. -/
abbrev recordLetter (r : TileRecord k ρ c) :
    Dart (PeriodicEdge k ρ ⊕ TileRecord k ρ c) × Bits (k + 1) := ((.inr r, false), fun _ => false)

/-- A letter (a dart with its datum) of the periodic model, seen among the edges with the extra ones
added. -/
abbrev tileLetter : PeriodicLetter k ρ k →
    Dart (PeriodicEdge k ρ ⊕ TileRecord k ρ c) × Bits (k + 1) := .map (.map .inl id) id

/-- Order the records `(τ, row)` by their numbers only, and pairs of a record and an index
lexicographically. A set is a chain if and only if it uses at most one record for each number. -/
theorem isChain_lex_iff {N R I : Type} [LinearOrder N] {_ : LinearOrder I}
    {M : Set ((N × R) × I)} : IsChain (Prod.Lex ((· < ·) on Prod.fst) (· < ·)) M ↔
      ∀ u ∈ M, ∀ v ∈ M, u.1.1 = v.1.1 → u.1 = v.1 := by
  -- Different numbers are comparable, and so are different indices.
  simp only [IsChain, Set.Pairwise, Prod.lex_def]
  grind

/-! ### The universal model -/

variable [HasCode (Fin ρ)]

/-- The *universal* model: one ordered model (`OrderedVertexModel`) whose configurations correspond
to those of any periodic vertex model, once the table of that model is given as the data of the
nodes. Each site guesses the row that it uses, and an extra open edge (leg) compares this guess with
the table.

For a record `r` (a row with its number) the site `(r, some j)` is the tile of `r`, translated to
the node `j`, with its letters and its weight. The *head* `(r, none)` has weight one and lies on the
extra leg named `r` (`recordLetter`). The boundary condition at the node with the number and data
`r` has this leg, and the bits of the codeword of `r` on the legs of the node. Sites are ordered by
the numbers of their records and, within one record, by their places; different records with the
same number are not comparable. So only records of the table can occur. A configuration keeps its
weight and gets `2 ^ k` more sites, the heads. -/
noncomputable def universal : OrderedVertexModel k c (TileRow k ρ k c)
    (TileRecord k ρ c × Option (Node k)) (PeriodicEdge k ρ ⊕ TileRecord k ρ c) (Bits (k + 1)) where
  Precedes := Prod.Lex ((· < ·) on Prod.fst) (codeOrder _).lt
  isStrictOrder := {} -- as a lexicographic product of strict orders
  letters := fun ((τ, row), place) =>
    place.elim {recordLetter (τ, row)} fun j => .map tileLetter (row.lettersAt j).val
  -- The leg `i` of the node `τ` carries the bit `i` of the codeword of its record.
  boundary := fun (τ, row) =>
    (portLetters (fun i => (.inl (τ, i), false)) fun i _ => paddedCode ρ (τ, row) i).map tileLetter
      + {recordLetter (τ, row)}
  exponent := fun ((_, _, entry), place) => place.elim 0 fun _ => entry

/-- Let each node have `σ 40` legs, and let the sizes obey the inequalities `HasEvaluatorSizes`.
Then circuits of bounded level compare the sites of the universal model and compute their letters
and weights and the boundary condition (`IsEasy`). -/
theorem isEasy_universal [HasCode (Fin (σ 40))] (sizes : HasEvaluatorSizes k k a σ cap) :
    (universal (k := k) (ρ := σ 40) (c := c)).IsEasy a ℓ σ := by
  -- Each part is a short expression in a record, so the closure rules for circuits (`first_order`)
  -- apply. They need these bounds on the lengths of the codes and on the number of legs.
  have record_le : size (TileRecord k (σ 40) c) ≤ σ 19 := sizes.size_tileRecord_le
  obtain ⟨hk : k ≤ σ 0, -, hc : c ≤ σ 0⟩ := sizes.short
  have leg_le : size (Fin (σ 40)) ≤ σ 0 := sizes.leg
  have lt_a : σ 40 < a := sizes.items.1
  have room : 5 ≤ a := lt_a.le.trans' (by level)
  have index : size (Option (Node k)) ≤ σ 1 := by level
  unfold universal TileRow.lettersAt portLetters
  exact
    { precedes := by
        simp only [Prod.lex_def, onFun]
        first_order [HasCircuitOfLevel.codeOrder_lt (ℓ := ℓ) index]
      letters := by first_order
      boundary := by first_order
      exponent := by first_order
      size_letter_le := by level
      size_site_le := le_mul_of_one_le_of_le (by omega) (by level) }

variable {α : PeriodicVertexModel k ρ k c}

/-- Let each node `τ` hold the row `α τ` of the table `α`. If the letters of a family `m` of sites
of the universal model pair up with the boundary, then `m` contains the site `((τ, α τ), none)`,
the *head* of this row. For the boundary has one end of the extra edge named `(τ, α τ)` and lacks
the other, and only the head lies on this edge. -/
theorem head_mem {m} (paired : universal.IsPaired α m) (τ) : ((τ, α τ), none) ∈ m := by
  let given := ∑ j, universal.boundary (j, α j)
  have present : recordLetter (τ, α τ) ∈ given := by simp [given, universal, Multiset.mem_sum]
  have absent : flipLetter (recordLetter (τ, α τ)) ∉ given := by
    simp [given, universal, Dart.flip, Multiset.mem_sum]
  have shown : recordLetter (τ, α τ) ∈ m.bind universal.letters :=
    (mem_or_mem_of_excess_eq flipLetter_flipLetter paired.symm present).resolve_left absent
  simpa [universal, Option.exists] using shown

variable (α) in
/-- The sites of the universal model that can occur when the input is the table `α`: the head
`(r, none)` for the record `r` of each node, and the site `(r, some j)` for each site of `α`, the
tile in the record `r` placed at the node `j`. -/
@[simps] def universalSite : Node k ⊕ α.Site ↪ TileRecord k ρ c × Option (Node k) where
  toFun := Sum.elim (fun τ => ((τ, α τ), none)) fun ⟨j, τ⟩ => ((τ, α τ), j)
  inj' := by rintro (_ | _) (_ | _) <;> simp +contextual [Subtype.ext_iff, Sigma.ext_iff]

/-- The set of sites that imitates the set `K` of sites of `α` in the universal model: their copies,
together with the heads of all records of the table. -/
def universalSites (K : Finset α.Site) := (univ.disjSum K).map (universalSite α)

/-- The letters of the sites `universalSites K` pair up with the boundary that the nodes give if and
only if `K` is a configuration of the table `α` for the data `α`. The legs named by records do not
matter, as each record of the table has its letter once at its head and once in the boundary. -/
theorem isPaired_universalSites_iff {K} :
    universal.IsPaired α (universalSites K).1 ↔ α.IsConfiguration α K := by
  -- The heads show the letters of the records, and the other sites the letters of `K`.
  let records := ∑ j, ({recordLetter (j, α j)} : Multiset _)
  let own : Multiset (PeriodicLetter k ρ k) := α.vertexModel.lettersOf K.1
  let legs : Multiset (PeriodicLetter k ρ k) := legLetters (constantString ∘ inputBits α)
  have inner : (universalSites K).1.bind universal.letters = records + own.map tileLetter := by
    rw [Multiset.map_bind]
    exact (sum_map ..).trans (sum_disjSum ..)
  -- The boundary has the letters on the legs and those of the records.
  have boundary : ∑ j, universal.boundary (j, α j) = legs.map tileLetter + records := by
    rw [show legs = _ from portLetters_prod .., Multiset.map_finsetSum]
    exact sum_add_distrib
  -- So the records cancel, and the embedding `tileLetter` keeps the rest.
  have injective : (tileLetter (k := k) (ρ := ρ) (c := c)).Injective :=
    (Sum.inl_injective.prodMap Function.injective_id).prodMap Function.injective_id
  rw [OrderedVertexModel.IsPaired, PairsUp, inner, boundary, add_comm records, map_add, map_add,
    add_left_inj]
  exact excess_map_eq_iff (m := own) (o := legs) (fun _ => rfl) injective

/-- Let the node `j` hold the row `α j` of the table `α` as its data. Copying the sites and adding
the heads `((j, α j), none)` (`universalSites`) is a bijection from the configurations of the
periodic model `α` onto those of the universal model. -/
theorem bijOn_universalSites :
    Set.BijOn (universalSites (α := α)) {K | α.IsConfiguration α K}
      {M | universal.IsConfiguration α M} := by
  -- The heads and the copies form a chain of sites, as they use records of `α` only.
  let e := universalSite α
  have chain : IsChain universal.Precedes (.range e) :=
    isChain_lex_iff.2 (by simp +contextual [e, Set.forall_mem_range, -Set.mem_range])
  -- A head has a letter, and a placed tile has one if its row is not blank.
  have placed {r : TileRecord k ρ c} {j} : universal.IsSite (r, some j) ↔ r.2.1.val ≠ [] := by
    simp [universal, OrderedVertexModel.degree, ShortList.map, List.length_pos_iff]
  have valid : ∀ t, universal.IsSite (e t) := Sum.rec (fun _ => one_pos) fun s => placed.2 s.2.2
  refine ⟨fun K hK => ?maps, fun K _ K' _ eq => (disjSum_inj.1 (map_injective e eq)).2,
    fun M hM => ?onto⟩
  case maps =>
    exact
      { chain := chain.mono (coe_map_subset_range ..)
        valid := forall_mem_map.2 fun t _ => valid t
        paired := isPaired_universalSites_iff.2 hK }
  -- A member of a configuration has the record of the head with its number, and a tile if it is
  -- placed. So it lies in this chain.
  have inside : M ⊆ univ.map e := by
    rintro ⟨⟨τ, row⟩, i⟩ mem
    obtain ⟨⟩ : (τ, α τ) = (τ, row) :=
      isChain_lex_iff.1 hM.chain _ (head_mem hM.paired τ) _ mem rfl
    obtain _ | j := i
    · exact mem_map_of_mem e (mem_univ (.inl τ))
    · exact mem_map_of_mem e (mem_univ (.inr ⟨j, τ, placed.1 (hM.valid _ mem)⟩))
  -- It holds all heads, so the rest of it is a configuration of `α`.
  obtain ⟨L, -, rfl⟩ := subset_map_iff.1 inside
  have heads : L.toLeft = univ := eq_univ_of_forall fun τ =>
    mem_toLeft.2 ((mem_map' e).1 (head_mem hM.paired τ))
  rw [← L.toLeft_disjSum_toRight, heads] at hM ⊢
  exact ⟨_, isPaired_universalSites_iff.1 hM.paired, rfl⟩

/-- Let the table `α` be a surface with `v` sites for each node and the caps `cap` (`IsSurface`),
and let the node `j` hold the row `α j`. Then the universal model imitates `α` (`Imitates`), if `a`
leaves room for four letters of each site and one for the head of each row. -/
theorem universal_imitates (surface : α.IsSurface cap v) (fits : v * 4 < a) :
    universal.Imitates a cap α α := by
  refine ⟨_, bijOn_universalSites, fun K _ => ⟨?exponents, fun counts => ?few⟩⟩
  case exponents => simp [universalSites, universal]
  -- A head has one letter, and a placed tile has at most four.
  calc ∑ u ∈ universalSites K, universal.degree u
    _ = 2 ^ k + ∑ s ∈ K, (α s.2).1.val.length := by
        simp [universalSites, universal, OrderedVertexModel.degree, ShortList.map]
    _ ≤ 2 ^ k + #K * 4 := by gcongr; exact sum_le_card_nsmul K _ 4 fun _ _ => ShortList.length_le _
    _ ≤ 2 ^ k * a := by grw [surface.capped K counts, ← Nat.add_one_le_of_lt fits]; lia

/-- **Universal evaluation.** Let `k`, `a`, `c` and the caps obey the inequalities
`HasEvaluatorSizes`. One local value `Φ` with words of `a * σ 40` bits (`IsLocalValue`)
evaluates all surfaces (`PeriodicVertexModel.IsSurface`) with `2 ^ k` rows, the caps `cap`, and
`σ 40` legs and `v` sites for each node: at the input `α`, with the row `α j` at the node `j`, it is
the value of `α` at the same input plus `1/4`, modulo one. The shift gives the contradiction in
`not_reducesVertices_twice`. By `fits` the nodes have room for the letters of `2 ^ k v` sites and
`2 ^ k` heads. -/
theorem exists_isLocalValue_add_quarter [HasCode (Fin (σ 40))]
    (sizes : HasEvaluatorSizes k k a σ cap) (fits : v * 4 < a) :
    ∃ Φ, IsLocalValue ℓ σ (a * σ 40) Φ ∧ ∀ α : PeriodicVertexModel k (σ 40) k c, α.IsSurface cap v →
      Φ α = α.valueModOne cap α + (1 / 4 : ℝ) := by
  obtain ⟨Φ, isLocal, value⟩ := (isEasy_universal (ℓ := ℓ) sizes).exists_isLocalValue sizes
  exact ⟨Φ, isLocal, fun α surface => value α α (universal_imitates surface fits)⟩

end PlaneNet

end

/- Original module New.Seed.Diagonalization.PatchEvaluation -/
@[expose] public section

/-!
# Evaluating a surface patch by patch

This file gives the second evaluation in the diagonal argument of step 1 (`NoVertexReduction`). Main
result (`PeriodicVertexModel.isLocalValue`, at the end): for bounded parameters
(`HasEvaluatorSizes`), the value modulo one of a *fixed* surface (`IsSurface`) with
`v ≤ σ 52 * σ 45` sites for each node, plus `1/4`, is a local value with words of `σ 52 * σ 40`
bits. In the proof the nodes sort only `σ 52` letters each, on average: there are about
`8 v / 2 ^ g` of them, for a gain `2 ^ g > σ 47`. `Evaluator` treats all surfaces but sorts up to
`4 v` letters at each node; here words are shorter, so the result reduces to a smaller surface. The
glossary of the folder is in `Diagonalization.Defs`. A *letter* is a dart with a datum.

As in planar separator theorems, a graph of small genus with `n` sites falls into small *patches*
with about `8 n / 2 ^ g` *ports*, the darts whose partners are outside their patch. Labels on sites
and edges record the division (`VertexReduction.Patches`). The nodes list patches instead of sites,
and only the ports have to be paired up. A patch is given by the sorted table of its labelled sites,
which a small circuit tests (`IsPatchTable`). These tables are the sites of a new model
(`patchModel`) that imitates the surface (`patchModel_imitates`), and `Listing` evaluates it and
adds the `1/4`. The section on circuits can be skipped.
-/

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {α : Type} {g k ρ n c v ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ}

/-! ### Patches as tables -/

/-- A site of a periodic model (`PeriodicVertexModel k ρ n c`) in a divided graph, as a circuit
receives it. A site is named by the node at which it lies and the number of its tile. The code has
two parts: the names of the clusters that contain the site at the successive stages of the division
(`VertexLabel`), the first being its own name; and its letters, at most four, each with the labels
of both ends of its edge (`EndLabels`). The division has the gain `2 ^ g`. -/
abbrev CodedSite (k ρ n g : ℕ) := VertexLabel (Node k × Node n) g ×
  ShortList (Dart (PeriodicEdge k ρ) × Bits (n + 1) × EndLabels (Node k × Node n) g)

/-- The darts and labels of a coded site, without the data on its edges. The test for patches
(`IsPatch`) reads this part only. -/
def CodedSite.vertex (u : CodedSite k ρ n g) :
    LabelledVertex (Node k × Fin ρ) (Node k × Node k) (Node k × Node n) g :=
  u.map id (.map (.map id Prod.snd))

/-- A list of at most `massBound g` coded sites. This number bounds the sites of a patch, so each
patch can be listed in one. -/
abbrev PatchTable (k ρ n g : ℕ) := ShortList (CodedSite k ρ n g) (massBound g)

/-- All letters of a table of coded sites. -/
def lettersOf (F : PatchTable k ρ n g) := (Multiset.ofList F.1).bind (Multiset.ofList ·.2.val)

/-- The ports of the table `F`: its letters whose partners, at the other end of the edge, are not
letters of `F`. -/
noncomputable def portsOf (F : PatchTable k ρ n g) :=
  (lettersOf F).filter (flipLetter · ∉ lettersOf F)

/-- Circuits compare the names of clusters by their codes. -/
noncomputable local instance : LinearOrder (Node k × Node n) := codeOrder _

namespace PeriodicVertexModel
open VertexModel LabelledSite
variable [HasCode (Fin ρ)] (𝒬 : PeriodicVertexModel k ρ n c)

/-- The name of a site: its node and the number of its tile. -/
def name : 𝒬.Site ↪ Node k × Node n :=
  ⟨fun s => (s.1, s.2), fun ⟨_, _⟩ ⟨_, _⟩ => by simp +contextual [Subtype.ext_iff]⟩

variable (g) in
/-- The form in which a circuit receives a site with cluster labels for the gain `2 ^ g`: its name
followed by the names of its clusters, and its labelled letters (`CodedSite`). -/
def encode : (𝒬.vertexModel.clusterLabelled (Node k × Node n) g).Site ↪ CodedSite k ρ n g :=
  ⟨fun u => (Matrix.vecCons (𝒬.name u.site) u.siteLabel, u.letters), fun _ _ eq =>
    LabelledSite.ext (𝒬.name.injective congr($eq.1 0)) congr(Matrix.vecTail $eq.1) congr($eq.2)⟩

omit [HasCode (Fin ρ)] in
/-- A coded site `u` is the code of a labelled site of `𝒬` if and only if, for its first label
`u.1 0 = (j, τ)`, the row `τ` of the table has a half-edge, so is a tile, and the letters of `u`
without their labels are those of this tile translated to the node `j`. -/
theorem mem_range_encode {u : CodedSite k ρ n g} : u ∈ Set.range (𝒬.encode g) ↔
    (𝒬 (u.1 0).2).1.val ≠ [] ∧ (𝒬 (u.1 0).2).lettersAt (u.1 0).1 = u.2.map (.map id Prod.fst) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.site.2.prop, Subtype.ext v.lettersAt_eq⟩
  · -- The first label names the site, and the others are its cluster labels.
    rintro ⟨used, shows⟩
    let v : (𝒬.vertexModel.clusterLabelled (Node k × Node n) g).Site :=
      { site := ⟨(u.1 0).1, (u.1 0).2, used⟩
        siteLabel := Matrix.vecTail u.1
        letters := u.2
        lettersAt_eq := congrArg Subtype.val shows }
    exact ⟨v, Prod.ext (Matrix.cons_head_tail u.1) rfl⟩

variable (g) in
/-- The table `F` may list the sites of a patch of a divided graph. A small circuit can run this
test. It does not ask for connectedness, which does no harm: if a graph is covered by tables that
pass, its labels are the true ones, and the tables that pass inside it are those of its patches
(`exists_bijOn_patches`). -/
@[mk_iff] structure IsPatchTable (F : PatchTable k ρ n g) : Prop where
  /-- The entries increase. -/
  sorted : F.1.Pairwise (codeOrder _).lt
  /-- The entries are codes of labelled sites. -/
  coded : ∀ u ∈ F.1, u ∈ Set.range (𝒬.encode g)
  /-- The labels pass the test for patches. -/
  isPatch : IsPatch ((Multiset.ofList F.1).map (·.vertex))
  /-- No letter occurs twice. -/
  nodup : (lettersOf F).Nodup

variable (g)

/-- Each table `F` that passes the test `IsPatchTable` lists the codes of a set `part F` of labelled
sites. These sets are different and pass the test for patches, the ports of `F` (`portsOf`) are the
letters of `part F` without a partner in it, and each configuration of a patch is such a set
(`IsPatchFamily`). -/
theorem exists_isPatchFamily : ∃ part : Subtype (𝒬.IsPatchTable g) → Finset _,
    (∀ F, F.1.1 = (part F).1.map (𝒬.encode g)) ∧
      IsPatchFamily (𝒮 := 𝒬.vertexModel) 𝒬.name part (portsOf ·.1) := by
  -- Tables are sorted by the order of the codewords. Their entries are different codes.
  let := codeOrder (CodedSite k ρ n g)
  have sites (F : Subtype (𝒬.IsPatchTable g)) : ∃ S : Finset _, F.1.1 = S.1.map (𝒬.encode g) := by
    have coded : ⟨F.1.1, F.2.sorted.nodup⟩ ⊆ univ.map (𝒬.encode g) :=
      fun u hu => by simpa using F.2.coded u hu
    obtain ⟨S, -, eq⟩ := subset_map_iff.1 coded
    exact ⟨S, congrArg val eq⟩
  choose part entries using sites
  -- A table that lists the codes of `S` has the vertices and the letters of `S`.
  have vertices {F : PatchTable k ρ n g} {S : Finset _} (lists : F.1 = S.1.map (𝒬.encode g)) :
      (Multiset.ofList F.1).map (·.vertex) = S.1.map (vertex 𝒬.name) := by
    rw [lists, Multiset.map_map]
    rfl
  have letters {F : PatchTable k ρ n g} {S : Finset _} (lists : F.1 = S.1.map (𝒬.encode g)) :
      lettersOf F = VertexModel.lettersOf _ S.1 := by
    rw [lettersOf, lists, Multiset.bind_map]
    rfl
  refine ⟨part, entries, fun F F' eq => ?injective, fun F => ?isPatch, fun F => ?hasBoundary,
    fun P δ S => ?mem_range⟩
  case injective =>
    have perm : F.1.1.Perm F'.1.1 := by rw [← Multiset.coe_eq_coe, entries, entries, eq]
    exact Subtype.ext (Subtype.ext (perm.eq_of_pairwise' F.2.sorted F'.2.sorted))
  case isPatch => exact vertices (entries F) ▸ F.2.isPatch
  case hasBoundary =>
    have ports : HasBoundary flipLetter (lettersOf F.1) (portsOf F.1) := ⟨F.2.nodup, by congr!⟩
    rwa [letters (entries F)] at ports
  -- A configuration `S` of a patch repeats no letter and is small, so its sorted table `F` passes.
  have nodup : (VertexModel.lettersOf _ S.val.1).Nodup := S.hasBoundary.nodup
  obtain ⟨S, fills : S.1.map (vertex 𝒬.name) = P.vertices.1, _⟩ := S
  have few : #S ≤ massBound g :=
    calc #S = #P.vertices := by simpa using congrArg Multiset.card fills
      _ ≤ massBound g := P.card_le
  let F : PatchTable k ρ n g := ⟨(S.map (𝒬.encode g)).sort (codeOrder _).le, by simpa⟩
  have lists : F.1 = S.1.map (𝒬.encode g) := sort_eq ..
  have test : 𝒬.IsPatchTable g F :=
    { sorted := (sortedLT_sort _).pairwise
      coded := by simp [F]
      isPatch := by simpa only [vertices lists, fills] using P.isPatch
      nodup := by rwa [letters lists] }
  have same : (part ⟨F, test⟩).1.map (𝒬.encode g) = S.1.map (𝒬.encode g) :=
    (entries _).symm.trans lists
  exact ⟨⟨F, test⟩, val_injective (Multiset.map_injective (𝒬.encode g).injective same)⟩

variable [HasCode α]

variable (α) in
/-- The model whose sites are the patches into which the graphs of `𝒬` are cut. A patch is given by
the sorted list `F` of its coded sites (`PatchTable`). The letters of `F` are its ports (`portsOf`),
and its exponents are the sums of those of its members. A list that fails the test `IsPatchTable`
has no letters, so it is no site. The order is linear, so every set of lists is a chain. The legs at
a node carry the bits of its number and data `y` (`inputBits`) and a fixed label. -/
noncomputable def patchModel : OrderedVertexModel k c α (PatchTable k ρ n g) (PeriodicEdge k ρ)
    (Bits (n + 1) × EndLabels (Node k × Node n) g) where
  Precedes := (codeOrder _).lt
  letters F := (portsOf F).filter fun _ => 𝒬.IsPatchTable g F
  boundary y := portLetters (fun i => (.inl (y.1, i), false))
    fun i => (fun _ => paddedCode ρ y i, Classical.arbitrary _)
  exponent F := ((Multiset.ofList F.1).map fun u => (𝒬 (u.1 0).2).2).sum

/-- Let `𝒬` be a surface (`IsSurface`): its graphs have genus at most `2 ^ k * ρ`, and those whose
weight counts for the caps `cap` have at most `2 ^ k * v` sites. Let `a` be at least
`ρ + (8 v + ρ * massBound g) / 2 ^ g` (`room`), a bound for the ports, the darts that leave a patch,
for each of the `2 ^ k` nodes; `massBound g` bounds the darts of a patch. Then the model of the
patches imitates `𝒬` at all data `x` (`Imitates`): the configurations correspond, with the same
exponents, and those that count have at most `2 ^ k * a` ports. -/
theorem patchModel_imitates {a : ℕ} (surface : 𝒬.IsSurface cap v)
    (room : 8 * v + 2 ^ g * ρ + ρ * massBound g ≤ 2 ^ g * a)
    (x : Node k → α) : (𝒬.patchModel α g).Imitates a cap 𝒬 x := by
  -- Divide a configuration into patches. The sets listed in the tables that pass the test may serve
  -- as the parts.
  let 𝓘 := 𝒬.patchModel α g
  let 𝒦 := {K | 𝒬.IsConfiguration x K}
  let Table := Subtype (𝒬.IsPatchTable g)
  let ports (F : Table) := portsOf F.1
  let bits : Node k × Fin ρ → Bits (n + 1) := constantString ∘ inputBits x
  obtain ⟨part, entries, parts⟩ := 𝒬.exists_isPatchFamily g
  -- The configurations correspond to the sets of patches whose ports pair up with each other and
  -- with the legs. The patches of `K` have the exponents `τ` of `K` in all, and few ports.
  let paired := {L : Finset Table | PairsUp (L.1.bind ports) (legLetters (labelledLegs bits))}
  let τ (s : 𝒬.Site) := (𝒬 s.2).2
  obtain ⟨patches, divides, few⟩ : ∃ patches, Set.BijOn patches 𝒦 paired ∧ ∀ K ∈ 𝒦,
      ∑ F ∈ patches K, ∑ u ∈ part F, τ u.site = ∑ s ∈ K, τ s ∧
      2 ^ g * ∑ F ∈ patches K, (ports F).card ≤
        8 * #K + 2 ^ g * card (Node k × Fin ρ) + 2 ^ k * ρ * massBound g :=
    exists_bijOn_patches surface.formsMaps (fun _ => ShortList.length_le _)
      (𝒬.name.injective.factorsThrough _) bits parts τ
  -- These sets of tables are the configurations of `𝓘`, as the order is linear, the nodes give the
  -- letters on the legs, and just the tables that pass the test show their ports.
  have legs : legLetters (labelledLegs bits) = ∑ j, 𝓘.boundary (j, x j) := portLetters_prod ..
  let table := Function.Embedding.subtype (𝒬.IsPatchTable g)
  have shown (F : Table) : 𝓘.letters (table F) = ports F := Multiset.filter_eq_self.2 fun _ _ => F.2
  have passes (F) (site : 𝓘.IsSite F) : 𝒬.IsPatchTable g F :=
    by_contra fun fails => by simp [𝓘, patchModel, OrderedVertexModel.degree, fails] at site
  have same (L) : 𝓘.IsPaired x (L.map table).1 ↔ L ∈ paired := by
    rw [OrderedVertexModel.IsPaired, map_val, Multiset.bind_map, ← legs, funext shown]
    rfl
  have tables : Set.BijOn (map table) paired {M | 𝓘.IsConfiguration x M} := by
    refine ⟨fun L hL => ?_, (map_injective _).injOn, fun M hM => ?_⟩
    · -- If the ports of `L` pair up, each member has a port, so it is a site.
      have pos (F) : F ∈ L → 0 < (ports F).card := parts.card_pos F surface.formsMaps hL
      exact
        { chain := isChain_of_trichotomous (r := (codeOrder _).lt) _
          valid := forall_mem_map.2 (by simpa only [← shown] using pos)
          paired := (same L).2 hL }
    · -- The members of a configuration are sites, so they pass the test.
      obtain ⟨L, rfl⟩ : ∃ L, map table L = M :=
        ⟨_, subtype_map_of_mem fun F hF => passes F (hM.valid F hF)⟩
      exact ⟨L, (same L).1 hM.paired, rfl⟩
  refine ⟨_ ∘ patches, tables.comp divides, fun K hK => ⟨?sums, fun counts => ?ports⟩⟩
  case sums =>
    -- A table adds up the exponents of its sites.
    calc _ = ∑ F ∈ patches K, ∑ u ∈ part F, τ u.site := by
          simp [patchModel, table, entries, -Multiset.map_coe]
          rfl
      _ = ∑ s ∈ K, τ s := (few K hK).1
  -- The count of ports, with at most `2 ^ k v` sites, fits into `room`.
  have bound : 2 ^ g * ∑ F ∈ patches K, (ports F).card ≤ 2 ^ g * (2 ^ k * a) := by
    grw [(few K hK).2, surface.capped K counts, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    linear_combination 2 ^ k * room
  calc ∑ F ∈ (patches K).map table, (𝓘.letters F).card
    _ = ∑ F ∈ patches K, (ports F).card := by
        simp only [sum_map, shown]
        rfl
    _ ≤ 2 ^ k * a := le_of_mul_le_mul_left bound g.two_pow_pos

end PeriodicVertexModel

/-! ### Circuits for the test

Small circuits run the test, as it is a first-order formula over short lists. Here `γ` is a type of
inputs of circuits. All levels are crude. -/

section
variable {γ N : Type} [HasCode γ] [HasCode N] {t : ℕ}

/-- A small circuit tests the rules of the division, if small circuits list the labels `Λ` of the
vertices and the pairs `Q` of labels on their darts (`IsListed`), and compare names. The rules are
first-order conditions with counting. -/
@[fun_prop] theorem hasCircuitOfLevel_obeysClusterRules [LinearOrder N] {G s : ℕ}
    {Λ : γ → Multiset (ClusterLabel N s)} {Q} (hΛ : IsListed ℓ σ t (σ t) Λ)
    (hQ : IsListed ℓ σ t (σ t) Q) (less : HasCircuitOfLevel ℓ σ t fun z : N × N => z.1 < z.2)
    (hN : size N ≤ σ t) (hs : s ≤ σ t) (hG : G ≤ σ t) :
    HasCircuitOfLevel ℓ σ (t + 300) fun x => ObeysClusterRules G (Λ x) (Q x) := by
  -- Both multisets are written into small arrays, by the circuits `vertices` and `darts`.
  obtain ⟨_, _, _, _, vertices, rfl⟩ := hΛ
  obtain ⟨_, _, _, _, darts, rfl⟩ := hQ
  -- The joining rule quantifies over all names `m` that may be joined. These are names at far ends
  -- of darts, so it is enough to quantify over `Q`.
  have far (Λ Q) (s : Fin s) (x m : N) (join : MayJoin G Λ Q s x m) :
      ∃ q ∈ Q, q.2 s.castSucc = m :=
    join.1.imp fun _ hq => ⟨Multiset.mem_of_mem_filter hq.1, hq.2⟩
  have next (Λ Q) (s : Fin s) (x n : N) : IsNextName s (MayJoin G Λ Q s x) x n ↔
      (n = x ∨ MayJoin G Λ Q s x n) ∧ ¬Precedes s n x ∧
        ∀ q ∈ Q, MayJoin G Λ Q s x (q.2 s.castSucc) → ¬Precedes s n (q.2 s.castSucc) := by
    grind [isNextName_iff]
  -- Now each quantifier runs over an array or a stage `≤ s`. The atoms compare labels, names
  -- (`less`) or, in `MayJoin`, the cardinalities of two listed multisets. Each quantifier and each
  -- comparison costs a fixed number of levels, and `300` bounds their sum.
  simp only [obeysClusterRules_iff, next, MayJoin, Precedes, ← Multiset.card_nsmul,
    ← Multiset.card_add, ← not_le (α := ℕ)]
  first_order [vertices, darts, less]

/-- A circuit reads the label at a given end of an edge by a case distinction. -/
theorem apply_eq_ite {X : Type} (c : Bool → X) (b) : c b = if b then c true else c false := by
  cases b <;> rfl

end

/-- The bound for the darts of a patch is at least the gain. -/
theorem two_pow_le_massBound (g : ℕ) : 2 ^ g ≤ massBound g :=
  le_mul_of_le_of_one_le (by omega) (by bound)

set_option maxHeartbeats 400000 in
/-- Small circuits compare the sites of the model of patches (`patchModel`) and
compute their letters and weights (`OrderedVertexModel.IsEasy`). The letters of a table fit into
`σ 52` places (`mass_le`); `sizes` bounds the other parameters. Gates read `n + 8` bits, so one gate
looks up a tile among the `2 ^ n` rows. -/
theorem PeriodicVertexModel.isEasy_patchModel [HasCode (Fin (σ 40))] [HasCode α]
    (𝒬 : PeriodicVertexModel k (σ 40) n c)
    (sizes : HasEvaluatorSizes k n (σ 52) σ cap) (mass_le : massBound g * 4 ≤ σ 52) :
    (𝒬.patchModel α g).IsEasy (σ 52) n σ := by
  -- The tactic `level` bounds sums and products of bounded sizes, one level up for each operation;
  -- `first_order` builds a circuit along a formula, from the circuits listed. Both read the bounds
  -- in the context.
  obtain ⟨⟨hk : k ≤ σ 0, hn : n ≤ σ 0, hc : c ≤ σ 0⟩,
    leg : size (Fin (σ 40)) ≤ σ 0, -, -,
    nodes : σ 70 ≤ 2 ^ k⟩ := sizes
  -- A gate finds a tile from its number.
  have rows : HasCircuitOfLevel n σ 20 (𝒬 ·) := .table _ (by simp)
  -- The gain is at most the number of nodes, so there are few stages.
  have lines : massBound g ≤ σ 52 := by omega
  have gain : 2 ^ g ≤ σ 52 := (two_pow_le_massBound g).trans lines
  have g_le : g ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    calc 2 ^ g ≤ σ 52 := gain
      _ ≤ σ 70 := by level
      _ ≤ 2 ^ k := nodes
  have stages : 192 * g ≤ σ 20 :=
    calc 192 * g ≤ 12 * 16 * k := by omega
      _ ≤ σ 20 := by level
  -- So labels and coded sites are short, and a circuit can compare them.
  have name : size (Node k × Node n) ≤ σ 26 := by level
  have site : size (CodedSite k (σ 40) n g) ≤ σ 36 := by level
  have table : size (PatchTable k (σ 40) n g) ≤ σ 52 * σ 39 := by
    rw [size_shortList]
    exact Nat.mul_le_mul lines (by level)
  -- A circuit checks a line of a table against its tile.
  have vertex : HasCircuitOfLevel n σ 100 (CodedSite.vertex : CodedSite k (σ 40) n g → _) := by
    unfold CodedSite.vertex
    first_order
  have coded : HasCircuitOfLevel n σ 400 (· ∈ Set.range (𝒬.encode g)) := by
    simp only [𝒬.mem_range_encode (g := g), TileRow.lettersAt]
    first_order [rows]
  -- A repetition is found by counting.
  have nodup_iff {L : Type} (m : Multiset L) : m.Nodup ↔ ∀ e ∈ m, m.count e ≤ 1 := by
    grind [Multiset.nodup_iff_count_le_one, Multiset.count_eq_zero]
  -- The test for patches counts vertices, letters and ports, lists the labels on the inner darts,
  -- and compares names of clusters.
  have test : HasCircuitOfLevel n σ 550 fun F => 𝒬.IsPatchTable g F := by
    simp only [isPatchTable_iff, ShortList.pairwise_iff, ← Multiset.mem_coe, isPatch_iff, nodup_iff,
      ← Nat.not_le, lettersOf, LabelledVertex.dartLabels, ← Sum.isSome_getRight?_iff_isRight,
      apply_eq_ite _ (Prod.snd _)]
    first_order [coded, vertex, HasCircuitOfLevel.codeOrder_lt (ℓ := n) name,
      HasCircuitOfLevel.codeOrder_lt (ℓ := n) site]
  -- A table shows its ports only if it passes this test.
  unfold patchModel portsOf lettersOf portLetters
  exact
    { precedes := .mono (.codeOrder_lt (s := 53) (table.trans (by level))) (by omega)
      letters := by first_order [test]
      boundary := by first_order
      exponent := by first_order [rows]
      size_letter_le := by level
      size_site_le := table }

/-! ### The value of a surface -/

/-- The division of a graph into patches has a parameter `2 ^ g`, the *gain*: it divides the number
of edges between patches, and a patch has at most `massBound g` sites of degree up to four. The
gain can be taken above `σ 47`, which makes these edges few enough for
`PeriodicVertexModel.isLocalValue`, while the half-edges of a patch still number at most `σ 52`. -/
theorem exists_massBound_le : ∃ g : ℕ, σ 47 < 2 ^ g ∧ massBound g * 4 ≤ σ 52 := by
  -- Take the gain between `σ 47` and `σ 48`. The mass of a patch is polynomial in the gain.
  obtain ⟨g, lt_gain, gain_le : 2 ^ g ≤ σ 48⟩ := σ.exists_lt_two_pow_le 47
  have growth : 49 ^ (192 * g) ≤ σ 49 :=
    calc _ ≤ (2 ^ 6) ^ (192 * g) := by gcongr; omega
      _ = (2 ^ g) ^ 1152 := by rw [← pow_mul, ← pow_mul, show 6 * (192 * g) = g * 1152 by omega]
      _ ≤ _ := σ.pow_le_size_succ_of_le_dim gain_le
        (GrowthScale.le_dim_of_le_two_pow (k := 11) (by omega) (by omega))
  refine ⟨g, lt_gain, ?_⟩
  unfold massBound
  level

/-- **Evaluation of one surface.** Let `𝒬` be a surface (`IsSurface`): a translation-invariant
vertex model with at most `2 ^ n` kinds of vertices (tiles), graphs of small genus and `v` sites for
each node. Then the value of `𝒬` modulo one (`valueModOne`) plus `1/4`, as a function of the data
`x` of the nodes, is a local value (`IsLocalValue`) with words of `σ 52 * σ 40` bits. In the proof
the nodes sort only `σ 52` letters each on average, although `v` may be `σ 45` times as large. For
with a gain `G > σ 47` there are at most `8 v / G + σ 40 + σ 40 σ 52 / G ≤ σ 52` ports for each node
(sites, legs, genus). Gates have `n + 8` bits, so they find the description of a tile from its
number. The hypothesis `sizes` bounds all parameters and the caps `cap` by levels of the scale
(`HasEvaluatorSizes`). -/
theorem PeriodicVertexModel.isLocalValue [HasCode (Fin (σ 40))] [HasCode α]
    (sizes : HasEvaluatorSizes k n (σ 52) σ cap) (v_le : v ≤ σ 52 * σ 45)
    {𝒬 : PeriodicVertexModel k (σ 40) n c} (surface : 𝒬.IsSurface cap v) :
    IsLocalValue n σ (σ 52 * σ 40) fun x : Node k → α => 𝒬.valueModOne cap x + (1 / 4 : ℝ) := by
  -- Divide with a gain far above `σ 45`. The model of patches imitates `𝒬`, as few vertices give
  -- few ports.
  obtain ⟨g, gain, mass_le⟩ : ∃ g : ℕ, σ 47 < 2 ^ g ∧ massBound g * 4 ≤ σ 52 := exists_massBound_le
  have easy := 𝒬.isEasy_patchModel (α := α) sizes mass_le
  obtain ⟨Φ, isLocal, value⟩ := easy.exists_isLocalValue sizes
  -- For each node there are about `8 v / 2 ^ g` ports, besides those for legs and genus.
  have room :=
    calc 8 * v + 2 ^ g * σ 40 + σ 40 * massBound g
      _ ≤ (8 * σ 45 + 2 * σ 40) * σ 52 := by
          grw [v_le, two_pow_le_massBound g, show massBound g ≤ σ 52 by omega]
          exact le_of_eq (by ring)
      _ ≤ 2 ^ g * σ 52 := Nat.mul_le_mul_right _ (gain.le.trans' (by level))
  convert isLocal with x
  exact (value 𝒬 x (𝒬.patchModel_imitates g surface room x)).symm

end PlaneNet

end

/- Original module New.Seed.Diagonalization.NoVertexReduction -/
@[expose] public section

/-!
# The diagonal argument: vertices cannot always be reduced

This file has the main theorem of the folder `Diagonalization`, the second half of step 1 (Seed).
`ReducesVertices g t₀ t` says that values modulo one of planar vertex models (`DiscModel`) of size
`t₀`, the number of bits of names and exponents, are close to such values for size `t` with `g`
times fewer sites. Main result (`exists_not_reducesVertices`): for some `g` it is false that, for
all large sizes and all `l`, the sites can be divided by `g ^ l` while the size grows by the factor
`z = 16 ^ l`. `New.Seed.Main` sets this against `VertexReduction.Main`.

*Why a ring of nodes.* The idea is Cantor's, as in the time hierarchy theorem: a circuit evaluates a
model given by its table of sites and adds `1/4`; being a disc model itself, it can be reduced and
fed its own table. The reduced model is only shown to exist, so its table is an input. But a reduced
model of size `t` has up to `2 ^ (t ^ 4 / 4)` sites, and a disc model of a smaller size has fewer
than `2 ^ t` legs to receive them. Nor can its own table be built into the gates, as gates of
`t ^ 4 + 8` bits make a model of size `16 t`, whose reduction has a longer table still. So take
`2 ^ k` processors (*nodes*) with `k = t ^ 4`, which run one circuit of size polynomial in `z` and
hold one row each. All copies reduce to copies of one model, so one table describes the whole: its
rows are *tiles*, sites placed at every node. To test that edges match, nodes exchange *words* of
bits. These become edges between the copies, so the glued graphs are not planar, but have one handle
for each word at most; such a table is a *surface*.

*The two maps.* A *local value* (`IsLocalValue`) is a number modulo one that the nodes compute from
their data by guessing, exchanging words and running small circuits. If vertices can be reduced,
each local value is within `1/8` of the value of a surface (`exists_isSurface_of_isLocalValue` in
`NodeSurface`). Conversely, the value of a surface plus `1/4` is a local value: the nodes guess a
sorted list of the sites of each graph (`Diagonalization.Defs`, `Listing`).

*Why two reductions.* Let each node list `b` entries. Its words have more than `b` bits, each bit is
a leg of a copy, and a reduction stops at four sites for each leg. So the surface may have `C b`
sites for each node, for a fixed factor `C > 1`, and an evaluator that lists all sites cannot
evaluate its own reduction. A second evaluator with a much shorter list closes the loop:

    Φ  —reduce→  𝒬₁  —add 1/4→  Ψ  —reduce→  𝒬₂.

| object | for each node            | value at the table `𝒬₂`                              |
|--------|--------------------------|------------------------------------------------------|
| `Φ`    | lists `long` entries     | `x₂ + 1/4`, as the sites of `𝒬₂` fit into the list   |
| `𝒬₁`   | up to `C * long` sites   | `x₁`, near that of `Φ`                               |
| `Ψ`    | lists `short` entries    | `x₁ + 1/4`, as only the ports of `𝒬₁` are listed     |
| `𝒬₂`   | up to `C * short` sites  | `x₂`, near that of `Ψ`                               |

`Φ` lists *long* entries, and `Φ 𝒬` is the value of the surface `𝒬` at its own table, plus `1/4`, if
all sites fit into the list (`exists_isLocalValue_add_quarter` in `Evaluator`). They need not for
`𝒬₁`, with up to `C * long`. But its graphs have small genus, so they fall into small patches with
few ports. `Ψ`, the value of `𝒬₁` plus `1/4`, lists only these, in *short* entries
(`PeriodicVertexModel.isLocalValue` in `PatchEvaluation`). It has the table of `𝒬₁` in its gates,
which is allowed as `𝒬₁` is fixed before and `𝒬₂` gets a larger size. Now `𝒬₂` has up to `C * short`
sites, which fit into the long list. Let `x₁, x₂` be the values of `𝒬₁, 𝒬₂` at the table `𝒬₂`. The
first reduction puts `x₁` within `1/8` of `Φ 𝒬₂ = x₂ + 1/4`, the second `x₂` within `1/8` of
`Ψ 𝒬₂ = x₁ + 1/4`. This is absurd modulo one. Read `Diagonalization.Defs` (with the glossary),
`Listing`, `Evaluator`, `PatchEvaluation`, `NodeSurface` and this file.
-/

open Circuit

namespace PlaneNet

/-! ### Sizes

All bounds are levels of a scale `σ` (`GrowthScale`), powers of `z` with `σ s ^ 2 ≤ σ (s + 1)`. As
`z ^ 8 ≤ k ≤ z ^ 24`, polynomial in `z` and polynomial in `k` mean the same. If the nodes sort `b`
letters each, words have `b * σ 40` bits, and the local value reduces to a surface with `b * σ 43`
sites for each node (`exists_isSurface_of_isLocalValue`); so `C = σ 43`. The levels up to `52`
depend on each other, and those from `60` to `1000` only leave room.

| level         | what it bounds                                | what forces it                 |
|---------------|-----------------------------------------------|--------------------------------|
| `0`           | `k`, bits of a datum, variables of a term     | `k ≤ z ^ 24`                   |
| `40`          | input bits, words read and genus of a node    | holds a row and its number     |
| `43`          | sites left for each sorted letter             | four sites for each leg        |
| `44`          | `long / short`                                | above `σ 43`                   |
| `45`          | sites of `𝒬₁` for each letter that `Ψ` sorts  | at least `σ 44 * σ 43`         |
| `47`          | the gain `G` of the patches, from below       | far above `σ 45` and `σ 40`    |
| `52`          | `short`; letters of a patch                   | polynomial in `G`              |
| `60`          | `b`                                           | room                           |
| `70`          | bits of a word, power of `1/2` at a node      | room; at most `2 ^ k`          |
| `900`, `1000` | bits of a guess; gates of a node              | room                           |
| `1100`        | vertices that draw the circuit of a node      | the factor of reduction        |

Here `b` is *short* `= σ 52` for `Ψ`, which sorts the ports of patches, and *long* `= σ 52 * σ 44`
for `Φ`, which sorts all letters. All other levels bound parts of circuits and codes. Two
inequalities carry the argument. `Φ` needs `4 v < long` for a surface with `v` sites at each node;
this fails for `𝒬₁`, where `v = long * σ 43`, and holds for `𝒬₂`, where `v = short * σ 43`. And `Ψ`
needs only `v ≤ short * σ 45`, as there are about `8 v / G` ports
(`PeriodicVertexModel.isLocalValue`). -/

/-! ### The diagonal -/

/-- Two points of `ℝ / ℤ` are not both within `1/8` of the other one plus `1/4`. -/
theorem not_near_add_quarter {x y : UnitAddCircle} (near : ‖y - (x + (1 / 4 : ℝ))‖ ≤ 1 / 8) :
    ¬‖x - (y + (1 / 4 : ℝ))‖ ≤ 1 / 8 := by
  intro near'
  have sum : y - (x + (1 / 4 : ℝ)) + (x - (y + (1 / 4 : ℝ))) = -(1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, AddCircle.coe_add]
    abel
  have half := norm_add_le_of_le near near'
  rw [sum, norm_neg, AddCircle.norm_half_period_eq] at half
  norm_num at half

/-- **The diagonal argument.** Let `t₀ ≤ t₁ ≤ t₂` be sizes, and let the bounds `σ s` of a scale
(`GrowthScale`) run from `t₂ ^ 4 ≤ σ 0` to `σ 1100 ≤ 2 ^ t₀`. Then the number of sites of disc
models cannot be divided by `σ 1100` twice, while the size goes from `16 t₀` to `t₁` and from
`16 t₁` to `t₂` (`ReducesVertices`).

The circuit at a node is drawn with at most `σ 1100` vertices, so it is a disc model of size `16 t`
for each `t ≥ t₀` (`exists_eq_sum_valueModOne`). In the words of the head of this file, the first
reduction is for `Φ` and the second for `Ψ`, whose gates read the number of a tile of `𝒬₁`. There
are `2 ^ k` nodes for `k = t₂ ^ 4`, one for each row of `𝒬₂`. The number `σ 40` of input bits of a
node is a power of two, so that they can be numbered in binary. -/
theorem not_reducesVertices_twice {σ : GrowthScale} {t₀ t₁ t₂ : ℕ} (le_t₁ : t₀ ≤ t₁)
    (le_t₂ : t₁ ≤ t₂) (bottom : t₂ ^ 4 ≤ σ 0) (top : σ 1100 ≤ 2 ^ t₀) (power : (σ 40).isPowerOfTwo)
    (reduces₁ : ReducesVertices (σ 1100) (16 * t₀) t₁) :
    ¬ReducesVertices (σ 1100) (16 * t₁) t₂ := by
  -- Take the function that adds `1/4` to the value of a surface. Reduce it, add `1/4` and reduce
  -- again: the new surface fits into the input, where it is near its value plus `1/2`.
  intro reduces₂
  -- The two surfaces have the sizes `t₁` and `t₂`, so data of about `t₁ ^ 4` and `k` bits. There
  -- are `2 ^ k` nodes.
  set k := t₂ ^ 4
  have ⟨le_k, narrow⟩ : t₂ ≤ k ∧ t₁ ^ 4 ≤ k :=
    ⟨Nat.le_self_pow four_ne_zero _, Nat.pow_le_pow_left le_t₂ 4⟩
  have small {t : ℕ} (ht : t₀ ≤ t) : σ 1100 ≤ 2 ^ t := by grw [top, ht]
  have room : σ 70 ≤ 2 ^ k := (σ.mono (by omega)).trans (small (by omega))
  -- The numbers below `σ 40` have binary codes.
  obtain ⟨_, leg⟩ : ∃ _ : HasCode (Fin (σ 40)), size (Fin (σ 40)) ≤ σ 0 := by
    obtain ⟨r, legs⟩ := power
    have r_le : r ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).1 (legs ▸ room.trans' (by level))
    rw [legs]
    exact ⟨inferInstance, by grw [size_fin_two_pow, r_le, bottom]⟩
  -- A node has `σ 40` bits of input. Words have `short` or `long` items, and words of `b` items
  -- give `b * σ 43` sites for each node. A surface from long words is evaluated with short ones,
  -- and conversely.
  let short := σ 52
  let long := σ 52 * σ 44
  have short_mem : short ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨show σ 40 + 1 ≤ σ 52 by level, σ.mono (by omega)⟩
  have long_mem : long ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨short_mem.1.trans_le (Nat.le_mul_of_pos_right _ (σ.one_le _)), by level⟩
  have short_fits : short * σ 43 * 4 < long :=
    calc _ < short * (σ 43 * 5) := by grind [Nat.mul_pos (σ.one_le 52) (σ.one_le 43)]
      _ ≤ long := Nat.mul_le_mul_left _ (by level)
  have long_fits : long * σ 43 ≤ short * σ 45 :=
    (mul_assoc ..).trans_le (Nat.mul_le_mul_left _ (by level))
  -- Local values with long words reduce to surfaces of size `t₁`. Those with short words, and
  -- gates that hold the number of a tile of these, reduce to surfaces of size `t₂`.
  obtain ⟨c₁, few₁ : c₁ ≤ t₁, cap₁, halves₁, shrink₁⟩ :=
    exists_isSurface_of_isLocalValue reduces₁ top ⟨narrow, bottom⟩ long_mem
  obtain ⟨c₂, few₂ : c₂ ≤ t₂, cap₂, halves₂, shrink₂⟩ :=
    exists_isSurface_of_isLocalValue (k := k) reduces₂ (small le_t₁) ⟨le_rfl, bottom⟩ short_mem
  have sizes₁ : HasEvaluatorSizes k (t₁ ^ 4) short σ cap₁ :=
    ⟨by omega, leg, short_mem, halves₁, room⟩
  have sizes₂ : HasEvaluatorSizes k k long σ cap₂ :=
    ⟨by omega, leg, long_mem, halves₂, room⟩
  -- The legs of a node have room to spell its number and a row of a table of tiles.
  have record_fits : size (TileRecord k (σ 40) c₂) ≤ σ 40 :=
    sizes₂.size_tileRecord_le.trans (σ.mono (by omega))
  -- Now the diagonal. The function `Φ` reads a surface of the second kind from its input and adds
  -- `1/4`. Reduce `Φ` to a surface `𝒬₁`, evaluate this with short words, and reduce again.
  obtain ⟨Φ, evaluator : IsLocalValue _ σ (long * σ 40) Φ, universal⟩ :=
    exists_isLocalValue_add_quarter sizes₂ short_fits
  obtain ⟨𝒬₁, surface₁ : 𝒬₁.IsSurface cap₁ (long * σ 43), near₁⟩ := shrink₁ record_fits evaluator
  have evaluated : IsLocalValue _ σ (short * σ 40)
      fun α : PeriodicVertexModel k (σ 40) k c₂ => 𝒬₁.valueModOne cap₁ α + (1 / 4 : ℝ) :=
    𝒬₁.isLocalValue sizes₁ long_fits surface₁
  obtain ⟨𝒬₂, surface₂ : 𝒬₂.IsSurface cap₂ (short * σ 43), near₂⟩ := shrink₂ record_fits evaluated
  -- At the input `𝒬₂`, the value of each surface is near that of the other plus `1/4`.
  let x₁ := 𝒬₁.valueModOne cap₁ 𝒬₂
  let x₂ := 𝒬₂.valueModOne cap₂ 𝒬₂
  have first : ‖x₁ - (x₂ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := universal 𝒬₂ surface₂ ▸ near₁ 𝒬₂
  have second : ‖x₂ - (x₁ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := near₂ 𝒬₂
  exact not_near_add_quarter second first

open Filter in
/-- **Vertices cannot be reduced at every rate.** For some `g ≥ 2` it is false that, for all large
`t` and all `l`, the number of sites of planar vertex models (`DiscModel`) of size `t` can be
divided by `g ^ l` while the size grows to `16 ^ l * t` (`ReducesVertices`). Put `z = 16 ^ l` and
take the bounds `σ s = z ^ (24 τ s)` for any fixed scale `τ` (`GrowthScale.exp`). Then
`σ 1100 = g ^ l = 2 ^ (b l)` for `g = 2 ^ b` and `b = 96 τ 1100`. Use `not_reducesVertices_twice` at
the sizes `t₀ = b l`, `t₁ = 16 z t₀` and `t₂ = 16 z t₁`; for large `l` we have `t₂ ≤ z ^ 6`. -/
theorem exists_not_reducesVertices :
    ∃ g ≥ 2, ¬∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  -- Fix a scale `τ`. Take `z = 16 ^ l` for a large `l`, and the powers of `z ^ 24` with the
  -- exponents `τ s`. Then the top of the scale is `g ^ l` for a fixed `g = 2 ^ b`.
  obtain ⟨τ⟩ : Nonempty GrowthScale := ⟨.slowest⟩
  let b := 96 * τ 1100
  have pos : 1 ≤ b := by grind [τ.one_le 1100]
  refine ⟨2 ^ b, Nat.one_lt_two_pow (by omega), fun shrinks => ?_⟩
  obtain ⟨T, shrinks⟩ := eventually_atTop.1 shrinks
  let l := b + T + 16
  let z := 16 ^ l
  have large : l < z := Nat.lt_pow_self (by omega)
  obtain ⟨X, base⟩ : ∃ X, z ^ 24 = X + 2 :=
    Nat.exists_eq_add_of_le' (Nat.one_lt_pow (by omega) (by omega))
  let σ := τ.exp (X + 2)
  have binary (s) : σ s = 2 ^ (96 * τ s * l) := by
    change (X + 2) ^ τ s = _
    rw [← base, show 96 * τ s * l = 4 * l * 24 * τ s by ring, pow_mul, pow_mul, pow_mul]
    rfl
  -- Start at the size `b l`, as `σ 1100 = 2 ^ (b l)`, and reduce twice.
  have grows (t) : t ≤ z * (16 * t) := le_mul_of_one_le_of_le (by omega) (by omega)
  have reduces {t} (ht : b * l ≤ t) : ReducesVertices (σ 1100) (16 * t) (z * (16 * t)) := by
    rw [binary, pow_mul]
    exact shrinks _ (by grw [← ht, ← pos]; omega) l
  refine not_reducesVertices_twice (grows _) (grows _) ?_ (binary 1100).le ⟨_, binary 40⟩
    (reduces le_rfl) (reduces (grows _))
  -- The last size has six factors, each at most `z`.
  calc _ = (16 * 16 * b * l * z * z) ^ 4 := by ring
    _ ≤ (z * z * z * z * z * z) ^ 4 := by gcongr <;> omega
    _ = z ^ 24 := by ring
    _ ≤ σ 0 := base.trans_le (τ.add_two_le_pow 0 X)

end PlaneNet

end

/- Original module New.Seed.Main -/
@[expose] public section

/-!
# A functional that is not a tree metric

This file proves the theorem of step 1 (Seed), `hasNonTreeFunctional`. Let `𝓞 K` be the ring of
integers of a number field, with the house as norm. A tensor over `𝓞 K` has its *legs* (index
positions) at given points. A *functional* `F ≥ 0`
(`Tensor.Functional`) is, like the rank of matrices, multiplicative under Kronecker products and
monotone for asymptotic restriction `(S, x) ≼ B`. This relates a tensor with a proposed bound
`F S ≤ exp x` to a set `B` of such pairs. Roughly, linear forms of size `exp O(k)` vanish on a given
0-1 image of `Sᵏ` if they vanish on `exp o(k)` suitable images of products of `k` members of `B`
whose bounds add up to about `k x` or less. On the `m × m` identity matrix with legs at `p` and `q`
(a *wire*) `F` has the value `m ^ d p q` for a pseudometric `d`. The theorem: for some `F` on four
points `d 0 2 + d 1 3 > max (d 0 1 + d 2 3) (d 0 3 + d 1 2)`, which is impossible in a tree. The
rank across a cut of the points gives a tree with one edge. Step 2 (`New.Model.Geodesic.Main`)
magnifies a non-tree metric to a normed plane with `ν (t, 1) = 1 + t² + o(t²)`, and `t²` is the
exponent of the Gaussians of step 3. Later parts read only this theorem and the folder `Tensor`.

Suppose that no `F` does this. Then weighted counts of plane graphs can be done with fewer vertices,
and a count that evaluates such counts refutes this by Cantor's diagonal argument, as in the
hierarchy theorems of complexity theory. The number of vertices, each of degree at most four, plays
the running time, the number of bits on an edge plays the word length, and the table at a vertex is
free. The folders, in reading order:

1. `Tensor`: functionals, `≼`, and duality: if a monoid `U` of bounds implies (`≼`) some bound for
   each tensor, it implies each strict bound that holds for all functionals obeying `U`
   (`rel_of_forall_lt`).
2. `PlaneGraphs`, `VertexModels`: graphs glued from a stock of possible vertices (*sites*), with
   data on the edges and bits on the open edges (*legs* of the graph). The *value*
   (`partitionFunction`) is the sum over these graphs of the products of the entries of a table at
   their sites. From item 4 on it is a sum of products of powers of `-1/2`, read modulo one
   (`DiscModel.valueModOne`).
3. `Uncrossing`, the only use of the assumption. Take the four points as the corners of a square. By
   duality `n` wires on each diagonal lie below products of `k₀` wires on each of two opposite sides
   and `k₁` on the others, with `k₀ + k₁ ≤ n + r` for a small fraction `r` of `n` (`thinCycles`).
   Plain routing needs `2 n` and so doubles the edges at a corner, while `r` more are paid for by
   summing over their bits, so that no degree grows. As only small forms are tested, transference
   for lattices gives a congruence between counts modulo `2 ^ b`, up to an error far below `2 ^ b`.
   Division by `2 ^ b` is why values are taken modulo one. Put the vertices of a bounded graph in a
   row and remove all crossings. Then some two neighbours can always be merged, as the bits between
   them and the rest fit on one edge, and no more vertices than legs remain, except in the error
   terms (`eventually_isSumOfPlanarCounts`).
4. `VertexReduction`: a plane graph falls into bounded pieces with few edges between them
   (`card_cut_le` in `Lib.Combinatorics.SurfaceMap.Division`); redraw these. For a *disc model*
   (`DiscModel`), a stock of sites for plane graphs, one step divides the number of vertices by any
   fixed `g ≥ 2`, nearly keeps the value, and multiplies the *size* `t`, the bit length of names of
   edges, by `16`, if `t` is large and more than four vertices remain for each leg.
5. `Diagonalization` refutes this for some `g` (`exists_not_reducesVertices`). A circuit is a count
   on a grid (`isPlanarCount_of_hasCircuitOfLevel`), so a disc model. Take a circuit that evaluates
   a model given by its table of sites and adds `1/4`. Reduce it until it can evaluate the result,
   and feed it its own table: the value is near itself plus a shift, which is absurd modulo one. The
   table is too long for one circuit, so many copies (*nodes*) share it, and two reductions are
   needed; the head of `Diagonalization.NoVertexReduction` has the argument.

The namespace `PlaneNet` holds the graphs of items 2 to 5; they are not drawn in the normed plane of
step 2. Each kind has its own words for vertices and edges. A *dart* is half an edge, a *letter* a
dart with a datum, and a *leg* an open edge.

| object         | vertices                | edges, what they carry  | defined in                |
|----------------|-------------------------|-------------------------|---------------------------|
| network        | parties                 | chords: a bit           | `Uncrossing.Network`      |
| planar count   | vertices of one graph   | edges, strands: a datum | `Uncrossing.Grid`         |
| vertex model   | sites (possible ones)   | named edges: a datum    | `VertexModels.Defs`       |
| disc model     | sites of plane graphs   | a datum; legs: a bit    | `VertexReduction.Defs`    |
| graph, cut up  | patches (from clusters) | ports: darts that leave | `VertexReduction.Patches` |
| surface        | tiles, put at nodes     | a datum; legs: a bit    | `Diagonalization.Defs`    |
| ring of copies | nodes                   | words: strings of bits  | `Diagonalization.Defs`    |

From `VertexReduction` on, a *weight* is a Laurent polynomial (`VertexReduction.Weight`), not the
coefficient of a sample as in `Tensor`.
-/

namespace PlaneNet

open Tensor

variable {K : Type} [Field K] [NumberField K]

open Filter in
/-- **Vertex reduction.** Suppose that no functional over `𝓞 K` breaks the four-point condition
(`HasNonTreeFunctional`), and let `g ≥ 2`. Then `ReducesVertices (g ^ l) t (16 ^ l * t)` holds for
all large `t` and all `l`. That is, for each `V` there are caps on the further exponents of the
new model `𝒟` with this property. Take copies, with fewer than `V / 4` legs in all, of a disc model
`𝒟₀` of size `t` whose entries `(-2) ^ (-q) X₀ ^ q X₁ ^ χ` have only two exponents; each site costs
`q + χ ≥ 2 t ^ 4`, so that caps on `q` and `χ` bound the number of sites. There is a disc model
`𝒟` of size `16 ^ l * t` such that, for all bits on the legs, in `ℝ / ℤ`

`‖value of the copies of 𝒟 with V sites - value of those of 𝒟₀ with g ^ l V sites‖ ≤ 2 ^ (-V)`.

The numbers of sites are budgets: larger graphs do not count (`DiscModel.valueModOne`).
The size is the number of bits allowed for names of edges and for exponents; `DiscModel` has an
example with two legs. -/
theorem reducesVertices_of_not_hasNonTreeFunctional (h : ¬HasNonTreeFunctional K) {g : ℕ}
    (hg : 2 ≤ g) :
    ∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  -- One reduction step divides the number of sites by `g` and multiplies the size by `16`. Use
  -- induction on the number `l` of steps.
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_reducesVertices_mul h hg),
    eventually_gt_atTop 0] with t round pos l
  induction l with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact fun V => ⟨0, pos, ![], fun I e 𝒟 _ => ⟨𝒟, fun x => by simp⟩⟩
  | succ l ih =>
    have wide : t ≤ 16 ^ l * t := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ' 16, mul_assoc]
    exact round _ wide ih

variable (K) in
/-- **A functional that is not a tree metric** (step 1, Seed). Over the integers `𝓞 K` of a
number field there is a functional on four points `0, 1, 2, 3`, the corners of a square,
whose wire metric `d` breaks the four-point condition of trees: `d 0 2 + d 1 3` (the diagonals)
exceeds both `d 0 1 + d 2 3` and `d 0 3 + d 1 2` (the pairs of opposite sides). -/
theorem hasNonTreeFunctional : HasNonTreeFunctional K := by
  by_contra h
  obtain ⟨g, hg, not_shrinks⟩ := exists_not_reducesVertices
  exact not_shrinks (reducesVertices_of_not_hasNonTreeFunctional h hg)

end PlaneNet

end

/- Original module New.Model.Geodesic.Main -/
@[expose] public section

/-!
# Liouville's inequality for a geodesic functional

This is the main file of step 2 (geodesic functional). By Liouville's argument an algebraic integer
that is small at some primes and has small conjugates is zero. For tensors it gives an upper bound:
a matrix with small entries that is congruent to one of low rank modulo a high power of a prime has
a low value. The classical case: let `T = A + p ^ k B` over `ℤ` have rank `R`, `rank A = r`, and
entries whose absolute values have sum at most `exp h`. A nonzero `R × R` minor of `T` is at most
`exp (h R)` and divisible by `p ^ (k (R - r))`, so `R ≤ r / (1 - h / (k log p))` if `h < k log p`.
Step 3 turns the inequality into Hadamard's bound for the loss of rank at the primes.

`𝓞 K` is the ring of integers of a number field, normed by the house `‖·‖` (largest absolute value
of a conjugate). A functional `F` (`Tensor.Functional`) gives a value to each tensor over `𝓞 K` with
legs at points, is multiplicative under Kronecker products and monotone for asymptotic restriction
`≼`, and has the value `2 ^ F.dist p q` on the `2 × 2` identity matrix with legs at `p`, `q`. It is
*geodesic* if the points are those of `ℝ²` and `F.dist p q = ν (q - p)` for a norm `ν` (`Basic`).
Main result (`exists_obeysLiouville`): for some such `F` the norm has
`ν (x, 1) = 1 + x ^ 2 + o(x ^ 2)`, dilating the plane by `t` raises values to the power `t`, and
`log (F T) ≤ ∑ w i u i + λ h`. Here `i` runs over finitely many valued points,
`0 ≤ ∑ w i log |z|_i + λ log ‖z‖` for `z ≠ 0` with `w i ≥ 0` and `∑ w i = 1`, the values of `F`
imply the bound `u i` for `T` at `i`, and the houses of the coefficients of `T` have sum at most
`exp h` (`ObeysLiouville`, with examples).

From step 1 come a functional whose metric breaks the four-point condition of trees
(`hasNonTreeFunctional`) and duality: a strict bound that holds for all functionals under given
bounds is implied by them, if they imply some bound for each tensor (`rel_of_forall_lt`), and
functionals extend (`Functional.exists_comp_eq`). The files, in reading order:

1. `Compactness`, `RandomPoint`, `Convexity`, `Basic`: functionals with bounded distances form a
   compact set, any two points can be joined by a geodesic in an extension, and `log F` is convex
   when the legs move along geodesics.
2. `NormedPlane`: a non-tree metric contains a thin strip of geodesics, which we magnify to a normed
   plane. Take `F` minimal among the functionals with these distances; it is homogeneous.
3. `ValuedPoints`: the numbers `∑ w i u i + λ h` made from `F` are the *adelic log bounds*. The
   functional that is `1` on nonzero tensors obeys them, with all distances `0`; the task is to obey
   them and keep the metric. For finitely many segments some functional keeps the total length up
   to a constant for each (`Segments`), and then some `H` has exactly the distances of `F`
   (`ExactMetric`).
4. This file: `H = F`. The true bound `log (F T)` is implied at every place, so
   `log (H T) ≤ log (F T) + λ h`. Dilate `T` by `n ≥ 1` to `T'`; this keeps `h`. By convexity
   `n log (H T) ≤ log (H T')` (`rpow_le_comap_smul`), and `log (F T') = n log (F T)`. So
   `n log (H T) ≤ n log (F T) + λ h` for all `n`, hence `H ≤ F`, and `H = F` by minimality.

The glossary of `New.Seed.Tensor.Hull` serves. Besides, *sliding*, *homogeneous* and *curved* are
explained in `Basic`, *valued point* (a non-archimedean absolute value `≤ 1`, as at a finite place;
not a position of a leg) in `BaseChange`, with the definition in
`Lib.AsymptoticSpectrum.Tensor.RealPowers`, the *loss* `c` for each segment and the *excess* `e` of
lengths in `ExactMetric`, and *word*, *move*, *jump*, *weaving* in `Weave`.
-/

open Real NumberField

namespace Tensor

open TensorClass

variable {K : Type} [Field K] [NumberField K]

/-- The functional `F` obeys an inequality of Liouville type: local bounds that `F` implies add up
to a global bound. Let `𝒱` be finitely many valued points `i` (non-archimedean absolute values `≤ 1`
on an `𝓞 K`-algebra, each with a valued ring), weights `w i ≥ 0` of sum one and `λ` with
`0 ≤ ∑ w i log |z|_i + λ log (house z)` for `z ≠ 0` (`WeightedValuedPoints`). Let `T` be a tensor
over `𝓞 K` whose coefficients have houses of sum at most `exp h`. Let the values of `F` imply the
bound `u i` for `T` at `i`: over the `i`-th ring, `T / exp (u i)` is an asymptotic restriction (`≼`)
of finitely many `S / exp x` with `S` over `𝓞 K` and `F S ≤ exp x` (`ValuedPoint.localLogBounds`).
The demand is `F T ≤ exp (∑ w i u i + λ h)` in all such cases. In Lean `≤` is an inclusion of
monoids: `adelicLogBounds` holds the pairs `(T, ∑ w i u i + λ h)`, and `logBounds` the pairs
`(T, x)` with `F T ≤ exp x`. Unfolded, with `w = 𝒱.weight` and `λ = 𝒱.massCoeff`, it says: if
`T.mass ≤ exp h` and `(T, u i) ∈ (𝒱.valuedPoint i).localLogBounds F.logBounds` for all `i`, then
`F T ≤ exp (∑ i, w i * u i + λ * h)`.

For a scalar `T = z` with all `|z|_i ≠ 0` one has `F T = 1`, the bound `u i = log |z|_i` is implied
(`scalar_isAsympRestriction`), and the hypothesis on `w` and `λ` comes back.

For tensors take `K = ℚ`, one prime `p`, `|z| = exp (-s ord_p z)` and `λ = s / log p`. Let
`T = A + p ^ k B` have its legs at the points `y`, with `F A ≤ a`, `F B ≤ b` and `0 < a ≤ b`. A sum
of two terms costs the factor `2 ^ ρ`, `ρ = F.ghzRate y` (`classOf_sum_isAsympRestriction`), so
the bound `u = ρ log 2 + max (log a) (log b - s k)` is implied. For `s = log (b / a) / k` we get
`F T ≤ 2 ^ ρ a (b / a) ^ (h / (k log p))`, nearly `2 ^ ρ a` if `h` is small against `k log p`.
For an `m × m` matrix with legs at the distance one, `ρ = 1`, `a = rank A` and `b = m` serve. There
`F T ≤ rank T` (`comap_fourLegs_le`), so the minors in the head give a bound of this kind. The
content lies in legs at more points, where `F` is no rank and there are no minors to take. Let `A`
arise from the three wires along the sides of a triangle, by integer matrices with any entries at
each corner; then `a = 2 ^ perimeter` serves, which depends on the shape. Step 3 draws a matrix with
labelled rows and columns as a tensor with legs along two sides of a thin triangle, and its value
depends on the labels (`Gaussian.ProductFormula.Rank`). -/
def GeodesicFunctional.ObeysLiouville (F : GeodesicFunctional (𝓞 K)) : Prop :=
  ∀ 𝒱 : WeightedValuedPoints K, F.adelicLogBounds 𝒱 ≤ F.logBounds

/-- **Minimal geodesic functionals obey Liouville's inequality.** Let the distances of `F` come
from a norm on the plane, and let no functional with the same distances lie strictly below `F`. Take
finitely many non-archimedean absolute values `i` with weights `w i` and the error term `λ` of the
product formula (`WeightedValuedPoints`). Then `log (F T) ≤ ∑ w i u i + λ h` for each tensor `T`
whose coefficients have houses of sum at most `exp h`, and all reals `u i` such that the log bound
`u i` for `T` at `i` follows (`≼`) from bounds that `F` obeys (`ObeysLiouville`). -/
theorem Functional.IsMinimal.obeysLiouville {F : GeodesicFunctional (𝓞 K)} (hF : F.IsMinimal) :
    F.ObeysLiouville := by
  -- `Segments` and `ExactMetric` give some `H` that obeys the adelic log bounds made from the
  -- values of `F` and has the distances of `F`.
  intro 𝒱
  obtain ⟨H, below, normed⟩ := F.isLong_adelicLogBounds.exists_dist_eq F.wire_mem_adelicLogBounds
  let G : GeodesicFunctional (𝓞 K) := { F with toFunctional := H, dist_eq_norm_sub := normed }
  have same : H.dist = F.dist := funext₂ fun p q => by rw [normed, F.dist_eq_norm_sub]
  -- `H` exceeds `F` by at most the power `λ` of the mass.
  have excess {a : TensorClass (𝓞 K) Plane} {h} (mass_le : a.mass ≤ exp h) :
      H a ≤ F a * exp (𝒱.massCoeff * h) := by
    refine le_mul_exp_of_forall_lt_exp (F.nonneg a) fun x lt => ?_
    rw [add_comm]
    have adelic : (a, x + 𝒱.massCoeff * h) ∈ F.adelicLogBounds 𝒱 :=
      𝒱.add_massCoeff_mul_mem_adelicLogBounds lt.le mass_le
    exact (below adelic :)
  -- By minimality it suffices to show `H ≤ F`. Dilating by `n` raises the values to the power `n`
  -- and keeps the mass, so the excess disappears on taking roots (the tensor power trick).
  suffices le : ⇑H ≤ F.toFunctional from fun q hq => (hF.le_of_le same le q.1).trans (below hq)
  intro a
  let h := log a.mass
  refine le_of_forall_pow_le_pow_mul_exp (c := 𝒱.massCoeff * h) (d := 0) (F.nonneg a)
    fun (n : ℕ) pos => ?_
  calc H a ^ n ≤ H.comap ((n : ℝ) • id) a := by
        simpa using G.rpow_le_comap_smul id a (Nat.one_le_cast.2 pos)
    _ ≤ F.comap ((n : ℝ) • id) a * exp (𝒱.massCoeff * h) := excess (by simp [h, le_exp_log])
    _ = _ := by simp [hF.isHomogeneous.comap_smul id a (Nat.cast_pos.2 pos)]

/-- **A geodesic functional that obeys Liouville's inequality.** Over the integers `𝓞 K` of every
number field, with the house as norm, there is a geodesic functional `F` with
`F.norm (t, 1) = 1 + t ^ 2 + o(t ^ 2)` as `t → 0` (`IsCurved`), whose values are raised to the power
`t` when the plane is dilated by `t > 0` (`IsHomogeneous`), and which obeys Liouville's inequality
(`ObeysLiouville`). Used in `Gaussian.ProductFormula.Rank`. -/
theorem exists_obeysLiouville (K : Type) [Field K] [NumberField K] :
    ∃ F : GeodesicFunctional (𝓞 K), F.IsCurved ∧ F.IsHomogeneous ∧ F.ObeysLiouville :=
  have ⟨F, curved, minimal⟩ := (PlaneNet.hasNonTreeFunctional K).exists_isCurved_isMinimal
  ⟨F, curved, minimal.isHomogeneous, minimal.obeysLiouville⟩

end Tensor

end

/- Original module New.Model.Gaussian.Spreading.Basic -/
@[expose] public section

/-!
# Liouville's bound and spreading

This folder prepares the last part of step 3 (Gaussian model), where ranks lose at the primes at
most Hadamard's bound. A tensor over the integers `𝓞 K` of a number field with the house `‖·‖` is
`∑ μ(ω) ⊗_q e([ω]_q)`, for coefficients `μ` on finitely many samples and partitions at finitely many
points `q` of the plane (`WeightedSamples`); the factor at `q` is a leg. For the geodesic functional
`F` (`GeodesicFunctional`) the unit tensor of `m` terms on `S` has the value `m ^ V(S)`. Liouville's
inequality of step 2 is `log (F T) ≤ P = ∑ w i u i + λ log ∑ ‖μ‖`, with local bounds `u i`, weights
`w i` of sum one and a number `λ ≥ 0` tied to them by the product formula (`adelicLogBounds`,
`WeightedValuedPoints`). Its last term counts the terms of the tensor, and Hadamard's bound does
not. Example: the `N × N` identity with legs at two points at distance `d` has
`log (F T) = d log N`, but with `u i = d log N` the bound is `P = (d + λ) log N`. The remedy is to
enlarge the left side. Copy each leg to its translates by a compact set `k` with `V(k) = λ`. For
homogeneous `F` rates add, so the log size becomes `(d + λ) log N`, and `Main` finds a `k` for which
the inequality survives (main theorem `exists_spreadSizeLE`), and `Triangle` shows this gain for
blocks of Kronecker powers. Why there is room: the vector of `m` ones at one point has size one and
the bound `λ log m`, so it may be spread to any `k` with `V(k) ≤ λ`; the theorem is that one `k`
with `V(k) = λ` serves all tensors. Read `Basic`, `Main` and `Triangle`. The files `TightSets`,
`CutTightSet`, `Contraction` serve only `SpreadSizeLE.exists_update` (a set of rate below `λ` takes
one more point) and can be skipped at first.

To spread (`spread`) is to copy the leg at each point `q` of a finite set `Q` to `q + k q` and to
drop the other legs. The size of the result is the supremum of `F` over the tensors on finite sets
of points (`Layout.size`), and `SpreadSizeLE` says that `P` still bounds its log. This file proves
three facts about it.
* It holds for `k = 0` if `F` obeys Liouville's inequality (`spreadSizeLE_zero`).
* For homogeneous `F` it forces `V(k q) ≤ λ` for `q ∈ Q` (`SpreadSizeLE.ghzRateOn_le`).
* It passes to limits of the sets (`isClosed_spreadSizeLE`).
-/

open Finset Tensor Real Classical TopologicalSpace Gaussian Layout NumberField
open Fintype (card)

noncomputable section

namespace Tensor

/-! ### Spreading -/

namespace Partitions

variable {Θ : Type} {κ : Partitions Plane Θ} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane}

variable (Q k) in
/-- The union of the sets `q + k q` for `q ∈ Q`, and for `q = 0` to make it nonempty. -/
abbrev _root_.Tensor.spreadSupport : NonemptyCompacts Plane :=
  (insert 0 Q).sup' (insert_nonempty ..) fun q => {q} + k q

variable (κ Q k) in
/-- The spreading of the partitions at the points of a finite set `Q` by compact sets `k q`: the
partition at `p` is the common refinement of the `κ q` with `q ∈ Q` and `p ∈ q + k q`. So the leg at
`q ∈ Q` is copied to all points of `q + k q`, and the legs outside `Q` are dropped. For `k q = {a}`
this is the translate by `a`; a vector of `m` ones at `q` becomes the unit tensor of `m` terms on
`q + k q`. The support does not depend on `κ`. -/
def spread : Layout Θ where
  support := spreadSupport Q k
  partitionAt p := ⟨fun s t => ∀ q : Q, p ∈ {q.1} + k q → κ q s t, fun _ _ _ => Setoid.refl' ..,
    fun h q hq => Setoid.symm' _ (h q hq), fun h h' q hq => Setoid.trans' _ (h q hq) (h' q hq)⟩
  partitionAt_of_notMem hp _ _ q hq :=
    absurd (le_sup' (fun q => {q} + k q) (mem_insert_of_mem q.2) hq) hp

@[simp] theorem partitionAt_spread {p : Plane} {s t : Θ} :
    (κ.spread Q k).partitionAt p s t ↔ ∀ q : Q, p ∈ {q.1} + k q → κ q s t := .rfl

/-- A copy `p ∈ q + k q` of the leg at `q ∈ Q` has a partition at least as fine as this leg. -/
theorem spread_le {p q} (hq : q ∈ Q) (hp : p ∈ {q} + k q) : (κ.spread Q k).partitionAt p ≤ κ q :=
  fun _ _ known => known ⟨q, hq⟩ hp

/-- Spreading more legs to larger sets does not lower the size. -/
theorem size_spread_mono {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
    {μ : Θ → 𝓞 K} [Fintype Θ] {Q' k'} (hQ : Q ⊆ Q') (hk : ∀ q ∈ Q, k q ≤ k' q) :
    (κ.spread Q k).size F μ ≤ (κ.spread Q' k').size F μ :=
  size_le_of_partitionAt F fun _ _ _ known q hq =>
    spread_le (hQ q.2) (add_le_add_right (hk q q.2) _ hq) known

/-- **Convexity.** The size of a spread tensor is convex in the sets `k q`, for Minkowski means. -/
theorem convexOn_size_spread {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
    (μ : Θ → 𝓞 K) [Fintype Θ] : ConvexOn ℝ .univ fun k => (κ.spread Q k).size F μ := by
  -- A copy in `q + (θ k q + θ' k' q)` is the mean of a copy in `q + k q` and one in `q + k' q`.
  refine convexOn_size F fun k k' θ θ' add_eq p s t known q hq => ?_
  obtain ⟨x, hx, x', hx', eq⟩ : ∃ x ∈ k q, ∃ x' ∈ k' q, θ • x + θ' • x' = p - q := by
    simpa [NonemptyCompacts.mem_smul_add_smul] using hq
  have centre : θ • (q + x) + θ' • (q + x') = p := by
    linear_combination (norm := module) add_eq • q.1 + eq
  exact mean_le centre (spread_le q.2 (by simpa)) (spread_le q.2 (by simpa)) known

end Partitions

/-! ### Log bounds

The right sides `P` of Liouville's inequality `log (F T) ≤ P` are the adelic log bounds made from
the values of `F` (`Functional.adelicLogBounds`): `P = ∑ w i u i + λ h`, where the mass `∑ ‖μ‖` of
the coefficients of `T` is at most `exp h`, and the bound `u i` for `T` is implied at the valued
point `i`. For a scalar `a` with all `|a|_i ≠ 0` one may take `u i = log |a|_i` and
`h = log ‖a‖`. -/

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K}

namespace WeightedValuedPoints

/-- The vector of `m` ones at the point `q` has the log bound `λ log m`: its value is at most one,
and its mass is `m`. -/
theorem single_mem_adelicLogBounds (U : Type) [Fintype U] (q : Plane) :
    (classOf (.single U q) 1, 𝒱.massCoeff * log (card U)) ∈ F.adelicLogBounds 𝒱 := by
  have free : (classOf (.single U q) 1, 0) ∈ F.logBounds :=
    F.isAsympMonotone.le_exp (single_isAsympRestriction_scalar_one (by simp) q) (by simp)
  simpa using! 𝒱.add_massCoeff_mul_mem_adelicLogBounds free (mass_one_le U)

end WeightedValuedPoints

end Tensor

namespace Gaussian.Layout

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane} {q : Plane}

variable (F 𝒱 Q k) in
/-- Liouville's bound survives spreading by the sets `k q`: if a tensor has the log bound `P`, then
its legs at the points `q ∈ Q`, each copied to `q + k q`, have log size at most `P`. -/
def SpreadSizeLE : Prop :=
  ∀ (T : WeightedSamples (𝓞 K) Plane) P,
    (classOf T.partitions T.weight, P) ∈ F.adelicLogBounds 𝒱 →
      (T.partitions.spread Q k).size F T.weight ≤ exp P

/-- If `F` obeys Liouville's inequality, the bound holds for the sets `k q = {0}`. -/
theorem spreadSizeLE_zero (hF : F.ObeysLiouville) : SpreadSizeLE F 𝒱 Q 0 := by
  -- The tensor simulates all parts of the layout.
  refine fun T _ price => ciSup_le fun _ => .trans (F.isAsympMonotone.monotone ?_) (hF 𝒱 price :)
  exact IsSimulatedBy.of_le fun p _ _ known =>
    Partitions.restrict_apply.2 fun _ q same => (by simpa using same : p = q) ▸ known

/-- **Upper bound for the rate.** For homogeneous `F`, sets `k q`, `q ∈ Q`, that keep Liouville's
bound have rate at most `λ`. Test the bound on the vector `(1, 1)` at `q`: spread, it has size
`2 ^ V(k q)`, and its log bound is `λ log 2`. -/
theorem SpreadSizeLE.ghzRateOn_le [F.IsHomogeneous] (keeps : SpreadSizeLE F 𝒱 Q k) (hq : q ∈ Q) :
    F.ghzRateOn (k q) ≤ 𝒱.massCoeff := by
  have le := calc exp (F.ghzRateOn ({q} + k q) * log (card Bool))
    _ ≤ ((Partitions.single Bool q).spread Q k).size F 1 :=
        exp_le_size F fun _ mem _ _ known => by simpa using Partitions.spread_le hq mem known
    _ ≤ exp (𝒱.massCoeff * log (card Bool)) :=
        keeps ⟨.single Bool q, 1⟩ _ (𝒱.single_mem_adelicLogBounds ..)
  simpa [log_pos] using le

/-- The families `k` of sets for which Liouville's bound survives spreading (`SpreadSizeLE`) form a
closed set, for pointwise convergence in the Hausdorff distance. -/
theorem isClosed_spreadSizeLE : IsClosed {k | SpreadSizeLE F 𝒱 Q k} := by
  -- The size of a spread tensor is monotone and convex in the sets `k q`, `q ∈ Q`, so continuous.
  have continuous (T : WeightedSamples (𝓞 K) Plane) :
      Continuous fun k => (T.partitions.spread Q k).size F T.weight :=
    NonemptyCompacts.continuous_pi_of_convexOn Q.finite_toSet (fun _ => size_nonneg ..)
      (fun _ _ => Partitions.size_spread_mono subset_rfl) (Partitions.convexOn_size_spread ..)
  simp only [SpreadSizeLE, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous _) continuous_const

end Gaussian.Layout

end
end

/- Original module New.Model.Gaussian.Spreading.TightSets -/
@[expose] public section

/-!
# Messages and tight sets

This file sets up the proof of the contraction lemma of step 3 (`SpreadSizeLE.exists_update`, in
`Spreading.Contraction`), in the notation of `Spreading.Basic`: `P` is an adelic log bound of a
tensor (`adelicLogBounds`), `λ` its coefficient of the log mass, and the unit tensor of `m` terms on
`S` has size `m ^ V(S)`. The lemma, for homogeneous `F`: let `P` remain a bound when the leg at each
point `p` of a finite set is copied to `p + k p` (`SpreadSizeLE`). If `V(k q) < λ` for a chosen
point `q`, the bound survives adding some point outside `k q` to `k q`.

A *message* (`Message`) is a tensor with a function of `m` values that factors through the partition
at `q`; to *tell* it to `S` is to refine the partitions on `S` by its fibres. The set `S` has
the *price* `r` (`HasPrice`) if the new log size is always at most `P + r log m`. The goal is a
point `v ∉ q + k q` of price `0`: telling it the class at `q` is adding `v - q` to `k q`. For
`S ⊇ q + k q` the price is at least `V(S) - λ`: the vector of `m` ones at `q` has `P = λ log m`, and
told its index it becomes the unit tensor on `S`, of log size `V(S) log m` (`bareIndex`). Call
`S` *tight* (`IsTight`) if it has the price `V(S) - λ`, so that this inequality is an equality, as
for tight sets in the theory of submodular functions. Main results: a large region is tight
(`isTight_of_support_le`), prices are not negative (`HasPrice.nonneg`), and they pass to limits of
sets (`isClosed_hasPrice`). `Spreading.Contraction` takes by compactness a minimal convex tight set
that contains `q + k q`, and finds `v` at its boundary with the help of `Spreading.CutTightSet`.
-/

open Finset Tensor Real TopologicalSpace NumberField
open Fintype (card)

noncomputable section

namespace Gaussian

open Layout Classical

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}

variable (F) in
/-- The setting of the contraction lemma. Liouville's bound remains true when the leg at each point
`p` of a finite set `Q` is copied to the compact set `p + k p` (`SpreadSizeLE`). One point `q` is
chosen, whose set `k q` is to be enlarged. Example: `F` obeys Liouville's inequality, and all `k p`
are `{0}`. -/
structure PointedSpread : Type 1 where
  /-- The absolute values and weights in Liouville's bound; they give `λ = 𝒱.massCoeff`. -/
  {𝒱 : WeightedValuedPoints K}
  /-- The points whose legs are copied. -/
  {Q : Finset Plane}
  /-- The leg at `p` is copied to `p + k p`. -/
  {k : Plane → NonemptyCompacts Plane}
  /-- Liouville's bound remains true after the copying. -/
  keeps : SpreadSizeLE F 𝒱 Q k
  /-- The chosen point `q`. The case in use is `q ∈ Q`, but no proof needs this. -/
  point : Plane

namespace PointedSpread

variable (𝒩 : PointedSpread F) (S : NonemptyCompacts Plane) {M M' : Type}

/-- The set `q + k q`. For `q ∈ Q` its points hold a copy of the leg at the chosen point `q`. -/
abbrev copies : NonemptyCompacts Plane := {𝒩.point} + 𝒩.k 𝒩.point

/-- A message: a tensor, a Liouville bound `P` for its log size, and a function of
the sample, with values in `M`, that is constant on the parts of the partition at the chosen point
`q`. Picture: `q` announces the value to a set of points. Examples of functions are the part at `q`
itself and a constant. -/
structure Message (M : Type) : Type 1 extends WeightedSamples (𝓞 K) Plane where
  /-- The bound for the log size. -/
  {P : ℝ}
  /-- `P` is one of the right sides of Liouville's inequality for the tensor. -/
  hasLogBound : (classOf partitions weight, P) ∈ F.adelicLogBounds 𝒩.𝒱
  /-- The function that is announced. -/
  value : Ω → M
  /-- The function is constant on the classes at `q`. -/
  knows : partitions 𝒩.point ≤ .ker value

variable {𝒩}

namespace Message

variable (σ : 𝒩.Message M) (σ' : 𝒩.Message M')

/-- The layout after the legs are copied and the message is told to `S`: the partitions at the
points of `S` are refined by the fibres of `σ.value`. -/
abbrev told : Layout σ.Ω := (σ.partitions.spread 𝒩.Q 𝒩.k).refineByFibres σ.value S

/-- The product of two messages, with the pair of the values as the function. -/
abbrev prod : 𝒩.Message (M × M') where
  toWeightedSamples := σ.kron σ'.toWeightedSamples
  hasLogBound := add_mem σ.hasLogBound σ'.hasLogBound
  value := Prod.map σ.value σ'.value
  knows _ _ same := Prod.ext (σ.knows same.1) (σ'.knows same.2)

variable (𝒩) in
/-- The bare index: the message whose tensor is the vector of `m = #U` ones at the point `q` and
whose function is the index. Its samples are `U`, with the discrete partition at `q` and the trivial
one elsewhere, and its log bound is `λ log m` for `λ = 𝒩.𝒱.massCoeff`. If the partitions on a set
`S ⊇ q + k q` are refined by the index, it becomes the unit tensor `∑ eᵤ ⊗ ⋯ ⊗ eᵤ` on `S`, of size
`m ^ V(S)` for the GHZ rate `V`. -/
abbrev bareIndex (U : Type) [Fintype U] : 𝒩.Message U where
  toWeightedSamples := ⟨.single U 𝒩.point, 1⟩
  hasLogBound := 𝒩.𝒱.single_mem_adelicLogBounds ..
  value := id
  knows _ _ same := by simpa using same

/-- After the copying, only the points of `q + k q` know anything of `bareIndex`. -/
theorem partitionAt_spread_bareIndex {U : Type} [Fintype U] {p} {u u' : U} :
    (p ∈ 𝒩.copies → u = u') → ((bareIndex 𝒩 U).partitions.spread 𝒩.Q 𝒩.k).partitionAt p u u' := by
  simp +contextual [-Prod.forall]

/-- The same tensor, with a function of the value as the message. -/
abbrev map (f : M → M') : 𝒩.Message M' :=
  { σ with
    value := f ∘ σ.value
    knows := σ.knows.trans fun _ _ => congrArg f }

/-- The `n`-th tensor power of a message: the values are words of length `n`, and the log bound is
multiplied by `n`. -/
abbrev pow (n : ℕ) : 𝒩.Message (Fin n → M) where
  toWeightedSamples := ⟨.pi fun _ => σ.partitions, fun s => ∏ l, σ.weight (s l)⟩
  P := n • σ.P
  hasLogBound := by
    rw [classOf_pow]
    exact nsmul_mem σ.hasLogBound n
  value s := σ.value ∘ s
  knows _ _ same := funext fun l => σ.knows (same l)

end Message

open Message

variable (𝒩) in
/-- The set `S` has the *price* `r`: after the partitions on `S` are refined by a message with `m`
values and the log bound `P`, the size is at most `exp P * m ^ r`. Example: for `q ∈ Q` a point of
`q + k q` knows every message already, so it has the price `0`. -/
def HasPrice (r : ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] [Nonempty M] (σ : 𝒩.Message M),
    (σ.told S).size F σ.weight ≤ exp (σ.P + r * log (card M))

variable (𝒩) in
/-- `S` is *tight* if it has the price `V(S) - λ`, where `V = F.ghzRateOn` is the rate and `λ` the
coefficient of the log mass in Liouville's bound. No set that contains `q + k q` has a lower price:
told to it, `bareIndex` has the log size `V(S) log m = P + (V(S) - λ) log m`. -/
abbrev IsTight : Prop := 𝒩.HasPrice S (F.ghzRateOn S - 𝒩.𝒱.massCoeff)

variable {S} {r : ℝ}

/-- It suffices to prove the bound in `HasPrice` up to a factor `exp x` that is the same for all
messages: apply it to the `n`-th power of a message (`Message.pow`) and take `n`-th roots. -/
theorem HasPrice.of_le_add (x : ℝ) (le : ∀ (M : Type) [Fintype M] [Nonempty M] (σ : 𝒩.Message M),
    (σ.told S).size F σ.weight ≤ exp (σ.P + r * log (card M) + x)) :
    𝒩.HasPrice S r := fun M _ _ σ => by
  refine le_of_forall_pow_le_pow_mul_exp (c := x) (d := 0) (exp_nonneg _) fun n _ => ?_
  -- A point that cannot tell two words apart cannot tell their letters apart, neither by a copied
  -- leg (`old`) nor by the message (`new`).
  have sizes : (σ.told S).size F σ.weight ^ n ≤ ((σ.pow n).told S).size F (σ.pow n).weight := by
    rw [← size_pow]
    exact size_le_of_partitionAt F fun _ _ _ ⟨old, new⟩ l =>
      ⟨fun q hq => old q hq l, fun hp => congrFun (new hp) l⟩
  -- The power has the log bound `n P` and `m ^ n` values, so its bound is the `n`-th power.
  simpa [← exp_nat_mul, ← exp_add, mul_add, mul_left_comm r] using
    sizes.trans (le _ (σ.pow n))

/-- Prices are not negative. So a tight set has rate at least `λ`. -/
theorem HasPrice.nonneg (price : 𝒩.HasPrice S r) : 0 ≤ r := by
  -- On one sample take a constant message with two possible values.
  simpa [size, log_pos] using price _ ((bareIndex 𝒩 Unit).map fun _ => true)

/-- **A large region is tight.** In the setting `𝒩` the factor of a tensor at each point `p ∈ Q` is
copied to `p + k p`. Let `E` contain all these sets and `k 0` (`spreadSupport`), and let its GHZ
rate `V` be at least the number `λ > 0` in Liouville's bound `P = ∑ w j u j + λ log ∑ ‖μ‖`. Then `E`
is tight (`IsTight`): if the partitions on `E` are refined by a function with `m` values that
factors through the partition at the chosen point, the size is at most `exp P * m ^ (V - λ)`. -/
theorem isTight_of_support_le {E} (pos : 0 < 𝒩.𝒱.massCoeff) (wide : 𝒩.𝒱.massCoeff ≤ F.ghzRateOn E)
    (inside : spreadSupport 𝒩.Q 𝒩.k ≤ E) : 𝒩.IsTight E := by
  -- Split the tensor into the parts `ν i` on the fibres of the function, of sizes `Z i`. Their
  -- masses add up, so `∑ Z i ^ (1 / λ) ≤ exp (P / λ)`. The size is at most
  -- `(∑ Z i ^ (1 / V)) ^ V`. Compare the two sums by the inequality of power means.
  intro M _ _ σ
  set V := F.ghzRateOn E
  set l := 𝒩.𝒱.massCoeff
  have V_pos : 0 < V := pos.trans_le wide
  let ν (i ω) := if i = σ.value ω then σ.weight ω else 0
  let Z (i) := (σ.told E).size F (ν i)
  -- Write `P = c + λ h` for the local terms `c = ∑ w j u j` and the log mass `h`. A part keeps the
  -- local bounds `u j`, as `q` can cut it out.
  obtain ⟨h, mass_le : mass σ.weight ≤ exp h, u, implied, P_eq : _ = σ.P⟩ := σ.hasLogBound
  set c := ∑ j, 𝒩.𝒱.weight j * u j
  have part_le (i y) (small : mass (ν i) ≤ exp y) : Z i ≤ exp (c + l * y) := by
    have simulated : classOf σ.partitions (ν i) ≤ classOf σ.partitions σ.weight :=
      IsSimulatedBy.ite (σ.knows.trans fun _ _ => congrArg (i = ·))
    have bound : (classOf σ.partitions (ν i), c + l * y) ∈ F.adelicLogBounds 𝒩.𝒱 :=
      ⟨y, small, u, fun j => ValuedPoint.mem_localLogBounds_of_le (implied j) simulated, rfl⟩
    -- On one part the message is constant, so telling it changes nothing.
    refine .trans (size_le_of_isSimulatedBy F ?_) (𝒩.keeps { σ with weight := ν i } _ bound)
    exact .of_le_on_support fun _ _ hs _ ht known =>
      ⟨known, fun _ => (ite_ne_right_iff.1 hs).1.symm.trans (ite_ne_right_iff.1 ht).1⟩
  -- Let `exp y` decrease to the mass of the part, and add up the masses.
  have root_le (i) : Z i ^ l⁻¹ ≤ mass (ν i) * exp (c / l) :=
    le_mul_exp_of_forall_lt_exp mass_nonneg fun y lt => by
      grw [part_le i y lt.le, ← exp_mul]
      · exact exp_le_exp.2 (le_of_eq (by field))
      · exact size_nonneg ..
  have total : ∑ i, Z i ^ l⁻¹ ≤ exp h * exp (c / l) := by
    grw [root_le, ← sum_mul]
    simpa [ν, mass, sum_comm (γ := M), apply_ite norm, exp_pos] using mass_le
  have subadditive : (σ.told E).size F σ.weight ≤ (∑ i, Z i ^ V⁻¹) ^ V := by
    have support : (σ.told E).support = E := sup_eq_right.2 inside
    have parts : σ.weight = ∑ i, ν i := by simp [ν, sum_fn]
    simpa only [support, parts] using size_sum_le F (L := σ.told E) (by rwa [support]) ν
  have nonneg (i) (_ : i ∈ univ) : 0 ≤ Z i ^ V⁻¹ := rpow_nonneg (size_nonneg ..) _
  rw [← rpow_le_rpow_iff (size_nonneg ..) (exp_nonneg _) (inv_pos.2 pos)]
  calc (σ.told E).size F σ.weight ^ l⁻¹
    _ ≤ (∑ i, Z i ^ V⁻¹) ^ (V / l) := by
        grw [subadditive, ← rpow_mul (sum_nonneg nonneg), div_eq_mul_inv]
        exact size_nonneg ..
    _ ≤ card M ^ (V / l - 1) * ∑ i, Z i ^ l⁻¹ := by
        simpa [Z, ← rpow_mul, size_nonneg, V_pos.ne', div_eq_mul_inv] using
          rpow_sum_le_const_mul_sum_rpow_of_nonneg univ ((one_le_div pos).2 wide) nonneg
    _ ≤ _ := by
        grw [total, rpow_def_of_pos (by positivity), ← exp_add, ← exp_add, ← exp_mul, ← P_eq]
        exact exp_le_exp.2 (le_of_eq (by field))

/-- For a continuous function `r`, the sets `S` with the price `r S` form a closed family for the
Hausdorff metric, as sizes are continuous in `S`. -/
theorem isClosed_hasPrice {r : NonemptyCompacts Plane → ℝ} (hr : Continuous r) :
    IsClosed {S | 𝒩.HasPrice S (r S)} := by
  simp only [HasPrice, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

end PointedSpread

end Gaussian



end
end
