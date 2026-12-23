module
public import Mathlib
public import ArithmeticBlocks.Foundations
public import New.Model.Adelic.Defs

/- Derived from abc-lean 6b1a33c. Imports grouped and file scopes isolated.
   See LICENSE, NOTICE and the provenance manifest. -/

/- Original module Lib.Convex.Bounded -/
@[expose] public section

/-!
# Convex functions with an upper bound

A convex function that is bounded above far out on a ray does not increase along it
(`ConvexOn.le_of_eventually_le_on_ray`). So it is monotone on a half line `(-∞, a]` if it is bounded
above near `-∞`, and constant on a real vector space if it is bounded above
(`ConvexOn.eq_of_forall_le`). It follows that a convex function that lies below a linear function
on a line through the origin is affine, with the same slope, on all parallel lines: if
`f (t v) ≤ t c` for all real `t`, then `f (x + v) = f x + c` for every `x`
(`ConvexOn.apply_add_eq_of_le_on_line`). For by convexity `f` obeys such a bound, up to a constant,
on the parallel line through `x`. Read by `New.Model.Geodesic`, `New.Model.Gaussian.LogVolume` and
`New.Curves.SharpMordell.MilnorWood.PoleOrder`.

Reference: Rockafellar, Convex Analysis, 1970, §8.
-/

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}

/-- Let `f` be convex on `S` and bounded above far out on the ray from `x ∈ S` through `y`, which
lies in `S`. Then `f y ≤ f x`. -/
theorem ConvexOn.le_of_eventually_le_on_ray {S : Set E} (hf : ConvexOn ℝ S f) {x y : E} (hx : x ∈ S)
    {M : ℝ} (far : ∀ᶠ t : ℝ in atTop, x + t • (y - x) ∈ S ∧ f (x + t • (y - x)) ≤ M) :
    f y ≤ f x := by
  -- The point `y` is a mean of `x` and a far point, which has the weight `s`. Let `s → 0`.
  have limit : Tendsto (fun s : ℝ ↦ (1 - s) * f x + s * M) (𝓝[>] 0) (𝓝 (f x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto limit ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually far, Ioo_mem_nhdsGT one_pos]
    with s ⟨mem, le⟩ hs
  calc f y = f ((1 - s) • x + s • (x + s⁻¹ • (y - x))) := by
        simp [hs.1.ne', sub_smul, ← add_assoc]
    _ ≤ (1 - s) * f x + s * f (x + s⁻¹ • (y - x)) :=
        hf.2 hx mem (sub_nonneg.2 hs.2.le) hs.1.le (sub_add_cancel ..)
    _ ≤ _ := by bound [hs.1]

/-- A convex function on a real vector space that is bounded above is constant. -/
theorem ConvexOn.eq_of_forall_le (hf : ConvexOn ℝ Set.univ f) {M : ℝ} (le : ∀ x, f x ≤ M)
    (x y : E) : f x = f y :=
  have all (x y) : f y ≤ f x := hf.le_of_eventually_le_on_ray trivial (M := M) (by simp [le])
  (all y x).antisymm (all x y)

/-- A convex function on `(-∞, a]` that is bounded above near `-∞` is monotone. -/
theorem ConvexOn.monotoneOn_of_eventually_le {m : ℝ → ℝ} {a C : ℝ}
    (hm : ConvexOn ℝ (Set.Iic a) m) (le : ∀ᶠ x in atBot, m x ≤ C) : MonotoneOn m (Set.Iic a) := by
  -- For `y < x` the ray from `x` through `y` tends to `-∞`.
  refine monotoneOn_iff_forall_lt.2 fun y _ x hx lt ↦ ?_
  have ray : Tendsto (fun t : ℝ ↦ x + t • (y - x)) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 lt))
  exact hm.le_of_eventually_le_on_ray hx (ray.eventually ((eventually_le_atBot a).and le))

/-- If a convex function `f` on a real vector space has `f (t v) ≤ t c` for all real `t`, then
`f (x + v) = f x + c` for every `x`. -/
theorem ConvexOn.apply_add_eq_of_le_on_line (hf : ConvexOn ℝ Set.univ f) {v : E} {c : ℝ}
    (line : ∀ t : ℝ, f (t • v) ≤ t * c) (x : E) : f (x + v) = f x + c := by
  -- The function `f (x + t v) - t c` of `t` is convex and bounded above, so it is constant.
  have convex : ConvexOn ℝ .univ fun t : ℝ => f (x + t • v) - t * c :=
    ((hf.translate_right x).comp_linearMap (.toSpanSingleton ℝ E v)).sub
      ((LinearMap.toSpanSingleton ℝ ℝ c).concaveOn convex_univ)
  have bounded (t : ℝ) : f (x + t • v) - t * c ≤ f ((2 : ℝ) • x) / 2 := by
    have midpoint : f (x + t • v) ≤ 2⁻¹ * f ((2 : ℝ) • x) + 2⁻¹ * f ((2 * t) • v) := by
      simpa [smul_smul] using hf.2 (Set.mem_univ ((2 : ℝ) • x)) (Set.mem_univ ((2 * t) • v))
        one_half_pos.le one_half_pos.le (add_halves 1)
    linarith [line (2 * t)]
  simpa [sub_eq_iff_eq_add] using convex.eq_of_forall_le bounded 1 0

end

/- Original module New.Model.Gaussian.LogVolume.Convexity -/
@[expose] public section

/-!
# Convex families in a metric lattice

This file, in step 3 (the Gaussian model), deduces inclusions between elements of a lattice from the
convexity of their dimensions. Here "lattice" means an ordered set with joins and meets. Let `L` be
a *metric lattice*: it has a strictly increasing real *dimension* `val`, which may be negative, with
`val (x ⊔ y) + val (x ⊓ y) = val x + val y`. Let `u` map a real vector space to `L`, with
`val (u a)` linear in `a` and `val (u a₀ ⊔ u a₁ ⊔ u a₂ ⊔ u a₃)` convex in `(a₀, a₁, a₂, a₃)`. If `r`
lies on the segment from `p` to `q`, then `(u b ⊔ u p) ⊓ (u b ⊔ u q) ≤ u b ⊔ u r` for every `b`
(`sup_inf_sup_le_of_convexOn`). The dual statement is `inf_le_inf_sup_inf_of_concaveOn`. The proof
finds a family through `u b ⊔ u r` with affine dimensions and convex dimensions of joins of two.
Such a family takes segments to geodesics, by the modular law; only the half of this that concerns
joins is needed and proved (`sup_inf_sup_le_of_concaveOn_of_convexOn`).

Example: `L` is the set of free modules of rank `N` in `k ^ N` over the valuation ring of a valued
field `k`, with the log volume as dimension, and `u a` is spanned by the `π ^ (-ℓⱼ(a)) eⱼ` for
linear forms `ℓⱼ`. A join has the dimension `∑ j, max i, ℓⱼ(aᵢ)`, which is convex. The theorem needs
no common basis `eⱼ`. Without one the element `u b` matters: for three lines `A`, `B`, `C` in a
plane, `(A ⊔ B) ⊓ (A ⊔ C)` is larger than `A ⊔ (B ⊓ C)`. In `LogVolume.Realization`, `u` sends the
coordinates of a label to its module, and `Model.Steps` takes for `u b` the balls `o` and `π ^ n o`
to get the same inclusions modulo `π ^ n`. They give the additivity of the Gaussian model.
-/

open Set

namespace MetricLattice

variable {L E : Type*} [Lattice L] [MetricLattice L] [AddCommGroup E] [Module ℝ E] {u : E → L}
  {p q r : E}

/-- **Segments go to geodesics**, the half for joins. Let the dimension of `u a` be concave in `a`,
and that of `u a ⊔ u a'` convex in `(a, a')`. If `r` lies on the segment from `p` to `q`, then `u p`
and `u q` are independent modulo `u r`: the meet of `u p ⊔ u r` and `u r ⊔ u q` lies in `u r`. -/
theorem sup_inf_sup_le_of_concaveOn_of_convexOn (concave : ConcaveOn ℝ univ fun a => val (u a))
    (convex : ConvexOn ℝ univ fun z : E × E => val (u z.1 ⊔ u z.2)) (mem : r ∈ segment ℝ p q) :
    (u p ⊔ u r) ⊓ (u r ⊔ u q) ≤ u r := by
  -- The two joins together have at most the dimension of `u r` plus that of `u p ⊔ u q`. By the
  -- modular law their meet is then no larger than `u r`.
  obtain ⟨θ, θ', hθ, hθ', sum, eq⟩ := mem
  have left : val (u p ⊔ u r) ≤ θ * val (u p) + θ' * val (u p ⊔ u q) := by
    simpa [eq, ← add_smul, sum] using convex.2 (mem_univ (p, p)) (mem_univ (p, q)) hθ hθ' sum
  have right : val (u r ⊔ u q) ≤ θ * val (u p ⊔ u q) + θ' * val (u q) := by
    simpa [eq, ← add_smul, sum] using convex.2 (mem_univ (p, q)) (mem_univ (q, q)) hθ hθ' sum
  have middle : θ * val (u p) + θ' * val (u q) ≤ val (u r) :=
    eq ▸ concave.2 (mem_univ p) (mem_univ q) hθ hθ' sum
  have join : val (u p ⊔ u q) ≤ val (u p ⊔ u r ⊔ (u r ⊔ u q)) := val_mono (by order)
  refine (eq_of_le_of_val_le (le_inf le_sup_right le_sup_left) ?_).ge
  linear_combination val_sup_add_val_inf (u p ⊔ u r) (u r ⊔ u q) + left + right + middle + join +
    val (u p ⊔ u q) * sum

variable {h : E →ₗ[ℝ] ℝ} (val_eq : ∀ a, val (u a) = h a)
include val_eq

/-- **Convex dimensions force inclusions.** Let `val (u a)` be linear in `a` (the hypothesis
`val_eq` above), and let the dimension of a join of four of the `u a` be a convex function of the
four points. If `r` lies on the segment from `p` to `q`, then for every `b` the meet of `u b ⊔ u p`
and `u b ⊔ u q` lies in `u b ⊔ u r`. -/
theorem sup_inf_sup_le_of_convexOn
    (convex : ConvexOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊔ u (a 1) ⊔ (u (a 2) ⊔ u (a 3))))
    (b : E) (mem : r ∈ segment ℝ p q) : (u b ⊔ u p) ⊓ (u b ⊔ u q) ≤ u b ⊔ u r := by
  -- Put `w a = u (b - r + a) ⊔ u a`, so that `w r = u b ⊔ u r`. Its dimension is affine in `a`: a
  -- convex function that is affine on a line, here that of four equal points, is affine on all
  -- parallel lines. Four points are needed because `w a ⊔ w a'` is a join of four of the `u a`.
  let w (a : E) := u (b - r + a) ⊔ u a
  let start := ![b - r, 0, b - r, 0]
  have affine (a) : val (w a) = val (u (b - r) ⊔ u 0) + h a := by
    simpa [w, start] using
      convex.apply_add_eq_of_le_on_line (v := fun _ => a) (by simp [val_eq]) start
  have pairs : ConvexOn ℝ univ fun z : E × E => val (w z.1 ⊔ w z.2) := by
    simpa [start, Function.comp_def] using!
      (convex.translate_right start).comp_linearMap (.pi ![.fst .., .fst .., .snd .., .snd ..])
  have between : (w p ⊔ w r) ⊓ (w r ⊔ w q) ≤ w r := sup_inf_sup_le_of_concaveOn_of_convexOn
    (by simpa only [affine] using! (concaveOn_const _ convex_univ).add (h.concaveOn convex_univ))
    pairs mem
  simp only [w, sub_add_cancel] at between
  order

/-- The dual statement. Let `val (u a)` be linear in `a` (`val_eq`), and let the dimension of a meet
of four of the `u a` be a concave function of the four points. If `r` lies on the segment from `p`
to `q`, then for every `b` the join of `u b ⊓ u p` and `u b ⊓ u q` contains `u b ⊓ u r`. -/
theorem inf_le_inf_sup_inf_of_concaveOn
    (concave : ConcaveOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊓ u (a 1) ⊓ (u (a 2) ⊓ u (a 3))))
    (b : E) (mem : r ∈ segment ℝ p q) : u b ⊓ u r ≤ u b ⊓ u p ⊔ u b ⊓ u q :=
  sup_inf_sup_le_of_convexOn (L := Lᵒᵈ) (h := -h) (congrArg Neg.neg <| val_eq ·) concave.neg b mem

end MetricLattice

end

/- Original module Lib.LinearAlgebra.Rank.Sylvester -/
@[expose] public section

/-!
# Sylvester rank functions of labelled matrices

This file derives the usual inequalities for the rank of block matrices from a few axioms. Let `O`
be a commutative ring and `Λ` a preordered set. Each row and each column of a matrix over `O` has a
*label* in `Λ`. A matrix *respects labels* (`Matrix.RespectsLabels`) if at each nonzero entry the
label of the column is at most that of the row. A *Sylvester rank function* (`SylvesterRank`) is a
real function `rk` of labelled matrices that is subadditive, is superadditive on the diagonal blocks
of a block triangular matrix, and has `rk (p m q) ≤ rk m` if `pᵀ` and `q` respect labels. The model
is the rank over a field, with a single label; but we do not require `rk 1 = 1`.

Such a function is additive on direct sums (`rank_fromBlocks_zero_zero`) and submodular in the
columns (`add_rank_fromCols_le`). The proofs write one block matrix as a sum or product of others.
`New.Model.Gaussian.Rank.Defs` uses these rank functions, and
`New.Foundations.RankModule.LogVolume` the matrices that respect labels.

Reference: Malcolmson, Determining homomorphisms to skew fields, 1980; Schofield, Representations of
Rings over Skew Fields, 1985, ch. 7; Li, arXiv 1901.07158, §2.
-/

open Matrix

section Labels

variable {R T : Type} [CommRing R] {ι κ μ : Type} [Preorder T]

/-- The matrix `θ` respects the labels `a` of its columns and `b` of its rows: at each nonzero entry
the label of the column is at most that of the row. If the labels `t` index submodules `U t` that
grow with `t`, such a matrix maps `∏ U (a i)` into `∏ U (b k)`. -/
def Matrix.RespectsLabels (θ : Matrix κ ι R) (a : ι → T) (b : κ → T) : Prop :=
  ∀ k i, θ k i ≠ 0 → a i ≤ b k

/-- The identity matrix respects column labels `a` and row labels `b` if `a i ≤ b i` for all `i`. -/
theorem Matrix.RespectsLabels.one [DecidableEq ι] {a b : ι → T} (le : a ≤ b := by exact le_rfl) :
    (1 : Matrix ι ι R).RespectsLabels a b :=
  fun _ i ne => not_imp_comm.1 one_apply_ne ne ▸ le i

/-- Every matrix respects one label common to all rows and columns. -/
theorem Matrix.RespectsLabels.const {θ : Matrix κ ι R} {a : T} :
    θ.RespectsLabels (fun _ => a) fun _ => a := fun _ _ _ => le_rfl

/-- If `θ` respects the labels `a`, `b` and `θ'` the labels `b`, `c`, then `θ' * θ` respects the
labels `a`, `c`. -/
theorem Matrix.RespectsLabels.mul [Fintype κ] {θ' : Matrix μ κ R} {θ : Matrix κ ι R}
    {a : ι → T} {b c} (h' : θ'.RespectsLabels b c) (h : θ.RespectsLabels a b) :
    (θ' * θ).RespectsLabels a c := fun m i ne => by
  obtain ⟨k, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact (h k i (right_ne_zero_of_mul ne)).trans (h' m k (left_ne_zero_of_mul ne))

end Labels

/-- A Sylvester rank function: a real function of matrices over `O`, with rows and columns labelled
in `Λ`, that obeys the inequalities of the rank for products, sums and block triangular matrices. No
value is prescribed for the identity. An example is the rank over a field, with a single label. -/
structure SylvesterRank (O Λ : Type) [CommRing O] [Preorder Λ] where
  /-- The rank of `m` with row labels `b` and column labels `a`. -/
  rank : ∀ {κ ι : Type} [Fintype κ] [Fintype ι], (κ → Λ) → (ι → Λ) → Matrix κ ι O → ℝ
  /-- Row and column operations that raise no label do not raise the rank. The conditions say that
  `b' k' ≤ b k` if `p k' k ≠ 0`, and `a' i' ≤ a i` if `q i i' ≠ 0`. -/
  rank_mul_mul_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {b : κ → Λ}
    {b' : κ' → Λ} {a : ι → Λ} {a' : ι' → Λ} (m : Matrix κ ι O) {p : Matrix κ' κ O}
    {q : Matrix ι ι' O}, pᵀ.RespectsLabels b' b → q.RespectsLabels a' a →
    rank b' a' (p * m * q) ≤ rank b a m
  /-- The rank is subadditive for fixed labels. -/
  rank_sum_le : ∀ {κ ι J : Type} [Fintype κ] [Fintype ι] [Fintype J] (b : κ → Λ) (a : ι → Λ)
    (m : J → Matrix κ ι O), rank b a (∑ j, m j) ≤ ∑ j, rank b a (m j)
  /-- Let `c` and `c'` sort the rows and the columns into numbered blocks, and let `m` be block
  lower triangular: `c' i ≤ c k` if `m k i ≠ 0`. The rank of `m` is at least the sum of the ranks of
  its diagonal blocks, each filled up with zeros to the size of `m`. -/
  sum_le_rank : ∀ {κ ι : Type} [Fintype κ] [Fintype ι] {n : ℕ} (b : κ → Λ) (a : ι → Λ)
    (m : Matrix κ ι O) (c : κ → Fin n) (c' : ι → Fin n), m.RespectsLabels c' c →
    ∑ j, rank b a (of fun k i => if c k = j ∧ c' i = j then m k i else 0) ≤ rank b a m

namespace SylvesterRank

variable {O Λ κ ι κ' ι' : Type} [CommRing O] [Preorder Λ] (N : SylvesterRank O Λ)
  [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι']

/-- The rank of a sum of two matrices is at most the sum of their ranks. -/
theorem rank_add_le (b : κ → Λ) (a : ι → Λ) (m m' : Matrix κ ι O) :
    N.rank b a (m + m') ≤ N.rank b a m + N.rank b a m' := by
  simpa using N.rank_sum_le b a ![m, m']

/-- Column operations that respect the labels do not raise the rank. -/
theorem rank_mul_right_le (b : κ → Λ) (a : ι → Λ) (a' : ι' → Λ) (m : Matrix κ ι O)
    (q : Matrix ι ι' O) (hq : q.RespectsLabels a' a) : N.rank b a' (m * q) ≤ N.rank b a m := by
  classical
  simpa using N.rank_mul_mul_le m (b := b) (b' := b) (p := 1) (by simpa using .one) hq

/-- Selecting rows and columns, possibly with repetitions and with lower labels, does not increase
the rank. -/
theorem rank_submatrix_le (b : κ → Λ) (a : ι → Λ) (m : Matrix κ ι O) (g : κ' → κ) (f : ι' → ι)
    {b' a'} (rows : ∀ k, b' k ≤ b (g k) := by simp) (columns : ∀ i, a' i ≤ a (f i) := by simp) :
    N.rank b' a' (m.submatrix g f) ≤ N.rank b a m := by
  classical
  have factor : m.submatrix g f =
      (1 : Matrix κ κ O).submatrix g id * m * (1 : Matrix ι ι O).submatrix id f := by
    simp [← ext_iff, Matrix.mul_apply, Matrix.one_apply]
  rw [factor]
  apply N.rank_mul_mul_le <;> simp [Matrix.one_apply, RespectsLabels] <;> grind

/-! ### Block matrices -/

section Blocks

variable (b : κ → Λ) (b' : κ' → Λ) (a : ι → Λ) (a' : ι' → Λ) (m : Matrix κ ι O)

/-- The rank of a block triangular matrix is at least the sum of those of its diagonal blocks. -/
theorem le_rank_triangular (m' : Matrix κ' ι' O) (u : Matrix κ ι' O) :
    N.rank b a m + N.rank b' a' m' ≤ N.rank (Sum.elim b b') (Sum.elim a a')
      (fromBlocks m u 0 m') := by
  -- Give the block `m'` the number `0` and the block `m` the number `1`.
  grw [← N.sum_le_rank (n := 2) _ _ (fromBlocks m u 0 m') (Sum.elim 1 0) (Sum.elim 1 0)
    (by simp [RespectsLabels]), Fin.sum_univ_two, add_comm]
  exact add_le_add (.trans_eq' (N.rank_submatrix_le _ _ _ Sum.inr Sum.inr) rfl)
    (.trans_eq' (N.rank_submatrix_le _ _ _ Sum.inl Sum.inl) rfl)

/-- The rank is additive on direct sums. -/
theorem rank_fromBlocks_zero_zero (m' : Matrix κ' ι' O) :
    N.rank (Sum.elim b b') (Sum.elim a a') (fromBlocks m 0 0 m') =
      N.rank b a m + N.rank b' a' m' := by
  refine le_antisymm ?_ (N.le_rank_triangular ..)
  -- The matrix is the sum of its two blocks, each moved into place by operations.
  classical
  have sum_eq : fromBlocks m 0 0 m' =
      fromRows (1 : Matrix κ κ O) 0 * m * fromCols (1 : Matrix ι ι O) 0 +
        fromRows 0 (1 : Matrix κ' κ' O) * m' * fromCols 0 (1 : Matrix ι' ι' O) := by
    simp [← Matrix.ext_iff]
  grw [sum_eq, N.rank_add_le]
  gcongr <;> apply N.rank_mul_mul_le <;> simp +contextual [Matrix.one_apply, RespectsLabels]

/-- The rank of a block matrix is at least the sum of those of its diagonal blocks, less that of the
lower left block. -/
theorem add_le_rank_fromBlocks_add (m' : Matrix κ' ι' O) (u) (w : Matrix κ' ι O) :
    N.rank b a m + N.rank b' a' m' ≤
      N.rank (Sum.elim b b') (Sum.elim a a') (fromBlocks m u w m') + N.rank b' a w := by
  -- Subtract the block `w`, moved into place by operations. This leaves a triangular matrix.
  classical
  have sum_eq : fromBlocks m u 0 m' = fromBlocks m u w m' +
      fromRows 0 (-1 : Matrix κ' κ' O) * w * fromCols (1 : Matrix ι ι O) 0 := by
    simp [← Matrix.ext_iff]
  grw [N.le_rank_triangular _ _ _ _ _ _ u, sum_eq, N.rank_add_le]
  gcongr
  apply N.rank_mul_mul_le <;> simp +contextual [Matrix.one_apply, RespectsLabels]

/-- **The rank is submodular in the columns.** For matrices `m`, `m'`, `w` with the same rows,
`rk w + rk [m | m'] ≤ rk [m | w] + rk [m' | w]`, where `[m | w]` is `m` and `w` side by side. -/
theorem add_rank_fromCols_le (c : κ' → Λ) (m' w) :
    N.rank b c w + N.rank b (Sum.elim a a') (fromCols m m') ≤
      N.rank b (Sum.elim a c) (fromCols m w) + N.rank b (Sum.elim a' c) (fromCols m' w) := by
  -- In the direct sum of `[m | w]` and `[m' | w]` add the upper rows to the lower ones, and replace
  -- the two groups of columns `w` by their difference. This gives a triangular matrix.
  classical
  let P : Matrix (κ ⊕ κ) (κ ⊕ κ) O := fromBlocks 1 0 1 1
  let Q : Matrix ((ι ⊕ κ') ⊕ ι' ⊕ κ') (κ' ⊕ ι ⊕ ι') O :=
    fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (fromRows 0 (-1)) (fromBlocks 0 1 0 0)
  have factor : fromBlocks w (fromCols m 0) 0 (fromCols m m') =
      P * fromBlocks (fromCols m w) 0 0 (fromCols m' w) * Q := by
    simp [P, Q, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks,
      ← Matrix.ext_iff]
  grw [N.le_rank_triangular, factor, ← N.rank_fromBlocks_zero_zero]
  apply N.rank_mul_mul_le <;> simp +contextual [P, Q, Matrix.one_apply, RespectsLabels]

end Blocks

/-- The rank of an identity matrix is the sum of the ranks of its diagonal entries, each taken as a
`1 × 1` matrix with the labels of its row and its column. -/
theorem rank_one [DecidableEq ι] (b a : ι → Λ) : N.rank b a (1 : Matrix ι ι O) =
    ∑ i, N.rank (fun _ : Unit => b i) (fun _ : Unit => a i) 1 := by
  apply le_antisymm
  · -- The identity is the sum of its entries, and each is a column times `1` times a row.
    have sum_eq : (1 : Matrix ι ι O) =
        ∑ i, single i () (1 : O) * (1 : Matrix Unit Unit O) * single () i (1 : O) := by
      simp [sum_single_one]
    grw [sum_eq, N.rank_sum_le]
    gcongr with i
    apply N.rank_mul_mul_le <;> simp +contextual [RespectsLabels, single_apply]
  · -- Number the indices, and let each be a block. The entry at `i` is a submatrix of its block.
    let e := Fintype.equivFin ι
    grw [← N.sum_le_rank b a 1 e e .one, ← e.sum_comp]
    gcongr with i
    have entry_eq : (1 : Matrix Unit Unit O) = submatrix (of fun k l =>
        if e k = e i ∧ e l = e i then (1 : Matrix ι ι O) k l else 0) (fun _ => i) fun _ => i := by
      ext
      simp
    rw [entry_eq]
    exact N.rank_submatrix_le b a _ _ _

end SylvesterRank

end

/- Original module New.Foundations.RankModule.LogVolume -/
@[expose] public section

/-!
# Log volumes of labelled matrices come from lattices

This is the main file of the folder and the part of the overview's Basics that step 3 (Gaussian
model) starts from: a real function on matrices that behaves like the log volume of a sum of
lattices is the log volume of such a sum. Let `R` be a commutative ring and `T` a preordered set of
labels. Picture lattices `U a` that grow with `a`, like `p ^ (-a) ℤ_p`, and let `vol v a` be the log
volume (minus the logarithm of the covolume) of `∑ i, v i • U (a i)`, for a surjective matrix with
columns `v i` labelled `a i`. A *log volume* of matrices is any `vol` with three laws of this
example (`LogVolume`, in the third section).

Main result (`LogVolume.val_mapSup_box`, in the last section): a complete `ValuedModule` has
subspaces `U a` (`lattice`) such that `v (∏ U aᵢ) + ∏ U bⱼ` has the value `vol [v | 1]`. Symmetries
of `vol` act on it (`exists_action`). Idea: a formula (`PPFormula`) is a pair of matrices `k`, `p`
with `[k; p]`, `k` stacked on `p`, surjective. It names the lattice `{p x : k x = 0, xⱼ ∈ U aⱼ}`,
whose log volume should be `vol [k; p] - vol k`. This log volume is monotone and modular
(`logVolume_mapSup_add_logVolume_infComap`), so formulas form a `Premodule`; complete it. Thus the
log volume is `vol` for matrices, `PPFormula.logVolume` for formulas and `val` for subspaces.
`New.Model.Gaussian.LogVolume.Realization` applies this.
-/

open Matrix MetricLattice

variable {R T : Type} [CommRing R] {ι κ μ : Type}

/-! ### Matrices -/

/-- A block upper triangular matrix with surjective diagonal blocks is surjective. -/
theorem Matrix.mulVec_surjective_fromBlocks_zero₂₁ {κ' ι'} [Fintype ι] [Fintype ι']
    {v : Matrix κ ι R} {u}
    {v' : Matrix κ' ι' R} (h : v.mulVec.Surjective) (h' : v'.mulVec.Surjective) :
    (fromBlocks v u 0 v').mulVec.Surjective := by
  refine Sum.forall_fun_iff_forall_elim.2 fun y y' => ?_
  obtain ⟨x', rfl⟩ := h' y'
  obtain ⟨x, eq⟩ := h (y - u *ᵥ x')
  exact ⟨Sum.elim x x', by simp [fromBlocks_mulVec, eq]⟩

/-- A surjective matrix stays surjective under a change of rings. -/
theorem Matrix.mulVec_surjective_map {R' : Type} [CommRing R'] (τ : R →+* R') [Fintype ι]
    [Fintype κ] {v : Matrix κ ι R} (onto : v.mulVec.Surjective) : (v.map τ).mulVec.Surjective := by
  classical
  simp only [mulVec_surjective_iff_exists_right_inverse] at *
  exact onto.imp' (·.map τ) fun _ eq => by simp [← Matrix.map_mul, eq]

attribute [-simp] mulVec_mulVec
attribute [local simp ←] mulVec_mulVec
attribute [local simp] fromBlocks_mulVec Sum.elim_eq_zero_iff

/-!
### Formulas and their maps

A formula `w` has bound variables `w.Var` with labels `w.label`, equations `k = w.eqn`, an output
matrix `p = w.out`, and `w.rows = [k; p]`. For `w' = (k', p')` the formula `w.mapSup t w'` for
`t A + B` has the equations `diag(k, k')` and the output `(t p, p')`. The formula `w.infComap t w'`
for `A ∩ t⁻¹ B` has all these rows as equations and the output `(p, 0)`. A matrix `θ` *respects the
labels* `a` of its columns and `b` of its rows (`θ.RespectsLabels a b`) if `θ j i ≠ 0` implies
`a i ≤ b j`; it then maps `∏ U (a i)` into `∏ U (b j)`.
-/

namespace ValuedModule

namespace PPFormula

variable {w : PPFormula R T ι} {w' : PPFormula R T κ} {w'' : PPFormula R T μ}

variable [Fintype ι] [Preorder T] [Fintype κ]

/-- The matrices `t` from `w` to `w'` that come from a substitution `x' = θ x` of the bound
variables: `θ` respects the labels and takes each solution over `R` of the equations of `w`, with
output `y`, to a solution for `w'` with output `t y`. It imitates the module of the `t` that map the
lattice named by `w` into the one named by `w'`. -/
def hom (w : PPFormula R T ι) (w' : PPFormula R T κ) : Submodule R (Matrix κ ι R) where
  carrier := {t | ∃ θ : Matrix w'.Var w.Var R, θ.RespectsLabels w.label w'.label ∧
    ∀ x, w.eqn *ᵥ x = 0 → w'.eqn *ᵥ θ *ᵥ x = 0 ∧ w'.out *ᵥ θ *ᵥ x = t *ᵥ w.out *ᵥ x}
  zero_mem' := ⟨0, by simp [RespectsLabels]⟩
  add_mem' := fun ⟨θ, hθ, h⟩ ⟨θ', hθ', h'⟩ =>
    ⟨θ + θ', by grind [RespectsLabels, Matrix.add_apply],
      by simp +contextual [add_mulVec, mulVec_add, h, h']⟩
  smul_mem' c _ := fun ⟨θ, hθ, h⟩ => ⟨c • θ, fun k i ne => hθ k i (right_ne_zero_of_mul ne),
    by simp +contextual [smul_mulVec, mulVec_smul, h]⟩

/-- If `t` comes from a substitution from `w` to `w'` and `s` from one from `w'` to `w''`, then
`s t` comes from one from `w` to `w''`. -/
theorem mul_mem_hom {s : Matrix μ κ R} {t} : s ∈ w'.hom w'' → t ∈ w.hom w' → s * t ∈ w.hom w'' := by
  intro ⟨θ', hθ', h'⟩ ⟨θ, hθ, h⟩
  exact ⟨θ' * θ, hθ'.mul hθ, by simp +contextual [*]⟩

/-- The universal property of `t A + B` for formulas, where a matrix maps one formula to another if
it lies in `PPFormula.hom`: `s` maps `w.mapSup t w'` to `w''` iff `s t` maps `w` to `w''` and `s`
maps `w'` to `w''`. -/
theorem mem_mapSup_hom {s : Matrix μ κ R} {t} :
    s ∈ (w.mapSup t w').hom w'' ↔ s * t ∈ w.hom w'' ∧ s ∈ w'.hom w'' := by
  -- A substitution `(θ θ')` has a block of columns for each summand. The solutions for the sum are
  -- the pairs `(x, x')` of solutions, with the output `t p x + p' x'`.
  constructor
  · intro ⟨Θ, hΘ, solves⟩
    obtain ⟨θ, θ', rfl⟩ : ∃ θ θ', fromCols θ θ' = Θ := ⟨_, _, fromCols_toCols Θ⟩
    -- On the pairs `(x, 0)` the equations say that `θ` serves `s t`, on `(0, x')` that `θ'`
    -- serves `s`.
    exact ⟨⟨θ, (hΘ · <| .inl ·), fun x => by simpa using solves (Sum.elim x 0)⟩,
      ⟨θ', (hΘ · <| .inr ·), fun x' => by simpa using solves (Sum.elim 0 x')⟩⟩
  · intro ⟨⟨θ, hθ, left⟩, ⟨θ', hθ', right⟩⟩
    refine ⟨fromCols θ θ', fun j => Sum.rec (hθ j) (hθ' j), ?_⟩
    suffices ∀ x x', w.eqn *ᵥ x = 0 → w'.eqn *ᵥ x' = 0 → w''.eqn *ᵥ (θ *ᵥ x + θ' *ᵥ x') = 0 ∧
        w''.out *ᵥ (θ *ᵥ x + θ' *ᵥ x') = s *ᵥ (t *ᵥ w.out *ᵥ x + w'.out *ᵥ x') by
      simpa [Sum.forall_fun_iff_forall_elim]
    -- Add the equations for `x` and `x'`.
    simp +contextual [mulVec_add, left, right]

/-- The universal property of `A ∩ t⁻¹ B` for formulas: `s` maps `w''` to `w.infComap t w'` iff `s`
maps `w''` to `w` and `t s` maps `w''` to `w'`. -/
theorem mem_hom_infComap [Fintype μ] {s : Matrix ι μ R} {t} :
    s ∈ w''.hom (w.infComap t w') ↔ s ∈ w''.hom w ∧ t * s ∈ w''.hom w' := by
  -- The preimage has the variables `y`, `y'` of `w`, `w'`. It asks for `k y = 0`, `k' y' = 0` and
  -- `p' y' = -t p y`, and its output is `p y`.
  classical
  constructor
  · -- Compose with the projections to `y` and to `y'`, which give the maps `1` and `-t`.
    have left : 1 ∈ (w.infComap t w').hom w :=
      ⟨fromCols 1 0, by simp +contextual [RespectsLabels, Matrix.one_apply], by simp +contextual⟩
    have right : -t ∈ (w.infComap t w').hom w' :=
      ⟨fromCols 0 1, by simp +contextual [RespectsLabels, Matrix.one_apply],
        by simp +contextual [neg_mulVec, add_eq_zero_iff_eq_neg']⟩
    exact fun hs => ⟨by simpa using mul_mem_hom left hs, by simpa using mul_mem_hom right hs⟩
  · -- Stack the substitution for `s` on the one for `-t s`.
    intro ⟨⟨θ, hθ, left⟩, hts⟩
    obtain ⟨θ', hθ', right⟩ : -(t * s) ∈ w''.hom w' := neg_mem hts
    exact ⟨fromRows θ θ', Sum.rec hθ hθ', by simp +contextual [neg_mulVec, left, right]⟩

end PPFormula

open PPFormula

/-! ### Volumes and the premodule of formulas -/

variable [Preorder T]

variable (R T) in
/-- A log volume is a real function of matrices over `R` with a label in `T` on each column that
obeys three rules. On surjective matrices they imitate those of the log volume (minus the logarithm
of the covolume) of the lattice `∑ i, v i • U (a i)`, for columns `v i` and lattices `U a` that
increase with the label `a`. Example: for `R = ℤ_p`, integer labels, `U a = p ^ (-a) ℤ_p` and
`log p` as unit, the row `(1 p)` with labels `a`, `b` has the volume `max a (b - 1)`. -/
structure LogVolume where
  /-- The volume of a finite matrix with labelled columns. -/
  vol : ∀ ⦃κ ι : Type⦄ [Fintype κ] [Fintype ι], Matrix κ ι R → (ι → T) → ℝ
  /-- The volume of `l v θ` is at most that of `v`, if both are surjective with the same number of
  rows and `θ` respects the labels: `θ i i' ≠ 0` implies `a' i' ≤ a i`. In the example `l` is
  invertible, so keeps log volumes, and `θ` maps `∏ U (a' i')` into `∏ U (a i)`. -/
  mul_mul_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] (l : Matrix κ' κ R)
    {v : Matrix κ ι R} (θ : Matrix ι ι' R) {a a'}, θ.RespectsLabels a' a →
    Fintype.card κ' = Fintype.card κ → v.mulVec.Surjective → (l * v * θ).mulVec.Surjective →
    vol (l * v * θ) a' ≤ vol v a
  /-- The volume of a block upper triangular matrix with surjective diagonal blocks is at least the
  sum of the volumes of these blocks. In the example the image lattice projects onto the image of
  the second block, with a kernel that contains the image of the first and may be larger. -/
  add_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R} u
    {v' : Matrix κ' ι' R} a a', v.mulVec.Surjective → v'.mulVec.Surjective →
    vol v a + vol v' a' ≤ vol (fromBlocks v u 0 v') (Sum.elim a a')
  /-- The volume of a block diagonal matrix is the sum of the volumes of its blocks. -/
  fromBlocks_eq : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} a a', vol (fromBlocks v 0 0 v') (Sum.elim a a') = vol v a + vol v' a'

/-- A log volume is applied as its function `vol` of a matrix and the labels of its columns. -/
instance : CoeFun (LogVolume R T) fun _ =>
    ∀ ⦃κ ι : Type⦄ [Fintype κ] [Fintype ι], Matrix κ ι R → (ι → T) → ℝ := ⟨LogVolume.vol⟩

/-- The number `vol [k; p] - vol k`, for a formula with equations `k = w.eqn` and output matrix
`p = w.out`, where `[k; p] = w.rows` is `k` stacked on `p`. It imitates the log volume (minus the
logarithm of the covolume) of a lattice. Let `X = ∏ j, U (a j)` be the product of the lattices named
by the labels, and let `vol v` be the log volume of the image `v X`. The projection `[k; p] X → k X`
has kernel `p (X ∩ ker k)`, the lattice that the formula names, and log volumes add in exact
sequences. So the difference is the log volume of `p (X ∩ ker k)`. -/
def PPFormula.logVolume (vol : LogVolume R T) [Fintype ι] (w : PPFormula R T ι) : ℝ :=
  vol w.rows w.label - vol w.eqn w.label

namespace LogVolume

variable [Fintype ι] [Fintype κ] (vol : LogVolume R T)

/-- Let `θ` respect the labels. If `v θ` and `v'` are surjective with the same number of rows and
`v'` vanishes on the kernel of `v θ`, the volume of `v'` is at most that of `v`. -/
theorem vol_le_of_ker_mul_le_ker {κ' ι'} [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} (θ : Matrix ι ι' R) {a a'} (respects : θ.RespectsLabels a' a)
    (hv : (v * θ).mulVec.Surjective) (hv' : v'.mulVec.Surjective)
    (ker : ∀ x, v *ᵥ θ *ᵥ x = 0 → v' *ᵥ x = 0)
    (card : Fintype.card κ' = Fintype.card κ := by simp; ring) :
    vol v' a' ≤ vol v a := by
  -- Let `u` be a right inverse of `v θ`. Then `v θ` vanishes at `u v θ x - x`, hence so does `v'`;
  -- so `v'` comes from `v θ` by the row operation `v' u`.
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have factor : v' * u * v * θ = v' := ext_iff_mulVec.2 fun x => by
    have inverse (y) : v *ᵥ θ *ᵥ u *ᵥ y = y := by simpa using congr($hu *ᵥ y)
    simpa [mulVec_sub, sub_eq_zero, inverse] using ker (u *ᵥ v *ᵥ θ *ᵥ x - x)
  have onto : v.mulVec.Surjective := fun y => (hv y).imp' θ.mulVec (by simp)
  simpa only [factor] using vol.mul_mul_le (v' * u) θ respects card onto (by rwa [factor])

/-- Surjective matrices with the same labels, kernel and number of rows have the same volume. -/
theorem eq_of_ker {κ'} [Fintype κ'] {v : Matrix κ ι R} {v' : Matrix κ' ι R} (a)
    (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective) (ker : ∀ x, v *ᵥ x = 0 ↔ v' *ᵥ x = 0)
    (card : Fintype.card κ = Fintype.card κ' := by simp; ring) : vol v a = vol v' a := by
  classical
  exact (vol.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv (by simp [ker]) card).antisymm
    (vol.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv' (by simp [ker]) card.symm)

/-- A matrix without rows has the volume zero. -/
theorem of_isEmpty {_ : Fintype μ} [IsEmpty μ] (v : Matrix μ ι R) (a) : vol v a = 0 := by
  -- All such matrices have the same volume, and it is additive.
  have same : vol (fromBlocks v 0 0 v) (Sum.elim a a) = vol v a := by
    -- Compare both ways by `θ = 0`. Without rows, all maps are onto and vanish on all vectors.
    apply le_antisymm <;> exact vol.vol_le_of_ker_mul_le_ker (θ := 0)
      (respects := by simp [RespectsLabels]) (Function.surjective_to_subsingleton _)
      (Function.surjective_to_subsingleton _) (ker := by simp [funext_iff]) (card := by simp)
  have double : vol (fromBlocks v 0 0 v) (Sum.elim a a) = vol v a + vol v a := vol.fromBlocks_eq a a
  linarith

/-- The log volume of a formula without equations is the volume of its output matrix. -/
theorem logVolume_of_isEmpty (w : PPFormula R T ι) [IsEmpty w.Eqn] :
    w.logVolume vol = vol w.out w.label := by
  rw [logVolume, vol.of_isEmpty w.eqn, sub_zero]
  exact vol.eq_of_ker _ w.onto (Sum.inr_injective.surjective_comp_right.comp w.onto)
    (by simp [funext_iff]) (by simp)

/-- **The log volume is monotone.** If the identity matrix maps the formula `w` to the formula `w'`,
the log volume of `w` is at most that of `w'`. -/
theorem logVolume_le_logVolume_of_one_mem_hom [DecidableEq ι] {w w' : PPFormula R T ι}
    (le : 1 ∈ w.hom w') : w.logVolume vol ≤ w'.logVolume vol := by
  -- Let `k`, `k'` be the equations and `p`, `p'` the outputs. The block triangular matrix
  -- `[[k, 0], [p, p'], [0, k']]` comes from `diag(k, [k'; p'])` by adding the columns of `w'`,
  -- combined by the substitution `θ`, to those of `w`, and by row operations.
  classical
  obtain ⟨θ, hθ, solves⟩ := le
  let labels := Sum.elim w.label w'.label
  let triangular := fromBlocks w.rows (fromRows 0 w'.out) 0 w'.eqn
  let diagonal := fromBlocks w.eqn 0 0 w'.rows
  let Q : Matrix (w.Var ⊕ w'.Var) (w.Var ⊕ w'.Var) R := fromBlocks 1 0 θ 1
  have respects : Q.RespectsLabels labels labels := by
    simpa +contextual [Q, labels, RespectsLabels, Matrix.one_apply] using hθ
  have onto : (diagonal * Q).mulVec.Surjective := by
    simpa only [Function.comp_def, mulVec_mulVec] using
      (mulVec_surjective_fromBlocks_zero₂₁ surjective_eqn w'.onto).comp
        (mulVec_surjective_iff_isUnit.2 (by simp [Q] : IsUnit Q))
  -- If `k x = 0`, then `k' θ x = 0` and `p' θ x = p x`. So if `[k'; p']` vanishes at `θ x + x'`,
  -- then `k' x' = 0` and `p x + p' x' = 0`.
  have ker : ∀ x, diagonal *ᵥ Q *ᵥ x = 0 → triangular *ᵥ x = 0 := by
    simp +contextual [diagonal, Q, triangular, mulVec_add, solves, ← Sum.elim_add_add]
  refine sub_le_sub_iff.2 ?_
  calc vol w.rows w.label + vol w'.eqn w'.label ≤ vol triangular labels :=
        vol.add_le _ _ _ w.onto surjective_eqn
    _ ≤ vol diagonal labels := vol.vol_le_of_ker_mul_le_ker Q respects onto
      (mulVec_surjective_fromBlocks_zero₂₁ w.onto surjective_eqn) ker
    _ = vol w'.rows w'.label + vol w.eqn w.label := (vol.fromBlocks_eq ..).trans (add_comm ..)

/-- **The modular law.** The log volumes of the formulas for `t A + B` and `A ∩ t⁻¹ B` add up to the
sum of the log volumes of the formulas `w = (k, p)`, `w' = (k', p')` for `A`, `B`. The first has
equations `diag(k, k')` and output `(t p, p')`. The second has all these rows as equations and
output `(p, 0)`; together its rows have the kernel of `diag([k; p], [k'; p'])`. -/
theorem logVolume_mapSup_add_logVolume_infComap (w : PPFormula R T ι) (t : Matrix κ ι R)
    (w' : PPFormula R T κ) : (w.mapSup t w').logVolume vol + (w.infComap t w').logVolume vol =
      w.logVolume vol + w'.logVolume vol := by
  -- The rows of the relative image are the equations of the relative preimage, so the volumes
  -- telescope.
  have same_rows (a) : vol (w.infComap t w').rows a = vol (fromBlocks w.rows 0 0 w'.rows) a :=
    vol.eq_of_ker a (onto _) (mulVec_surjective_fromBlocks_zero₂₁ w.onto w'.onto)
      (by simp +contextual [fromCols_mulVec, and_comm, iff_def])
  simp only [logVolume, same_rows, vol.fromBlocks_eq]
  ring

variable [Nonempty T]

/-- **The premodule of a log volume.** A `Premodule` is a system of formal submodules of the powers
of a module not yet constructed: it has operations `t A + B` and `A ∩ t⁻¹ B`, a relation "`t` maps
`A` into `B`", and a monotone real `val` that satisfies the modular law. Here the objects are the
formulas, `t` maps one into another if it comes from a substitution of variables (`PPFormula.hom`),
and `val` is the log volume. -/
abbrev premodule : Premodule R where
  Obj ι _ := PPFormula R T ι
  hom := hom
  mapSup w t w' := w.mapSup t w'
  infComap w t w' := w.infComap t w'
  val := logVolume vol
  nonempty ι _ := by classical exact ⟨box (Classical.arbitrary _)⟩
  one_mem _ := by classical exact ⟨1, .one fun _ => le_rfl, by simp⟩
  mul_mem := mul_mem_hom
  mem_mapSup := mem_mapSup_hom
  mem_infComap := mem_hom_infComap
  val_mono := vol.logVolume_le_logVolume_of_one_mem_hom
  modular := vol.logVolume_mapSup_add_logVolume_infComap

/-! ### Lattices for a log volume -/

open Premodule (toSub mem_toSub_hom toSub_mapSup toSub_infComap val_toSub)

/- Below, `φ w` is the subspace of the completion that the formula `w` names. -/
local notation "φ" => toSub (premodule vol)

/-- The subspace `U a` that plays the lattice with the label `a`, in the completion of the formulas:
the image of the formula with one variable, labelled `a`, no equation and the output matrix `1`. -/
noncomputable def lattice (a : T) : vol.premodule.completion.Sub Unit := φ (box fun _ => a)

/-- A matrix that respects the labels is a substitution, so it maps boxes into boxes. -/
theorem mem_toSub_box_hom [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {a b}
    (ht : t.RespectsLabels a b) : t ∈ (φ (box a)).hom (φ (box b)) :=
  mem_toSub_hom ⟨t, ht, by simp⟩

/-- The lattice `U a` grows with the label `a`. -/
theorem lattice_mono : Monotone vol.lattice := fun _ _ le =>
  Sub.one_mem_hom_iff_le.1 (vol.mem_toSub_box_hom (.one fun _ => le))

variable [DecidableEq κ] (b : κ → T)

/-- The formula for a box with labels `b j` goes to the box `∏ j, U (b j)`. -/
theorem toSub_box : φ (box b) = Sub.box fun j => vol.lattice (b j) :=
  -- The inclusions of the sides and the projections to the sides respect the labels.
  Sub.eq_pi_iff.2 fun j =>
    ⟨vol.mem_toSub_box_hom fun k _ => RespectsLabels.one le_rfl k j,
      vol.mem_toSub_box_hom (by simp +contextual [RespectsLabels, selectionMatrix])⟩

/-- The value of the box `∏ j, U (b j)` is the volume of the identity matrix. -/
theorem val_box : val (Sub.box fun j => vol.lattice (b j)) = vol (1 : Matrix κ κ R) b := by
  rw [← toSub_box, val_toSub]
  exact vol.logVolume_of_isEmpty (box b)

/-- **Log volumes of matrices come from lattices.** The value of `v (∏ U (a i)) + ∏ U (b j)` is the
volume of the matrix `[v | 1]`, the columns of `v` followed by those of the identity, with the
labels `a`, `b`. The second term makes the matrix surjective and the sum a subspace, as `0` need not
be one. -/
theorem val_mapSup_box (v : Matrix κ ι R) (a : ι → T) :
    val ((Sub.box fun i => vol.lattice (a i)).mapSup v (.box fun j => vol.lattice (b j))) =
      vol (v.fromCols 1) (Sum.elim a b) := by
  -- This is the image of a formula without equations.
  classical
  rw [← toSub_box, ← toSub_box, ← toSub_mapSup, val_toSub]
  simpa using! vol.logVolume_of_isEmpty ((box a).mapSup v (box b))

/-- **Symmetries of the volume act on the lattices.** Let a monoid `G` act on the labels. Suppose
that moving all labels of a surjective matrix with `n` rows by `g` raises its volume by `n d(g)`.
Then `G` acts on the completion of the formulas, with `g (U a) = U (g a)`. For `U a = p ^ (-a) ℤ_p`,
lowering all labels by `s` is multiplication by `p ^ s`, with `d = -s`. In step 3 a label is a
profile with a real number, its shift, and lowering the shifts gives the action of `π ^ s`. -/
theorem exists_action {G : Type} [Monoid G] [MulAction G T] (d : G → ℝ)
    (invariant : ∀ (g : G) {κ ι} [Fintype κ] [Fintype ι] {v : Matrix κ ι R}, v.mulVec.Surjective →
      ∀ a, vol v ((g • ·) ∘ a) = vol v a + Fintype.card κ * d g) :
    ∃ c : G →* Hom _ _, ∀ g a, (c g).app (vol.lattice a) = vol.lattice (g • a) := by
  -- Relabelling formulas by `g` changes log volumes by a constant and commutes with preimages, so
  -- by the extension theorem a map `r g` takes each `φ w` to `ψ g w`, the relabelled formula.
  classical
  let ψ (g : G) {ι : Type} [Fintype ι] (w : PPFormula R T ι) := φ (w.relabel (g • ·))
  have shift (g) {ι : Type} [Fintype ι] (w : PPFormula R T ι) :
      val (ψ g w) = val (φ w) + Fintype.card ι * d g := by
    rw [val_toSub, val_toSub]
    show vol w.rows ((g • ·) ∘ w.label) - vol w.eqn ((g • ·) ∘ w.label) = w.logVolume vol + _
    rw [invariant g w.onto, invariant g surjective_eqn, logVolume, Fintype.card_sum,
      Nat.cast_add]
    ring
  have commutes (g) {ι κ : Type} [Fintype ι] [Fintype κ] (w : PPFormula R T ι) (t w') :
      ψ g (w.infComap (κ := κ) t w') = (ψ g w).infComap t (ψ g w') := by
    simp only [ψ, ← toSub_infComap, relabel, Sum.comp_elim]
  have dense (ι) [Fintype ι] := vol.premodule.denseRange_toSub ι
  choose r exact agree using fun g => exists_extension_of_denseRange (ψ := ψ g) (.id R) dense
    (fun _ _ _ => toSub_infComap ..) (commutes g) (by simp [shift])
  -- Maps that agree on the dense range of `φ` are equal, and relabelling is an action.
  let M := vol.premodule.completion
  have ext {c c' : M.Hom M} (eq : ∀ ι [Fintype ι] w, c.app (φ w : M.Sub ι) = c'.app (φ w)) :
      c = c' :=
    Hom.ext fun ι _ S => (dense ι).induction_on S (isClosed_eq (by fun_prop) (by fun_prop)) (eq ι)
  let c : G →* M.Hom M :=
    { toFun g := ⟨r g, exact g⟩
      map_one' := ext fun _ _ w => by simpa only [ψ, one_smul] using! agree 1 w
      map_mul' g g' := ext fun _ _ w => by
        simp only [Hom.mul_app, agree, ψ, mul_smul]
        rfl }
  exact ⟨c, fun g a => agree g _⟩

end LogVolume

end ValuedModule

end

/- Original module New.Model.Gaussian.Profile.Frame -/
@[expose] public section

/-!
# Labels and their linear coordinates

This file belongs to step 3 of the overview (Gaussian model). It only sets up coordinates, so that
ranks and log volumes of matrices with labelled rows and columns can be called convex in the labels.
A profile `x = g • ofCoeffs ξ` (`Profile.Basic`), for a local permutation `g` of the sample space
and finitely supported real coefficients `ξ`, names a centred Gaussian variable `X` of variance
`siteVariance ξ`. A *label* (`Label`) is a pair `(x, β)` with `β` real; it names `X + β`. The number
`β` is its *shift*, a log weight. A symmetry or local permutation moves only the profile,
`g • (x, β) = (g • x, β)`, while `c ≥ 0` scales both, `c • (x, β) = (c • x, c β)`. A real `c` raises
the shift, `c +ᵥ (x, β) = (x, β + c)`.

Profiles form no vector space, but those with one `g` are parametrised by the vector space of the
`ξ`, like filtrations split by one basis. The map `frame g` sends the coordinates
`(ξ, β) : (Site →₀ ℝ) × ℝ` to their label, and the *frame* of `g` is its image. A function of a
family of labels is *convex in the labels* if it is convex in the coordinates, for each choice of
one `g` for each member (`frames`). Every label lies in a frame (`exists_frame`), and a rotation
maps a frame linearly to a frame (`exists_map_rotate_frame`). Also defined: the Laplace transform
`laplace (ξ, β) = E exp (X + β)`. Read by `Rank.MatrixLayout`, `Rank.Defs` and `LogVolume.Basic`.
-/

open Discrete Discrete.PartitionProfile
open scoped NNReal

noncomputable section

namespace Gaussian

/-- A label `(x, β)`, for a row or column of a matrix: a profile `x` and a real shift `β`. It names
the Gaussian variable `X + β`, where `X` is the centred variable of `x`. Example: `(0, β)` names the
constant `β`. -/
abbrev Label : Type := PartitionProfile × ℝ

/-- Symmetries act on the profile of a label: `φ (x, β) = (φ x, β)`. -/
instance : MulAction Symmetry Label where
  smul φ p := (φ • p.1, p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul φ φ' p := Prod.ext (mul_smul φ φ' p.1) rfl

@[simp] theorem Label.smul_mk (φ : Symmetry) (x : PartitionProfile) (β : ℝ) :
    φ • (x, β) = (φ • x, β) := rfl

/-- Symmetries commute with dilations of labels. -/
instance : SMulCommClass Symmetry ℝ≥0 Label where
  smul_comm φ t p := Prod.ext (smul_comm φ t p.1) rfl

/-- A real number raises the shift of a label: `c +ᵥ (x, β) = (x, β + c)`. -/
instance : AddAction ℝ Label where
  vadd c p := (p.1, p.2 + c)
  zero_vadd p := Prod.ext rfl (add_zero _)
  add_vadd c c' p := Prod.ext rfl (show p.2 + (c + c') = p.2 + c' + c by ring)

theorem Label.vadd_def (c : ℝ) (p : Label) : c +ᵥ p = (p.1, p.2 + c) := rfl

/-- Linear coordinates for labels. For a local permutation `g`, `frame g` maps the real vector space
of pairs `(ξ, β)` to labels, by `(g • ofCoeffs ξ, β)`. It imitates the map that takes real weights
to the filtration with these jumps at the vectors of a fixed basis. Example: the coefficient `2` at
a site `m` and the coefficient `2` at a site `n` give two labels of the frame of `1`, and their
midpoint has the coefficient `1` at both sites, as `X m + X n` is the midpoint of `2 X m` and
`2 X n`.

The label determines `β` and the `ξ n` at sites with at least two symbols, once `g` is fixed. It
does not determine `g`: a permutation of the symbols at one site fixes every `ofCoeffs ξ`. Two
labels need not lie in one frame. For bits `a`, `b`, `c` at three sites take two profiles; at the
levels in `(0, 1]` one knows just `a`, the other just the majority of `a`, `b`, `c`. In one frame
these two bits would give the same partition or be independent, but they agree with probability
`3 / 4`. -/
def frame (g : LocalPerm) (a : (Site →₀ ℝ) × ℝ) : Label := (g • ofCoeffs a.1, a.2)

/-- Every label has coordinates for some local permutation `g`. -/
theorem exists_frame (p : Label) : ∃ g a, frame g a = p :=
  p.1.exists_eq.imp fun _ ⟨ξ, eq⟩ => ⟨(ξ, p.2), Prod.ext eq rfl⟩

/-- The family of labels `frame (g i) (a i)`: each index has its own local permutation,
coefficients and shift. A function `f` of families of labels is called convex in the labels if
`a ↦ f (frames g a)` is convex for each fixed `g`. -/
@[simp] def frames {ι : Type} (g : ι → LocalPerm) (a : ι → (Site →₀ ℝ) × ℝ) (i : ι) : Label :=
  frame (g i) (a i)

theorem exists_frames {ι : Type} (p : ι → Label) : ∃ g a, frames g a = p := by
  simpa only [funext_iff, Classical.skolem] using! (exists_frame <| p ·)

theorem frame_smul (g) (c : ℝ≥0) (a) : frame g (c • a) = c • frame g a := by
  simp [frame, nnreal_smul_smul_ofCoeffs]

theorem frames_smul {ι : Type} (g) (c : ℝ≥0) (a : ι → _) : frames g (c • a) = c • frames g a :=
  funext fun _ => frame_smul ..

@[simp] theorem frame_zero (g) (β : ℝ) : frame g (0, β) = (0, β) := by
  simp [frame, ofCoeffs_zero, PartitionProfile.smul_zero]

@[simp] theorem frame_origin (g) : frame g 0 = 0 := frame_zero g 0

@[simp] theorem frames_zero {ι : Type} (g : ι → _) : frames g 0 = 0 :=
  funext fun _ => frame_origin _

/-- For each `g` there is a `k` such that all rotations `x ↦ c₀ x ⊕ c₁ x` take the frame of
`g` to that of `k`, by the linear map `rotateCoeffs c` of the coefficients. -/
theorem exists_map_rotate_frame (g) : ∃ k, ∀ c a,
    Symmetry.rotation c • frame g a = frame k ((rotateCoeffs c).prodMap .id a) :=
  (exists_smul_rotate g).imp fun _ hk _ _ =>
    Prod.ext ((hk ..).symm.trans (congrArg _ (rotate_ofCoeffs ..))) rfl

/-- The Laplace transform `E exp (X + β) = exp (β + siteVariance ξ / 2)` for `a = (ξ, β)` and the
centred Gaussian variable `X` that `ξ` names. In `Rank.Defs` a column with the label
`frame g (ξ, β)` counts with the weight `exp (β + X)`, and a row with the label `frame g (η, d)`
with the weight `exp (d - Y)`. So the `1 × 1` matrix `1` has the rank
`E exp (X - Y + β + d) = laplace (ξ - η, β + d)` (`GaussianRank.rank_frame_one`). -/
def laplace (a : (Site →₀ ℝ) × ℝ) : ℝ := Real.exp (a.2 + siteVariance a.1 / 2)

@[simp] theorem laplace_zero (β : ℝ) : laplace (0, β) = Real.exp β := by
    simp [laplace, siteVariance]

open Filter Topology in
/-- The sum of the numbers `laplace (t • a j)` has at `t = 0` the right-hand slope `∑ βⱼ`, the sum
of the shifts: the variances enter only to the second order. -/
theorem tendsto_slope_sum_laplace {ι : Type} [Fintype ι] (a : ι → (Site →₀ ℝ) × ℝ) :
    Tendsto (fun t : ℝ => (∑ j, laplace (t • a j) - Fintype.card ι) / t) (𝓝[>] 0)
      (𝓝 (∑ j, (a j).2)) := by
  have deriv (j) : HasDerivAt (fun t : ℝ => laplace (t • a j)) (a j).2 0 := by
    simpa [laplace, mul_div_assoc] using ((hasDerivAt_mul_const (a j).2).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (siteVariance (a j).1 / 2))).exp
  simpa [inv_mul_eq_div, Prod.zero_eq_mk] using
    (HasDerivAt.fun_sum (u := .univ) fun j _ => deriv j).tendsto_slope_zero_right

end Gaussian

end
end

/- Original module New.Model.Gaussian.LogVolume.Basic -/
@[expose] public section

/-!
# Convex and Gaussian log volumes

This file belongs to step 3, the Gaussian model, and defines its central notion: a *log volume*
(`ConvexLogVolume`, which extends the `LogVolume` of `RankModule.LogVolume`) of matrices whose
columns are labelled by Gaussian variables, an abstract log
determinant. In the folder `LogVolume` read this file, then `Convexity` (a lemma on ordered sets),
then `Realization`, the main file, which finds lattices for a log volume. The folder `Rank` produces
log volumes as slopes of ranks, and `Model` turns a log volume into a Gaussian model.

Let `O` be a commutative ring. A *label* `(x, β)` is a profile (`PartitionProfile`), which plays a
centred Gaussian variable `X`, with a real *shift* `β`; it names `X + β`. `ConvexLogVolume` lists
the rules, and `GaussianLogVolume` adds homogeneity and the bounds that make `X` neither too large
nor zero.

The letters of the following picture occur in no statement. Let `O` map to a valuation ring `R`
whose fraction field `L` has an element `π ^ s` of valuation `s` for each real `s`, and let
`o = R ^ N` be the base lattice in `L ^ N`. For a basis `eₖ` of `o` give the lattice spanned by the
`π ^ (-aₖ) eₖ` the log volume `(∑ aₖ) / N`, the mean of a variable with the values `aₖ`. A profile
`x` names such a lattice `U(x)` of log volume `0`, in a basis that depends on `x`, and `U(0) = o`. A
surjective matrix with `ρ` rows and columns `vᵢ` labelled `(xᵢ, βᵢ)` names the lattice
`∑ vᵢ π ^ (-βᵢ) U(xᵢ)` in `(L ^ N) ^ ρ`, and is given its log volume. Example: the row `(1 1)` with
the labels `(x, β)`, `(0, r)` names the span of the `π ^ (-max (aₖ + β) r) eₖ`, of log volume
`E max (X + β, r)`. So sums of lattices imitate maxima of variables. `Realization` makes the picture
exact for the matrices `[v | 1]`, with abstract lattices. So a log volume is a number attached to a
lattice, or to a labelled matrix that names it.
-/

open Matrix Finset ValuedModule Discrete
open scoped NNReal

noncomputable section

namespace Gaussian

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]

/-! ### The order on labels, and two special values -/

/-- Profiles are compared only for equality, as no inclusion between the lattices `U(x)` of
different profiles is claimed. So in the product order a label is below another if the profiles
agree and its shift is at most the other. -/
instance : Preorder PartitionProfile where
  le := Eq
  le_refl := .refl
  le_trans _ _ _ := .trans

/-- The bordered matrix `[v | 1]`: the columns of `v` followed by those of the identity. It is
surjective for every `v` and describes a sum `v A + B`. -/
abbrev _root_.Matrix.bordered [DecidableEq ρ] (v : Matrix ρ κ O) : Matrix ρ (κ ⊕ ρ) O :=
  v.fromCols 1

/-- The matrix `[v | 1]` is surjective. -/
theorem _root_.Matrix.bordered_mulVec_surjective [DecidableEq ρ] (v : Matrix ρ κ O) :
    v.bordered.mulVec.Surjective :=
  fun y => ⟨Sum.elim 0 y, by simp⟩

variable (f : LogVolume O Label)

/-- The *pair log volume*: the value of `f` on the row `(1 1)` whose two columns carry the labels
`p = (x, β)` and `(0, r)`. It stands for the log volume of `π ^ (-β) U(x) + π ^ (-r) o`, and for
`E max (X + β, r)`, as the head of the file works out. The tail bounds of `GaussianLogVolume` are
stated with it. -/
def _root_.ValuedModule.LogVolume.pairLogVolume (p : Label) (r : ℝ) : ℝ :=
  f (1 : Matrix Unit Unit O).bordered (Sum.elim (fun _ => p) fun _ => (0, r))

/-- The log volume `f` treats the scalar `a` as having valuation at least `e`: the row `(a 1)` with
the labels `(0, 0)`, `(0, -e)` has the same value as its second column alone, which is `-e` for a
convex log volume. In the picture of the head the lattices `a o + π ^ e o` and `π ^ e o` have the
same log volume, so `a o ≤ π ^ e o` (`ConvexLogVolume.smul_mem_hom`). This ties the local log volume
at a prime `𝔭` to the valuation: in `LocalLogVolumeFamily` it holds for `a ∈ 𝔭 ^ e`. -/
def _root_.ValuedModule.LogVolume.HasOrderGE (a : O) (e : ℝ) : Prop :=
  f (a • 1 : Matrix Unit Unit O).bordered (Sum.elim 0 fun _ => (0, -e)) =
    f (1 : Matrix Unit Unit O) fun _ => (0, -e)

/-! ### Convex and Gaussian log volumes -/

variable (O) in
/-- **Convex log volume.** A real function `J = vol` of matrices over `O` with a label `(xᵢ, βᵢ)` on
each column `vᵢ`; it imitates the log volume of `∑ vᵢ π ^ (-βᵢ) U(xᵢ)`. It has the three rules of
`LogVolume`, in which `v`, `v'` are surjective:
* `J (l v θ) p' ≤ J v p` if `l v θ` is surjective with as many rows as `v`, and `θ k i ≠ 0` only if
  `p' i ≤ p k` (the same profile, and at most the shift);
* `J v p + J v' p' ≤ J [[v, u], [0, v']] (p, p')` for every block `u`;
* equality holds in the second rule for `u = 0`, for all `v`, `v'`.

It is also the sum of the shifts on identity matrices and, on surjective matrices, convex in the
labels and invariant under the symmetries of profiles. Example, all `U(x) = o`: for surjective `v`
the maximum of `∑ i ∈ I, βᵢ - ord (det v_I)` over the sets `I` of columns that form a square matrix
`v_I` with as many rows as `v` and nonzero determinant, for the valuation `ord` of `R` in the head
of the file. -/
structure ConvexLogVolume extends LogVolume O Label where
  /-- On the identity matrix, which describes a product of the lattices, the log volume is the sum
  of the shifts. -/
  one : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Label),
    vol (1 : Matrix ι ι O) p = ∑ i, (p i).2
  /-- Moving all profiles by one symmetry does not change the value on a surjective matrix. The
  symmetries are generated by the local permutations of the sample space (`LocalPerm`) and the
  rotations `X ↦ a X + b X'`, with `X'` an independent copy, `a, b ≥ 0` and `a ^ 2 + b ^ 2 = 1`. -/
  invariant : ∀ (g : PartitionProfile.Symmetry) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O}, v.mulVec.Surjective → ∀ p, vol v (g • p) = vol v p
  /-- The value on a surjective matrix is convex in the coefficients and shifts of the columns. Here
  `frames g` gives column `i` the label `(g i • ofCoeffs ξ, β)` with the coordinates `(ξ, β)`, where
  `ofCoeffs ξ` is the profile with the real coefficients `ξ` and `g i` is a fixed permutation of the
  patterns on finitely many sites (`LocalPerm`). -/
  convexOn : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ g : κ → LocalPerm, ConvexOn ℝ .univ (vol v <| frames g ·)

/-- Raising all shifts by `c` adds `c` for each row of a surjective matrix, as multiplying a lattice
by `π ^ (-c)` adds `c` times its rank to the log volume. -/
theorem ConvexLogVolume.raise (J : ConvexLogVolume O) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p) (c : ℝ) : J.vol v (c +ᵥ p) = J.vol v p + Fintype.card ρ * c := by
  -- In coordinates the log volume is a convex function `f`. On the line of the constant labels
  -- `(0, t c)` it is at most the log volume of the identity matrix, which is linear in `t`.
  classical
  obtain ⟨g, a, rfl⟩ := exists_frames p
  let f (a) := J.vol v (frames g a)
  let e : κ → (Site →₀ ℝ) × ℝ := fun _ => (0, c)
  have line (t : ℝ) := calc f (t • e)
    _ = J.vol v fun _ => (0, t * c) := by simp [f, e, frames.eq_unfold]
    _ ≤ J.vol (1 : Matrix ρ ρ O) fun _ => (0, t * c) :=
        J.vol_le_of_ker_mul_le_ker v .const (by simpa) hv (by simp) rfl
    _ = t * (Fintype.card ρ * c) := by simp [J.one, mul_left_comm]
  have parallel : f (a + e) = f a + Fintype.card ρ * c :=
    (J.convexOn hv g).apply_add_eq_of_le_on_line line a
  simpa [f, e, frames.eq_unfold, frame] using! parallel

variable (O) in
/-- **Gaussian log volume.** A convex log volume that is homogeneous, and for which the variable `X`
of the profile with coefficients `ξ` has about the size of a Gaussian variable of the variance
`siteVariance ξ = ∑ ξₙ ^ 2 log qₙ`. Over a field such a log volume has a Gaussian model
(`GaussianLogVolume.model`). -/
structure GaussianLogVolume extends ConvexLogVolume O where
  /-- Multiplying all profiles and shifts by `c > 0` multiplies the value on surjective matrices by
  `c`. In the picture this holds if `R` is a ring of series in `π` over the field `O`: all nonzero
  entries are units, and `π ↦ π ^ c` is a symmetry. It fails for the local log volume at a prime, as
  `βᵢ - ord (det v_I)` is not homogeneous in the `βᵢ`. -/
  homogeneous : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, vol v (c • p) = c * vol v p
  /-- A bound of Chernoff's type for the upper tail, `E max (X + β, 0) ≤ E exp (X + β)`: for
  `a = (ξ, β)` the right side is `laplace a = exp (β + siteVariance ξ / 2)`. -/
  pairLogVolume_zero_le : ∀ g a, toLogVolume.pairLogVolume (frame g a) 0 ≤ laplace a
  /-- Non-degeneracy, a lower bound for the lower tail: for the variance twelve,
  `exp (-5) ≤ E max (X + 1, 0) - E max (X + 1, -5)`. The difference is at most `5 P (X < -1)`, so
  `X` is not zero; this excludes the example with all `U(x) = o`. Its one use is
  `GaussianLogVolume.variance_le` (in `Model.OfLogVolume`): the squared norm of the filtration of
  `x` is at least a constant times the variance, so the model is not zero. The numerals are those
  that the laws of ranks give in `Rank.Tails`; they are not sharp. -/
  le_pairLogVolume_sub : ∀ g ξ, siteVariance ξ = 12 →
    letI M := toLogVolume.pairLogVolume (frame g (ξ, 1))
    Real.exp (-5) ≤ M 0 - M (-5)

end Gaussian

end
end

/- Original module New.Model.Gaussian.LogVolume.Realization -/
@[expose] public section

/-!
# The lattices of a convex log volume

This file, the main one of the folder `LogVolume` in step 3 (the Gaussian model), shows that a
function with the formal rules of a log volume of lattices is the log volume of lattices in an
axiomatic system. The subspaces of the Gaussian model (`Model.Steps`) and the lattices at the primes
(`Adelic.Lattices`) are limits of these lattices.

Let `f` be a convex log volume over a ring `O` (`ConvexLogVolume`; `LogVolume.Basic` has the rules
and the picture): a real function of matrices whose columns carry labels `(x, β)`, a profile and a
real shift. A `PlaceModule` is a system of abstract lattices with sums, intersections, images and
preimages under matrices over `O`, a strictly increasing modular log volume `val`, a base lattice
`o` that plays a valuation ring, and powers `π ^ s`, `s ∈ ℤ`, of a uniformiser. No place of a field
is involved, and `val` is not a valuation.

Main result (`placeModule`, `val_bordered`): some place module has lattices `U(x, β)`, with
`U(0, 0) = o` and `π U(x, β) = U(x, β - 1)`, such that `v (∏ U(pᵢ)) + ∏ U(qⱼ)` has the log volume
`f [v | 1] (p, q)`. Here `v` is any matrix over `O`, `[v | 1]` is `v` followed by the identity, and
`pᵢ`, `qⱼ` label the columns of the two blocks. Example: `U(0, β)` plays `π ^ (-β) o`, of log volume
`β`, and for `v = (1)` the sum `U(0, β) + U(0, γ)` has `max β γ`. The lattices come from
`RankModule.LogVolume`: expressions in generators `U(p)` get a value from `f`, and lattices are the
points of the completion (`premodule.completion`) for the distance `val (A + B) - val (A ∩ B)`.
Labels in one `frame` have lattices that behave like those diagonal in one basis
(`sup_inf_sup_le_of_mem_segment` and its dual).

Notation: `A.mapSup v B = v A + B`, `A.infComap v B = A ∩ v⁻¹ B`, `Sub.box U = ∏ U i`,
`(twist s).app A = π ^ s A`, `ball φ κ = π ^ φ o ^ κ`, `v.bordered = [v | 1]`, `v ∈ A.hom B` for
`v A ≤ B`, and `ψ.app A` for the image of `A` under a map `ψ` of systems of lattices.
-/

open ValuedModule Matrix PlaceModule MetricLattice Discrete PartitionProfile

noncomputable section

namespace Gaussian.ConvexLogVolume

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ] (f : ConvexLogVolume O)

/-! ### The system of lattices

In `labelAction_lattice` and `placeModule`, `f.lattice p` is `LogVolume.lattice`: the generator
`U(p)` in the completion, which has no base lattice or uniformiser yet. The definition `lattice`
below is the same element, seen in `placeModule`. -/

/-- Raising the shift of a label commutes with the symmetries of profiles. -/
local instance : SMulCommClass (Multiplicative ℝ) Symmetry Label := ⟨fun _ _ _ => rfl⟩

/-- A pair `(c, g)` of a real number and a symmetry of profiles moves the label `(x, β)` to
`(g x, β + c)`. The pairs `(-s, 1)`, `s ∈ ℤ`, will act on lattices as the powers `π ^ s`. -/
local instance : MulAction (Multiplicative ℝ × Symmetry) Label := .prodOfSMulCommClass ..

/-- Moving all labels of a surjective matrix by `(c, g)` raises the log volume by `c` for each
row. -/
theorem apply_smul (g : Multiplicative ℝ × Symmetry) {ρ κ} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O} (onto : v.mulVec.Surjective) (p) :
    f.vol v ((g • ·) ∘ p) = f.vol v p + Fintype.card ρ * g.1.toAdd := by
  rw [← f.invariant g.2 onto p, ← f.raise onto]
  rfl

/-- The pairs `(c, g)` of a real number and a symmetry of profiles act on the system of lattices
whose log volume is `f`. The pair takes the generator with the label `(x, β)` to that with the
label `(g x, β + c)` (`labelAction_lattice`). -/
def labelAction :
    Multiplicative ℝ × Symmetry →* f.premodule.completion.Hom f.premodule.completion :=
  (f.exists_action _ f.apply_smul).choose

/-- The pair `(c, g)` takes the lattice of `(x, β)` to that of `(g x, β + c)`. -/
theorem labelAction_lattice (c : ℝ) (g p) :
    (f.labelAction (.ofAdd c, g)).app (f.lattice p) = f.lattice (c +ᵥ g • p) :=
  (f.exists_action _ f.apply_smul).choose_spec (.ofAdd c, g) p

/-- **The system of lattices (`PlaceModule`) whose log volume is `f`.** It is the completion
of the expressions in one generator for each label `(x, β)`, a profile and a real shift
(`LogVolume.lattice`). The base lattice `o` has the label `(0, 0)`, and `π ^ s` is the action of the
pair `(-s, 1)` (`labelAction`), which lowers shifts by `s`. For the function `J` of step 3 picture
lattices over a ring of series in `π` over `K`, for `Δ 𝔭` lattices over a valuation ring above `𝔭`.
-/
def placeModule : PlaceModule O where
  toValuedModule := f.premodule.completion
  base := f.lattice (0, 0)
  twist := {
    toFun s := f.labelAction (.ofAdd (-s : ℝ), 1)
    map_zero_eq_one' := by simp [← Prod.one_eq_mk]
    map_add_eq_mul' s t := by simp [← map_mul, mul_comm] }
  twist_base_le := (f.labelAction_lattice (-(1 : ℤ)) 1 _).trans_le
    (f.lattice_mono ⟨one_smul .., by simp [Label.vadd_def]⟩)
  val_base_pow s ι _ := by
    classical
    let g := f.labelAction (.ofAdd (-s : ℝ), 1)
    calc val ((g.app (f.lattice (0, 0))).pow ι)
      _ = val (Sub.box (f.lattice ∘ fun _ : ι => (0, -s))) := by
          rw [labelAction_lattice, one_smul, Label.vadd_def, zero_add]
          rfl
      _ = _ := (f.val_box _).trans (by simp [f.one, mul_comm])

/-- The generator `U(x, β)` with the profile `x` and the shift `β`, as a lattice of `placeModule`.
It has the log volume `β` and grows with `β`; it plays `π ^ (-β) U(x, 0)`. -/
def lattice (p : Label) : f.placeModule.Sub Unit := f.toLogVolume.lattice p

/-- Multiplication by `π ^ s` lowers the shift of the label by `s`. -/
theorem twist_lattice (s : ℤ) (p) :
    (f.placeModule.twist s).app (f.lattice p) = f.lattice (p.1, p.2 - s) := by
  simpa [sub_eq_add_neg] using! f.labelAction_lattice (-s) 1 p

/-- The ball `π ^ φ o` is the lattice of the label `(0, -φ)`. -/
theorem ball_eq_lattice (φ : ℤ) : f.placeModule.ball φ Unit = f.lattice (0, -φ) := by
  simpa [ball, Sub.pow_unit] using! f.twist_lattice φ (0, 0)

/-- The symmetries of profiles act on the lattices; they fix `o` and commute with the `π ^ s`. -/
def action : Symmetry →* f.placeModule.symmetries :=
  (f.labelAction.comp (.inr ..)).codRestrict _ fun g =>
    ⟨by simpa using! f.labelAction_lattice 0 g (0, 0),
      fun s => ((MonoidHom.commute_inl_inr (.ofAdd (-s : ℝ)) g).map f.labelAction).symm⟩

/-- Symmetries act on the lattices of labels through the profiles: `g U(x, β) = U(g x, β)`. -/
theorem action_lattice (g p) : (f.action g).1.app (f.lattice p) = f.lattice (g • p) := by
  simpa using! f.labelAction_lattice 0 g p

/-- The log volume of `∏ U(xⱼ, βⱼ)` is `∑ βⱼ`. -/
theorem val_box (q : ρ → _) : val (Sub.box (f.lattice ∘ q)) = ∑ j, (q j).2 := by
  classical exact (f.toLogVolume.val_box q).trans (f.one q)

/-- **Realisation.** For every matrix `v` over `O`, the log volume of `v (∏ U(pᵢ)) + ∏ U(qⱼ)` is the
value of `f` on `[v | 1]` with the labels `p` on the columns of `v` and `q` on the unit columns. -/
theorem val_bordered [DecidableEq ρ] (v : Matrix ρ κ O) (p : κ → _) (q) :
    val ((Sub.box (f.lattice ∘ p)).mapSup v (.box (f.lattice ∘ q))) =
      f.vol v.bordered (Sum.elim p q) := f.val_mapSup_box q v p

/-- The lattice `U(x, β)` grows with the shift `β`. -/
theorem lattice_mono (x) : Monotone (f.lattice ⟨x, ·⟩) := fun _ _ le =>
  f.toLogVolume.lattice_mono ⟨rfl, le⟩

/-- The log volume of `U(p) + π ^ φ o` is `f.pairLogVolume p (-φ)`, the value of `f` on the row `(1
1)` with the labels `p`, `(0, -φ)`. -/
theorem val_lattice_sup_ball (p) (φ : ℤ) :
    val (f.lattice p ⊔ f.placeModule.ball φ Unit) = f.pairLogVolume p (-φ) := by
  simpa [f.ball_eq_lattice] using!
    f.val_bordered (1 : Matrix Unit Unit O) (fun _ => p) fun _ => (0, -φ)

/-- The log volume of `U(x, β)` is `β`. -/
theorem val_lattice (p) : val (f.lattice p) = p.2 := by
  simpa using f.val_box fun _ : Unit => p

/-- `U(x, β)` is continuous in `β`: it grows with `β` and has the log volume `β`, so the distance
from `U(x, β)` to `U(x, γ)` is `|β - γ|`. -/
theorem continuous_lattice (x) : Continuous (f.lattice ⟨x, ·⟩) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_eq, ← (f.lattice_mono x).map_inf, ← (f.lattice_mono x).map_sup, val_lattice]
  fun_prop

/-- The number of conditions that `vⱼ x ∈ U(qⱼ)` impose on `o ^ κ` is a value of `f`, less the
shifts. For `qⱼ = (0, -dⱼ)` these are the congruences `vⱼ x ≡ 0` modulo `π ^ dⱼ`. -/
theorem conditions_ball [DecidableEq ρ] (v : Matrix ρ κ O) (q) :
    (f.placeModule.ball 0 κ).conditions v (.box (f.lattice ∘ q)) =
      f.vol v.bordered (Sum.elim 0 q) - ∑ j, (q j).2 := by
  rw [Sub.conditions, val_box, ← f.val_bordered, ball_eq_box, ball_eq_lattice]
  simp [Function.comp_def, Prod.zero_eq_mk]

/-- Conditions on `X ∩ ∏ U(pᵢ)` are counted on `X`, by the chain rule: count the conditions
`xᵢ ∈ U(pᵢ)` and `vⱼ x ∈ U(qⱼ)` together, less the first ones alone. -/
theorem conditions_inf_box [DecidableEq κ] (X : f.placeModule.Sub κ) (v : Matrix ρ κ O) (p q) :
    (X ⊓ .box (f.lattice ∘ p)).conditions v (.box fun j => f.lattice (q j)) =
      X.conditions (fromRows 1 v) (.box (f.lattice ∘ Sum.elim p q)) -
        X.conditions 1 (.box (f.lattice ∘ p)) := by
  rw [Sub.box_sum (f.lattice ∘ Sum.elim p q), Sub.conditions_fromRows, Sub.infComap_one]
  exact (add_sub_cancel_left ..).symm

/-! ### The lattices of one frame

Fix a local permutation `g`. A point `a = (ξ, β)` of the vector space of coefficients and shifts has
the label `frame g a` and the lattice `U[a]`. Picture: `U[a]` is spanned by the `π ^ (-ℓᵢ(a)) eᵢ`,
for a basis `eᵢ` and linear forms `ℓᵢ`. -/

section Frame

variable (g : LocalPerm)

local notation "U[" a "]" => lattice f (frame g a)

/-- The log volume of `v (∏ U[pᵢ]) + ∏ U[qⱼ]` is convex in the points. Here they are chosen, by
maps `e`, `e'`, from four points `a`, as the next two lemmas need. -/
theorem convexOn_val_mapSup (v : Matrix ρ κ O) (e : κ → Fin 4) (e' : ρ → Fin 4) :
    ConvexOn ℝ .univ fun a => val ((Sub.box (f.lattice ∘ frame g ∘ a ∘ e)).mapSup v
      (.box (f.lattice ∘ frame g ∘ a ∘ e'))) := by
  classical
  simpa only [f.val_bordered, ← Sum.comp_elim] using!
    (f.convexOn v.bordered_mulVec_surjective fun _ => g).comp_linearMap
      (.funLeft _ _ (Sum.elim e e'))

/-- **Lattices along a segment.** Let `b`, `p`, `q`, `r` be pairs of coefficients and a shift, and
`U[a]` the lattice of the label `frame g a`, for the fixed local permutation `g`. If `r` lies on
the segment from `p` to `q`, then `(U[b] + U[p]) ∩ (U[b] + U[q]) ≤ U[b] + U[r]` for every `b`: the
lattice `U[r]` contains `U[p] ∩ U[q]`, also after `U[b]` is added to each of the three. -/
theorem sup_inf_sup_le_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    (U[b] ⊔ U[p]) ⊓ (U[b] ⊔ U[q]) ≤ U[b] ⊔ U[r] := by
  -- The log volume of `U[a]` is the shift, which is linear in `a`. So it is enough that the log
  -- volume of a sum of four lattices of the frame is convex in the four points.
  suffices convex : ConvexOn ℝ .univ fun a : Fin 4 → (Site →₀ ℝ) × ℝ =>
      val (U[a 0] ⊔ U[a 1] ⊔ (U[a 2] ⊔ U[a 3])) from
    sup_inf_sup_le_of_convexOn (h := .snd ..) (fun a => f.val_lattice (frame g a)) convex b mem
  -- The sum is `v P + U[a 0]`, for `P = U[a 1] × U[a 2] × U[a 3]` and the row `v = (1 1 1)`.
  let v : Matrix Unit (Fin 3) O := of 1
  let P (a : Fin 4 → _) := Sub.box (f.lattice ∘ frame g ∘ a ∘ .succ)
  have column (i) : replicateCol Unit (v · i) = 1 := Matrix.ext (by simp [v])
  have join (a) : U[a 0] ⊔ U[a 1] ⊔ (U[a 2] ⊔ U[a 3]) = (P a).mapSup v U[a 0] := by
    -- A lattice contains either side if and only if it contains the four `U[a i]`.
    refine eq_of_forall_ge_iff fun _ => ?_
    simp [P, Sub.mapSup_le_iff, Sub.mem_box_hom, column, Sub.one_mem_hom_iff_le,
      Fin.forall_fin_succ]
    tauto
  simpa only [join, P, Sub.box_unit] using! f.convexOn_val_mapSup g v .succ 0

/-- The dual of `sup_inf_sup_le_of_mem_segment`, for pairs `b`, `p`, `q`, `r` of coefficients and a
shift, with `U[a]` the lattice of the label `frame g a`. If `r` lies on the segment from `p` to
`q`, then `U[b] ∩ U[r] ≤ U[b] ∩ U[p] + U[b] ∩ U[q]` for every `b`: the lattice `U[r]` lies in
`U[p] + U[q]`, also after each of the three is intersected with `U[b]`. -/
theorem inf_le_inf_sup_inf_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    U[b] ⊓ U[r] ≤ U[b] ⊓ U[p] ⊔ U[b] ⊓ U[q] := by
  -- Dually, it is enough that the log volume of an intersection of four lattices of the frame is
  -- concave in the four points.
  suffices concave : ConcaveOn ℝ .univ fun a : Fin 4 → (Site →₀ ℝ) × ℝ =>
      val (U[a 0] ⊓ U[a 1] ⊓ (U[a 2] ⊓ U[a 3])) from
    inf_le_inf_sup_inf_of_concaveOn (h := .snd ..) (fun a => f.val_lattice (frame g a)) concave b
      mem
  -- The intersection is `U[a 0] ∩ v⁻¹ P`, for `P = U[a 1] × U[a 2] × U[a 3]` and the diagonal map
  -- `v x = (x, x, x)`.
  let v : Matrix (Fin 3) Unit O := selectionMatrix O default
  let P (a : Fin 4 → _) := Sub.box (f.lattice ∘ frame g ∘ a ∘ .succ)
  have meet (a) : U[a 0] ⊓ U[a 1] ⊓ (U[a 2] ⊓ U[a 3]) = U[a 0].infComap v (P a) :=
    Sub.ext fun x => by simpa [v, P, Fin.forall_fin_succ] using! and_assoc
  -- By the modular law its log volume is the sum of the four shifts less that of `v U[a 0] + P`.
  let shifts : (Fin 4 → (Site →₀ ℝ) × ℝ) →ₗ[ℝ] ℝ := ∑ i, .snd .. ∘ₗ .proj i
  have modular (a) : val (U[a 0].infComap v (P a)) = shifts a - val (U[a 0].mapSup v (P a)) := by
    simpa [shifts, P, f.val_box, f.val_lattice, Fin.sum_univ_succ] using!
      eq_sub_of_add_eq' (val_mapSup_add_val_infComap U[a 0] v (P a))
  have convex : ConvexOn ℝ .univ fun a => val (U[a 0].mapSup v (P a)) := by
    simpa only [Sub.box_unit] using! f.convexOn_val_mapSup g v 0 .succ
  -- A linear function less a convex one is concave.
  simpa only [meet, modular] using! (shifts.concaveOn convex_univ).sub convex

end Frame

/-- If `f` gives the scalar `a` an order at least `e` (`HasOrderGE`), multiplication by `a` maps `o`
into `π ^ e o`: adding the image does not raise the log volume, which is strictly increasing. -/
theorem smul_mem_hom {a} {e : ℕ} (order : f.HasOrderGE a e) :
    a • 1 ∈ (f.placeModule.ball 0 Unit).hom (f.placeModule.ball e Unit) := by
  refine (Sub.mapSup_le_iff.1 (eq_of_le_of_val_le (Sub.right_le_mapSup ..) ?_).ge).1
  simpa [f.one, ← f.val_bordered, f.ball_eq_lattice, f.val_lattice] using! order.le

end Gaussian.ConvexLogVolume

end
end

/- Original module New.Model.Gaussian.Model.Steps -/
@[expose] public section

/-!
# The steps of a convex log volume

This file belongs to step 3 of the overview (Gaussian model). It obtains subspaces, to serve as the
events `{X + β ≥ 0}`, as limits of the lattices of a log volume. A label `p = (x, β)` names `X + β`,
for the centred Gaussian variable `X` of the profile `x`. A convex log volume `J` on matrices over a
commutative ring `O` is, on the matrices that end with an identity block, the log volume `val` of
sums `∑ vᵢ U(pᵢ)` in an axiomatic system of lattices on which such matrices act
(`LogVolume.Realization`). The system has a base lattice `o`, like a valuation ring to which `O`
maps, and the powers `π ^ s` of a uniformiser.

Picture: `o` has a basis `eᵢ`, `X` takes the value `aᵢ` at `i`, and `U(t p)` is spanned by the
`π ^ (-t (aᵢ + β)) eᵢ` for `t ≥ 0`. Then `o ∩ U(t p) + π ^ n o` shrinks, as `t → ∞`, to
`V ∩ o + π ^ n o` for the span `V` of the `eᵢ` with `aᵢ + β ≥ 0`. In general there is no basis, and
convexity replaces it: an inclusion `A ≤ A'` is the equation `val (A + A') = val A'`, so convexity
of `J` in the labels forces inclusions (`LogVolume.Convexity`, `layer_mem_uIcc`).

Main results. The limits of `o ∩ U(t p) + π ^ n o`, the *step lattices*, behave like the
`V ∩ o + π ^ n o`, `n ∈ ℕ`, for a subspace `V` (`isRay_stepLattice`); this sequence is the *step*
`V(p)`. So "step" names a lattice (`stepLattice p n`), their sequence (`step p`), and, in
`Model.OfLogVolume`, the subspace `F(x)_(-β)` of the model; note the sign. In one frame
`V(p) ∩ V(q) ≤ V(p + q) ≤ V(p) + V(q)` (`step_add_mem_uIcc`). For congruences modulo at most
`π ^ n`, numbers of conditions on step lattices of depth `n` are limits of those on
`o ^ κ ∩ ∏ U(t pᵢ)` (`tendsto_conditions`), which are differences of values of `J`, up to shifts.
Read by `Model.OfLogVolume`, by `StepLattice` and `Hadamard` in `Adelic.Lattices`, and by
`Adelic.Main`.
-/

open ValuedModule RankModule PlaceModule MetricLattice Filter Topology Discrete
open scoped NNReal

noncomputable section

namespace Gaussian.ConvexLogVolume

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ] (J : ConvexLogVolume O)

local notation "U" => lattice J
local notation "B" => PlaceModule.ball (placeModule J)

/-! ### Notation

* `J.placeModule`: the system of lattices of `J`, and `J.action` the action of the symmetries on
  it. `J.placeModule.Sub ι`: the lattices of rank `ι`, a complete metric space for
  `val (A + A') - val (A ∩ A')`; limits are taken in it.
* `U p : J.placeModule.Sub Unit` is the lattice of the label `p`, and `B s ι` is the ball
  `π ^ s o ^ ι`, so that `U (0, -s) = B s Unit`.
* `layer s n A = o ∩ π ^ (-s) A + π ^ n o`, and `J.pairLogVolume p (-s) = val (U p + π ^ s o)`.
* `Sub.box A = ∏ Aᵢ`, `A.mapSup v D = v A + D`, and `(Sub.box V).map v = ∑ vᵢ Vᵢ` for the columns
  `vᵢ` of `v`.
* `J.placeModule.genericFibre`: the rank module whose subspaces are the rays, the sequences of
  lattices as in `isRay_stepLattice`.
* `Set.uIcc A A'`, in a lattice, is the set of all `S` with `A ⊓ A' ≤ S ≤ A ⊔ A'`. -/

/-! ### The step lattices -/

/-- The family of the lattices `o ∩ U(p) + π ^ n o`, `n ∈ ℕ`, where `U(p)` is the lattice of the
label `p` (`ConvexLogVolume.lattice`). These are the integral points of `U(p)`, read modulo `π ^ n`.
The step lattices are limits of such families, which are ordered, and converge, depth by depth. -/
def layers (p : Label) (n : ℕ) : J.placeModule.Sub Unit := layer 0 n (U p)

/-- The labels with the local permutation `g` have coordinates in a real vector space (`frame g`);
write `U[a]` for the lattice of its point `a`. If `c` lies on the segment from `a` to `b`, the
layer `o ∩ U[c] + π ^ n o` lies between the meet and the join of the layers for `a` and `b`. -/
theorem layer_mem_uIcc (g n) {a b c} (mem : c ∈ segment ℝ a b) :
    J.layers (frame g c) n ∈ Set.uIcc (J.layers (frame g a) n) (J.layers (frame g b) n) := by
  -- The balls `o` and `π ^ n o` are lattices of the frame.
  let W (a) := U (frame g a)
  have meet : (W a ⊔ B n Unit) ⊓ (W b ⊔ B n Unit) ≤ W c ⊔ B n Unit := by
    simpa only [frame_zero, ball_eq_lattice, Int.cast_natCast, sup_comm] using
      J.sup_inf_sup_le_of_mem_segment g (0, -n) mem
  have join : B 0 Unit ⊓ W c ≤ B 0 Unit ⊓ W a ⊔ B 0 Unit ⊓ W b := by
    simpa only [frame_zero, ball_eq_lattice, Int.cast_zero] using
      J.inf_le_inf_sup_inf_of_mem_segment g (0, -0) mem
  -- Cut `meet` down to `o`, by the modular law, and add `π ^ n o` to `join`.
  have modular (p) : J.layers p n = B 0 Unit ⊓ (U p ⊔ B n Unit) := by simp [layers, layer_eq]
  have sum (p) : J.layers p n = B 0 Unit ⊓ U p ⊔ B n Unit := by simp [layers, layer]
  constructor
  · simpa only [modular, ← inf_inf_distrib_left] using inf_le_inf_left _ meet
  · simpa only [sum, ← sup_sup_distrib_right] using sup_le_sup_right join _

/-- The layers of the label `0`, whose lattice is `o`, are `o`. -/
theorem layers_zero (n : ℕ) : J.layers 0 n = B 0 Unit := by
  simpa [J.ball_eq_lattice, Prod.zero_eq_mk] using!
    layer_ball (P := J.placeModule) (ι := Unit) 0 n 0

/-- The layers of `(x, β)` grow with the shift `β`. -/
theorem monotone_layers (x) : Monotone (J.layers ⟨x, ·⟩) :=
  fun _ _ le _ => (isLax_layer ..).monotone (J.lattice_mono x le)

/-- For each label `p` the layers of `t p` decrease as the real number `t ≥ 0` grows. -/
theorem antitone_layers (p) : Antitone fun t : ℝ≥0 => J.layers (t • p) := fun s t le n => by
  -- In a frame, the point `s a` lies between `0` and `t a`, and the layer for `0` is `o`, the
  -- largest one.
  obtain ⟨g, a, rfl⟩ := exists_frame p
  let V (a) := J.layers (frame g a) n
  suffices V (t • a) ≤ V (s • a) by simpa only [V, frame_smul]
  have mem : (s : ℝ) • a ∈ segment ℝ 0 ((t : ℝ) • a) := by
    rw [mem_segment_iff_sameRay, sub_zero, ← sub_smul]
    exact (SameRay.sameRay_nonneg_smul_left a s.2).nonneg_smul_right (sub_nonneg.2 le)
  have top : V 0 = B 0 Unit := by
    simpa only [V, Prod.zero_eq_mk, frame_zero] using J.layers_zero n
  calc V (t • a)
    _ ≤ V 0 ⊓ V (t • a) := le_inf ((layer_mem_Icc ..).2.trans top.ge) le_rfl
    _ ≤ V (s • a) := (J.layer_mem_uIcc g n mem).1

/-- The step lattices of `p = (x, β)`: that at the depth `n` is the limit of the layers
`o ∩ U(t p) + π ^ n o` as `t → ∞`. It stands for the integral points modulo `π ^ n` of the subspace
`{X + β ≥ 0}` (`step`). In the picture of the head it is spanned by `π ^ n o` and the `eᵢ` with
`aᵢ + β ≥ 0`. -/
def stepLattice (p : Label) : ℕ → J.placeModule.Sub Unit :=
  limUnder atTop fun t : ℝ≥0 => J.layers (t • p)

variable {n : ℕ}

/-- The layers of `t p` tend to the step lattices of `p` as `t → ∞`. -/
theorem tendsto_layers (p) :
    Tendsto (fun t : ℝ≥0 => J.layers (t • p)) atTop (𝓝 (J.stepLattice p)) :=
  tendsto_nhds_limUnder
    (exists_tendsto_of_mem_Icc (.inr (J.antitone_layers p)) fun _ _ => layer_mem_Icc ..)

/-- The step lattices do not change if the label is multiplied by `c > 0`. -/
theorem stepLattice_smul {c : ℝ≥0} (hc : c ≠ 0) (p) :
    J.stepLattice (c • p) = J.stepLattice p := Tendsto.limUnder_eq <| by
  simpa only [smul_smul, mul_comm c] using!
    (J.tendsto_layers p).comp (tendsto_id.const_mul_atTop hc.bot_lt)

/-- The step lattices of `p` lie in the layers of each `t p`. -/
theorem stepLattice_le (p) (t : ℝ≥0) : J.stepLattice p ≤ J.layers (t • p) :=
  (J.antitone_layers p).le_of_tendsto (J.tendsto_layers p) t

/-- Continuity from the right: a family of lattices that lies in the step lattices of `(x, β)` for
all `β > α` lies in those of `(x, α)`. -/
theorem le_stepLattice {S x α} (le : ∀ β > α, S ≤ J.stepLattice (x, β)) :
    S ≤ J.stepLattice (x, α) := by
  -- Each layer for `α` is the limit of the layers for `β > α`, which contain `S`.
  refine ge_of_tendsto' (J.tendsto_layers _) fun t n => ?_
  have lattice : Continuous fun β => U (t • (x, β)) :=
    (J.continuous_lattice (t • x)).comp (continuous_const_mul (t : ℝ))
  have limit : ContinuousWithinAt (fun β => J.layers (t • (x, β)) n) (Set.Ioi α) α :=
    ((continuous_layer 0 n).comp lattice).continuousWithinAt
  exact ge_of_tendsto limit
    (eventually_nhdsWithin_of_forall fun β lt => (le β lt).trans (J.stepLattice_le _ t) n)

/-- **Step lattices behave like half-spaces.** In one frame the step lattice of a sum of two labels
lies between the meet and the join of theirs, at each depth. This imitates
`{X ≥ 0} ∩ {Y ≥ 0} ⊆ {X + Y ≥ 0} ⊆ {X ≥ 0} ∪ {Y ≥ 0}`. -/
theorem stepLattice_add_mem_uIcc (g a b n) : J.stepLattice (frame g (a + b)) n ∈
    Set.uIcc (J.stepLattice (frame g a) n) (J.stepLattice (frame g b) n) := by
  -- The point `t (a + b) / 2` is the midpoint of `t a` and `t b`. So the layers obey the two
  -- inclusions, which pass to the limit.
  rw [← J.stepLattice_smul (c := 2⁻¹) (by simp) (frame g (a + b))]
  have between (t : ℝ≥0) : J.layers (t • (2⁻¹ : ℝ≥0) • frame g (a + b)) n ∈
      Set.uIcc (J.layers (t • frame g a) n) (J.layers (t • frame g b) n) := by
    simpa [← frame_smul, midpoint_eq_smul_add, smul_comm (t : ℝ), NNReal.smul_def] using
      J.layer_mem_uIcc g n (midpoint_mem_segment (t • a) (t • b))
  -- Meets and joins are continuous.
  have limit (p) := (J.tendsto_layers p).apply_nhds n
  constructor
  · exact le_of_tendsto_of_tendsto' ((limit _).inf_nhds (limit _)) (limit _) fun t => (between t).1
  · exact le_of_tendsto_of_tendsto' (limit _) ((limit _).sup_nhds (limit _)) fun t => (between t).2

/-- **The step lattices of a label form a ray** (`IsRay`). Write `Lₙ` for the one at the depth `n`.
Then `o ∩ π ^ (-s) L_(s + n + l) + π ^ n o = Lₙ` for all natural numbers `s`, `n`, `l`, as for
`Lₙ = V ∩ o + π ^ n o` with a subspace `V`. The case `s = 0` says that deeper lattices reduce to
`Lₙ` modulo `π ^ n`. The case `l = 0` says that the family is saturated: the points of `L_(s + n)`
that are divisible by `π ^ s` give `Lₙ` after division. -/
theorem isRay_stepLattice (p : Label) : IsRay (J.stepLattice p) := fun (s, l) => by
  obtain ⟨x, α⟩ := p
  let V (β) := J.stepLattice (x, β)
  have step (β) : Tendsto (fun t : ℝ≥0 => J.layers (t • x, t * β)) atTop (𝓝 (V β)) :=
    J.tendsto_layers (x, β)
  -- Dividing by `π ^ s` raises shifts by `s`. So the shifted family is a limit of layers as well.
  have raised (y γ) : depthShift (s, l) (J.layers (y, γ)) = J.layers (y, γ + s) := by
    funext n
    rw [depthShift, layers, layer_layer _ le_self_add]
    simp [layers, layer, twist_lattice]
  have limit :
      Tendsto (fun t : ℝ≥0 => J.layers (t • x, t * α + s)) atTop (𝓝 (depthShift (s, l) (V α))) :=
    (((continuous_depthShift _).tendsto _).comp (step α)).congr fun _ => raised ..
  -- Compare the shifts: `t α ≤ t α + s ≤ t β` for `β > α` and large `t`.
  have lower : V α ≤ depthShift (s, l) (V α) := le_of_tendsto_of_tendsto' (step α) limit
    fun t => J.monotone_layers _ (le_add_of_nonneg_right s.cast_nonneg)
  have upper (β) (lt : β > α) : depthShift (s, l) (V α) ≤ V β := by
    have gap : Tendsto (fun t : ℝ≥0 => t * (β - α)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const (sub_pos.2 lt)
    exact le_of_tendsto_of_tendsto limit (step β) <|
      (gap.eventually_ge_atTop s).mono fun t far => J.monotone_layers _ (by linarith)
  exact (J.le_stepLattice upper).antisymm lower

/-! ### The steps -/

/-- The step of `p = (x, β)`, which plays the event `{X + β ≥ 0}` for the variable `X` of `x`. It is
the subspace `V` given by its lattices `V ∩ o + π ^ n o` (a ray, see `genericFibre`), namely the
limits of `o ∩ U(t p) + π ^ n o` as `t → ∞`. -/
def step (p : Label) : J.placeModule.genericFibre.Sub Unit :=
  ⟨_, J.isRay_stepLattice p⟩

/-- The step of `(x, β)` grows with the shift `β`. -/
theorem monotone_step (x) : Monotone (J.step ⟨x, ·⟩) := fun _ _ le => ray_le_iff.2 <|
  le_of_tendsto_of_tendsto' (J.tendsto_layers _) (J.tendsto_layers _) fun t =>
    J.monotone_layers _ (smul_le_smul_of_nonneg_left le t.2)

/-- Continuity from the right: a subspace that lies in the steps of `(x, β)` for all `β > α` lies in
that of `(x, α)`. -/
theorem le_step {S x α} (le : ∀ β > α, S ≤ J.step (x, β)) : S ≤ J.step (x, α) :=
  ray_le_iff.2 (J.le_stepLattice fun β lt => ray_le_iff.1 (le β lt))

/-- A symmetry `g` of profiles (a product of local permutations and rotations) takes the step of
`(x, β)` to that of `(g x, β)`. -/
theorem step_smul (g : PartitionProfile.Symmetry) (p : Label) :
    J.step (g • p) = (J.placeModule.rayAction (J.action g)).app (J.step p) := by
  -- The map `a` of lattices commutes with layers and takes `U(t p)` to `U(g t p) = U(t g p)`.
  let a := (J.action g).1
  have moves (t : ℝ≥0) : a.app ∘ J.layers (t • p) = J.layers (t • g • p) := by
    simp [funext_iff, a, layers, app_layer, action_lattice, smul_comm g]
  -- It is continuous, so the layers of `t g p` tend to the images of the step lattices of `p`.
  have limit : Tendsto (fun t : ℝ≥0 => a.app ∘ J.layers (t • p)) atTop
      (𝓝 (a.app ∘ J.stepLattice p)) :=
    ((Pi.continuous_postcomp a.continuous_app).tendsto _).comp (J.tendsto_layers p)
  exact Subtype.ext (limit.congr moves).limUnder_eq

/-- **The law of the steps.** In one frame the step of a sum of two labels lies between the meet and
the join of their steps. -/
theorem step_add_mem_uIcc (g a b) :
    J.step (frame g (a + b)) ∈ Set.uIcc (J.step (frame g a)) (J.step (frame g b)) :=
  Set.mem_uIcc_of_apply ray_le_iff.symm (forall_and.1 (J.stepLattice_add_mem_uIcc g a b))

/-! ### Dimensions of steps

The dimension of the step of `p = (x, β)` plays `ℙ (X + β ≥ 0)`. -/

/-- The steps of two opposite labels span the whole space, so their dimensions add up to at least
one. -/
theorem one_le_dim_step_add_dim_step (g a) :
    1 ≤ dim (J.step (frame g a)) + dim (J.step (frame g (-a))) := by
  -- All layers of the label `0` are `o`, so its step is the whole space. And `0 = a + -a`.
  have whole : ⊤ ≤ J.step 0 := ray_le_iff.2 <| ge_of_tendsto' (J.tendsto_layers 0)
    fun t n => by simpa using! (J.layers_zero n).ge
  have spans : J.step 0 ≤ J.step (frame g a) ⊔ J.step (frame g (-a)) := by
    simpa using (J.step_add_mem_uIcc g a (-a)).2
  simpa using
    (val_mono (whole.trans spans)).trans (CompleteMetricLattice.val_sup_le ..)

/-- **Markov's inequality** `ℙ (X + β ≥ 0) ≤ E max (X + β + 1, 0)` for the variable `X` of the
profile `x`. The left side is played by the dimension of the step of `(x, β)`, the right side by
`J.pairLogVolume (x, β + 1) 0`, the log volume of the sum of `o` and the lattice of `(x, β + 1)`. -/
theorem dim_step_le (x β) : dim (J.step (x, β)) ≤ J.pairLogVolume (x, β + 1) 0 := by
  -- Read the dimension at depth one, where the step lattice lies in `U(x, β) + π o`. Dividing by
  -- `π` raises the shift by one and turns `π o` into `o`.
  let S := U (x, β) ⊔ B 1 Unit
  have below : J.stepLattice (x, β) 1 ≤ S := by
    simpa using (J.stepLattice_le _ 1 1).trans (sup_le_sup_right inf_le_right _)
  calc val (J.stepLattice (x, β) 1) + Fintype.card Unit
    _ ≤ val ((J.placeModule.twist (-1)).app S) := by simpa [val_twist] using val_mono below
    _ = val (U (x, β + 1) ⊔ B 0 Unit) := by simp [S, Hom.app_sup, twist_ball, twist_lattice]
    _ = _ := by simp [val_lattice_sup_ball]

/-- The length of `U p + o` modulo `U p + π ^ n o`, which plays
`E max (X + β, 0) - E max (X + β, -n)`, is at most `n` times the codimension of the step of
`p = (x, β)`, which plays `ℙ (X + β < 0)`. This turns the lower bound of a Gaussian log volume into
a lower bound for a probability (`GaussianLogVolume.variance_le`). -/
theorem pairLogVolume_sub_le (p) (n : ℕ) :
    J.pairLogVolume p 0 - J.pairLogVolume p (-n) ≤ n * (1 - dim (J.step p)) := by
  -- The step lattice at the depth `n` lies in the layer at `t = 1`.
  have le := calc n * (dim (J.step p) - 1)
    _ = val (J.stepLattice p n) := by simpa using! (val_ray (J.step p) n).symm
    _ ≤ val (J.layers p n) := by simpa using val_mono (J.stepLattice_le p 1 n)
    _ = J.pairLogVolume p (-n) - J.pairLogVolume p 0 := by
      simp [layers, val_layer, val_lattice_sup_ball]
  linarith

/-! ### Images of step lattices -/

variable (v : Matrix ρ κ O) (p : κ → Label)

/-- **Conditions on steps are counted inside `o ^ κ`.** Let `v` be a `ρ × κ` matrix over `O` with
labels `pᵢ` on its columns, and `D` a lattice that contains the ball `B n ρ = π ^ n o ^ ρ`. The
number of conditions that `v x ∈ D` imposes on the points `x` of a lattice `X` is the length
`val (v X + D) - val D` (`Sub.conditions`). As `t → ∞`, this number for `X = o ^ κ ∩ ∏ U(t pᵢ)`
tends to that for `X = ∏ stepLattice pᵢ n`. For `D = ∏ U(qⱼ)` the former is a difference of values
of `J`, less the shifts of the `qⱼ` (`conditions_inf_box`, `conditions_ball`), so inequalities
between two log volumes pass to their steps (`Adelic.Lattices.StepLattice`). -/
theorem tendsto_conditions {D : J.placeModule.Sub ρ} (deep : B n ρ ≤ D) :
    Tendsto (fun t : ℝ≥0 => (B 0 κ ⊓ .box (U ∘ (t • p))).conditions v D) atTop
      (𝓝 (((Sub.box fun i => J.step (p i)).1 n).conditions v D)) := by
  -- Rays and layers keep products.
  have box : (Sub.box fun i => J.step (p i)).1 n = .box fun i => J.stepLattice (p i) n :=
    (isLax_ray n).map_box _
  have box' (q : κ → Label) : layer 0 n (.box (U ∘ q)) = .box fun i => J.layers (q i) n :=
    (isLax_layer ..).map_box _
  -- The products of the layers tend to that of the step lattices, and the count is continuous.
  have limit : Tendsto (fun t : ℝ≥0 => Sub.box fun i => J.layers (t • p i) n) atTop
      (𝓝 (.box fun i => J.stepLattice (p i) n)) :=
    (continuous_box.tendsto _).comp (tendsto_pi_nhds.2 fun _ => (J.tendsto_layers _).apply_nhds n)
  have continuous : Continuous fun X : J.placeModule.Sub κ => X.conditions v D := by
    unfold Sub.conditions
    fun_prop
  -- The layer of `X` is `o ^ κ ∩ X + π ^ n o ^ κ`, and `v` maps the ball into `D`.
  have same (X) : (layer 0 n X).conditions v D = (B 0 κ ⊓ X).conditions v D := by
    simp [layer, Sub.conditions, sup_ball_mapSup _ _ deep]
  simpa only [← same, box, box'] using! (continuous.tendsto _).comp limit

/-- For a Gaussian log volume, counts of conditions on `o ^ κ` are homogeneous in the labels. -/
theorem _root_.Gaussian.GaussianLogVolume.conditions_ball_smul (J : GaussianLogVolume O) {c : ℝ≥0}
    (pos : 0 < c) (q : ρ → Label) :
    (J.placeModule.ball 0 κ).conditions v (.box (J.lattice ∘ (c • q))) =
      c * (J.placeModule.ball 0 κ).conditions v (.box (J.lattice ∘ q)) := by
  classical
  have labels : Sum.elim (0 : κ → Label) (c • q) = c • Sum.elim (0 : κ → Label) q := by
    simp [funext_iff]
  simp [conditions_ball, labels, J.homogeneous v.bordered_mulVec_surjective c pos, mul_sub,
    Finset.mul_sum, NNReal.smul_def]

/-- Let `J (c p) = c J p` for `c > 0` (`GaussianLogVolume`). Let `N n` be the number of conditions
that `v x ≡ 0` modulo `π ^ n` imposes on the product of the lattices `stepLattice pᵢ n` of the depth
`n`, that is, the length of the product modulo the solutions in it. Then `N (m n) = m N n` for
`m ≠ 0`. -/
theorem _root_.Gaussian.GaussianLogVolume.conditions_mul_depth
    (J : GaussianLogVolume O) {m : ℕ} (ne : m ≠ 0) (n : ℕ) :
    ((Sub.box fun i => J.step (p i)).1 (m * n)).conditions v (J.placeModule.ball (m * n : ℕ) ρ) =
      m * ((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ) := by
  -- Both numbers are limits of counts on `o ^ κ ∩ ∏ U(t pᵢ)`.
  classical
  let count (n : ℕ) (t : ℝ≥0) :=
    (J.placeModule.ball 0 κ ⊓ .box (J.lattice ∘ (t • p))).conditions v (J.placeModule.ball n ρ)
  have limit (n : ℕ) : Tendsto (count n) atTop
      (𝓝 (((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ))) :=
    J.tendsto_conditions v p le_rfl
  -- The labels for the depth `m n` at `m t` are `m` times those for the depth `n` at `t`.
  have pos : (0 : ℝ≥0) < m := by positivity
  have labels (t : ℝ≥0) : Sum.elim ((m * t) • p) (fun _ : ρ => (0, -(m * n : ℕ))) =
      (m : ℝ≥0) • Sum.elim (t • p) fun _ => (0, -n) := by
    simp [funext_iff, mul_smul, NNReal.smul_def]
  -- A count is a difference of two counts on `o ^ κ`, and these are homogeneous in the labels.
  have scale (t) : m * count n t = count (m * n) (m * t) := by
    simp only [count, ball_eq_box (ι := ρ), ball_eq_lattice, Int.cast_natCast, conditions_inf_box,
      labels]
    simp [mul_smul, J.conditions_ball_smul _ pos, mul_sub]
  -- So the function `t ↦ count (m n) (m t)` tends to both sides.
  exact tendsto_nhds_unique ((limit _).comp (tendsto_id.const_mul_atTop pos))
    (((limit n).const_mul _).congr scale)

/-- **For a Gaussian log volume counts are multiples of dimensions.** Let `J` be Gaussian
(`GaussianLogVolume`), so that `J (c p) = c J p` for `c > 0`. Let `Vᵢ` be the subspace `step pᵢ` and
`vᵢ` the columns of `v`. Then `v x ≡ 0` modulo `π ^ n` imposes `n dim (∑ vᵢ Vᵢ)` conditions on the
product of the step lattices, as it does on the product of the lattices `Vᵢ ⊗ K⟦π⟧`. -/
theorem _root_.Gaussian.GaussianLogVolume.conditions_eq_mul (J : GaussianLogVolume O) (n : ℕ) :
    ((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ) =
      n * dim ((Sub.box fun i => J.step (p i)).map v) := by
  -- The count is linear in the depth `m`, and its growth rate is the dimension.
  let A := Sub.box fun i => J.step (p i)
  let count (m : ℕ) := (A.1 m).conditions v (J.placeModule.ball m ρ)
  have linear {m : ℕ} (ne : m ≠ 0) : count m = m * count 1 := by
    simpa only [mul_one] using J.conditions_mul_depth v p ne 1
  have rate : Tendsto (fun m => count m / m) atTop (𝓝 (count 1)) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ne_atTop 0] with m ne
    simp [linear ne, ne]
  have dimension : count 1 = dim (A.map v) := tendsto_nhds_unique rate (tendsto_conditions_div A v)
  obtain rfl | ne := eq_or_ne n 0
  · -- At the depth zero the count is its own double.
    simpa [two_mul] using J.conditions_mul_depth v p two_ne_zero 0
  · exact (linear ne).trans (congrArg _ dimension)

end Gaussian.ConvexLogVolume

end
end

/- Original module New.Model.Gaussian.Model.OfLogVolume -/
@[expose] public section

/-!
# The Gaussian model of a Gaussian log volume

This is the main file of the folder `Model`, in step 3 of the overview (Gaussian model). It turns a
log volume of lattices into a linear model of a Gaussian process: subspaces are events, and a real
dimension of total one is probability. A profile `x = g • ofCoeffs ξ` names a centred Gaussian
variable `X` of variance `Q = siteVariance ξ`. A Gaussian log volume `J` over a field
(`GaussianLogVolume`) is the log volume of sums `∑ vᵢ π ^ (-βᵢ) U(xᵢ)`, for abstract lattices `U(x)`
with `U(0) = o` (`ConvexLogVolume.placeModule`); the log volume of `U(x) + π ^ (-b) o` plays
`E max (X, b)`. `J` is convex, homogeneous and invariant under symmetries. It has the upper bound
`E max (X + β, 0) ≤ exp (β + Q / 2)` and a crude lower bound, which keeps `X` away from `0`.

Main result (`model`): a `GaussianModel`, generated by its steps `F(x)_b`, which play the events
`{X ≥ b}`. A subspace `V` is given by a *ray*, a sequence of lattices like `V ∩ o + π ^ n o`; that
of `F(x)_b` is the limit of `o ∩ π ^ (t b) U(t x) + π ^ n o` as `t → ∞` (`Model.Steps`). The
subspaces of the model are the limits of the rays built from steps (`definableClosure`). Additivity
is `F(ξ)_a ∩ F(η)_b ≤ F(ξ + η)_(a + b) ≤ F(ξ)_a + F(η)_b`. The upper bound gives exponential tails
in terms of `Q`, not the Gaussian law itself. The lower bound gives `Q ≤ 2 ^ 18 ‖F(x)‖ ^ 2`
(`variance_le`), so `F ≠ 0`, and a factor on the coefficients fixes the scale (`normalizingFactor`).
These two bounds and the value `∑ βᵢ` of `J` on identity matrices are all that the model takes from
the Gaussian value of `Rank.Edge`. The factor `c` is not computed, so the law of `F(x)` is not
known, and the structure records `‖F(c x)‖ ^ 2 = Q` only for one fair coin `x`. Read by
`Gaussian.Main`, `Adelic.Lattices` and `Adelic.Main`.
-/

open ValuedModule RankModule MetricLattice Discrete
open scoped NNReal CatZeroCone

noncomputable section

namespace Gaussian.GaussianLogVolume

open RealFiltration

variable {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ]
  (J : GaussianLogVolume K) (x : PartitionProfile) (g : LocalPerm) (ξ : Site →₀ ℝ)

/-! ### The rays that the steps generate -/

/-- The subspaces of the model. A ray (`genericFibre`) stands for a subspace `V` of `W ^ ι`: it is a
sequence of lattices that fit together as the `V ∩ o ^ ι + π ^ n o ^ ι`, `n ∈ ℕ`, do, for the base
lattice `o` and the uniformiser `π`. The steps (`ConvexLogVolume.step`) are the rays that play the
events `{X + β ≥ 0}`. Take the rays definable from them, that is built from them, `0` and
`W` by `t A + B` and `A ∩ t⁻¹ B` for matrices `t` over `K`, and all their limits. These are stable
under both operations, which are continuous. They play the events that a process generates. -/
def definableClosure : J.placeModule.genericFibre.Subquotient 1 where
  carrier _ _ := closure {A | IsDefinableFrom (Set.range J.step) A}
  isClosed _ _ := isClosed_closure
  mapSup_infComap_mem t _ hA _ hB :=
    ⟨map_mem_closure₂ (f := (·.mapSup t ·)) (by fun_prop) hA hB fun _ h _ => h.mapSup t,
      map_mem_closure₂ (f := (·.infComap t ·)) (by fun_prop) hA hB fun _ h _ => h.infComap t⟩
  boundedOrder _ _ := Subtype.boundedOrder (subset_closure .bot) (subset_closure .top)
  val_top _ _ := show dim ⊤ - dim ⊥ = _ by simp [dim_top, dim_bot]

/- The rank module whose subspaces are these limits. -/
local notation "N" => Subquotient.rankModule (definableClosure J) (Ideal.Quotient.mk _)

/-- The inclusion of the limits of definable rays in all rays. -/
def toRays : (N).Hom J.placeModule.genericFibre where
  app := Subtype.val
  app_infComap _ _ _ := Subquotient.coe_infComap rfl
  val_sub A A' := by simpa using! (Subquotient.val_sub A A').symm

/-- The step of `p = (x, β)`, the ray that plays the event `{X + β ≥ 0}` for the variable `X` of the
profile `x`, as a member of `definableClosure`. -/
def stepInClosure (p : Label) : (N).Sub Unit :=
  ⟨J.step p, subset_closure (.of_mem ⟨p, rfl⟩)⟩

/-- A step has the same dimension in `definableClosure` as among all rays. -/
theorem dim_stepInClosure (p) : dim (J.stepInClosure p) = dim (J.step p) :=
  (J.toRays.dim_app _).symm

/-! ### Tails -/

/-- **Tails in terms of the variance.** The profile `x = g • ofCoeffs ξ` names a Gaussian variable
`X` of variance `Q = siteVariance ξ`, and the step `F(x)_b` of the label `(x, -b)` plays the event
`{X ≥ b}`. The tail of `F(x)` at `b`, which is `dim F(x)_b` for `b > 0` and `1 - dim F(x)_b` for
`b ≤ 0`, is at most `exp (Q / 2 + 1 - |b|)`. -/
theorem tail_le (b : ℝ) :
    tail (J.stepInClosure ⟨g • .ofCoeffs ξ, -·⟩) b ≤ Real.exp (siteVariance ξ / 2 + 1 - |b|) := by
  -- Here `frame g (ξ, β)` is the label `(x, β)`; its step plays `{X + β ≥ 0}`.
  -- Markov and Chernoff: `ℙ (X + β ≥ 0) ≤ E max (X + β + 1, 0) ≤ E exp (X + β + 1)`.
  have upper (ξ β) := calc dim (J.stepInClosure (frame g (ξ, β)))
    _ ≤ J.pairLogVolume (frame g (ξ, β + 1)) 0 :=
      (J.dim_stepInClosure _).trans_le (J.dim_step_le ..)
    _ ≤ laplace (ξ, β + 1) := J.pairLogVolume_zero_le ..
    _ = Real.exp (siteVariance ξ / 2 + 1 + β) := congrArg Real.exp (by ring)
  rw [tail_eq]
  split_ifs with nonpos
  · -- The lower tail of `X` is at most the upper tail of `-X`, which has the same variance.
    calc _ = 1 - dim (J.stepInClosure (frame g (ξ, -b))) := by simp [frame]
      _ ≤ dim (J.stepInClosure (frame g (-ξ, b))) := by
          simpa [dim_stepInClosure, add_comm] using J.one_le_dim_step_add_dim_step g (ξ, -b)
      _ ≤ _ := by simpa [abs_of_nonpos nonpos] using upper (-ξ) b
  · rw [abs_of_pos (not_le.1 nonpos)]
    exact upper ξ (-b)

/-! ### The filtrations -/

/-- The decreasing family `F(x)` of the steps of the labels `(x, -b)`, `b` real. It stands for the
Gaussian variable `X` that `x` names, as the events `{X ≥ b}` determine `X`. -/
def filtration : (N).Filtration :=
  have antitone : Antitone (J.stepInClosure ⟨x, -·⟩) := fun a b le =>
    Subquotient.coe_le_coe.1 (J.monotone_step x (neg_le_neg le))
  { step := (J.stepInClosure ⟨x, -·⟩)
    antitone_step := antitone
    continuousWithinAt_step a := antitone.continuousWithinAt_Iio_of_iInf_le <|
      Subquotient.coe_le_coe.1 <| J.le_step <| neg_surjective.forall.2 fun b lt =>
        Subquotient.coe_le_coe.2 (biInf_le (J.stepInClosure ⟨x, -·⟩) (neg_lt_neg_iff.1 lt))
    integrable_mul := by
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      exact antitone.integrable_mul_of_tails_le_exp (J.tail_le g ξ) }

/-- The filtrations are homogeneous: `F(a x) = a F(x)` for `a ≥ 0`. -/
theorem filtration_smul (a : ℝ≥0) : J.filtration (a • x) = a • J.filtration x := by
  -- For `a ≠ 0` the label `(a x, -b)` is `a` times `(x, -b / a)`, so both have the same step.
  have of_ne {a : ℝ≥0} (ha : a ≠ 0) (x) : J.filtration (a • x) = a • J.filtration x := by
    refine RealFiltration.ext fun b => ?_
    have label : ((a • x, -b) : Label) = a • (x, -(b / a)) := by
      simp [NNReal.smul_def a, mul_div_cancel₀, ha]
    calc J.stepInClosure (a • x, -b)
      _ = J.stepInClosure (x, -(b / a)) :=
          label ▸ Subtype.ext (Subtype.ext (J.stepLattice_smul ha _))
      _ = (a • J.filtration x).step b := (step_smul ha (J.filtration x) b).symm
  obtain rfl | ha := eq_or_ne a 0
  · -- The filtration of `0` is its own double, so it has norm zero.
    have double : ‖J.filtration 0‖ = 2 * ‖J.filtration 0‖ := by
      simpa [CatZeroCone.norm_smul] using congrArg norm (of_ne two_ne_zero 0)
    simpa [two_mul, CatZeroCone.norm_eq_zero] using double
  · exact of_ne ha x

/-- For the profiles of real vectors `ξ`, `η` (`ofCoeffs`) the filtration `F(ξ + η)` is the sum
`F(ξ) ∔ F(η)`, which plays `X + Y`: its steps obey the two inclusions that define the sum. -/
theorem filtration_ofCoeffs_add (ξ η) :
    J.filtration (.ofCoeffs (ξ + η)) = J.filtration (.ofCoeffs ξ) ∔ J.filtration (.ofCoeffs η) :=
  eq_coneAdd_of_step_mem_uIcc fun a b => Set.mem_uIcc_of_apply Subquotient.coe_le_coe <| by
    simpa only [frame, one_smul, Prod.mk_add_mk, ← neg_add] using!
      J.step_add_mem_uIcc 1 (ξ, -a) (η, -b)

/-- **Variance bound.** The second moment `‖F(x)‖ ^ 2` is at least `2 ^ (-18)` times the variance of
`x = g • ofCoeffs ξ`. It puts `‖F(x)‖` in place of the variance in `dist_truncate_sq_le`, and shows
that the filtrations are not all zero. The constant is not sharp. For the variance `12` the lower
bound of a Gaussian log volume, `pairLogVolume_sub_le` and Chebyshev give
`exp (-5) ≤ E max (X + 1, 0) - E max (X + 1, -5) ≤ 5 ℙ (X < -1) ≤ 5 ‖F(x)‖ ^ 2`, and
`exp (-5) / 5 ≥ 12 / 2 ^ 18`. -/
theorem variance_le : siteVariance ξ ≤ 2 ^ 18 * ‖J.filtration (g • .ofCoeffs ξ)‖ ^ 2 := by
  wlog variance : siteVariance ξ = 12 generalizing ξ
  · -- Both sides are homogeneous.
    obtain zero | pos := (siteVariance_nonneg (ξ := ξ)).eq_or_lt
    · simp [← zero, sq_nonneg]
    let c : ℝ≥0 := ⟨√(12 / siteVariance ξ), Real.sqrt_nonneg _⟩
    have square : (c : ℝ) ^ 2 = 12 / siteVariance ξ := Real.sq_sqrt (by positivity)
    have scaled := this (c • ξ) (by simp [NNReal.smul_def, square, pos.ne'])
    rw [← PartitionProfile.nnreal_smul_smul_ofCoeffs] at scaled
    simpa [J.filtration_smul, CatZeroCone.norm_smul, mul_pow, mul_left_comm (2 ^ 18 : ℝ),
      NNReal.smul_def, square, pos] using scaled
  set x := g • PartitionProfile.ofCoeffs ξ
  -- The probability `P` of `X < -1` is not small. Then use Chebyshev's inequality.
  let F := J.filtration x
  let P := 1 - val (F.step (-1))
  have often := calc (3 ^ 5)⁻¹
    _ ≤ Real.exp (-5) := by
        grw [Real.exp_neg, ← Real.exp_one_lt_three, Real.exp_one_pow, Nat.cast_ofNat]
    _ ≤ J.pairLogVolume (x, 1) 0 - J.pairLogVolume (x, 1) (-5) :=
        J.le_pairLogVolume_sub g ξ variance
    _ ≤ 5 * P := by
        simpa [P, F, filtration, dim_stepInClosure] using! J.pairLogVolume_sub_le (x, 1) 5
  have chebyshev : P ≤ ‖F‖ ^ 2 := by simpa [P, tail_eq] using F.tail_mul_sq_le (-1)
  linarith

/-- **Error of truncation.** Moving the jumps of `F(x)` outside `[-r, r]` to the nearer end moves
`F(x)` by a squared distance of at most `exp (2 ^ 17 ‖F(x)‖ ^ 2 + 5 - r)`. Integration of the tails
gives `4 exp (Q / 2 + 1 - r)` for the variance `Q ≤ 2 ^ 18 ‖F(x)‖ ^ 2`, and `4 ≤ exp 4`. -/
theorem dist_truncate_sq_le (r : ℝ≥0) : dist (J.filtration x) ((J.filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖J.filtration x‖ ^ 2 + 5 - r) := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  calc _ ≤ 4 * Real.exp (siteVariance ξ / 2 + 1 - r) :=
        RealFiltration.dist_truncate_sq_le _ (by exact J.tail_le g ξ) r
    _ ≤ Real.exp 4 * Real.exp (siteVariance ξ / 2 + 1 - r) := by
        gcongr
        linarith [Real.add_one_le_exp 4]
    _ ≤ _ := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [J.variance_le g ξ])

/-! ### The model -/

/-- The profile with the coefficient `1` at one site with two symbols is a fair coin. Its filtration
is not zero, as its variance `log 2` is not zero. -/
theorem norm_filtration_coin_pos : 0 < ‖J.filtration (.block 1 {(2, 0)})‖ := by
  refine (CatZeroCone.norm_nonneg _).lt_of_ne' fun zero => (Real.log_pos one_lt_two).not_ge ?_
  calc Real.log 2
    _ ≤ 2 ^ 18 * ‖J.filtration (.block 1 {(2, 0)})‖ ^ 2 := by
        simpa [siteVariance, Finsupp.indicator_singleton, PartitionProfile.block] using
          J.variance_le 1 (.indicator {(2, 0)} fun _ _ => 1)
    _ = 0 := by simp [zero]

/-- The factor `c = √(log 2) / ‖F(x)‖` for the profile `x` of a fair coin, which makes
`‖F(c x)‖ ^ 2` the variance `log 2`. The model multiplies all coefficients by it. -/
def normalizingFactor : ℝ≥0 := .mk (√(Real.log 2) / ‖J.filtration (.block 1 {(2, 0)})‖)
  (by positivity [J.norm_filtration_coin_pos])

/-- **The Gaussian model of a Gaussian log volume.** The filtrations `F(x)` are equivariant under
the symmetries, homogeneous and additive in the coefficients. The model takes `F(c x)` as the
filtration of `x`, for the `normalizingFactor` `c`. The subspaces are the members of
`definableClosure`. -/
def model : GaussianModel K where
  M := N
  action := J.definableClosure.action _ (J.placeModule.rayAction.comp J.action) fun g ι _ =>
    -- The symmetries permute the steps. So they keep the definable rays, and their closure.
    let c := J.placeModule.rayAction (J.action g)
    let definable := {A : J.placeModule.genericFibre.Sub ι | IsDefinableFrom (Set.range J.step) A}
    have moves : Set.MapsTo c.app definable definable := fun _ hA =>
      hA.app c (Set.forall_mem_range.2 fun p => ⟨_, J.step_smul g p⟩)
    moves.closure c.continuous_app
  filtration x := J.filtration (J.normalizingFactor • x)
  filtration_smul g x := by
    rw [← smul_comm]
    exact RealFiltration.ext fun b => Subtype.ext (J.step_smul g (_, -b))
  filtration_nnreal_smul a x := by rw [smul_comm, J.filtration_smul]
  filtration_ofCoeffs_add ξ η := by
    simp only [← PartitionProfile.ofCoeffs_smul, smul_add, J.filtration_ofCoeffs_add]
  norm_sq_eq := by
    simp [filtration_smul, CatZeroCone.norm_smul, normalizingFactor,
      J.norm_filtration_coin_pos.ne', Real.log_nonneg]

/-- The factor on the coefficients permutes the steps: those of the model are those of `J`. -/
theorem steps_model : J.model.steps = Set.range J.stepInClosure :=
  -- The step `F(x)_b` of the model is that of the label `(c x, -b)`, and every label has this form.
  have pos : 0 < J.normalizingFactor := div_pos (by positivity) J.norm_filtration_coin_pos
  ((MulAction.surjective₀ pos.ne').prodMap neg_surjective).range_comp J.stepInClosure

/-- **The steps generate the model**: in each power `W ^ ι` the subspaces definable from them are
dense. So a map out of it can be built from its values on steps; `Adelic.Lattices.StepLattice` gets
the lattices at the primes in this way. -/
theorem dense_isDefinableFrom ι [Fintype ι] :
    Dense {A : J.model.M.Sub ι | IsDefinableFrom J.model.steps A} := by
  -- Every definable ray comes from a definable subspace of the model, whose topology is induced.
  have onto : {A | IsDefinableFrom (Set.range J.step) A} ⊆
      J.toRays.app '' {A : J.model.M.Sub ι | IsDefinableFrom J.model.steps A} := fun _ hA =>
    hA.exists_app_eq J.toRays <| Set.range_subset_iff.2 fun p =>
      ⟨J.stepInClosure p, J.steps_model.ge ⟨p, rfl⟩, rfl⟩
  exact Subquotient.isUniformInducing_coe.isInducing.dense_iff.2 fun X => closure_mono onto X.2

/-- A sum of steps has the same dimension in the model as among all rays. -/
theorem dim_span_step (v : Matrix ρ κ K) (p : κ → Label) :
    dim ((Sub.box fun i => J.stepInClosure (p i)).map v) =
      dim ((Sub.box fun i => J.step (p i)).map v) := by
  refine (J.toRays.dim_app _).symm.trans (congrArg dim ?_)
  exact (J.toRays.app_map ..).trans (congrArg _ (J.toRays.isLax.map_box _))

end Gaussian.GaussianLogVolume


end
end

/- Original module New.Model.Gaussian.Rank.Defs -/
@[expose] public section

/-!
# Gaussian ranks

This folder is the middle of step 3 (Gaussian model): it makes a log determinant for matrices whose
columns carry Gaussian weights. This file gives the laws of a real-valued rank of such matrices.
`Edge`, `MatrixLayout` and `Existence` build one from the functional of step 2 (main theorem
`profileRank`). `DilationSlope` and `Tails` multiply the labels by `t` and take the slope at
`t = 0`, as `∑ σᵢ ^ t` gives `∑ log σᵢ`; a mean of such slopes is a Gaussian log volume
(`ProductFormula.MeanSlope`). Read the files in this order.

Entries lie in a commutative ring `O`. A label is a profile (`PartitionProfile`), which stands for a
centred Gaussian variable, with a real shift. Rows have labels `b`, with variables `Y` and shifts
`β`; columns have labels `a`, with variables `X` and shifts `α` (where only columns have labels,
their shift is `β`). The shift is a log weight, and the rank is a real number attached to a labelled
matrix, not the dimension of a `RankModule`.

* `GaussianRank`: the laws.
* `rotate`, `rotate_comm`: a convex log volume must be invariant under rotations, which imitate
  `X ↦ c₀ X + c₁ X'` for an independent copy `X'` and `c₀² + c₁² = 1`. A rotated rank is a rank and
  rotations commute, so `ProductFormula.InvariantMean` can average over them.
* `dilationSlope`: the difference quotient in `t`, a log volume, studied in `DilationSlope`.
* `convexOn` to `rank_const_le`: consequences of the laws, from which `DilationSlope`, `Tails` and
  `ProductFormula.Rank` get bounds that hold for all ranks.
-/

open Matrix Filter Discrete Discrete.PartitionProfile Real
open scoped NNReal

noncomputable section

namespace Gaussian

/-- A Gaussian rank: a real function `N(b; a; m)` of matrices `m` with row labels `b` and column
labels `a`. A label is below another if they have one profile and its shift is at most the other.
Three laws come from `SylvesterRank`, and three more are the fields below.
* `rank_mul_mul_le`: `N(b'; a'; p m q) ≤ N(b; a; m)` if `b' k' ≤ b k` where `p k' k ≠ 0` and
  `a' i' ≤ a i` where `q i i' ≠ 0`. So a new row or column is a combination of old ones with its
  profile and at least its shift.
* `rank_sum_le`: `N(b; a; ∑ mⱼ) ≤ ∑ N(b; a; mⱼ)`.
* `sum_le_rank`: a block triangular matrix has at least the sum of the ranks of its diagonal blocks.

All profiles zero, `O` a field: such operations reduce `m` to a matrix with entries `0`, `1` and at
most one `1` in each row and column, and the rank is the sum of `exp (α i + β k)` over its ones.
These terms are non-archimedean singular values `σ`: the absolute values of the elementary divisors
of the matrix `m k i * π ^ (-α i - β k)`, where `|π| = exp (-1)` and `O` is trivially valued.
Multiplying the shifts by `t` gives `∑ σ ^ t`. The identity has the rank `∑ exp (α i + β i)`, and
the row `(1 1)` with `β = 0` has the rank `exp (max (α 0) (α 1))`.

With profiles, picture the expectation of this sum for the random shifts `α + X` and `β - Y`. The
sign: `m` maps the lattice `⨁ π ^ (-α - X) o` of the columns to `⨁ π ^ (β - Y) o` of the rows, so
equal profiles on both sides cancel. The laws make the picture exact for identity matrices whose
`i`-th row and column lie in one frame (`rank_one`); elsewhere it is a guide. Example: let the
column of the matrix `(1)` have the coefficient `c` at one site with `q` symbols, and all shifts be
zero. The rank is `q ^ (c² / 2)` if the row profile is zero, and `1` if it is that of the column.

In the fields `frame g (ξ, α)` is the label of shift `α` whose profile has the real coefficients `ξ`
after the local permutation `g` (a permutation of the sample space that involves finitely many
sites); `frames g z` is the family of the `frame (g i) (z i)`; and
`laplace (ξ, α) = exp (α + Q / 2)` for the variance `Q = siteVariance ξ`. -/
@[ext] structure GaussianRank (O : Type) [CommRing O] extends SylvesterRank O Label where
  /-- Fix a frame for each row and column. The rank is jointly convex in their coefficients and
  shifts; `z.1` holds those of the rows and `z.2` those of the columns. -/
  convexOn_prod : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : κ → LocalPerm) (g' : ι → LocalPerm) m,
    ConvexOn ℝ .univ fun z : _ × _ => rank (frames g z.1) (frames g' z.2) m
  /-- For a row `b = (η, β)` and a column `a = (ξ, α)` in one frame the matrix `(1)` has the rank
  `exp (α + β + siteVariance (ξ - η) / 2)`, which is `E exp (X - Y + α + β)`. -/
  rank_frame_one : ∀ g b a, rank (fun _ : Unit => frame g b) (fun _ : Unit => frame g a) 1 =
    laplace (a.1 - b.1, a.2 + b.2)
  /-- The rank does not change if one local permutation moves the profiles of all rows and
  columns. -/
  rank_localPerm_smul : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : LocalPerm) (b : κ → Label)
    (a : ι → Label) m, rank (g • b) (g • a) m = rank b a m

namespace GaussianRank

open Symmetry (rotation)

variable {O : Type} [CommRing O] (N : GaussianRank O)

/-- **Rotation of a rank.** Rotate the profiles of all rows and columns, `x ↦ c₀ x ⊕ c₁ x` for
`c₀, c₁ ≥ 0` with `c₀² + c₁² = 1` (`Symmetry.rotation`), and then take the rank. This is a
Gaussian rank again. Labels with one profile keep one profile, which gives the three Sylvester laws.
Rotations map frames linearly to frames, keep variances, and turn the action of one local
permutation into that of another. -/
def rotate (c : UnitPair) : GaussianRank O where
  rank b a := N.rank (rotation c • b) (rotation c • a)
  rank_mul_mul_le m _ _ hp hq := N.rank_mul_mul_le m
    (hp · · · |>.imp_left (congrArg (rotation c • ·)))
    (hq · · · |>.imp_left (congrArg (rotation c • ·)))
  rank_sum_le _ _ := N.rank_sum_le _ _
  sum_le_rank _ _ := N.sum_le_rank _ _
  convexOn_prod g g' m := by
    choose k hk using exists_map_rotate_frame
    let T := (rotateCoeffs c).prodMap (.id (M := ℝ))
    simpa only [Pi.smul_def, frames, hk] using!
      (N.convexOn_prod (k ∘ g) (k ∘ g') m).comp_linearMap (.prodMap (T.compLeft _) (T.compLeft _))
  rank_frame_one g b a := by
    obtain ⟨k, hk⟩ := exists_map_rotate_frame g
    simp [Pi.smul_def, hk, N.rank_frame_one, laplace, ← map_sub, siteVariance_rotateCoeffs]
  rank_localPerm_smul g b a m := by
    -- The local permutation `k` moves the rotated profiles as `g` moves the profiles.
    obtain ⟨k, hk⟩ := exists_smul_rotate g
    have moved (p : Label) : k • rotation c • p = rotation c • g • p := Prod.ext (hk ..) rfl
    simpa only [Pi.smul_def, moved] using
      N.rank_localPerm_smul k (rotation c • b) (rotation c • a) m

/-- Two rotations of a Gaussian rank commute. -/
theorem rotate_comm (c d) : (N.rotate c).rotate d = (N.rotate d).rotate c := by
  -- One local permutation exchanges the two orders in all rows and columns.
  ext _ _ _ _ b a m
  obtain ⟨k, exchanged⟩ := exists_smul_rotate_rotate d c (Sum.elim b a · |>.1)
  have rows : k • rotation d • rotation c • b = rotation c • rotation d • b :=
    funext fun j => Prod.ext (exchanged (.inl j)) rfl
  have columns : k • rotation d • rotation c • a = rotation c • rotation d • a :=
    funext fun i => Prod.ext (exchanged (.inr i)) rfl
  simp only [rotate]
  rw [← rows, ← columns, N.rank_localPerm_smul]

variable {κ ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι']

/-- The dilation slope `(N(t) - ρ) / t`, where `N(t)` is the rank of `v` with all row labels
`(0, 0)` and with the profiles and shifts of the column labels `p` multiplied by the scale `t`, and
`ρ` is the number of rows (in the code, their type). For surjective `v` one has `N(0) = ρ`, so this
is the difference quotient at zero. The rank `N(t)` imitates `∑ σ ^ t`, whose derivative at `t = 0`
is a log determinant. Example: for the identity with columns of shift `α i` and variance `Q i` it is
`∑ exp (t α i + t² Q i / 2)`, and the slope tends to `∑ α i`. At each scale the slope obeys
the three rules of a log volume, by the three laws of a Sylvester rank. -/
def dilationSlope (t : ℝ≥0) : ValuedModule.LogVolume O Label where
  vol ρ _ _ _ v p := (N.rank 0 (t • p) v - Fintype.card ρ) / t
  mul_mul_le l v θ p p' le card _ _ := by
    -- Any `l` may act on the rows, and dilations preserve the order of the labels.
    have rank_le : N.rank 0 (t • p') (l * v * θ) ≤ N.rank 0 (t • p) v :=
      N.rank_mul_mul_le v .const fun k k' ne =>
        (le k k' ne).imp (congrArg (_ • ·)) (mul_le_mul_of_nonneg_left · t.2)
    exact div_le_div_of_nonneg_right (by grw [rank_le, card]) t.2
  add_le {_ _ _ _ _ _ _ _ v} u v' p p' _ _ := by
    -- Ranks are superadditive on block triangular matrices, and the numbers of rows add.
    have le_rank : N.rank 0 (t • p) v + N.rank 0 (t • p') v' ≤
        N.rank 0 (t • Sum.elim p p') (fromBlocks v u 0 v') := by
      convert N.le_rank_triangular (u := u) .. <;> simp [funext_iff]
    simp only [← add_div, ← add_sub_add_comm]
    exact div_le_div_of_nonneg_right (by grw [le_rank, Fintype.card_sum, Nat.cast_add]) t.2
  fromBlocks_eq p p' := by
    -- Ranks are additive on block diagonal matrices.
    simp only [← add_div, ← add_sub_add_comm, ← N.rank_fromBlocks_zero_zero]
    congr! <;> simp [funext_iff]

/-- For fixed row labels the rank is convex in the coefficients and shifts of the columns, for a
fixed frame in each column. -/
theorem convexOn (b : κ → Label) (g : ι → LocalPerm) (m : Matrix κ ι O) :
    ConvexOn ℝ .univ fun a => N.rank b (frames g a) m := by
  obtain ⟨g', b, rfl⟩ := exists_frames b
  exact (N.convexOn_prod g' g m).comp_affineMap (.prod (.const ℝ _ b) (.id ..))

/-- Multiply the labels of some columns by `θ ≤ 1`. The rank is then at most `1 - θ` times that at
the scale `0` plus `θ` times that at the scale `1`, a case of convexity (`convexOn`). -/
theorem rank_smul_le {θ : ℝ≥0} (le_one : θ ≤ 1) (b : κ → Label) (a : ι → Label)
    (a' : ι' → Label) (m) : N.rank b (Sum.elim a (θ • a')) m ≤
      (1 - θ) * N.rank b (Sum.elim a 0) m + θ * N.rank b (Sum.elim a a') m := by
  obtain ⟨g, z, rfl⟩ := exists_frames a
  obtain ⟨g', z', rfl⟩ := exists_frames a'
  -- In the frames `(g, g')` the three families of labels have the coordinates `(z, θ z')`,
  -- `(z, 0)` and `(z, z')`, and the first is a mean of the other two.
  have labels (w) : Sum.elim (frames g z) (frames g' w) = frames (Sum.elim g g') (Sum.elim z w) :=
    by simp [funext_iff]
  have mean : Sum.elim z (θ • z') = (1 - θ : ℝ) • Sum.elim z 0 + (θ : ℝ) • Sum.elim z z' := by
    simp [funext_iff, ← add_smul, NNReal.smul_def]
  have origin : 0 = frames g' 0 := by simp
  rw [← frames_smul, origin, labels, labels, labels, mean]
  exact (N.convexOn b _ m).2 trivial trivial (sub_nonneg.2 le_one) θ.2 (sub_add_cancel ..)

/-- The rank of an identity matrix is the sum of the ranks of its diagonal entries. In this
statement `β i` and `α i` are pairs (coefficients, shift): the coordinates of the `i`-th row and
column in the frame of `g i`. So the ranks of the entries are those of `rank_frame_one`. -/
theorem rank_one [DecidableEq ι] (g : ι → LocalPerm) (β α) :
    N.rank (frames g β) (frames g α) (1 : Matrix ι ι O) =
      ∑ i, laplace ((α i).1 - (β i).1, (α i).2 + (β i).2) :=
  (N.toSylvesterRank.rank_one ..).trans (Finset.sum_congr rfl fun _ _ => N.rank_frame_one ..)

/-- Let all labels lie in the frame of `g`, with the coordinates `b k` for the rows and the same `q`
for all columns. Then no matrix has a larger rank than the identity on its rows. -/
theorem rank_const_le (g b q) (m : Matrix κ ι O) : N.rank (frame g ∘ b) (fun _ => frame g q) m ≤
    ∑ k, laplace (q.1 - (b k).1, q.2 + (b k).2) := by
  classical
  simpa [← N.rank_one (fun _ => g) b fun _ => q] using!
    N.rank_mul_right_le (frame g ∘ b) (fun _ => frame g q) _ 1 m .const

end GaussianRank

end Gaussian

end
end

/- Original module Lib.Analysis.TensorPowerTrick -/
@[expose] public section

/-!
# The tensor power trick

This file removes error terms from inequalities between real numbers. One applies an inequality to
the `n`-th power of an object, so that the main terms are multiplied by `n` while the error grows
more slowly, then divides by `n` and lets `n` tend to infinity. Precisely, if
`n a ≤ n b + o(n)` for arbitrarily large `n`, then `a ≤ b`
(`le_of_frequently_mul_le_add_of_isLittleO`). The error may be constant
(`le_of_frequently_mul_le_add`) or logarithmic (`le_of_frequently_nat_mul_le_add_log`). There are
variants for `n`-th powers (`le_of_forall_pow_le_pow_mul_exp`) and for quadratic polynomials
(`le_of_eventually_mul_sq_le`), characterisations of the logarithm
(`mul_log_eq_mul_log_of_pow_le_pow`) and of linear functions (`Real.eq_mul_of_superadditive`), and a
test for `a ≤ b` by the exponentials above `b` (`Real.le_of_forall_lt_exp`,
`Real.le_mul_exp_of_forall_lt_exp`).
An error that depends continuously on a small parameter is removed by `le_apply_zero`, and one whose
bounds can be halved by `Real.le_of_forall_le_half`.
These facts are used throughout, for instance for translation numbers
(`Lib.Combinatorics.TranslationNumber`) and for slopes of families of curves
(`New.Curves.CanonicalClass.FunctionField.KappaBound`).
-/

open Asymptotics Filter

/-- If `f` is continuous and `a ≤ f ε` for all `ε > 0`, then `a ≤ f 0`. -/
theorem le_apply_zero {α : Type*} [TopologicalSpace α] [Preorder α] [ClosedIciTopology α] {a : α}
    {f : ℝ → α} (le : ∀ ε > 0, a ≤ f ε) (hf : Continuous f := by fun_prop) : a ≤ f 0 :=
  ge_of_tendsto hf.continuousWithinAt (eventually_nhdsWithin_of_forall (s := .Ioi 0) le)

open Set in
/-- Let a function be bounded above on a set `K`. If each upper bound `M ≥ δ` on `K` can be improved
to the mean of `δ` and `M`, then the function is at most `δ` on `K`. -/
theorem Real.le_of_forall_le_half {α : Type*} {N : α → ℝ} {K : Set α} {δ : ℝ}
    (bounded : ∃ C, ∀ x ∈ K, N x ≤ C)
    (halves : ∀ M ≥ δ, (∀ x ∈ K, N x ≤ M) → ∀ x ∈ K, N x ≤ (δ + M) / 2) : ∀ x ∈ K, N x ≤ δ := by
  -- Otherwise the supremum `M` exceeds `δ` and is at most `(δ + M) / 2`.
  intro x hx
  by_contra! lt
  obtain ⟨M, bound, least⟩ := Real.exists_isLUB ⟨_, mem_image_of_mem N hx⟩
    (bounded.imp fun _ ↦ forall_mem_image.2)
  have M_gt : δ < M := lt.trans_le (bound ⟨x, hx, rfl⟩)
  have half : M ≤ (δ + M) / 2 :=
    least (forall_mem_image.2 (halves M M_gt.le (forall_mem_image.1 bound)))
  linarith

/-- A multiple of `log x` is at most `x` for large `x`. -/
theorem Real.eventually_mul_log_le_self (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x := by
  filter_upwards [(isLittleO_log_id_atTop.const_mul_left C).eventuallyLE,
    eventually_ge_atTop 0] with x le nonneg
  exact (le_abs_self _).trans (le.trans_eq (abs_of_nonneg nonneg))

section

variable {ι : Type*} {l : Filter ι} {r e : ι → ℝ} {a b c : ℝ} (hr : Tendsto r l atTop)
include hr

/-- **The tensor power trick.** Let `r i` tend to infinity along a filter, and let the error `e i`
be `o(r i)`. If `r i * a ≤ r i * b + e i` holds frequently, then `a ≤ b`. -/
theorem le_of_frequently_mul_le_add_of_isLittleO (he : e =o[l] r)
    (h : ∃ᶠ i in l, r i * a ≤ r i * b + e i) : a ≤ b := by
  -- Divide by `r i`. The quotient `e i / r i` tends to zero.
  have divided : ∃ᶠ i in l, a - b ≤ e i / r i :=
    h.mp ((hr.eventually_gt_atTop 0).mono fun i pos le => (le_div_iff₀ pos).2 (by linarith))
  exact sub_nonpos.1 (ge_of_tendsto_of_frequently he.tendsto_div_nhds_zero divided)

/-- If `r i` tends to infinity along a filter and `r i * a ≤ r i * b + c` holds frequently, then
`a ≤ b`. -/
theorem le_of_frequently_mul_le_add (h : ∃ᶠ i in l, r i * a ≤ r i * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add_of_isLittleO hr ((isLittleO_const_id_atTop c).comp_tendsto hr) h

end

/-- If `n a ≤ n b + c` for all natural numbers `n`, then `a ≤ b`. -/
theorem le_of_forall_nat_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add tendsto_natCast_atTop_atTop (.of_forall h)

/-- If `n a ≤ n b + c + d log (n + 1)` for infinitely many natural numbers `n`, then `a ≤ b`. -/
theorem le_of_frequently_nat_mul_le_add_log {a b c d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, n * a ≤ n * b + c + d * Real.log (n + 1)) : a ≤ b := by
  -- Multiply `a` and `b` by `x = n + 1`. The error is a constant plus `d log x`, which is `o(x)`.
  have shift : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have error : (fun x => a - b + c + d * Real.log x) =o[atTop] id :=
    (isLittleO_const_id_atTop _).add (Real.isLittleO_log_id_atTop.const_mul_left d)
  refine le_of_frequently_mul_le_add_of_isLittleO shift (error.comp_tendsto shift)
    (h.mono fun n le => ?_)
  simp only [Function.comp]
  linarith

/-- Let `M ≥ 1` and `N ≥ 2`. If the multiples `k a` and `j b` compare as the powers `M ^ k` and
`N ^ j` do, then `a : b = log M : log N`. So a monotone function of positive integers that turns
powers into multiples is a multiple of the logarithm. -/
theorem mul_log_eq_mul_log_of_pow_le_pow {a b : ℝ} {M N : ℕ} (hM : 0 < M) (hN : 1 < N)
    (le : ∀ k j : ℕ, M ^ k ≤ N ^ j → k * a ≤ j * b)
    (ge : ∀ j k : ℕ, N ^ j ≤ M ^ k → j * b ≤ k * a) :
    a * Real.log N = b * Real.log M := by
  -- Enclose `M ^ k` between consecutive powers of `N`.
  have nonneg : 0 ≤ b := by simpa using le 0 1 (by simpa using hN.le)
  choose j lower upper using fun k => exists_nat_pow_near (Nat.one_le_pow k M hM) hN
  have log_ge (k : ℕ) : j k * Real.log N ≤ k * Real.log M := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (lower k))
  have log_le (k : ℕ) : k * Real.log M ≤ (j k + 1) * Real.log N := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (upper k).le)
  have value_le (k : ℕ) : k * a ≤ (j k + 1) * b := mod_cast le k _ (upper k).le
  -- So `k` times the two sides differ by at most `b log N`.
  apply le_antisymm <;> refine le_of_forall_nat_mul_le_add (c := b * Real.log N) fun k => ?_
  · linear_combination Real.log N * value_le k + b * log_ge k
  · linear_combination Real.log N * ge _ k (lower k) + b * log_le k

open NNReal in
/-- Let `g ≥ 0` be superadditive on `[0, ∞)`, and let `g (r v) ≤ r g v` for arbitrarily large `r`.
Then `g` is linear. -/
theorem Real.eq_mul_of_superadditive {g : ℝ≥0 → ℝ} (nonneg : ∀ v, 0 ≤ g v)
    (le : ∀ s t, g s + g t ≤ g (s + t))
    (scaling : ∃ᶠ r in atTop, ∀ v, g (r * v) ≤ r * g v) (v : ℝ≥0) : g v = v * g 1 := by
  -- As in Fekete's lemma, fit many copies of one number into a large multiple of another.
  have multiples (d u : ℝ≥0) (n : ℕ) : n * g d ≤ g (n * d + u) := by
    induction n with
    | zero => simp [nonneg]
    | succ n ih =>
      simp only [n.cast_succ, add_one_mul, add_right_comm _ d]
      grw [← le, ← ih]
  -- The number `r a d` holds `n > r a - 1` multiples of `d`. Divide by `r`.
  have compare (a d : ℝ≥0) : a * g d ≤ g (a * d) := by
    refine le_of_frequently_mul_le_add (c := g d) (tendsto_coe_atTop.2 tendsto_id)
      (scaling.mono fun r scale => show r * (a * g d) ≤ r * g (a * d) + g d from ?_)
    let n := ⌊r * a⌋₊
    obtain ⟨u, eq⟩ : ∃ u, r * a = n + u := exists_add_of_le (Nat.floor_le zero_le)
    have lt : (r * a : ℝ) < n + 1 := mod_cast Nat.lt_floor_add_one (r * a)
    have fits : n * g d ≤ r * g (a * d) := by grw [← scale, ← mul_assoc, eq, add_mul, ← multiples]
    have near : r * a * g d ≤ (n + 1) * g d := mul_le_mul_of_nonneg_right lt.le (nonneg d)
    linear_combination near + fits
  -- Compare `v` with `1`, and `1` with `v`.
  refine le_antisymm ?_ (by simpa using compare v 1)
  obtain rfl | pos := eq_zero_or_pos v
  · simpa using le 0 0
  · simpa [pos.ne', inv_mul_le_iff₀, pos] using compare v⁻¹ v

/-- If `a n² ≤ b n² + c n + d` for all large natural numbers `n`, then `a ≤ b`. -/
theorem le_of_eventually_mul_sq_le {a b : ℝ} (c d : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, a * n ^ 2 ≤ b * n ^ 2 + c * n + d) : a ≤ b := by
  refine le_of_frequently_mul_le_add (c := c + |d|) tendsto_natCast_atTop_atTop
    (Eventually.frequently ?_)
  filter_upwards [h, (eventually_ge_atTop (1 : ℝ)).natCast_atTop] with n le one_le
  nlinarith [le_abs_self d, abs_nonneg d]

/-- If `y ≥ 0` and `x ^ n ≤ y ^ n * exp c * (n + 1) ^ d` for all natural numbers `n > 0`, then
`x ≤ y`: a polynomial factor disappears on taking `n`-th roots. -/
theorem le_of_forall_pow_le_pow_mul_exp {x y c d : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ y ^ n * Real.exp (c + d * Real.log (n + 1))) : x ≤ y := by
  obtain hx | hx := le_or_gt x 0
  · exact hx.trans hy
  have y_pos : 0 < y := hy.lt_of_ne fun zero => hx.not_ge (by simpa [← zero] using h 1)
  rw [← Real.log_le_log_iff hx y_pos]
  refine le_of_frequently_nat_mul_le_add_log (c := c) (d := d)
    ((eventually_gt_atTop 0).frequently.mono fun n pos => ?_)
  simpa [Real.log_mul, y_pos.ne', add_assoc] using Real.log_le_log (by positivity) (h n pos)

/-- To prove `a ≤ b` for `b ≥ 0`, it suffices to bound `a` by the exponentials above `b`. -/
theorem Real.le_of_forall_lt_exp {a b : ℝ} (hb : 0 ≤ b) (h : ∀ x, b < exp x → a ≤ exp x) : a ≤ b :=
  le_of_forall_gt_imp_ge_of_dense fun y lt => by
    simpa only [exp_log (hb.trans_lt lt), lt, forall_const] using h (log y)

/-- To prove `a ≤ b * exp c` for `b ≥ 0`, it suffices to bound `a` by `exp (c + x)` for the
exponentials `exp x` above `b`. -/
theorem Real.le_mul_exp_of_forall_lt_exp {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, b < exp x → a ≤ exp (c + x)) : a ≤ b * exp c :=
  (div_le_iff₀ (exp_pos c)).1 <| le_of_forall_lt_exp hb fun x lt => by
    simpa [div_le_iff₀' (exp_pos c), exp_add] using h x lt

end

/- Original module Lib.Entropy.MethodOfTypes -/
@[expose] public section

/-!
# The method of types

This file proves the counting facts of the method of types. They reduce a bound for a direct sum of
tensors to a bound for each type in its high powers, in steps 1 and 3 of the overview
(`New.Seed.Tensor.Sums`, `New.Model.Gaussian.Layout.Sums`); there the letters are the summands. A
*word* of length `n` in a finite alphabet `α` is a map `Fin n → α`, and its *type* is its vector of
letter counts. The words of one type are the rearrangements of any one of them, an orbit of the
permutations of the positions, and this set stands for the type (`rearrangements`).

Give the letters weights `a i ≥ 0` and a word the product of the weights of its letters. Then
`#(rearrangements of w) · ∏ a (w l) ≤ (∑ a i) ^ n` (`card_mul_prod_le`); for `aab`, `aba`, `baa`
this is `3 a² b ≤ (a + b)³`. With the letter frequencies of `w` as weights, it says that `w` has at
most `exp (n H)` rearrangements, where `H` is the entropy of these frequencies. Conversely, as there
are at most `(n + 1) ^ |α|` types, `∑ a i ≤ b` as soon as for every `n` the words of each type
together weigh at most `b ^ n` (`sum_le_of_card_mul_prod_le`).

Reference: Csiszár, Körner, Information Theory: Coding Theorems for Discrete Memoryless Systems, 1st
ed., 1982, §1.2 (ch. 2 of the 2nd ed.).
-/

open Real Finset Equiv MulAction

namespace Discrete

variable {α : Type*} {n : ℕ}

/-- The permutations of the positions act on the words: `(σ • w) l = w (σ⁻¹ l)`. -/
scoped instance : MulAction (Perm (Fin n)) (Fin n → α) := arrowAction

/-- A function of the words of length `n` that does not see the order of the letters has at most
`(n + 1) ^ |α|` values, since it depends only on the letter counts. -/
theorem card_image_le_of_smul [Fintype α] {β : Type*} [DecidableEq β] {τ : (Fin n → α) → β}
    (hτ : ∀ (σ : Perm (Fin n)) w, τ (σ • w) = τ w) :
    #(univ.image τ) ≤ (n + 1) ^ Fintype.card α := by
  -- Choose a word `w b` for each value `b`. Its letter counts determine `b`, as two words with the
  -- same letter counts differ by a permutation of the positions.
  classical
  choose w _ eq using fun b : univ.image τ ↦ mem_image.1 b.2
  let count (b a) : Fin (n + 1) := ⟨#{l | w b l = a}, Nat.lt_succ_of_le (card_finset_fin_le _)⟩
  have injective : count.Injective := fun b b' same ↦ by
    have fibres (a : α) : {l // w b l = a} ≃ {l // w b' l = a} :=
      Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using congr(($same a).val))
    let σ : Perm (Fin n) := ofFiberEquiv fibres
    have moved : σ⁻¹ • w b' = w b := funext (ofFiberEquiv_map fibres)
    rw [Subtype.ext_iff, ← eq, ← eq, ← moved, hτ]
  simpa using Fintype.card_le_of_injective count injective

/-- The rearrangements of `w₀`: its orbit under the permutations of the positions. They are the
words with the letter counts of `w₀`, its type class in the method of types. -/
abbrev rearrangements (w₀ : Fin n → α) : Set (Fin n → α) := orbit (Perm (Fin n)) w₀

namespace rearrangements

variable (w₀ : Fin n → α)

noncomputable instance [Finite α] : Fintype (rearrangements w₀) := .ofFinite _

instance : Inhabited (rearrangements w₀) := ⟨⟨w₀, mem_orbit_self w₀⟩⟩

variable {w₀} in
/-- The product of `f` over the letters of a rearrangement of `w₀` equals its product over the
letters of `w₀`. -/
@[to_additive]
theorem prod_comp {M : Type*} [CommMonoid M] (w : rearrangements w₀) (f : α → M) :
    ∏ l, f (w.1 l) = ∏ l, f (w₀ l) := by
  obtain ⟨_, σ, rfl⟩ := w
  exact Equiv.prod_comp σ⁻¹ fun l ↦ f (w₀ l)

open Classical in
/-- The rearrangements of `w₀` all have the weight of `w₀`, for any weights `a` of the letters. -/
theorem sum_prod_eq_card_mul [Fintype α] (a : α → ℝ) :
    ∑ w with rearrangements w = rearrangements w₀, ∏ l : Fin n, a (w l) =
      Fintype.card (rearrangements w₀) * ∏ l, a (w₀ l) :=
  calc _ = ∑ w : rearrangements w₀, ∏ l, a (w.1 l) := sum_subtype _ (by simp [orbit_eq_iff]) _
    _ = _ := by simp [prod_comp _ a]

/-- For nonnegative weights `a` of the letters, the rearrangements of `w₀` together weigh at
most `(∑ a i) ^ n`, the total weight of all words. -/
theorem card_mul_prod_le [Fintype α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Fintype.card (rearrangements w₀) * ∏ l, a (w₀ l) ≤ (∑ i, a i) ^ n := by
  rw [← sum_prod_eq_card_mul, Fintype.sum_pow]
  exact sum_le_univ_sum_of_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ ha _

end rearrangements

/-- **The method of types.** Let the weight of a word be the product of the real weights `a i` of
its letters, and let `b ≥ 0`. If, for every length `n` and every word of that length, the
rearrangements of the word together weigh at most `b ^ n`, then `∑ a i ≤ b`. -/
theorem sum_le_of_card_mul_prod_le [Fintype α] {a : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (n : ℕ) (w : Fin n → α), Fintype.card (rearrangements w) * ∏ l, a (w l) ≤ b ^ n) :
    ∑ i, a i ≤ b := by
  -- There are only polynomially many types, and a polynomial factor is lost in the `n`-th root.
  classical
  refine le_of_forall_pow_le_pow_mul_exp (c := 0) (d := Fintype.card α) hb fun (n : ℕ) _ ↦ ?_
  let types := univ.image (rearrangements : (Fin n → α) → _)
  calc (∑ i, a i) ^ n = ∑ c ∈ types, ∑ w : Fin n → α with rearrangements w = c, ∏ l, a (w l) := by
        rw [Fintype.sum_pow, sum_fiberwise_of_maps_to (by simp [types])]
    _ ≤ #types • b ^ n := sum_le_card_nsmul _ _ _ <| forall_mem_image.2 fun w _ ↦
        (rearrangements.sum_prod_eq_card_mul w a).trans_le (h n w)
    _ ≤ (n + 1) ^ Fintype.card α • b ^ n := by
        grw [card_image_le_of_smul orbit_smul]
    _ = _ := by simp [exp_nat_mul, exp_log n.cast_add_one_pos, mul_comm]

end Discrete

end

/- Original module Lib.Growth.Logarithm -/
@[expose] public section

/-!
# Powers against exponentials and logarithms

This file has the elementary inequalities by which an exponential outgrows every power, and a
logarithm is negligible, with explicit constants. They follow from `x ≤ 2 ^ x` and `log x ≤ x`,
applied to a fraction or a root of the argument. They serve to pass between polynomial and
exponential bounds, in the rules for growth scales (`Lib.Growth.Scale`) and in the effective
theorems. For example, a bound for `M` in which `log M` appears can be solved for `M`
(`Nat.le_of_le_mul_log_pow`), and the logarithm of a power of `x` is at most `x / a` plus a
constant (`Real.mul_log_le_div_add`).
-/

/-- A power `x ^ k` is at most `2 ^ (x * k)`, since `x ≤ 2 ^ x`. -/
theorem Nat.pow_le_two_pow_mul (x k : ℕ) : x ^ k ≤ 2 ^ (x * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

/-- If `2 x ≤ n`, then `exp x ≤ 2 ^ n`. This turns exponentials into powers of two. -/
theorem Real.exp_le_two_pow {x : ℝ} {n : ℕ} (le : 2 * x ≤ n) : exp x ≤ 2 ^ n :=
  have half_le : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  calc exp x ≤ exp (n * (1 / 2)) := exp_le_exp.2 (by linarith)
    _ ≤ exp (n * log 2) := by grw [half_le]
    _ = 2 ^ n := by rw [exp_nat_mul, exp_log two_pos]

/-- A power `c ^ m` of a number `c ≥ 0` is at most `exp (m c)`, as `c ≤ exp c`. -/
theorem Real.pow_le_exp_mul {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : c ^ m ≤ exp (m * c) :=
  (pow_le_pow_left₀ hc (by linarith [add_one_le_exp c]) m).trans_eq (exp_nat_mul ..).symm

/-- The natural logarithm of two is at most one. -/
theorem Real.log_two_le_one : log 2 ≤ 1 := by linarith [log_two_lt_d9]

/-- The logarithm is monotone on natural numbers. This includes zero, as `log 0 = 0`. -/
theorem Real.log_natCast_le_log_natCast {a b : ℕ} (le : a ≤ b) : log a ≤ log b := by
  obtain rfl | pos := a.eq_zero_or_pos
  · simpa using log_natCast_nonneg b
  · gcongr

/-- The `k`-th power of `n + 1` is at most `k ^ k` times `2 ^ n`. -/
theorem Nat.add_one_pow_le_pow_self_mul_two_pow (n k : ℕ) :
    (n + 1) ^ k ≤ k ^ k * 2 ^ n := by
  obtain rfl | pos := k.eq_zero_or_pos
  · simpa using Nat.one_le_two_pow
  calc (n + 1) ^ k ≤ (k * (n / k + 1)) ^ k := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n pos) k
    _ ≤ (k * 2 ^ (n / k)) ^ k := by
      gcongr
      exact Nat.lt_two_pow_self
    _ = k ^ k * 2 ^ (n / k * k) := by ring
    _ ≤ k ^ k * 2 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (n.div_mul_le_self k))

/-- The bound `n ^ 2 ≤ 2 ^ (n + 1)` is the case `k = 2` of the last one. -/
theorem Nat.sq_le_two_pow_succ : ∀ n : ℕ, n ^ 2 ≤ 2 ^ (n + 1)
  | 0 => by simp
  | n + 1 => (n.add_one_pow_le_pow_self_mul_two_pow 2).trans_eq (by ring)

/-- A number `M` that is at most `(B (log₂ M + 1)) ^ d`, with the logarithm rounded down, is at most
`(2 d B) ^ (2 d)`. This solves an implicit bound for `M` in which `log M` appears on the right. -/
theorem Nat.le_of_le_mul_log_pow {M B d : ℕ} (le : M ≤ (B * (Nat.log 2 M + 1)) ^ d) :
    M ≤ (2 * d * B) ^ (2 * d) := by
  rcases M.eq_zero_or_pos with rfl | M_pos
  · exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_right ?_ M_pos
  calc M * M ≤ (B * (Nat.log 2 M + 1)) ^ d * (B * (Nat.log 2 M + 1)) ^ d := Nat.mul_le_mul le le
    _ = B ^ (2 * d) * (Nat.log 2 M + 1) ^ (2 * d) := by rw [← pow_add, ← two_mul, mul_pow]
    _ ≤ B ^ (2 * d) * ((2 * d) ^ (2 * d) * M) := by
      grw [Nat.add_one_pow_le_pow_self_mul_two_pow, Nat.pow_log_le_self 2 M_pos.ne']
    _ = (2 * d * B) ^ (2 * d) * M := by ring

/-- **Logarithms are negligible.** For `x, c ≥ 0` and `a > 0`, we have
`c log x ≤ x / a + a c ^ 2`. -/
theorem Real.mul_log_le_div_add {x c a : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 < a) :
    c * log x ≤ x / a + a * c ^ 2 :=
  calc c * log x = 2 * c * log √x := by linear_combination -2 * c * log_sqrt hx
    _ ≤ 2 * c * √x := by grw [log_le_self (sqrt_nonneg x)]
    _ ≤ a * c ^ 2 + a⁻¹ * √x ^ 2 := two_mul_le_add_mul_sq ha
    _ = x / a + a * c ^ 2 := by rw [sq_sqrt hx, inv_mul_eq_div, add_comm]

end

/- Original module Lib.Topology.MinkowskiSum -/
@[expose] public section

/-!
# Minkowski sums of compact sets

This file provides the algebra and topology of compact sets that are needed to study additive
functions of convex bodies. The nonempty compact subsets of a real topological vector space `E`,
with the Vietoris topology (that of the Hausdorff distance if `E` is normed), form a commutative
topological monoid under the Minkowski sum `S + T = {x + y | x ∈ S, y ∈ T}`. The real numbers act on
it continuously by dilation.

A closed property that is true of points and stable under unions is true of all these sets, as the
finite sets are dense (`induction_of_isClosed`). If `E` is Hausdorff and `R ∪ B` is convex, then
`R + B ⊆ (R ∪ B) + (R ∩ B)` (`exists_add_le_sup_add`). In finite dimension an arbitrarily small cap
can be cut off a compact convex set `S` so as to leave a convex set that contains a given compact
`D ⊆ S` with a smaller convex hull (`exists_small_cap`; the proof cuts at an extreme point), and a
nonnegative function that is monotone and convex for Minkowski means is continuous
(`continuous_of_convexOn`). The results are used in the folder `New.Model`, for functions of compact
subsets of the plane.

Reference: Schneider, Convex Bodies: the Brunn–Minkowski Theory, 2014.
-/

open Pointwise Filter Topology Metric

/-- In finite dimension the convex hull of a compact set is compact. -/
protected theorem IsCompact.convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  -- The hull of `dim E + 1` points is an image of the standard simplex. So the union of these hulls
  -- over the points of `K` is compact.
  let ι := Fin (Module.finrank ℝ E + 1)
  let simplex : Set (ι → ℝ) := convexHull ℝ (.range (Pi.single · 1))
  have hull (z : ι → E) : (fun w => ∑ i, w i • z i) '' simplex = convexHull ℝ (.range z) := by
    simpa [← Set.range_comp'] using!
      (Fintype.linearCombination ℝ z).image_convexHull (.range (Pi.single · 1))
  have compact : IsCompact (⋃ z ∈ Set.univ.pi fun _ : ι => K, convexHull ℝ (.range z)) := by
    simp only [← hull, Set.iUnion_image_right, ← Set.image_prod]
    exact (((Set.finite_range _).isCompact_convexHull ℝ).prod
      (isCompact_univ_pi fun _ => hK)).image (by fun_prop)
  -- By Carathéodory's theorem it is the whole hull.
  convert compact
  refine subset_antisymm (fun x hx => ?_)
    (by simp +contextual [convexHull_mono, Set.range_subset_iff])
  obtain ⟨t, independent, subset, mem⟩ : ∃ t : Finset E, AffineIndependent ℝ ((↑) : t → E) ∧
      ↑t ⊆ K ∧ x ∈ convexHull ℝ ↑t := by simpa using convexHull_eq_union.le hx
  have few : (t : Set E).ncard ≤ Module.finrank ℝ E + 1 := by
    grw [Set.ncard_coe_finset, ← Fintype.card_coe, independent.card_le_finrank_succ,
      Submodule.finrank_le]
  -- List the points of `t`, with repetitions.
  obtain ⟨z, eq⟩ := t.finite_toSet.exists_range_eq (convexHull_nonempty_iff.1 ⟨x, mem⟩) few
  exact Set.mem_iUnion₂.2 ⟨z, fun i _ => subset (eq.le ⟨i, rfl⟩), by rwa [eq]⟩

namespace TopologicalSpace.NonemptyCompacts

section Union

variable {E : Type*} [TopologicalSpace E]

/-- A point is added to a compact set, so that `{a, b, c}` denotes a compact set. -/
instance : Insert E (NonemptyCompacts E) := ⟨({·} ⊔ ·)⟩

@[simp, norm_cast] theorem coe_insert (p : E) (S : NonemptyCompacts E) :
    (↑(insert p S) : Set E) = insert p ↑S := rfl

@[simp] theorem mem_sup {p : E} {S T : NonemptyCompacts E} : p ∈ S ⊔ T ↔ p ∈ S ∨ p ∈ T := .rfl

@[simp] theorem mem_insert {p q : E} {S : NonemptyCompacts E} : p ∈ insert q S ↔ p = q ∨ p ∈ S :=
  .rfl

/-- A property of nonempty compact sets is true of all of them if it defines a closed set, is true
of all singletons, and passes from two sets to their union. -/
theorem induction_of_isClosed {p : NonemptyCompacts E → Prop} (closed : IsClosed {S | p S})
    (point : ∀ x, p {x}) (union : ∀ S, p S → ∀ T, p T → p (S ⊔ T)) (S) : p S := by
  -- Finite sets are dense, and they are unions of points.
  refine dense_setOfPred_finite.induction (fun S finite => ?_) closed S
  have points : S = finite.toFinset.sup' (by simpa using S.nonempty) ({·}) :=
    le_antisymm (fun x hx => singleton_le_iff.1 (Finset.le_sup' _ (by simpa))) (by simp)
  exact points ▸ Finset.sup'_induction _ _ union fun x _ => point x

instance [T1Space E] : CompactIccSpace (NonemptyCompacts E) :=
  ⟨fun {_ S} => (isCompact_subsets_of_isCompact S.isCompact).inter_left isClosed_Ici⟩

end Union

section Algebra

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]

instance : Zero (NonemptyCompacts E) := ⟨{0}⟩

@[simp] theorem mem_zero {p : E} : p ∈ (0 : NonemptyCompacts E) ↔ p = 0 := .rfl

variable [ContinuousAdd E]

instance : Add (NonemptyCompacts E) :=
  ⟨fun S T => ⟨⟨S + T, S.isCompact.add T.isCompact⟩, S.nonempty.add T.nonempty⟩⟩

@[simp, norm_cast] theorem coe_add (S T : NonemptyCompacts E) : (↑(S + T) : Set E) = ↑S + ↑T := rfl

theorem add_sup (S T U : NonemptyCompacts E) : S + (T ⊔ U) = (S + T) ⊔ (S + U) :=
  SetLike.coe_injective Set.add_union

instance : AddCommMonoid (NonemptyCompacts E) where
  add_assoc _ _ _ := SetLike.coe_injective (add_assoc ..)
  zero_add _ := SetLike.coe_injective (zero_add ..)
  add_zero _ := SetLike.coe_injective (add_zero ..)
  add_comm _ _ := SetLike.coe_injective (add_comm ..)
  nsmul := nsmulRec

/-- The set `{q} + S` is the translate of `S` by `q`. -/
@[simp] theorem mem_singleton_add {S : NonemptyCompacts E} {p q : E} : p ∈ {q} + S ↔ p - q ∈ S :=
  show p ∈ ({q} : Set E) + (S : Set E) ↔ _ by simp [neg_add_eq_sub]

variable [Module ℝ E] [ContinuousSMul ℝ E]

instance : DistribMulAction ℝ (NonemptyCompacts E) where
  smul t S := ⟨⟨t • S, S.isCompact.smul t⟩, S.nonempty.smul_set⟩
  one_smul _ := SetLike.coe_injective (one_smul ..)
  mul_smul _ _ _ := SetLike.coe_injective (mul_smul ..)
  smul_zero _ := SetLike.coe_injective (smul_zero ..)
  smul_add _ _ _ := SetLike.coe_injective (smul_add ..)

instance : SMulWithZero ℝ (NonemptyCompacts E) where
  zero_smul S := SetLike.coe_injective (Set.zero_smul_set S.nonempty)

instance : ContinuousAdd (NonemptyCompacts E) where
  continuous_add := (continuous_add.nonemptyCompacts_map.comp continuous_prod).congr fun _ =>
    SetLike.coe_injective (Set.add_image_prod ..)

instance : ContinuousSMul ℝ (NonemptyCompacts E) where
  continuous_smul := continuous_snd.nonemptyCompacts_map' (g := fun p x => p.1 • x) (by fun_prop)

@[simp, norm_cast] theorem coe_smul (t : ℝ) (S : NonemptyCompacts E) :
    (↑(t • S) : Set E) = t • ↑S := rfl

instance : IsOrderedAddMonoid (NonemptyCompacts E) where
  add_le_add_left _ _ le _ := Set.add_subset_add_right le

/-- For all real `a` and `b`, the dilate `(a + b) S` is contained in the Minkowski sum `a S + b
S`. -/
theorem add_smul_le (a b : ℝ) (S : NonemptyCompacts E) : (a + b) • S ≤ a • S + b • S :=
  Set.add_smul_subset ..

/-- The set `a S + b T` consists of the points `a x + b y` with `x ∈ S` and `y ∈ T`. -/
theorem mem_smul_add_smul {S T : NonemptyCompacts E} {a b : ℝ} {p : E} :
    p ∈ a • S + b • T ↔ ∃ x ∈ S, ∃ y ∈ T, a • x + b • y = p :=
  show p ∈ a • (S : Set E) + b • (T : Set E) ↔ _ by simp [Set.mem_add, Set.mem_smul_set]

variable [T2Space E]

/-- For Hausdorff `E`, the convex sets form a closed subset of the space of nonempty compact
sets. -/
theorem isClosed_setOf_convex : IsClosed {S : NonemptyCompacts E | Convex ℝ (S : Set E)} := by
  have closed (a b : ℝ) : IsClosed {S : NonemptyCompacts E | a • S + b • S ≤ S} :=
    isClosed_le (by fun_prop) continuous_id
  simp only [convex_iff_pointwise_add_subset, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact closed ..

/-- If `E` is Hausdorff and `R ∪ B` is convex, then there is a nonempty compact set `I ⊆ R ∩ B` with
`R + B ⊆ (R ∪ B) + I`. -/
theorem exists_add_le_sup_add {R B : NonemptyCompacts E} (convex : Convex ℝ (R ∪ B : Set E)) :
    ∃ I ≤ R, I ≤ B ∧ R + B ≤ R ⊔ B + I := by
  -- The segment from `r ∈ R` to `b ∈ B` is connected, so it has a point `i` in both sets.
  have meet {r b} (hr : r ∈ R) (hb : b ∈ B) : (segment ℝ r b ∩ (R ∩ B)).Nonempty :=
    isPreconnected_closed_iff.1 (convex_segment r b).isPreconnected _ _ R.isCompact.isClosed
      B.isCompact.isClosed (convex.segment_subset (.inl hr) (.inr hb))
      ⟨r, left_mem_segment .., hr⟩ ⟨b, right_mem_segment .., hb⟩
  refine ⟨⟨⟨_, R.isCompact.inter B.isCompact⟩,
    (meet R.nonempty.some_mem B.nonempty.some_mem).right⟩,
    Set.inter_subset_left, Set.inter_subset_right, ?_⟩
  -- The mirror image `r + b - i` lies on the segment too.
  rintro _ ⟨r, hr, b, hb, rfl⟩
  obtain ⟨_, ⟨s, t, hs, ht, sum, rfl⟩, both⟩ := meet hr hb
  have mirror : s • b + t • r ∈ R ⊔ B := convex (.inr hb) (.inl hr) hs ht sum
  exact ⟨_, mirror, _, both, by linear_combination (norm := module) sum • (r + b)⟩

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Monotone convex functions are continuous.** Let `f ≥ 0` be a function of families `k` of
nonempty compact sets in a finite-dimensional normed space, and `J` a finite set of indices. Let
`f k ≤ f k'` whenever `k q ⊆ k' q` for all `q ∈ J`, and let `f` be convex for Minkowski means. Then
`f` is continuous. -/
theorem continuous_pi_of_convexOn {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {f : (ι → NonemptyCompacts E) → ℝ} (nonneg : ∀ k, 0 ≤ f k)
    (mono : ∀ k k', (∀ q ∈ J, k q ≤ k' q) → f k ≤ f k') (convex : ConvexOn ℝ .univ f) :
    Continuous f := by
  -- Let `B` be the unit ball. A set within `r` of `T` lies in `T + r B ⊆ (1 - r) T + r (T + B)`.
  let B : NonemptyCompacts E := ⟨⟨_, isCompact_closedBall 0 1⟩, by simp⟩
  have thick {S T : NonemptyCompacts E} {r} (near : dist S T < r) : S ≤ T + r • B := fun p hp => by
    obtain ⟨q, hq, lt⟩ := exists_dist_lt_of_hausdorffDist_lt hp near (edist_ne_top S T)
    have short : p - q ∈ r • closedBall (0 : E) 1 := by
      simpa [smul_unitClosedBall_of_nonneg (dist_nonneg.trans lt.le), dist_eq_norm] using lt.le
    exact ⟨q, hq, p - q, short, add_sub_cancel q p⟩
  have mean {S T U : NonemptyCompacts E} {r} (near : dist S T < r) (le : T ≤ U) :
      S ≤ (1 - r) • T + r • (U + B) :=
    calc S ≤ (1 - r + r) • T + r • B := by simpa using thick near
      _ ≤ (1 - r) • T + r • (T + B) := by grw [add_smul_le, smul_add, add_assoc]
      _ ≤ _ := add_le_add_right (Set.smul_set_mono (add_le_add_left le B)) _
  -- So within `r < 1` of `k` two values differ by at most `r f U`, where `U = k + B + B`.
  refine continuous_iff_continuousAt.2 fun k => Metric.tendsto_nhds.2 fun ε hε => ?_
  let U (q) := k q + (1 : ℝ) • B + B
  obtain ⟨r, pos, small⟩ := exists_pos_mul_lt hε (f U + ε)
  obtain ⟨error, short⟩ : r * f U < ε ∧ r < 1 := by constructor <;> nlinarith [nonneg U]
  have close {k₁ k₂} (near : ∀ q ∈ J, dist (k₁ q) (k₂ q) < r ∧ dist (k₂ q) (k q) < 1) :
      f k₁ - f k₂ < ε := by
    have le := calc f k₁
      _ ≤ f ((1 - r) • k₂ + r • U) :=
          mono _ _ fun q hq => mean (near q hq).1 (thick (near q hq).2)
      _ ≤ (1 - r) * f k₂ + r * f U := convex.2 trivial trivial (by linarith) pos.le (by ring)
    linarith [mul_nonneg pos.le (nonneg k₂)]
  filter_upwards [hJ.eventually_all.2 fun q _ =>
    Metric.tendsto_nhds.1 (continuousAt_apply q k) r pos] with k' near
  exact abs_sub_lt_iff.2 ⟨close (by simpa), close (by grind [dist_comm])⟩

/-- In finite dimension a function `f ≥ 0` of compact sets that is monotone and convex for Minkowski
means is continuous. -/
theorem continuous_of_convexOn {f : NonemptyCompacts E → ℝ} (nonneg : ∀ S, 0 ≤ f S)
    (mono : Monotone f) (convex : ConvexOn ℝ .univ f) : Continuous f :=
  -- Read `f` as a function of families with one index.
  have families : Continuous fun k : Unit → _ => f (k ()) :=
    continuous_pi_of_convexOn Set.finite_univ (fun _ => nonneg _)
      (fun _ _ le => mono (le () trivial)) ⟨convex_univ, fun _ _ _ _ => convex.2 trivial trivial⟩
  families.comp (continuous_pi fun _ => continuous_id)

/-- **A small cap can be cut off.** In finite dimension, let the compact convex set `S` contain `D`
and not lie in the convex hull of `D`. Call `B` a *cap* if `S = R ∪ B` for a compact convex set `R`
with `D ⊆ R ⊊ S`. Then some point outside `D` is a limit of caps, for the Hausdorff distance. -/
theorem exists_small_cap {S D : NonemptyCompacts E} (outside : ¬↑S ⊆ convexHull ℝ (D : Set E))
    (convex : Convex ℝ (S : Set E)) (le : D ≤ S) :
    ∃ v ∉ D, {v} ∈ closure {B | ∃ R ∈ Set.Ico D S, Convex ℝ (R : Set E) ∧ R ⊔ B = S} := by
  -- By the Krein–Milman theorem some extreme point `v` of `S` lies outside `D`.
  obtain ⟨v, extreme, new⟩ : ∃ v ∈ Set.extremePoints ℝ (S : Set E), v ∉ D := by
    contrapose! outside
    rw [← closure_convexHull_extremePoints S.isCompact convex]
    exact closure_minimal (convexHull_mono outside) D.isCompact.convexHull.isClosed
  obtain ⟨hv, punctured⟩ := convex.mem_extremePoints_iff_convex_sdiff.1 extreme
  refine ⟨v, new, (mem_closure_iff_nhds_basis nhds_basis_closedBall).2 fun r pos => ?_⟩
  -- Let `R` be the convex hull of `D` and `S ∖ ball v r`. It misses `v`, as `S ∖ {v}` is convex.
  let K : Set E := D ∪ S \ ball v r
  have compact : IsCompact K := D.isCompact.union (S.isCompact.diff isOpen_ball)
  have holds : K ⊆ convexHull ℝ K := subset_convexHull ℝ K
  have misses : convexHull ℝ K ⊆ ↑S \ {v} := convexHull_min
    (Set.union_subset (Set.subset_sdiff_singleton le new) (by gcongr; simpa)) punctured
  have near : v ∈ ↑S ∩ closedBall v r := ⟨hv, mem_closedBall_self pos.le⟩
  let R : NonemptyCompacts E := ⟨⟨_, compact.convexHull⟩, D.nonempty.inl.mono holds⟩
  let B : NonemptyCompacts E := ⟨⟨_, S.isCompact.inter_right isClosed_closedBall⟩, _, near⟩
  have proper : R < S := misses.trans_ssubset (Set.sdiff_singleton_ssubset.2 hv)
  have cover : R ⊔ B = S := le_antisymm (sup_le proper.le Set.inter_subset_left) fun x hx =>
    (le_total r (dist x v)).imp (fun far => holds (.inr ⟨hx, far.not_gt⟩)) (⟨hx, ·⟩)
  have small : dist B {v} ≤ r :=
    hausdorffDist_le_of_mem_dist pos.le (fun x hx => ⟨v, rfl, hx.2⟩) (forall_eq.2 ⟨v, near, near.2⟩)
  exact ⟨B, ⟨R, ⟨Set.subset_union_left.trans holds, proper⟩, convex_convexHull ℝ K, cover⟩, small⟩

end TopologicalSpace.NonemptyCompacts

end

/- Original module Lib.Analysis.SumBounds -/
@[expose] public section

/-!
# Elementary bounds for sums and products

This file collects elementary inequalities with explicit constants, for use in estimates of Gaussian
sums, theta series and Poincaré series. For finite sums it compares norms of vectors, a term with
the sum, and bounds two-sided geometric sums. From `1 + t ≤ exp t` it derives that a decaying
exponential times a power is bounded (`Real.exp_neg_mul_mul_pow_le`). For infinite series it bounds
the error of a finite partial sum (`norm_tsum_sub_sum_le`), and shows that a finite product of
absolutely convergent series may be multiplied out (`RCLike.hasSum_pi_prod`). This bounds sums over
a lattice (`Real.exists_hasSum_pi_prod_le`, `sum_inv_one_add_norm_pow_le`).
-/

open Finset

/-! ### Finite sums and exponentials -/

/-- The supremum norm is at most the sum of the norms of the coordinates. -/
theorem pi_norm_le_sum {ι E : Type*} [Fintype ι] [SeminormedAddGroup E] (x : ι → E) :
    ‖x‖ ≤ ∑ i, ‖x i‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    single_le_sum (fun j _ ↦ norm_nonneg (x j)) (mem_univ i)

/-- The square of the supremum norm of a real vector is at most the sum of the squares of its
coordinates. -/
theorem pi_norm_sq_le_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  -- The square of the norm is the norm of the vector of the squares.
  grw [sq, ← CStarRing.norm_star_mul_self, pi_norm_le_sum]
  simp [dotProduct]

/-- If all terms of a sum are at least `-h`, then a term exceeds the sum by at most `h` for each of
the other terms. -/
theorem Finset.add_le_sum_add_card_mul {ι : Type*} {s : Finset ι} {t : ι → ℝ} {h : ℝ}
    (lower : ∀ b ∈ s, -h ≤ t b) {a : ι} (mem : a ∈ s) :
    t a + h ≤ ∑ b ∈ s, t b + #s * h := by
  simpa [sum_add_distrib] using
    single_le_sum (fun b hb ↦ neg_le_iff_add_nonneg.1 (lower b hb)) mem

namespace Real

/-- The weights `exp (-s |z|)` of distinct integers `z` add up to at most `1 + 2 / s`. -/
theorem sum_exp_neg_pow_natAbs_le {s : ℝ} (pos : 0 < s) (t : Finset ℤ) :
    ∑ z ∈ t, exp (-s) ^ z.natAbs ≤ 1 + 2 / s := by
  -- Add up two geometric series.
  set x := exp (-s)
  have x_le : x * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have geometric :=
    hasSum_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.2 (neg_neg_of_pos pos) : x < 1)
  have both : HasSum (fun z : ℤ => x ^ z.natAbs) ((1 - x)⁻¹ + (1 - x)⁻¹ * x) :=
    .of_nat_of_neg_add_one geometric (geometric.mul_right x)
  grw [sum_le_hasSum t (by bound) both, ← mul_one_add, inv_mul_le_iff₀ (by simpa [x])]
  field_simp
  linarith

/-- For `a > 0`, the function `exp (-a t) * (1 + t) ^ c` of `t ≥ 0` is at most `(1 + c / a) ^ c`. -/
theorem exp_neg_mul_mul_pow_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (c : ℕ) :
    exp (-(a * t)) * (1 + t) ^ c ≤ (1 + c / a) ^ c := by
  obtain rfl | pos := c.eq_zero_or_pos
  · simpa using mul_nonneg ha.le ht
  have base : 1 + t ≤ (1 + a * t / c) * (1 + c / a) :=
    le_of_le_of_eq (le_add_of_nonneg_right (by positivity : 0 ≤ a * t / c + c / a)) (by field)
  grw [base, mul_pow, one_add_div_pow_le_exp (by nlinarith), exp_neg,
    inv_mul_cancel_left₀ (exp_ne_zero _)]

/-- A sum of nonnegative terms over the positive multiples of `q` up to `M` is at most the sum over
the first `M` positive multiples of `q`. -/
theorem sum_Icc_filter_dvd_le {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∑ m ∈ Icc 1 M with q ∣ m, f m ≤ ∑ k ∈ Icc 1 M, f (q * k) := by
  rw [← sum_image (mul_right_injective₀ hq.ne').injOn]
  refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ hf m
  obtain ⟨hm, k, rfl⟩ := mem_filter.1 hm
  exact mem_image_of_mem _ (by grind [Nat.le_mul_of_pos_left k hq, Nat.pos_of_mul_pos_left])

end Real

/-! ### Infinite series -/

/-- If every finite sum of the norms `‖f i‖` over indices outside a finite set `A` is at most `B`,
then the sum of the series differs from its partial sum over `A` by at most `B`. -/
theorem norm_tsum_sub_sum_le {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ι → E}
    (A : Finset ι) {B : ℝ} (others : ∀ S : Finset ι, (∀ i ∈ S, i ∉ A) → ∑ i ∈ S, ‖f i‖ ≤ B) :
    ‖∑' i, f i - ∑ i ∈ A, f i‖ ≤ B := by
  have partial_le (S : Finset {i // i ∉ A}) : ∑ i ∈ S, ‖f i‖ ≤ B := by
    simpa using others (S.map (.subtype _)) fun _ => Finset.property_of_mem_map_subtype S
  have summable := summable_of_sum_le (fun _ => norm_nonneg _) partial_le
  rw [← (A.summable_compl_iff.1 summable.of_norm).sum_add_tsum_compl (s := A), add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm summable).trans (summable.tsum_le_of_sum_le partial_le)

open MeasureTheory in
/-- A finite product of absolutely convergent real or complex series may be multiplied out: the
products of one term from each series are summable, and their sum is the product of the sums. -/
theorem RCLike.hasSum_pi_prod {𝕜 L κ : Type*} [RCLike 𝕜] [Fintype L] [Countable κ] {f : L → κ → 𝕜}
    {s : L → 𝕜} (hf : ∀ l, HasSum (f l) (s l)) :
    HasSum (fun n : L → κ ↦ ∏ l, f l (n l)) (∏ l, s l) := by
  -- This is Fubini's theorem for counting measures.
  let _ : MeasurableSpace κ := ⊤
  have count : Measure.pi (fun _ : L ↦ .count) = (.count : Measure (L → κ)) :=
    Measure.ext_of_singleton fun n ↦ by simp
  have integrable (l) : Integrable (f l) .count := integrable_count_iff.2 (hf l).summable.norm
  have product : Integrable (fun n : L → κ ↦ ∏ l, f l (n l)) .count :=
    count ▸ .fintype_prod integrable
  rw [(integrable_count_iff.1 product).of_norm.hasSum_iff]
  simpa [count, integral_countable, product, integrable, (hf _).tsum_eq] using
    integral_fintype_prod_eq_prod f (μ := fun _ ↦ .count)

/-- If the finite sums of the numbers `g k ≥ 0` are at most `B`, then the products `∏ g (n i)`, over
all families `n` indexed by `ι`, have a sum of at most `B ^ card ι`. -/
theorem Real.exists_hasSum_pi_prod_le (ι : Type*) {κ : Type*} [Fintype ι] [Countable κ] {g : κ → ℝ}
    {B} (nonneg : 0 ≤ g) (sum_le : ∀ t, ∑ k ∈ t, g k ≤ B) :
    ∃ G ≤ B ^ Fintype.card ι, HasSum (fun n : ι → κ ↦ ∏ i, g (n i)) G := by
  refine ⟨_, ?_, RCLike.hasSum_pi_prod fun _ ↦ (summable_of_sum_le nonneg sum_le).hasSum⟩
  grw [prod_const, Real.tsum_le_of_sum_le nonneg sum_le, card_univ]
  exact tsum_nonneg nonneg

/-- **A sum over a lattice.** The finite sums of `(1 + ‖x‖) ^ (-2 r)` over `x ∈ ℤ ^ r` are at most
`3 ^ r`. -/
theorem sum_inv_one_add_norm_pow_le {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ)) :
    ∑ x ∈ S, (1 + ‖x‖)⁻¹ ^ (2 * Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  -- A term is at most the product of the `g (x i)`, and `g` has the sum `π² / 3 - 1 ≤ 3` over `ℤ`.
  let g (m : ℤ) := (1 + ‖m‖)⁻¹ ^ 2
  have half : HasSum (fun m : ℕ ↦ g m) (.pi ^ 2 / 6) := by
    simpa [g, add_comm] using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have line : HasSum g (.pi ^ 2 / 6 + .pi ^ 2 / 6 - g 0) :=
    half.of_nat_of_neg (by simpa [g] using half)
  have sum_le (t) : ∑ m ∈ t, g m ≤ 3 := by
    grw [sum_le_hasSum t (by bound) line, Real.pi_lt_d2]
    norm_num [g]
  obtain ⟨G, G_le, product⟩ := Real.exists_hasSum_pi_prod_le ι (fun _ ↦ by positivity) sum_le
  grw [← G_le, ← sum_le_hasSum S (fun _ _ ↦ by positivity) product]
  simp only [pow_mul, ← card_univ, ← prod_const, g]
  gcongr with x _ i
  exact norm_le_pi_norm x i

end

/- Original module Lib.Combinatorics.Fermion -/
@[expose] public section

/-!
# Fermionic operators on a ladder of levels

This file constructs fermionic creation and annihilation operators as matrices, for a tensor
decomposition (`Lib.Combinatorics.FermionSplit`) and for operators on differential forms. A state
marks each of finitely many modes as filled or empty. The operators that fill or empty a mode
satisfy the canonical anticommutation relations (`ladderOperator_anticomm`).

Then each of two letters `x` gets a mode at each level `0, …, 2 M`. A filled level above `M`, or an
empty one below `M`, has its distance from `M` as energy. Let `A x` be the sum of the annihilation
operators of `x`, and `D j y` the difference of the creation operators of `y` at the levels `j + 1`
and `j`. They anticommute (`annihilateLetter_mul_createDifference`), yet on the rows and columns of
states of energy less than `M` the telescoping sum `∑ j, A x * D j y` is `δ x y` times the identity
(`sum_annihilateLetter_mul_createDifference`). Chernoff's method bounds the number of states of low
energy independently of `M` (`log_card_lowEnergyStates_le`).

Reference: Jordan, Wigner 1928 (modes); Chernoff 1952; for the levels compare Claude, A 2^{o(n)}
time algorithm for 3-SAT, 2026, Thm B, App. B (on partitions), as in Majdoddin, arXiv 2610.41622,
§§3.5, 4.7.
-/

open Finset Real Function
open Fintype (equivFin)
open scoped Matrix

noncomputable section

namespace Fermion

/-! ### Modes -/

section Modes

variable {I : Type} [Fintype I] [DecidableEq I] {h : I → Bool} {μ ν : I} {b : Bool}
  {R : Type*} [CommRing R]

/-- The Jordan–Wigner sign of the mode `μ` in the state `h`: `-1` to the number of filled modes
before `μ`, in a fixed order of the modes (the unspecified one of `Fintype.equivFin`). -/
def sign (h : I → Bool) (μ : I) : ℤ := ∏ ν with equivFin I ν < equivFin I μ, if h ν then -1 else 1

variable (R) in
/-- The creation operator (`b = true`) or annihilation operator (`b = false`) of the mode `μ`, as a
matrix over `R` in the basis of states. It fills or empties the mode, with the Jordan–Wigner sign,
and is zero on the states where the mode is already filled or empty. -/
def ladderOperator (μ : I) (b : Bool) : Matrix (I → Bool) (I → Bool) R :=
  .of fun g h => if h μ ≠ b ∧ g = update h μ b then sign h μ else 0

/-- Switching the mode `ν` changes the sign of exactly the modes after `ν`. -/
theorem sign_update (ne : h ν ≠ b) (μ : I) :
    sign (update h ν b) μ = (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ := by
  have factor (i) : (if update h ν b i then -1 else 1 : ℤ) =
      (if i = ν then -1 else 1) * if h i then -1 else 1 := by grind
  simp only [sign, factor, prod_mul_distrib, prod_ite_eq', mem_filter_univ]

/-- A product of two operators switches first the mode `ν` and then the mode `μ`, and is zero if one
of them is found already switched. Its sign is the product of the signs of the two modes in the
first state, negated if `ν` comes before `μ`. -/
theorem ladderOperator_mul_apply (μ ν : I) (b b' : Bool) (g h : I → Bool) :
    (ladderOperator R μ b * ladderOperator R ν b') g h =
      if h ν ≠ b' ∧ update h ν b' μ ≠ b ∧ g = update (update h ν b') μ b then
        (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ * sign h ν else 0 := by
  -- The only intermediate state is `update h ν b'`, where `sign_update` gives the sign of `μ`.
  by_cases state : h ν = b' <;>
    simp [Matrix.mul_apply, ladderOperator, ite_and, sign_update, state]

/-- **The canonical anticommutation relations.** The creation and the annihilation operator of one
mode have anticommutator one, and all other pairs of these operators anticommute. -/
theorem ladderOperator_anticomm (μ ν : I) (b b' : Bool) :
    ladderOperator R μ b * ladderOperator R ν b' + ladderOperator R ν b' * ladderOperator R μ b =
      if μ = ν ∧ b ≠ b' then 1 else 0 := by
  ext g h
  rw [Matrix.add_apply]
  obtain rfl | ne := eq_or_ne μ ν
  · rw [ladderOperator_mul_apply, ladderOperator_mul_apply]
    obtain rfl | differ := eq_or_ne b b'
    · -- The second operator finds the mode already switched, so both products vanish.
      simp
    -- Exactly one product switches the mode and switches it back, with the same sign twice.
    have square : sign h μ * sign h μ = 1 := prod_mul_distrib.symm.trans (prod_eq_one (by grind))
    have state : h μ = b ∨ h μ = b' := by grind [cases Bool]
    obtain rfl | rfl := state <;> simp [differ, differ.symm, square, Matrix.one_apply]
  · -- Both products make the same two switches, and the order of the two modes gives a minus sign
    -- to exactly one of them.
    have cancel : (ladderOperator R μ b * ladderOperator R ν b') g h =
        -(ladderOperator R ν b' * ladderOperator R μ b) g h := by
      simp only [ladderOperator_mul_apply, update_of_ne ne, update_of_ne ne.symm, update_comm ne]
      obtain lt | lt := ((equivFin I).injective.ne ne).lt_or_gt <;>
        simp [lt, lt.not_gt, neg_ite, and_left_comm, mul_comm]
    simp [cancel, ne]

/-- The adjoint of a creation operator is the annihilation operator of the same mode. -/
theorem star_ladderOperator [StarRing R] (μ : I) :
    star (ladderOperator R μ true) = ladderOperator R μ false := by
  ext g h
  by_cases filled : g μ = false ∧ h = update g μ true
  · simp [ladderOperator, filled, sign_update, update_eq_self_iff.2]
  · have : ¬ (h μ = true ∧ g = update h μ false) := fun emptied =>
      filled (by simp [emptied, update_eq_self_iff.2])
    simp [ladderOperator, *]

end Modes

/-! ### Levels -/

variable {M N : ℕ}

/-- A basis state of a system of fermions, given by its occupation numbers. A particle has one of
two species (its *letter*) and a position `0, …, 2 M` on a ladder (its *level*). Each pair of a
level and a letter is a *mode*, which holds at most one particle; the state marks it as filled
(`true`) or empty (`false`). The ladder has `M` levels on each side of the middle level `M`. As in
the Dirac sea, the energy is zero when those below are filled and those above are empty
(`energy`). -/
abbrev State (M : ℕ) : Type := Fin (2 * M + 1) × Fin 2 → Bool

/-- The energy of a state: the sum of the distances from `M` of the levels of its empty modes below
`M` and of its filled modes above `M`. So `M` plays the part of the Fermi level. -/
def energy (h : State M) : ℕ :=
  ∑ μ with h μ ≠ decide (μ.1 < M), (μ.1 - M : ℤ).natAbs

variable (M) in
/-- The operator that takes out the letter `x`: the sum of its annihilation operators over all
levels. -/
def annihilateLetter (x : Fin 2) : Matrix (State M) (State M) ℤ :=
  ∑ k, ladderOperator ℤ (k, x) false

/-- The creation operator of the letter `y` at level `j + 1` minus that at level `j`. -/
def createDifference (j : Fin (2 * M)) (y : Fin 2) : Matrix (State M) (State M) ℤ :=
  ladderOperator ℤ (j.succ, y) true - ladderOperator ℤ (j.castSucc, y) true

/-- The anticommutator of `annihilateLetter M x` and a creation operator of the letter `y` is one if
`x = y` and zero otherwise, whatever the level. -/
theorem annihilateLetter_mul_ladderOperator (x y : Fin 2) (k : Fin (2 * M + 1)) :
    annihilateLetter M x * ladderOperator ℤ (k, y) true =
      (if x = y then 1 else 0) - ladderOperator ℤ (k, y) true * annihilateLetter M x := by
  simp [annihilateLetter, eq_sub_iff_add_eq, sum_mul, mul_sum, ← sum_add_distrib,
    ladderOperator_anticomm, ite_and]

/-- The operators `annihilateLetter M x` and `createDifference j y` anticommute, also for
`x = y`. -/
theorem annihilateLetter_mul_createDifference (x y : Fin 2) (j : Fin (2 * M)) :
    annihilateLetter M x * createDifference j y = createDifference j y * -annihilateLetter M x := by
  simp only [createDifference, mul_sub, annihilateLetter_mul_ladderOperator]
  noncomm_ring

/-- Filling an empty mode at the level `k` raises the energy by `k - M`. -/
theorem energy_add_eq_of_ladderOperator_ne_zero {μ} {g h : State M}
    (ne : ladderOperator ℤ μ true g h ≠ 0) : energy g + M = energy h + μ.1 := by
  obtain ⟨was_empty, rfl⟩ : h μ = false ∧ g = update h μ true := by
    simpa using (ite_ne_right_iff.1 ne).1
  -- Only the contribution of `μ` changes: it falls by `M - k` or rises by `k - M`.
  simp only [energy, sum_filter, ← add_sum_erase _ _ (mem_univ μ)]
  rw [sum_congr rfl fun ν hν => by rw [update_of_ne (ne_of_mem_erase hν)]]
  grind

/-- Between states of energy less than `M`, putting in the letter `y` by a difference of creation
operators and then taking out the letter `x`, summed over all levels `j`, is the identity if `x = y`
and zero otherwise. So a letter passes through a state without changing it. -/
theorem sum_annihilateLetter_mul_createDifference {g h : State M}
    (hg : energy g < M) (hh : energy h < M) (x y : Fin 2) :
    ∑ j : Fin (2 * M), (annihilateLetter M x * createDifference j y) g h =
      if h = g ∧ x = y then 1 else 0 := by
  -- The sum telescopes to the highest and the lowest level. Filling the highest level raises the
  -- energy by `M`, which `g` does not have, and filling the lowest level lowers it by `M`, which
  -- `h` does not have.
  let create (k : Fin (2 * M + 1)) := ladderOperator ℤ (k, y) true
  have telescope : ∑ j, createDifference j y = create (.last _) - create 0 := by
    simp only [createDifference, sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
    rw [add_comm, ← Fin.sum_univ_succ create, Fin.sum_univ_castSucc, add_comm]
  have highest (k) : create (.last _) g k = 0 := of_not_not fun ne => by
    have : energy g + M = energy k + 2 * M := energy_add_eq_of_ladderOperator_ne_zero ne
    omega
  have lowest (k) : create 0 k h = 0 := of_not_not fun ne => by
    have : energy k + M = energy h := energy_add_eq_of_ladderOperator_ne_zero ne
    omega
  calc _ = ((if x = y then 1 else 0) - create (.last _) * annihilateLetter M x -
          annihilateLetter M x * create 0) g h := by
        rw [← Matrix.sum_apply, ← mul_sum, telescope, mul_sub, annihilateLetter_mul_ladderOperator]
    _ = (if x = y then 1 else 0 : Matrix _ _ ℤ) g h := by simp [Matrix.mul_apply, highest, lowest]
    _ = _ := by by_cases same : x = y <;> simp [same, Matrix.one_apply, eq_comm]

/-- If the operator `createDifference j y` has a nonzero entry from the state `h` to the state `g`,
then `energy g - energy h` is `j - M` or `j + 1 - M`. -/
theorem energy_mem_Icc_of_createDifference_ne_zero {j : Fin (2 * M)} {y : Fin 2} {g h : State M}
    (ne : createDifference j y g h ≠ 0) :
    energy g + M ∈ Set.Icc (energy h + j) (energy h + j + 1) := by
  -- The difference of creation operators fills the level `j + 1` or `j`.
  obtain upper | lower : ladderOperator ℤ (j.succ, y) true g h ≠ 0 ∨
      ladderOperator ℤ (j.castSucc, y) true g h ≠ 0 :=
    not_and_or.1 fun zero => ne (by simp [createDifference, zero])
  · simp [energy_add_eq_of_ladderOperator_ne_zero upper, add_assoc]
  · simp [energy_add_eq_of_ladderOperator_ne_zero lower]

/-! ### Counting states -/

variable {β : ℝ}

variable (M N) in
/-- The lists of `N` states whose total energy is at most `m`. -/
abbrev lowEnergyStates (m : ℕ) : Finset (Fin N → State M) := {h | ∑ i, energy (h i) ≤ m}

/-- There is a list of states of energy at most `m`: the state filled exactly below level `M` has
energy zero. -/
theorem lowEnergyStates_nonempty (m : ℕ) : (lowEnergyStates M N m).Nonempty :=
  ⟨fun _ μ => μ.1 < M, by simp [energy]⟩

/-- **Chernoff's method**, for one count. For every `β > 0`, the logarithm of the number of lists of
`N` states with energy at most `m` is at most `β m + 2 N (1 + 2 / β)`, where `2` is the number of
letters. -/
theorem log_card_lowEnergyStates_le (hβ : 0 < β) (m : ℕ) :
    log #(lowEnergyStates M N m) ≤ β * m + N * (2 * (1 + 2 / β)) := by
  -- Give a list the weight `x ^ energy`. The modes are independent. A mode at the level `k` has the
  -- energy `0` for one occupation `c` and `d = |k - M|` for the other: weights `1` and `x ^ d`.
  let x := exp (-β)
  have level (c : Bool) (d : ℕ) : ∑ b, x ^ (if b ≠ c then d else 0) ≤ exp (x ^ d) := by
    cases c <;> simp [add_comm (1 : ℝ), add_one_le_exp]
  have weights : ∑ k : Fin (2 * M + 1), x ^ (k - M : ℤ).natAbs ≤ 1 + 2 / β := by
    grw [← sum_exp_neg_pow_natAbs_le hβ (univ.image fun k : Fin (2 * M + 1) => k - M),
      sum_image (by grind [Set.InjOn])]
  rw [log_le_iff_le_exp (mod_cast (lowEnergyStates_nonempty m).card_pos), exp_add,
    ← inv_mul_le_iff₀ (exp_pos _)]
  calc _ = #(lowEnergyStates M N m) • x ^ m := by simp [x, ← exp_nat_mul, exp_neg, mul_comm]
    _ ≤ ∑ h : Fin N → State M, x ^ ∑ i, energy (h i) :=
        (card_nsmul_le_sum _ _ _ fun h hh =>
          pow_le_pow_of_le_one (exp_nonneg _) (by simpa [x] using hβ.le) (mem_filter.1 hh).2).trans
          (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    _ = (∏ μ : Fin (2 * M + 1) × Fin 2,
          ∑ b, x ^ if b ≠ decide (μ.1 < M) then (μ.1 - M : ℤ).natAbs else 0) ^ N := by
        -- Expand the product over the modes and the power.
        simp only [energy, sum_filter, ← prod_pow_eq_pow_sum, Fintype.prod_sum, Fintype.sum_pow]
    _ ≤ exp (N * (2 * (1 + 2 / β))) := by
        -- Bound each factor by `level`, and add up the exponents of each letter by `weights`.
        grw [level, ← exp_sum, ← exp_nat_mul, Fintype.sum_prod_type_right, weights, sum_const]
        simp [mul_add]

variable (M N) in
/-- Let `S m` be the logarithm of the number of lists of `N` states with energy at most `m`, and let
`0 < β ≤ 1`. There is an `m` at which `S m - β m` is at least as large as at all `k ≤ D`, and
`β m ≤ S m ≤ 24 N / β` there. The constant `24` is twice `12`, as the last term of Chernoff's bound
at `β / 2` is at most `12 N / β`. -/
theorem exists_log_card_lowEnergyStates_le (hβ : β ∈ Set.Ioc 0 1) (D : ℕ) : ∃ m : ℕ,
    log #(lowEnergyStates M N m) ∈ Set.Icc (β * m) (N * (24 / β)) ∧
      ∀ k ≤ D, log #(lowEnergyStates M N k) - β * k ≤ log #(lowEnergyStates M N m) - β * m := by
  -- Take the maximum of the difference `e`. It is at least `e 0 ≥ 0`.
  let e (m : ℕ) := log #(lowEnergyStates M N m) - β * m
  obtain ⟨m, -, largest⟩ := Set.exists_max_image _ e (Set.finite_Iic D) Set.nonempty_Iic
  have nonneg : 0 ≤ e m := .trans (by simpa [e] using log_natCast_nonneg _) (largest 0 D.zero_le)
  have chernoff := calc log #(lowEnergyStates M N m)
    _ ≤ β / 2 * m + N * (2 * (2 / β + 2 / (β / 2))) := by
        grw [log_card_lowEnergyStates_le (half_pos hβ.1),
          ← (one_le_div hβ.1).2 (hβ.2.trans one_le_two)]
    _ = β / 2 * m + 12 * N / β := by field
  exact ⟨m, ⟨sub_nonneg.1 nonneg, by linear_combination 2 * chernoff + nonneg⟩, largest⟩

end Fermion

end
end

/- Original module Lib.LinearAlgebra.Aeval -/
@[expose] public section

/-!
# Polynomials in a matrix

This file collects elementary facts on the value `aeval A p` of a polynomial `p` at a square matrix
`A`, over a commutative semiring or a field `K`, for use throughout the linear algebra and Lie
theory.

Evaluation commutes with a change of scalars (`map_aeval`), and `A X = X B` implies
`p(A) X = X p(B)` (`aeval_intertwine`). The matrix `p(A)` multiplies an eigenvector with eigenvalue
`a` by `p(a)` (`aeval_mulVec_eq_eval_smul`).
-/

open Polynomial

/-- If a linear map `T` intertwines two endomorphisms, it intertwines their polynomials. -/
theorem Module.End.apply_aeval {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {f : End R V} {g : End R W} {T : V →ₗ[R] W}
    (eq : ∀ v, T (f v) = g (T v)) (p : R[X]) (v : V) : T (aeval f p v) = aeval g p (T v) :=
  (LinearMap.ofAEval f ((AEval'.of g).toLinearMap ∘ₗ T)
    fun x ↦ by simp [AEval'.X_smul_of, eq]).map_smul p (AEval'.of f v)

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Values of polynomials -/

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Applying a ring homomorphism to the entries of `p(A)` is the same as applying it to the entries
of `A` and the coefficients of `p`. -/
theorem map_aeval {A : Matrix ι ι R} (φ : R →+* S) (p : R[X]) :
    (aeval A p).map φ = aeval (A.map φ) (p.map φ) :=
  map_aeval_eq_aeval_map (ψ := φ.mapMatrix)
    (RingHom.ext fun c => by simp [algebraMap_eq_diagonal, Pi.algebraMap_def]) p A

/-- A polynomial in the linear map of a matrix is the linear map of that polynomial in the
matrix. -/
theorem aeval_mulVecLin (A : Matrix ι ι R) (p : R[X]) :
    aeval A.mulVecLin p = (aeval A p).mulVecLin :=
  aeval_algHom_apply toLinAlgEquiv' A p

variable {A : Matrix ι ι S} {B : Matrix κ κ S} {X : Matrix ι κ S}

/-- If `A X = X B`, then `A ^ m X = X B ^ m` for every `m`. -/
theorem pow_mul_eq_mul_pow_of_mul_eq_mul (intertwines : A * X = X * B) (m : ℕ) :
    A ^ m * X = X * B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, intertwines, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]

variable [Algebra R S]

/-- If `A X = X B`, then `p(A) X = X p(B)` for every polynomial `p`. -/
theorem aeval_intertwine (intertwines : A * X = X * B) (p : Polynomial R) :
    aeval A p * X = X * aeval B p := by
  simp only [aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    pow_mul_eq_mul_pow_of_mul_eq_mul intertwines]

end Semiring

/-! ### The algebra generated by matrices -/

variable {K L : Type*} [Field K] [Field L] {A : Matrix ι ι K} (φ : K →+* L)

/-- Let `a' i` be a conjugate of `a` by `g i`, in the sense that `a' i * g i = g i * a`, and let
each `a' i - a` lie in the algebra generated by the `g i`. Then the commutator with `a` maps that
algebra into itself. -/
theorem _root_.Algebra.lie_mem_adjoin {R B ι : Type*} [CommRing R] [Ring B] [Algebra R B]
    {g a' : ι → B} {a z : B} (conj : ∀ i, a' i * g i = g i * a)
    (sub_mem : ∀ i, a' i - a ∈ Algebra.adjoin R (Set.range g))
    (mem : z ∈ Algebra.adjoin R (Set.range g)) : ⁅a, z⁆ ∈ Algebra.adjoin R (Set.range g) := by
  -- The commutator is a derivation, and `⁅a, g i⁆ = -(a' i - a) * g i`.
  induction mem using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simpa [Ring.lie_def, sub_mul, conj] using
      neg_mem (mul_mem (sub_mem i) (Algebra.subset_adjoin ⟨i, rfl⟩))
  | algebraMap c => simp [Ring.lie_def, Algebra.commutes]
  | add x y _ _ hx hy =>
    simpa [Ring.lie_def, mul_add, add_mul, add_sub_add_comm] using add_mem hx hy
  | mul x y x_mem y_mem hx hy =>
    simpa [Ring.lie_def, mul_sub, sub_mul, mul_assoc] using
      add_mem (mul_mem hx y_mem) (mul_mem x_mem hy)

section

variable {R : Type*} [CommRing R] {A X : Matrix ι ι R} {W : Submodule R (ι → R)}

/-- A submodule is stable under the algebra generated by matrices that preserve it. -/
theorem mulVec_mem_of_mem_adjoin {S} (mem : A ∈ Algebra.adjoin R S)
    (stable : ∀ X ∈ S, ∀ w ∈ W, X *ᵥ w ∈ W) : ∀ w ∈ W, A *ᵥ w ∈ W := by
  induction mem using Algebra.adjoin_induction with
  | mem x hx => exact stable x hx
  | algebraMap c => simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using fun w => W.smul_mem c
  | add x y _ _ hx hy => exact fun w hw => add_mulVec x y w ▸ add_mem (hx w hw) (hy w hw)
  | mul x y _ _ hx hy => exact fun w hw => mulVec_mulVec w x y ▸ hx _ (hy w hw)

/-- A submodule that is stable under `X` is stable under every polynomial `A` in `X`. -/
theorem mulVec_mem_of_mem_adjoin_singleton (mem : A ∈ Algebra.adjoin R {X})
    (stable : ∀ w ∈ W, X *ᵥ w ∈ W) : ∀ w ∈ W, A *ᵥ w ∈ W :=
  mulVec_mem_of_mem_adjoin mem (by simpa)

end

/-- If `A` lies in the algebra generated by `S`, the same holds after applying a homomorphism of
fields to the entries of all matrices. -/
theorem map_mem_adjoin {S : Set (Matrix ι ι K)} (mem : A ∈ Algebra.adjoin K S) :
    A.map φ ∈ Algebra.adjoin L ((·.map φ) '' S) := by
  let := φ.toAlgebra
  rw [← Algebra.adjoin_adjoin_of_tower K]
  exact Algebra.subset_adjoin (((Algebra.ofId K L).mapMatrix.map_adjoin S).le ⟨A, mem, rfl⟩)

/-! ### The spectrum -/

/-- If `A v = a v`, then `p(A) v = p(a) v`. -/
theorem aeval_mulVec_eq_eval_smul {S : Type*} [CommRing S] {A : Matrix ι ι S} {v : ι → S} {a : S}
    (eigen : A *ᵥ v = a • v) (p : S[X]) : aeval A p *ᵥ v = p.eval a • v := by
  simpa [aeval_mulVecLin] using Module.End.aeval_apply_of_mem_apply_eq_smul (f := A.mulVecLin) eigen

/-- The spectrum of a matrix over a field is its set of eigenvalues. -/
theorem mem_spectrum_iff_exists_mulVec_eq {a : K} :
    a ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = a • v := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp [and_comm]

/-- Matrices intertwined by an invertible matrix have the same trace. -/
theorem _root_.SemiconjBy.trace_eq {R : Type*} [CommRing R] {g A B : Matrix ι ι R}
    (eq : SemiconjBy g A B) (unit : IsUnit g) : B.trace = A.trace := by
  rw [← trace_conj unit A, eq, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 unit)]

/-- Over a field `K`, the trace of an idempotent matrix is its rank, cast to `K`. -/
theorem _root_.IsIdempotentElem.trace_eq_rank (idem : IsIdempotentElem A) : A.trace = A.rank := by
  rw [← trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ (idem.map toLinAlgEquiv')).trace

end Matrix

end

/- Original module Lib.Growth.Scale -/
@[expose] public section

/-!
# Growth scales

This file is the bookkeeping behind the effective bounds, used above all from step 9 of the overview
on: it lets a lemma be stated without its constants. A *scale* `σ` (`GrowthScale`) is a pair of
increasing sequences of integers. The *dimension* `σ.dim s` bounds exponents and numbers of
variables; the larger *size* `σ s` bounds degrees, logarithmic heights and cardinalities. A quantity
has *level* `s`, or is *small*, if it is at most `σ s`. A lemma that takes data of level `s` to a
result of level `s + c` has *cost* `c`. Where *level* has its usual sense (level structures, theta
functions), files say *index* for `s`, *term* for `σ s` and *step* for the passage to `s + 1`.

Each basic rule costs one level: `a + b` and `a * b` (`add_le`, `mul_le`), and `a ^ n` and `n !` for
`n ≤ σ.dim s`. Costs add: `a, b ≤ σ s` gives `a * b + a ≤ σ (s + 2)`. The scale is chosen last. On
`σ.polySameDim X`, data at most `X` have level `0` and each size is polynomial in `X`
(`polySameDim_le_pow_size`); for `σ = slowest` the example reads `a * b + a ≤ (X + 2) ^ 64`. On a
fast scale a given function may cost only one level; it is then *absorbed* (`Absorbs`). Read next
`Lib.Growth.Ackermann`, for the scales of the final theorems, and `Lib.Growth.Exponential`, for
multiplicative heights. The tactic `small` (`Lib.Elimination.Tactic`) applies the rules.
-/

/-- **Costs add under iteration.** If `f` takes the numbers up to `u s` to numbers up to
`u (s + c)`, for all `s`, then its `k`-th iterate takes them to numbers up to `u (s + c * k)`. -/
theorem Nat.iterate_le_apply_add_mul {f u : ℕ → ℕ} {c s a : ℕ}
    (hf : ∀ s, ∀ x ≤ u s, f x ≤ u (s + c)) (ha : a ≤ u s) (k : ℕ) :
    f^[k] a ≤ u (s + c * k) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply', mul_add_one, ← add_assoc]
    exact hf _ _ ih

/-! ### Scales and levels -/

/-- A growth scale: two increasing sequences of integers `dim s ≤ size s`, indexed by the level `s`,
in terms of which effective bounds are stated. The size `σ.size s` is written `σ s`. Both are only
bounds; `dim s` is not the dimension of a space. Going up one level allows doubling a dimension and
raising a size to the power of a dimension. This is what elimination needs: two copies of a system
have twice as many variables, and `n` equations of degree `d` define a variety of degree up to
`d ^ n`. An example is `dim s = 2 ^ (s + 1)` with `size s = 2 ^ (2 ^ ((s + 1) ^ 2))`. -/
structure GrowthScale where
  /-- The bound for exponents and numbers of variables at a level. -/
  dim : ℕ → ℕ
  /-- The bound for degrees, logarithmic heights and cardinalities at a level. -/
  size : ℕ → ℕ
  two_le_dim (s : ℕ) : 2 ≤ dim s
  dim_le_size (s : ℕ) : dim s ≤ size s
  /-- The dimension at least doubles from one level to the next. -/
  two_mul_dim_le (s : ℕ) : 2 * dim s ≤ dim (s + 1)
  /-- The size raised to the power of the dimension is at most the next size. -/
  size_pow_dim_le (s : ℕ) : size s ^ dim s ≤ size (s + 1)

namespace GrowthScale

instance : CoeFun GrowthScale fun _ => ℕ → ℕ := ⟨size⟩

/-- The scale `σ` absorbs `f` if `x ≤ σ s` implies `f x ≤ σ.dim (s + 1)`. So applying `f` costs one
level, and the result may serve as an exponent. -/
def Absorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ s → f x ≤ σ.dim (s + 1)

/-- The scale `σ` absorbs `f` on dimensions if `x ≤ σ.dim s` implies `f x ≤ σ.dim (s + 1)`. Unlike
`Absorbs`, this puts no upper bound on the sizes. -/
def DimAbsorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ.dim s → f x ≤ σ.dim (s + 1)

variable {σ : GrowthScale} {s t a b : ℕ} {f g : ℕ → ℕ}

theorem dim_mono (σ : GrowthScale) : Monotone σ.dim :=
  monotone_nat_of_le_succ fun s => by linarith [σ.two_mul_dim_le s]

theorem two_le (σ : GrowthScale) (s : ℕ) : 2 ≤ σ s := (σ.two_le_dim s).trans (σ.dim_le_size s)

theorem one_le (σ : GrowthScale) (s : ℕ) : 1 ≤ σ s := one_le_two.trans (σ.two_le s)

instance (σ : GrowthScale) (s : ℕ) : NeZero (σ s) := ⟨ne_of_gt (σ.one_le s)⟩

/-- A number of level `s`, raised to an exponent at most `σ.dim s`, has level `s + 1`. -/
theorem pow_le_size_succ_of_le_dim (ha : a ≤ σ s) (hb : b ≤ σ.dim s) : a ^ b ≤ σ (s + 1) :=
  (pow_le_pow ha (σ.one_le s) hb).trans (σ.size_pow_dim_le s)

/-- The square of a size is at most the next size. -/
theorem mul_self_le (σ : GrowthScale) (s : ℕ) : σ s * σ s ≤ σ (s + 1) :=
  sq (σ s) ▸ pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s)

theorem strictMono (σ : GrowthScale) : StrictMono σ :=
  strictMono_nat_of_lt_succ fun s => (Nat.lt_mul_self_iff.2 (σ.two_le s)).trans_le (σ.mul_self_le s)

theorem mono (σ : GrowthScale) : Monotone σ := σ.strictMono.monotone

/-- Multiplying a dimension by `2 ^ k` costs `k` levels. -/
theorem two_pow_mul_le_dim (ha : a ≤ σ.dim s) (k : ℕ) : 2 ^ k * a ≤ σ.dim (s + k) := by
  simpa using Nat.iterate_le_apply_add_mul (f := (2 * ·))
    (fun s _ hx => (Nat.mul_le_mul_left 2 hx).trans (σ.two_mul_dim_le s)) ha k

/-- The dimension at level `s` is at least `2 ^ (s + 1)`. -/
theorem two_pow_le_dim (σ : GrowthScale) (s : ℕ) : 2 ^ (s + 1) ≤ σ.dim s := by
  simpa [pow_succ] using two_pow_mul_le_dim (σ.two_le_dim 0) s

/-- A number at most `s + 2` is at most the dimension at level `s`, in every scale. -/
theorem le_dim_of_le_add_two (ha : a ≤ s + 2) : a ≤ σ.dim s :=
  ha.trans (Nat.lt_two_pow_self.trans_le (σ.two_pow_le_dim s))

/-- A number at most `2 ^ k` is at most the dimension at every level `s` with `k ≤ s + 1`. -/
theorem le_dim_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) (hk : k ≤ s + 1) : a ≤ σ.dim s :=
  ha.trans ((Nat.pow_le_pow_right two_pos hk).trans (σ.two_pow_le_dim s))

/-- A number at most `2 ^ k` is at most the dimension at level `s + k`. -/
theorem le_dim_add_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) : a ≤ σ.dim (s + k) :=
  le_dim_of_le_two_pow ha (by omega)

/-! ### The cost of arithmetic operations -/

/-- A number of level `s` is at most `2 ^ σ s`. -/
theorem le_two_pow_of_le (ha : a ≤ σ s) : a ≤ 2 ^ σ s := ha.trans Nat.lt_two_pow_self.le

/-- A number of level `s` has every level `t ≥ s`. -/
theorem le_size_of_level_le (ha : a ≤ σ s) (hst : s ≤ t) : a ≤ σ t := ha.trans (σ.mono hst)

/-- A bound by a dimension persists at higher levels. -/
theorem le_dim_of_level_le (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ.dim t :=
  ha.trans (σ.dim_mono hst)

/-- A number at most the dimension at level `s` has every level `t ≥ s`. -/
theorem le_size_of_le_dim (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ t :=
  le_size_of_level_le (ha.trans (σ.dim_le_size s)) hst

/-- The sum of two numbers of level `s` has level `s + 1`. -/
theorem add_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a + b ≤ σ (s + 1) := by
  nlinarith [σ.mul_self_le s, σ.two_le s]

/-- The product of two numbers of level `s` has level `s + 1`. -/
theorem mul_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a * b ≤ σ (s + 1) :=
  (Nat.mul_le_mul ha hb).trans (σ.mul_self_le s)

/-- There is a power of two between two consecutive sizes. -/
theorem exists_lt_two_pow_le (σ : GrowthScale) (s : ℕ) :
    ∃ m : ℕ, σ s < 2 ^ m ∧ 2 ^ m ≤ σ (s + 1) :=
  have ⟨m, le, lt⟩ := exists_nat_pow_near (σ.one_le s) one_lt_two
  ⟨m + 1, lt, mul_le le (σ.two_le s)⟩

/-- The factorial of a number at most `σ.dim s` has level `s + 1`. -/
theorem factorial_le (ha : a ≤ σ.dim s) : a.factorial ≤ σ (s + 1) :=
  a.factorial_le_pow.trans (pow_le_size_succ_of_le_dim (le_size_of_le_dim ha le_rfl) ha)

/-- A sum of at most `σ s` numbers of level `s` has level `s + 1`. -/
theorem sum_le {ι : Type*} {I : Finset ι} {u : ι → ℕ} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, u i ≤ σ s) : ∑ i ∈ I, u i ≤ σ (s + 1) :=
  (Finset.sum_le_card_nsmul I u _ hu).trans (mul_le hI le_rfl)

/-- For `s ≤ t`, a union of at most `σ s` sets with at most `σ t` elements each has at most
`σ (t + 1)` elements. -/
theorem encard_biUnion_le {ι α : Type*} {I : Set ι} {A : ι → Set α} (hI : I.encard ≤ σ s)
    (hA : ∀ i ∈ I, (A i).encard ≤ σ t) (hst : s ≤ t) : (⋃ i ∈ I, A i).encard ≤ σ (t + 1) := by
  lift I to Finset ι using Set.finite_of_encard_le_coe hI
  have card_le : I.card ≤ σ t := le_size_of_level_le (by simpa using hI) hst
  calc (⋃ i ∈ I, A i).encard ≤ ∑ i ∈ I, (A i).encard := I.set_encard_biUnion_le A
    _ ≤ I.card * σ t := by simpa using Finset.sum_le_card_nsmul I _ _ hA
    _ ≤ σ (t + 1) := mod_cast mul_le card_le le_rfl

/-- The sum of two numbers at most `σ.dim s` is at most the next dimension. -/
theorem add_le_dim (ha : a ≤ σ.dim s) (hb : b ≤ σ.dim s) : a + b ≤ σ.dim (s + 1) := by
  linarith [σ.two_mul_dim_le s]

/-!
### Real numbers

Here the sizes are read as real numbers. The lemmas `add_le_cast`, `mul_le_cast` and `pow_le_cast`
are the real forms of the rules for sums, products and powers.
-/

section Real

variable {x y : ℝ}

theorem cast_le (ha : a ≤ σ s) : (a : ℝ) ≤ σ s := Nat.cast_le.2 ha

theorem ofNat_le [a.AtLeastTwo] (ha : a ≤ σ s) : (ofNat(a) : ℝ) ≤ σ s := cast_le ha

theorem one_le_cast (σ : GrowthScale) (s : ℕ) : (1 : ℝ) ≤ σ s :=
  Nat.one_le_cast.2 (σ.one_le s)

theorem cast_pos (σ : GrowthScale) (s : ℕ) : (0 : ℝ) < σ s := one_pos.trans_le (σ.one_le_cast s)

/-- Every real number has level `s` for all large `s`. -/
theorem eventually_le (σ : GrowthScale) (x : ℝ) : ∀ᶠ s in Filter.atTop, x ≤ σ s :=
  (tendsto_natCast_atTop_atTop.comp σ.strictMono.tendsto_atTop).eventually_ge_atTop x

/-- A real number of level `s` has every level `t ≥ s`. -/
theorem le_cast_size_of_level_le (hx : x ≤ σ s) (hst : s ≤ t) : x ≤ σ t :=
  hx.trans (cast_le (σ.mono hst))

/-- The sum of two real numbers of level `s` has level `s + 1`. -/
theorem add_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) : x + y ≤ σ (s + 1) :=
  (add_le_add hx hy).trans (mod_cast add_le le_rfl le_rfl)

/-- The product of two real numbers of level `s`, the second nonnegative, has level `s + 1`. -/
theorem mul_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) (nonneg : 0 ≤ y) : x * y ≤ σ (s + 1) :=
  (mul_le_mul hx hy nonneg (Nat.cast_nonneg _)).trans (mod_cast σ.mul_self_le s)

/-- A nonnegative real of level `s`, raised to an exponent at most `σ.dim s`, has level `s + 1`. -/
theorem pow_le_cast (hx : x ≤ σ s) (hb : b ≤ σ.dim s) (nonneg : 0 ≤ x) : x ^ b ≤ σ (s + 1) :=
  (pow_le_pow_left₀ nonneg hx b).trans (mod_cast pow_le_size_succ_of_le_dim le_rfl hb)

/-- Two factors `σ s` and `σ t` in front of `y ≥ 0` may be replaced by one factor `σ r`, for any
level `r` above both `s` and `t`. -/
theorem mul_mul_le (σ : GrowthScale) {r : ℕ} (nonneg : 0 ≤ y) (lt : max s t < r) :
    σ s * (σ t * y) ≤ σ r * y := by
  have level : σ s * σ t ≤ σ r :=
    le_size_of_level_le (mul_le (σ.mono (le_max_left s t)) (σ.mono (le_max_right s t))) lt
  rw [← mul_assoc]
  gcongr
  exact mod_cast level

/-- A sum of at most `σ s` terms, each at most `y ≥ 0`, is at most `σ s * y`. -/
theorem sum_le_size_mul_of_card_le {ι : Type*} [Fintype ι] {f : ι → ℝ} (card : Fintype.card ι ≤ σ s)
    (nonneg : 0 ≤ y) (hf : ∀ i, f i ≤ y) : ∑ i, f i ≤ σ s * y :=
  calc ∑ i, f i ≤ Fintype.card ι * y := by
        simpa using Finset.univ.sum_le_card_nsmul f y fun i _ => hf i
    _ ≤ σ s * y := by gcongr

/-- If `x * σ s ≤ σ t`, then `x` times the error `1 / σ t` is at most the error `1 / σ s`. -/
theorem mul_inv_le_inv (le : x * σ s ≤ σ t) : x * (σ t : ℝ)⁻¹ ≤ (σ s : ℝ)⁻¹ := by
  rwa [mul_inv_le_iff₀ (σ.cast_pos t), le_inv_mul_iff₀' (σ.cast_pos s)]

/-- If `x ≤ σ a` and `a < b`, then `x H / σ b ≤ H / σ a` for `H ≥ 0`: dividing by a later term of a
scale makes up for a factor bounded by an earlier one. -/
theorem mul_div_le (σ : GrowthScale) {a b : ℕ} {x H : ℝ} (nonneg : 0 ≤ H) (hx : x ≤ σ a)
    (lt : a < b) : x * (H / σ b) ≤ H / σ a := by
  have le :=
    σ.mul_inv_le_inv (σ.le_cast_size_of_level_le (σ.mul_le_cast hx le_rfl (Nat.cast_nonneg _)) lt)
  grw [div_eq_mul_inv, mul_left_comm, le, div_eq_mul_inv]

theorem inv_le_one (σ : GrowthScale) (s : ℕ) : (σ s : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (σ.one_le_cast s)

/-- The logarithm of a natural number at most `2 ^ σ s` has level `s`. -/
theorem log_natCast_le (ha : a ≤ 2 ^ σ s) : Real.log a ≤ σ s := by
  calc Real.log a ≤ Real.log (2 ^ σ s) := mod_cast Real.log_natCast_le_log_natCast ha
    _ = σ s * Real.log 2 := Real.log_pow _ _
    _ ≤ σ s := mul_le_of_le_one_right (Nat.cast_nonneg _) Real.log_two_le_one

end Real

/-! ### Scales that absorb a function -/

/-- A scale that absorbs a function absorbs every smaller function. -/
theorem Absorbs.mono (hσ : σ.Absorbs g) (hfg : f ≤ g) : σ.Absorbs f :=
  fun s x hx => (hfg x).trans (hσ s x hx)

theorem Absorbs.dimAbsorbs (hσ : σ.Absorbs f) : σ.DimAbsorbs f :=
  fun s x hx => hσ s x (hx.trans (σ.dim_le_size s))

/-- If the scale absorbs `f`, applying `f` repeatedly, `k` times, costs `k` levels. -/
theorem Absorbs.iterate_le (hσ : σ.Absorbs f) (ha : a ≤ σ s) (k : ℕ) : f^[k] a ≤ σ (s + k) := by
  simpa using Nat.iterate_le_apply_add_mul (fun s x hx => le_size_of_le_dim (hσ s x hx) le_rfl) ha k

/-- In a scale that absorbs the identity, a number of level `s` is at most `σ.dim (s + 1)`. -/
theorem Absorbs.le_dim_succ_of_le_size (hσ : σ.Absorbs id) (ha : a ≤ σ s) : a ≤ σ.dim (s + 1) :=
  hσ s a ha

/-- In a scale that absorbs the identity, a number at most `2 ^ σ s` has level `s + 2`. -/
theorem Absorbs.le_of_le_two_pow (hσ : σ.Absorbs id) (ha : a ≤ 2 ^ σ s) : a ≤ σ (s + 2) :=
  ha.trans (pow_le_size_succ_of_le_dim (σ.two_le _) (hσ.le_dim_succ_of_le_size le_rfl))

/-- If the scale absorbs `2 ^ x` on dimensions, a product of two dimensions costs two levels. -/
theorem DimAbsorbs.mul_le_dim_add_two (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a * b ≤ σ.dim (s + 2) :=
  calc a * b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm
    _ ≤ σ.dim (s + 2) := hσ (s + 1) _ (add_le_dim ha hb)

/-- If the scale absorbs `2 ^ x` on dimensions and `a, b ≤ σ.dim s`, then
`a ^ b ≤ σ.dim (s + 3)`. -/
theorem DimAbsorbs.pow_le_dim_add_three (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a ^ b ≤ σ.dim (s + 3) :=
  (a.pow_le_two_pow_mul b).trans (hσ _ _ (hσ.mul_le_dim_add_two ha hb))

/-! ### Scales whose sizes are polynomial in a parameter -/

/-- The *polynomial scale with the dimensions of* `σ`: its sizes are
`(X + σ.dim 0) ^ ((σ.dim s) ^ s)`. They are all at least `X`, and for fixed `s` the size is a
polynomial in `X`. It serves for bounds that are polynomial in a parameter `X`. -/
def polySameDim (σ : GrowthScale) (X : ℕ) : GrowthScale where
  dim := σ.dim
  size s := (X + σ.dim 0) ^ σ.dim s ^ s
  two_le_dim := σ.two_le_dim
  dim_le_size
    | 0 => by simp
    | s + 1 => (Nat.le_self_pow s.succ_ne_zero _).trans
      (Nat.lt_pow_self (le_add_left (σ.two_le_dim 0))).le
  two_mul_dim_le := σ.two_mul_dim_le
  size_pow_dim_le s := by
    rw [← pow_mul, ← pow_succ]
    gcongr <;> linarith [σ.two_le_dim 0, σ.two_mul_dim_le s]

/-- The number `X` has every level in the scale `σ.polySameDim X`. -/
theorem le_polySameDim (σ : GrowthScale) (X s : ℕ) : X ≤ σ.polySameDim X s :=
  le_size_of_level_le (s := 0) (by simp [polySameDim]) s.zero_le

/-- The scale `σ.polySameDim X` absorbs on dimensions what `σ` does, as it has the same
dimensions. -/
theorem DimAbsorbs.polySameDim (hσ : σ.DimAbsorbs f) (X : ℕ) : (σ.polySameDim X).DimAbsorbs f := hσ

/-- For `X ≥ 2`, the size of `σ.polySameDim X` at level `s` is at most a pure power of `X`, with the
exponent `σ.dim s ^ (s + 1)`. -/
theorem polySameDim_le_pow (σ : GrowthScale) {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    σ.polySameDim X s ≤ X ^ σ.dim s ^ (s + 1) := by
  have base_le : X + σ.dim 0 ≤ X ^ σ.dim s := by
    grw [σ.dim_mono s.zero_le, Nat.add_le_mul hX (σ.two_le_dim s), Nat.mul_le_pow (by omega)]
  rw [pow_succ', pow_mul]
  exact Nat.pow_le_pow_left base_le _

/-- For `X ≥ 2`, the size of `σ.polySameDim X` at level `s` is at most `X ^ σ (s + 2)`. -/
theorem polySameDim_le_pow_size (σ : GrowthScale) {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    σ.polySameDim X s ≤ X ^ σ (s + 2) :=
  have exponent_le : σ.dim s ^ (s + 1) ≤ σ (s + 2) :=
    pow_le_size_succ_of_le_dim (le_size_of_le_dim le_rfl s.le_succ)
      (le_dim_of_le_add_two (by omega))
  (σ.polySameDim_le_pow hX s).trans (Nat.pow_le_pow_right (by omega) exponent_le)

/-- The scale with the least possible dimensions, `dim s = 2 ^ (s + 1)`. Applying an effective lemma
with the scale `slowest.polySameDim X`, the *slowest scale that starts above* `X`, gives an explicit
bound, polynomial in `X`. Data in `n` variables have level `n` (`le_dim_of_le_add_two`). Only the
dimensions are the least possible, not the sizes. -/
def slowest : GrowthScale where
  dim s := 2 ^ (s + 1)
  size s := 2 ^ 2 ^ ((s + 1) * s)
  two_le_dim s := Nat.le_self_pow s.succ_ne_zero 2
  dim_le_size s := Nat.pow_le_pow_right two_pos (by nlinarith [((s + 1) * s).lt_two_pow_self])
  two_mul_dim_le s := (pow_succ' ..).ge
  size_pow_dim_le s := by
    rw [← pow_mul, ← pow_add]
    gcongr
    nlinarith

theorem slowest_apply (s : ℕ) : slowest s = 2 ^ 2 ^ ((s + 1) * s) := rfl

/-- The size of `slowest.polySameDim X` at level `s < m` is at most `(X + 2) ^ (2 ^ (m ^ 2))`. -/
theorem slowest_polySameDim_le_pow {X m : ℕ} (hm : s + 1 ≤ m) :
    slowest.polySameDim X s ≤ (X + 2) ^ 2 ^ m ^ 2 := by
  dsimp [polySameDim, slowest]
  rw [← pow_mul]
  gcongr
  nlinarith

/-- The size of `slowest` at level `s < m` is at most `2 ^ (2 ^ (m ^ 2))`. -/
theorem slowest_le_pow {m : ℕ} (hm : s + 1 ≤ m) : slowest s ≤ 2 ^ 2 ^ m ^ 2 := by
  simpa [polySameDim, slowest, pow_mul] using slowest_polySameDim_le_pow (X := 0) hm

-- The towers are never unfolded again: unification would try to evaluate them.
attribute [irreducible] slowest

/-- **A slow scale fits between two levels of a fast one.** If `s < r` and
`2 ^ ((t + 1) ^ 2) ≤ σ.dim r`, then some scale `τ` starts above `σ s` and stays below `σ (r + 1)` up
to its term `t`. So an induction with `t ≤ σ.dim s` steps, whose bounds are taken from `τ`, costs
only a fixed number of levels of a scale `σ` that absorbs exponentials. -/
theorem exists_growthScale_le_size {r : ℕ} (ht : 2 ^ (t + 1) ^ 2 ≤ σ.dim r)
    (hs : s < r := by omega) :
    ∃ τ : GrowthScale, (∀ k, σ s ≤ τ k) ∧ ∀ k ≤ t, τ k ≤ σ (r + 1) := by
  -- Take the slowest scale that starts above `σ s`.
  refine ⟨slowest.polySameDim (σ s), le_polySameDim _ _, fun k hk => ?_⟩
  have base_le : σ s + 2 ≤ σ r := le_size_of_level_le (add_le le_rfl (σ.two_le s)) hs
  calc slowest.polySameDim (σ s) k ≤ (σ s + 2) ^ 2 ^ (t + 1) ^ 2 :=
        slowest_polySameDim_le_pow (by omega)
    _ ≤ σ (r + 1) := pow_le_size_succ_of_le_dim base_le ht

/-- Suppose that `2 ^ σ.dim r ≤ σ.dim (r + 1)` for all `r`. Then between `σ s` and `σ (s + 10)`
there is room for `σ.dim s` terms of another scale `τ`. The number ten is not sharp. -/
theorem DimAbsorbs.exists_growthScale_between_levels (hσ : σ.DimAbsorbs (2 ^ ·)) (s : ℕ) :
    ∃ τ : GrowthScale, (∀ t, σ s ≤ τ t) ∧ ∀ t ≤ σ.dim s, τ t ≤ σ (s + 10) := by
  have length_le : σ.dim s + 1 ≤ σ.dim (s + 1) := by linarith [σ.two_mul_dim_le s, σ.two_le_dim s]
  have square_le : (σ.dim s + 1) ^ 2 ≤ σ.dim (s + 4) :=
    hσ.pow_le_dim_add_three length_le (σ.two_le_dim _)
  exact exists_growthScale_le_size (le_dim_of_level_le (hσ _ _ square_le) (by omega))

end GrowthScale

end

/- Original module Lib.LinearAlgebra.Determinant.AlternatingMap -/
@[expose] public section

/-!
# Alternating maps and exterior powers

This file computes alternating maps on linear combinations of vectors, and gives two facts on
exterior powers. Modules are over a commutative ring `R`. If the arguments of an alternating map are
transformed by a square matrix `A`, its value is multiplied by `det A`
(`AlternatingMap.map_sum_smul_eq_det_smul`), because both sides are alternating in the rows of `A`.
The determinant of a product of rectangular matrices is a combination of minors
(`Matrix.det_mul_eq_sum`).
Over a field, `v₁ ∧ … ∧ v_p` is nonzero if the `v i` are linearly independent
(`LinearIndependent.ιMulti_ne_zero`). The exterior powers of a finite projective module are
torsion free (`exteriorPower.isTorsionFree_of_projective`).

These are used for Jacobians (`Lib.Derivation.Jacobian`) and for indices of modules
(`Lib.NumberField.Ideal.ModuleIndex`).

Reference: Bourbaki, Algebra I, 1974, ch. III; Gantmacher, The Theory of Matrices, vol. I, 1959, ch.
I.
-/

open Set Matrix Module

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[R] N)

/-- An alternating map of top degree is the determinant times its value on a basis. -/
theorem AlternatingMap.apply_eq_det_smul (e : Basis ι R M) (θ : ι → M) : f θ = e.det θ • f e := by
  -- Both sides are alternating in `θ` and agree at the permutations of the basis.
  suffices f = e.det.smulRight (f e) from congr($this θ)
  refine e.ext_alternating fun i hi ↦ ?_
  lift i to Equiv.Perm ι using hi.bijective_of_finite
  simp [← Function.comp_def e i, map_perm, e.det_self]

/-- If the arguments `v` of an alternating map are replaced by their linear combinations with the
square matrix of coefficients `A`, the value is multiplied by `det A`. -/
theorem AlternatingMap.map_sum_smul_eq_det_smul (A : Matrix ι ι R) (v : ι → M) :
    f (fun i => ∑ j, A i j • v j) = A.det • f v := by
  simpa [Pi.basisFun_det] using!
    (f.compLinearMap (Fintype.linearCombination R v)).apply_eq_det_smul (Pi.basisFun R ι) A

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Cauchy–Binet formula**, before the terms are collected into minors of `B`. The sum is over all
maps `J` from the rows of `A` to its columns: the determinant of `A B` is `∑ J, ∏ l, B (J l) l`
times the minor of `A` on the columns `J l`. -/
theorem Matrix.det_mul_eq_sum {κ : Type*} [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ J : ι → κ, (∏ l, B (J l) l) * (A.submatrix id J).det := by
  -- Expand the products in the Leibniz formula for `A B` and exchange the sums.
  simp [det_apply', Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib,
    Finset.sum_comm (α := Equiv.Perm ι), mul_comm, mul_assoc]

open Submodule in
/-- **The vector of cofactors.** On a vector space of finite dimension greater than `m`, an
alternating form `Ψ ≠ 0` of degree `m` gives a nonzero alternating map `E` of degree `m + 1`: the
combination of the `θ j` whose coefficients are, up to sign, the values of `Ψ` on the other members
of `θ`. For a linear form `φ` the form `φ ∘ E` is the exterior product of `φ` and `Ψ`. -/
theorem AlternatingMap.exists_eq_sum_smul {m : ℕ} {Ψ : V [⋀^Fin m]→ₗ[K] K} (ne : Ψ ≠ 0)
    (lt : m < finrank K V) : ∃ E ≠ (0 : V [⋀^Fin (m + 1)]→ₗ[K] V),
      ∀ θ, E θ = ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) • Ψ (j.removeNth θ) • θ j := by
  let E := alternatizeUncurryFin
    { toFun := Ψ.smulRight (M₂ := V)
      map_add' _ _ := ext fun _ ↦ smul_add ..
      map_smul' _ _ := ext fun _ ↦ smul_comm .. }
  refine ⟨E, fun zero ↦ ne (ext fun x ↦ ?_), fun _ ↦ alternatizeUncurryFin_apply ..⟩
  -- Modulo the span of `x`, which misses some vector `y`, the value `E (y, x)` is `Ψ x • y`.
  obtain ⟨y, hy⟩ : ∃ y, y ∉ span K (range x) := by
    by_contra! spans
    simpa [lt.not_ge] using finrank_le_of_span_eq_top (eq_top_iff'.2 spans)
  let π := (span K (range x)).mkQ
  have kills (j) : π (x j) = 0 := by simp [π, mem_span_of_mem]
  have value : Ψ x • π y = 0 := by
    simpa [E, alternatizeUncurryFin_apply, Fin.sum_univ_succ, kills] using
      congr(π ($zero (Fin.cons y x)))
  simpa [π, hy] using value

/-- Over a field, the wedge product of linearly independent vectors is not zero. -/
theorem LinearIndependent.ιMulti_ne_zero {p : ℕ} {v : Fin p → V} (hv : LinearIndependent K v) :
    exteriorPower.ιMulti K p v ≠ 0 := by
  -- The products of `p` of the vectors are independent, and this is the only one.
  simpa [exteriorPower.ιMulti_family] using
    (exteriorPower.ιMulti_family_linearIndependent_field p hv).ne_zero
      (powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin p)).toOrderEmbedding)

/-- The exterior powers of a finite projective module are torsion free. -/
theorem exteriorPower.isTorsionFree_of_projective [Module.Finite R M] [Projective R M] {n : ℕ} :
    IsTorsionFree R (⋀[R]^n M) := by
  obtain ⟨m, f, g, -, -, retract⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  exact (exteriorPower.map_injective (n := n) f retract).moduleIsTorsionFree _
    (LinearMap.map_smul _)

end

/- Original module Lib.LinearAlgebra.Determinant.Pivoting -/
@[expose] public section

/-!
# Triangular families and triangular matrices

If a linear form is attached to each vector, then subspaces of large enough dimensions contain
nonzero vectors such that the form of each vanishes at the earlier ones
(`Submodule.exists_ne_zero_apply_eq_zero`). The
determinant of a block triangular matrix depends only on the diagonal blocks
(`Matrix.BlockTriangular.det_congr`). A matrix that is triangular after its indices are sorted by a
*level* function has the product of its diagonal as determinant
(`Matrix.det_eq_prod_diag_of_triangular`).

The results are used for orthonormal bases (`Lib.GeometricField.Degree`) and for matrices of jets
(`Lib.Complex.Disc.Jet`), among others.
-/

variable {ι : Type*}

/-- Attach a linear form `π y` to each vector `y`, and let the subspace `U i`, for `i < n`, have
dimension at least `n - i`. Then there are vectors `u i ≠ 0` in `U i` such that the form of each
`u j` vanishes at the earlier `u i`. -/
theorem Submodule.exists_ne_zero_apply_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {n : ℕ} {U : Fin n → Submodule K V}
    (large : ∀ i, n ≤ Module.finrank K (U i) + i) (π : V → Module.Dual K V) :
    ∃ u : Fin n → V, ∀ i, u i ≠ 0 ∧ u i ∈ U i ∧ ∀ j > i, π (u j) (u i) = 0 := by
  induction n with
  | zero => exact ⟨0, nofun⟩
  | succ n ih =>
    -- Choose the later vectors first. Their `n` forms are fewer than the dimension of `U 0`.
    obtain ⟨u, hu⟩ := ih (U := Fin.tail U) fun i ↦ Nat.le_of_succ_le_succ (large i.succ)
    let forms : U 0 →ₗ[K] Fin n → K := .pi fun j ↦ (π (u j)).domRestrict (U 0)
    have fewer : Module.finrank K (Fin n → K) < Module.finrank K (U 0) := by simpa using large 0
    obtain ⟨x, zero : forms x = 0, ne⟩ :=
      (Submodule.ne_bot_iff _).1 (forms.ker_ne_bot_of_finrank_lt fewer)
    refine ⟨Fin.cons x u, Fin.cases ?_ ?_⟩
    · simpa [Fin.forall_fin_succ, ne, forms, funext_iff] using zero
    · simpa [Fin.forall_fin_succ, Fin.tail] using hu

/-- A matrix that agrees with a block triangular matrix `B` in and below the diagonal blocks has the
same determinant as `B`. -/
theorem Matrix.BlockTriangular.det_congr {R α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [LinearOrder α] {A B : Matrix ι ι R} {b : ι → α} (hB : B.BlockTriangular b)
    (eq : ∀ i j, b j ≤ b i → A i j = B i j) : A.det = B.det := by
  have hA : A.BlockTriangular b := fun i j lt => (eq i j lt.le).trans (hB lt)
  have blocks (a : α) : A.toSquareBlock b a = B.toSquareBlock b a :=
    Matrix.ext fun i j => eq i j (j.2.trans i.2.symm).le
  simp only [hA.det, hB.det, blocks]

/-- If every nonzero entry `t i j` off the diagonal has `level j < level i`, then the determinant of
`t` is the product of its diagonal entries. The levels need only be partially ordered. -/
theorem Matrix.det_eq_prod_diag_of_triangular {R α : Type*} [CommRing R] [PartialOrder α]
    [Fintype ι] [DecidableEq ι] {t : Matrix ι ι R} (level : ι → α)
    (triangular : ∀ i j, t i j ≠ 0 → i = j ∨ level j < level i) : t.det = ∏ i, t i i := by
  -- Sort the indices by a linear extension of the order of the levels.
  rw [← det_diagonal]
  refine (blockTriangular_diagonal (b := OrderDual.toDual ∘ toLinearExtension ∘ level) _).det_congr
    fun i j le => ?_
  have : ¬ level j < level i := fun lt =>
    (toLinearExtension.monotone.strictMono_of_injective Function.injective_id lt).not_ge le
  grind [diagonal_apply]

end

/- Original module Lib.LinearAlgebra.Rank.Basic -/
@[expose] public section

/-!
# Rank and minors

This file relates linear independence and rank to the nonvanishing of minors, for a matrix `A` over
a field `K` with finitely many columns; the set of rows may be infinite.

The rank of `A` is at least `r` if and only if `A` has a nonzero minor of size `r`
(`le_rank_iff_exists_submatrix_det_ne_zero`). The proof chooses a basis among the columns and then a
basis among the rows. A nonzero minor with rows from given sets is found by expanding a determinant
(`exists_forall_mem_det_ne_zero`), and a nonzero minor with the cheapest rows sees each row only
modulo the cheaper ones (`det_eq_of_sub_mem_span_cheaper`). These facts are used wherever a system
is solved by Cramer's rule or a rank condition is expressed by polynomials. The file also defines
subspaces that are spanned by their vectors with a given property (`Submodule.IsSpannedBy`), and the
orthogonal complement for the bilinear form of a matrix (`perp`). Over a principal ideal domain,
every submodule of `Rⁿ` is the column space of a matrix (`exists_range_mulVecLin_eq`).
-/

open Module Function

namespace Module.Basis

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (e : Basis ι K V) {s t : Set V}
include e

/-- An independent subset `s` of a spanning set `t` extends to a basis in `t`, which may be indexed
like a given basis. -/
theorem exists_subset_range_subset (hs : LinearIndepOn K id s) (subset : s ⊆ t)
    (spans : ⊤ ≤ Submodule.span K t) : ∃ b : Basis ι K V, s ⊆ .range b ∧ .range b ⊆ t := by
  let b := extendLe hs subset spans
  use b.reindex (b.indexEquiv e)
  rw [range_reindex]
  exact ⟨subset_extendLe .., extendLe_subset ..⟩

/-- A spanning set contains a basis, which may be indexed like a given basis. -/
theorem exists_forall_mem_of_span_eq_top (spans : Submodule.span K s = ⊤) :
    ∃ b : Basis ι K V, ∀ i, b i ∈ s := by
  simpa [Set.range_subset_iff] using
    e.exists_subset_range_subset (linearIndepOn_empty ..) s.empty_subset spans.ge

end Module.Basis

open Set in
/-- Let `ψ` map a nonempty set `A` to `K ^ τ`, with `τ` finite. Then the span of `ψ '' A` is already
spanned by the images of a family of elements of `A` indexed by `τ`. -/
theorem Submodule.exists_span_image_le {K V τ : Type*} [Field K] [Fintype τ] {A : Set V}
    {a : V} (ha : a ∈ A)
    (ψ : V → τ → K) : ∃ v : τ → V, (∀ b, v b ∈ A) ∧ span K (ψ '' A) ≤ span K (range (ψ ∘ v)) := by
  -- Index a basis of the span by members of `A`, embed the index set in `τ`, fill up with `a`.
  obtain ⟨κ, b, -, spans, independent⟩ := exists_linearIndependent' K fun x : A ↦ ψ x
  obtain ⟨e⟩ : Nonempty (κ ↪ τ) :=
    Cardinal.lift_mk_le'.1 (by simpa using independent.cardinal_lift_le_rank)
  obtain ⟨v, rfl : v ∘ e = b⟩ := e.injective.surjective_comp_right' (fun _ ↦ ⟨a, ha⟩) b
  rw [image_eq_range, ← spans]
  exact ⟨(v ·), fun t ↦ (v t).2, span_mono (range_comp_subset_range e fun t ↦ ψ (v t))⟩

/-- The subspace `M` is spanned by those of its vectors that have the property `p`, typically a
bound for their size. -/
def Submodule.IsSpannedBy {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (M : Submodule K V)
    (p : V → Prop) : Prop :=
  M ≤ span K {x ∈ M | p x}

namespace Submodule.IsSpannedBy

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {M : Submodule K V} {p p' : V → Prop}

theorem span_eq (h : M.IsSpannedBy p) : span K {x ∈ M | p x} = M :=
  le_antisymm (span_le.2 (Set.sep_subset ..)) h

/-- In a finite-dimensional space, a subspace spanned by vectors with the property `p` has a basis
of them. -/
theorem exists_basis [Module.Finite K V] (h : M.IsSpannedBy p) : ∃ b : Fin (Module.finrank K M) → V,
    (∀ i, p (b i)) ∧ Submodule.span K (Set.range b) = M ∧ LinearIndependent K b := by
  obtain ⟨b, mem, basis⟩ := h.span_eq ▸ exists_fun_fin_finrank_span_eq K {x ∈ M | p x}
  exact ⟨b, fun i ↦ (mem i).2, basis⟩

theorem mono (h : M.IsSpannedBy p) (imp : ∀ x, p x → p' x) : M.IsSpannedBy p' :=
  h.trans (span_mono fun x ↦ .imp_right (imp x))

protected theorem sup {N : Submodule K V} (h : M.IsSpannedBy p) (h' : N.IsSpannedBy p) :
    (M ⊔ N).IsSpannedBy p :=
  sup_le (h.trans (span_mono fun _ ↦ .imp_left mem_sup_left))
    (h'.trans (span_mono fun _ ↦ .imp_left mem_sup_right))

protected theorem span {S : Set V} (hS : ∀ x ∈ S, p x) : (span K S).IsSpannedBy p :=
  span_mono fun x hx ↦ ⟨subset_span hx, hS x hx⟩

protected theorem map (h : M.IsSpannedBy p) (f : V →ₗ[K] W) {q : W → Prop}
    (imp : ∀ x, p x → q (f x)) : (M.map f).IsSpannedBy q :=
  map_le_iff_le_comap.2 <| h.trans <| span_le.2 fun x hx ↦
    subset_span ⟨mem_map_of_mem hx.1, imp x hx.2⟩

end Submodule.IsSpannedBy

/-- If a multilinear map takes the families with `x k ∈ G k` into a submodule, then it does so for
the families in the spans of the `G k`. -/
theorem MultilinearMap.map_mem_of_mem_span {R κ M N : Type*} [CommRing R] [Fintype κ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : (κ → M) →ₘₗ[R] N) {G : κ → Set M} {W : Submodule R N}
    (hG : ∀ x, (∀ k, x k ∈ G k) → f x ∈ W) {y : κ → M}
    (hy : ∀ k, y k ∈ Submodule.span R (G k)) : f y ∈ W := by
  classical
  choose n c g eq using fun k ↦ Submodule.mem_span_set'.1 (hy k)
  rw [← funext eq, f.map_sum]
  refine sum_mem fun r _ ↦ ?_
  rw [f.map_smul_univ]
  exact W.smul_mem _ (hG _ fun k ↦ (g k (r k)).2)

namespace Submodule

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- The rank-nullity theorem for the restriction of a linear map to a subspace. -/
theorem finrank_map_add_finrank_inf_ker (W : Submodule K V) [Module.Finite K W] (f : V →ₗ[K] V') :
    finrank K (W.map f) + finrank K ↥(W ⊓ LinearMap.ker f) = finrank K W := by
  simpa [← finrank_eq_rank, ← Nat.cast_add] using f.lift_rank_map_add_rank_inf_ker W

/-- A linear map that kills no nonzero vector of a subspace keeps its dimension. -/
theorem finrank_map_of_forall_eq_zero {W : Submodule K V} {f : V →ₗ[K] V'}
    (separates : ∀ x ∈ W, f x = 0 → x = 0) : finrank K (W.map f) = finrank K W := by
  rw [← f.range_domRestrict, LinearMap.finrank_range_of_inj]
  simpa [injective_iff_map_eq_zero]

/-- If `f` vanishes at every vector of `E` at which `g` vanishes, then `dim f(E) ≤ dim g(E)`. -/
theorem rank_map_le_of_ker {K V U W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] {E : Submodule K V}
    {f : V →ₗ[K] U} {g : V →ₗ[K] W} (zero : ∀ x ∈ E, g x = 0 → f x = 0) :
    Module.rank K (E.map f) ≤ Module.rank K (E.map g) := by
  -- The images are quotients of `E` by kernels, and the first is a quotient of the second.
  have le : (g.domRestrict E).ker ≤ (f.domRestrict E).ker := fun x ↦ zero x x.2
  rw [← f.range_domRestrict, ← g.range_domRestrict, ← (LinearMap.quotKerEquivRange _).rank_eq,
    ← (LinearMap.quotKerEquivRange _).rank_eq]
  exact (factor le).rank_le_of_surjective (factor_surjective le)

end Submodule

namespace Matrix

/-! ### Column spaces -/

section ColumnSpace

variable {R m r : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype m] [Fintype r]

/-- Over a principal ideal domain, a submodule of `R^m` of rank at most `r` is spanned by the
columns of a matrix with `r` columns. -/
theorem exists_range_mulVecLin_eq_of_finrank_le {L : Submodule R (m → R)}
    (le : Module.finrank R L ≤ Fintype.card r) : ∃ C : Matrix m r R, C.mulVecLin.range = L := by
  classical
  -- Take an isomorphism of `R^r` with `L × R^k`, and project onto `L`.
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le le
  let e : (r → R) ≃ₗ[R] L × (Fin k → R) := .ofFinrankEq _ _ (by simp [eq])
  refine ⟨(L.subtype ∘ₗ .fst R L _ ∘ₗ e.toLinearMap).toMatrix', ?_⟩
  simp [← toLin'_apply', LinearMap.range_comp, Submodule.map_top]

/-- Over a principal ideal domain, every submodule of `R^m` is spanned by the columns of a square
matrix. -/
theorem exists_range_mulVecLin_eq (L : Submodule R (m → R)) :
    ∃ C : Matrix m m R, C.mulVecLin.range = L :=
  exists_range_mulVecLin_eq_of_finrank_le (by simpa using L.finrank_le)

end ColumnSpace

/-! ### Orthogonal complements -/

section Complement

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {G : Matrix ι ι R}
  {U : Submodule R (ι → R)} {a : ι → R}

variable (G U) in
/-- The orthogonal complement of `U` for the bilinear form with matrix `G`: the vectors `a` with
`xᵀ G a = 0` for all `x ∈ U`. The form need not be symmetric. For `G = 1` it is the dot product. -/
def perp : Submodule R (ι → R) := G.toBilin'.orthogonal U

/-- A vector `a` lies in the orthogonal complement of `U` if and only if `xᵀ G a = 0` for all
`x ∈ U`. -/
theorem mem_perp : a ∈ G.perp U ↔ ∀ x ∈ U, x ⬝ᵥ G *ᵥ a = 0 := by
  simp [perp, toBilin'_apply']

/-- A vector is orthogonal to a span if and only if it is orthogonal to the generators. -/
theorem mem_perp_span {S : Set (ι → R)} : a ∈ G.perp (.span R S) ↔ ∀ x ∈ S, x ⬝ᵥ G *ᵥ a = 0 :=
  Submodule.mem_orthogonalBilin_span.trans (by simp [toBilin'_apply'])

/-- A vector `a` is orthogonal to the column space of `B` if and only if `Bᵀ G a = 0`. -/
theorem mem_perp_range {κ : Type*} [Fintype κ] {B : Matrix ι κ R} :
    a ∈ G.perp B.mulVecLin.range ↔ (Bᵀ * G) *ᵥ a = 0 := by
  rw [range_mulVecLin, mem_perp_span, Set.forall_mem_range, ← mulVec_mulVec, funext_iff]
  rfl

/-- For an invertible symmetric matrix over a field, every subspace is the orthogonal complement of
its orthogonal complement. -/
theorem perp_perp {K : Type*} [Field K] {G : Matrix ι ι K} (unit : IsUnit G) (symm : G.IsSymm)
    (W : Submodule K (ι → K)) : G.perp (G.perp W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
      ((isUnit_iff_isUnit_det _).1 unit).ne_zero) (isSymm_toBilin'_iff_isSymm.2 symm).isRefl W

end Complement

variable {α ι K : Type*} [Fintype ι] [Field K]

/-! ### Maximal minors -/

section Maximal

variable [DecidableEq ι]

/-- Over a domain, a square matrix with linearly independent rows has nonzero determinant. -/
theorem _root_.LinearIndependent.det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {v : ι → ι → R}
    (hv : LinearIndependent R v) : (of v).det ≠ 0 :=
  nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row hv)

/-- Among vectors that span `K ^ ι` one can choose the rows of a square matrix with nonzero
determinant. -/
theorem exists_det_ne_zero_of_span_eq_top {g : α → ι → K}
    (span_eq : Submodule.span K (Set.range g) = ⊤) : ∃ p : ι → α, (of fun i ↦ g (p i)).det ≠ 0 := by
  obtain ⟨e, mem⟩ := (Pi.basisFun K ι).exists_forall_mem_of_span_eq_top span_eq
  choose p eq using mem
  use p
  simpa only [eq] using! e.linearIndependent.det_ne_zero

/-- Vectors are linearly independent if and only if some maximal minor is nonzero. -/
theorem _root_.linearIndependent_iff_exists_det_ne_zero {v : ι → α → K} :
    LinearIndependent K v ↔ ∃ r : ι → α, (of fun i j ↦ v i (r j)).det ≠ 0 := by
  refine ⟨fun independent ↦ ?_, fun ⟨r, det_ne⟩ ↦
    (linearIndependent_rows_of_det_ne_zero det_ne).of_comp (LinearMap.funLeft K K r)⟩
  -- The columns of the matrix with rows `v i` span, so some of them form a basis.
  obtain ⟨r, det_ne⟩ :=
    exists_det_ne_zero_of_span_eq_top (span_flip_eq_top_iff_linearIndependent.2 independent)
  exact ⟨r, by rwa [← det_transpose]⟩

/-- Let `M` have a nonzero determinant, and let its `i`-th row be a combination of the rows of `A`
with numbers in `S i`. Then `A` has a nonzero maximal minor whose `i`-th row is taken from `S i`. -/
theorem exists_forall_mem_det_ne_zero_of_mem_span {R : Type*} [CommRing R] {A : Matrix α ι R}
    {S : ι → Set α} {M : Matrix ι ι R} (ne : M.det ≠ 0)
    (mem : ∀ i, M i ∈ Submodule.span R (A '' S i)) :
    ∃ p : ι → α, (∀ i, p i ∈ S i) ∧ (A.submatrix p id).det ≠ 0 := by
  -- The determinant of `M` is a combination of the minors in question.
  contrapose! ne
  refine detRowAlternating.toMultilinearMap.map_mem_of_mem_span (W := ⊥) (fun C hC ↦ ?_) mem
  choose p hp eq using hC
  exact funext eq ▸ ne p hp

/-- Let `M` have a nonzero determinant, and let the equations `A a ⬝ᵥ x = 0` with numbers `a` in
`S i` imply `M i ⬝ᵥ x = 0`, for each `i`. Then `A` has a nonzero maximal minor whose `i`-th row is
taken from `S i`. -/
theorem exists_forall_mem_det_ne_zero {A : Matrix α ι K} {S : ι → Set α} {M : Matrix ι ι K}
    (ne : M.det ≠ 0) (implied : ∀ i x, (∀ a ∈ S i, A a ⬝ᵥ x = 0) → M i ⬝ᵥ x = 0) :
    ∃ p : ι → α, (∀ i, p i ∈ S i) ∧ (A.submatrix p id).det ≠ 0 := by
  -- By duality the `i`-th row of `M` is a combination of the rows in `S i`.
  refine exists_forall_mem_det_ne_zero_of_mem_span ne fun i ↦ ?_
  rw [← perp_perp isUnit_one isSymm_one (.span ..), mem_perp]
  simp only [mem_perp_span, one_mulVec]
  exact fun x hx ↦ dotProduct_comm x _ ▸ implied i x fun a ha ↦ hx _ ⟨a, ha, rfl⟩

variable {R C : Type*} [CommRing R] [Preorder C] {A : Matrix α ι R} {cost : α → C} {r : ι → α}
  (best : MinimalFor (fun r ↦ (A.submatrix r id).det ≠ 0) (cost ∘ ·) r)
include best

/-- Give each row of `A` a cost. Let the rows `r i` have a nonzero determinant, which becomes zero
whenever some of them are replaced by cheaper rows and the others by rows of the same cost (`best`).
Then this determinant does not change if one adds to each row a combination of cheaper rows. -/
theorem det_eq_of_sub_mem_span_cheaper {B : Matrix ι ι R}
    (hB : ∀ i, B i - A (r i) ∈ Submodule.span R (A '' {a | cost a < cost (r i)})) :
    B.det = (A.submatrix r id).det := by
  -- Write `B = E + M`, with the given rows in `M`, and expand the determinant by rows.
  let M (i) := A (r i)
  let E (i) := B i - M i
  have expand : B.det = ∑ t : Finset ι, det (t.piecewise E M) := by
    rw [← sub_add_cancel B M]
    exact detRowAlternating.toMultilinearMap.map_add_univ E M
  -- A nonzero term that takes the rows `t ≠ ∅` from `E` would give a cheaper nonzero minor.
  have mixed (t : Finset ι) (ht : t ≠ ∅) : det (t.piecewise E M) = 0 := by
    by_contra ne
    let S (i) := {a | cost a ≤ cost (r i) ∧ (i ∈ t → cost a < cost (r i))}
    have mem (i) : t.piecewise E M i ∈ Submodule.span R (A '' S i) := by
      by_cases hi : i ∈ t
      · simpa [S, hi, and_iff_right_of_imp le_of_lt] using hB i
      · exact Submodule.subset_span ⟨r i, by simp [S, hi, M]⟩
    obtain ⟨p, hp, minor_ne⟩ := exists_forall_mem_det_ne_zero_of_mem_span ne mem
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 ht
    have cheaper : cost ∘ p < cost ∘ r := Pi.lt_def.2 ⟨fun i ↦ (hp i).1, j, (hp j).2 hj⟩
    exact best.not_prop_of_lt cheaper minor_ne
  rw [expand, Fintype.sum_eq_single ∅ mixed, Finset.piecewise_empty]
  rfl

/-- Over a domain, no row of a nonzero minor with the cheapest rows (`best`) has a nonzero multiple
that is a combination of cheaper rows. -/
theorem smul_notMem_span_cheaper [IsDomain R] {c : R} (hc : c ≠ 0) (j : ι) :
    c • A (r j) ∉ Submodule.span R (A '' {a | cost a < cost (r j)}) := fun mem ↦ by
  -- Otherwise multiplying the row `j` by `c + 1` would not change the determinant.
  let M := A.submatrix r id
  have row (i) : M i = A (r i) := rfl
  have same : (M.updateRow j ((c + 1) • M j)).det = M.det :=
    det_eq_of_sub_mem_span_cheaper best fun i ↦ by
      by_cases i = j <;> simp [*, add_smul]
  simp [det_updateRow_smul, add_mul, hc, M, best.prop] at same

end Maximal

/-! ### The rank -/

/-- If a set `s` of vectors spans a space of finite dimension at least `r`, then some `r` members of
`s` are the columns of a matrix with a nonzero minor of size `r`. -/
theorem exists_det_ne_zero_of_le_finrank {s : Set (α → K)} {r : ℕ}
    [FiniteDimensional K (Submodule.span K s)] (le : r ≤ Module.finrank K (Submodule.span K s)) :
    ∃ c : Fin r → α → K, (∀ j, c j ∈ s) ∧ ∃ row : Fin r →
      α, (of fun i j ↦ c j (row i)).det ≠ 0 := by
  -- Choose `r` independent members; some `r` of their rows are independent.
  obtain ⟨b, mem, -, independent⟩ := Submodule.exists_fun_fin_finrank_span_eq K s
  obtain ⟨row, det_ne⟩ :=
    linearIndependent_iff_exists_det_ne_zero.1 (independent.comp _ (Fin.castLE_injective le))
  exact ⟨_, fun _ ↦ mem _, row, (det_transpose _).symm.trans_ne det_ne⟩

/-- **Rank and minors.** A matrix over a field has rank at least `r` if and only if it has a nonzero
minor of size `r`. -/
theorem le_rank_iff_exists_submatrix_det_ne_zero {A : Matrix α ι K} {r : ℕ} :
    r ≤ A.rank ↔ ∃ (row : Fin r → α) (col : Fin r → ι), (A.submatrix row col).det ≠ 0 := by
  refine ⟨fun le ↦ ?_, fun ⟨row, col, h⟩ ↦ by
    simpa [rank_of_det_ne_zero h] using rank_submatrix_le A row col⟩
  have := FiniteDimensional.span_of_finite K (Set.finite_range A.col)
  obtain ⟨c, mem, row, det_ne⟩ :=
    exists_det_ne_zero_of_le_finrank (le.trans_eq A.rank_eq_finrank_span_cols)
  choose col eq using mem
  obtain rfl : A.col ∘ col = c := funext eq
  exact ⟨row, col, det_ne⟩

end Matrix

end

/- Original module Lib.LinearAlgebra.Determinant.BestBasis -/
@[expose] public section

/-!
# Bases of largest determinant

This file chooses columns of a matrix `A` with independent rows, over a field `K`, in terms of which
all columns have bounded coordinates. Scalars are measured by a multiplicative map `v`, such as an
absolute value or a valuation. Some columns `p j` form an invertible matrix `B` such that the
entries of `B⁻¹ A` have size at most `1` (`Matrix.exists_abs_inv_mul_le_one`). The proof takes those
of largest determinant: by Cramer's rule, exchanging the column `p j` for the column `i` multiplies
the determinant by the entry `(j, i)`. The file also defines the maximal minors of a matrix
(`Matrix.maximalMinor`).

Users include `Lib.Analysis.Normed.Auerbach` and `Lib.LinearAlgebra.Subspace.EchelonBasis`.

Reference: Auerbach's lemma; Mikhalev, Oseledets, Rectangular maximum-volume submatrices and their
applications, arXiv 1502.07838, Def. 1 and (1).
-/

open Module Set Submodule

variable {K V F Γ ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace Module.Basis

variable [Fintype ι] [DecidableEq ι]

section Ring

variable {R : Type*} [CommRing R] [Module R V] (e : Basis ι R V)

/-- **Cramer's rule.** The vector `x` times the determinant of a family `θ` is the combination of
the `θ l` whose coefficients are the determinants of `θ` with `θ l` replaced by `x`. -/
theorem det_smul_eq_sum (θ : ι → V) (x : V) :
    e.det θ • x = ∑ l, e.det (Function.update θ l x) • θ l := by
  refine e.ext_elem fun i ↦ ?_
  simpa [det_apply, toMatrix_update, Matrix.mulVec, dotProduct, Matrix.cramer_apply, toMatrix_apply,
    mul_comm] using congrFun ((e.toMatrix θ).mulVec_cramer (e.repr x)).symm i

/-- Replacing the member `b i` of a basis by `x` multiplies the determinant by the `i`-th coordinate
of `x` in this basis. This is the `i`-th coordinate of Cramer's rule. -/
theorem det_update (b : Basis ι R V) (i : ι) (x : V) :
    e.det (Function.update b i x) = e.det b * b.repr x i := by
  simpa [Finsupp.single_apply] using congr(b.repr $(e.det_smul_eq_sum b x) i).symm

/-- A family whose determinant relative to a basis is a unit is itself a basis. -/
theorem exists_coe_eq {x : ι → V} (unit : IsUnit (e.det x)) : ∃ b : Basis ι R V, ⇑b = x :=
  have ⟨independent, spans⟩ := e.is_basis_iff_det.2 unit
  ⟨.mk independent spans.ge, Basis.coe_mk ..⟩

end Ring

end Module.Basis

namespace Matrix

variable {R : Type*} [CommRing R] [Fintype κ] [DecidableEq κ] (A : Matrix κ ι R) (I : κ → ι)

/-- The determinant of the square matrix formed by the columns `I k` of `A`, with all the rows. As a
function of `I`, these are the Plücker coordinates of the rows of `A`. -/
def maximalMinor : R := (A.submatrix id I).det

/-- **Cramer's rule.** Let `B` be the square matrix of the columns `I` of `A`. The entry `(j, c)` of
`adj B * A` is the determinant of `B` with its column `j` replaced by the column `c` of `A`. -/
theorem adjugate_submatrix_mul_apply_eq_maximalMinor (j : κ) (c : ι) :
    ((A.submatrix id I).adjugate * A) j c = A.maximalMinor (Function.update I j c) := by
  have columns :
      A.submatrix id (Function.update I j c) = (A.submatrix id I).updateCol j (A · c) :=
    funext fun i ↦ Function.comp_update (A i) I j c
  rw [maximalMinor, columns, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

/-- **Cramer's rule.** The coordinates of a column in the basis of the columns `I` are ratios of
maximal minors. If these columns are not a basis, both sides are the junk value `0`. -/
theorem inv_submatrix_mul_apply (A : Matrix κ ι K) (j : κ) (c : ι) :
    ((A.submatrix id I)⁻¹ * A) j c =
      A.maximalMinor (Function.update I j c) / A.maximalMinor I := by
  show _ = _ / (A.submatrix id I).det
  simp [inv_def, ← adjugate_submatrix_mul_apply_eq_maximalMinor, inv_mul_eq_div]

end Matrix

/-- **The echelon basis at given coordinates.** Let `A` have the rows `φ (e j)`, and let its columns
`p j` form an invertible matrix `B`. Changing the basis `e` by `B⁻¹` gives a basis `b` such that
`φ (b j)` is `1` at `p j` and `0` at the other `p l`; the `φ (b j)` are the rows of `B⁻¹ A`. -/
theorem Module.Basis.exists_echelon_of_maximalMinor_ne_zero [Fintype κ] [DecidableEq κ]
    (e : Basis κ K V) (φ : V →ₗ[K] ι → K) {A : Matrix κ ι K} {p : κ → ι}
    (ne : A.maximalMinor p ≠ 0) (rows : ∀ j, φ (e j) = A j) :
    ∃ b : Basis κ K V, (∀ j l, φ (b j) (p l) = if j = l then 1 else 0) ∧
      ∀ j i, φ (b j) i = ((A.submatrix id p)⁻¹ * A) j i := by
  set B := A.submatrix id p
  obtain ⟨b, hb⟩ := e.exists_coe_eq (x := fun j ↦ ∑ l, B⁻¹ j l • e l) <| by
    simpa [e.det.map_sum_smul_eq_det_smul, e.det_self] using! ne
  have entry (j i) : φ (b j) i = (B⁻¹ * A) j i := by simp [hb, rows, Matrix.mul_apply]
  exact ⟨b, fun j l ↦ (entry ..).trans congr($(B.nonsing_inv_mul ne.isUnit) j l), entry⟩

variable [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ] [ZeroLEOneClass Γ]
  [FunLike F K Γ] [MonoidWithZeroHomClass F K Γ] (v : F) [Fintype κ] [DecidableEq κ] [Finite ι]

/-- **Auerbach's lemma for matrices.** A finite matrix `A` with independent rows has an invertible
square submatrix `B`, made of some of its columns, such that `v` is at most `1` on all entries of
`B⁻¹ A`. -/
theorem Matrix.exists_abs_inv_mul_le_one {A : Matrix κ ι K} (hA : LinearIndependent K A.row) :
    ∃ p : κ → ι, (A.submatrix id p).det ≠ 0 ∧ ∀ j i, v (((A.submatrix id p)⁻¹ * A) j i) ≤ 1 := by
  -- Take the columns `p` of largest determinant, relative to some nonzero minor.
  obtain ⟨p₀, ne : A.maximalMinor p₀ ≠ 0⟩ := linearIndependent_iff_exists_det_ne_zero.1 hA
  have : Nonempty (κ → ι) := ⟨p₀⟩
  obtain ⟨p, largest⟩ := Finite.exists_max fun p ↦ v (A.maximalMinor p / A.maximalMinor p₀)
  have pos : 0 < v (A.maximalMinor p / A.maximalMinor p₀) := (largest p₀).trans_lt' (by simp [ne])
  refine ⟨p, fun zero : A.maximalMinor p = 0 ↦ by simp [zero] at pos, fun j i ↦ ?_⟩
  -- By Cramer's rule the entry is the ratio of another minor to the largest one.
  rw [inv_submatrix_mul_apply, ← div_div_div_cancel_right₀ ne, map_div₀, div_eq_inv_mul,
    inv_mul_le_one₀ pos]
  exact largest _

/-- An echelon basis with entries bounded for the multiplicative map `v`. Let `φ` embed `V` into
`K^ι`, with `ι` finite. There are a basis `b` of `V`, indexed like a given one, and coordinates
`p j` such that `φ (b j)` is `1` at `p j` and `0` at the other `p l`, and `v` is at most `1` on all
its entries. -/
theorem Module.Basis.exists_echelon_le_one (e : Basis κ K V) {φ : V →ₗ[K] ι → K}
    (hφ : Function.Injective φ) : ∃ (b : Basis κ K V) (p : κ → ι),
      (∀ j i, v (φ (b j) i) ≤ 1) ∧ ∀ j l, φ (b j) (p l) = if j = l then 1 else 0 := by
  -- Take the echelon basis at the best columns of the matrix with the rows `φ (e j)`.
  obtain ⟨p, det_ne, small⟩ := (Matrix.of (φ ∘ e)).exists_abs_inv_mul_le_one v
    (e.linearIndependent.map' φ (LinearMap.ker_eq_bot.2 hφ))
  obtain ⟨b, dual, entry⟩ := e.exists_echelon_of_maximalMinor_ne_zero φ det_ne fun _ ↦ rfl
  exact ⟨b, p, by simpa only [entry] using small, dual⟩

end

/- Original module Lib.LinearAlgebra.Integral.IntegerMatrix -/
@[expose] public section

/-!
# Integer matrices over other rings

This file transfers identities between integer matrices to an arbitrary ring `R`, and finds left
inverses up to a factor. If an integer matrix `A` is injective on real vectors, then `B A = k` for
an integer matrix `B` and an integer `k > 0` (`Matrix.exists_mul_eq_smul_one_of_injective`): the
Gram matrix `Aᵀ A` is positive definite, so one can take `B = adj (Aᵀ A) Aᵀ`. The image of a square
matrix `B` with nonzero determinant has the index `|det B|`
(`Matrix.natCard_quotient_range_mulVecLin`). The file ends with a case of Siegel's lemma: a small
integer solution of at most `n / 2` equations in `n` unknowns
(`Int.exists_dotProduct_eq_zero_norm_le`).

This is used for homomorphisms of complex tori, as in `Lib.Theta.LineBundle.ZeroClosure`.
-/

namespace Matrix

/-- Matrices with entries in a torsion-free module form a torsion-free module. -/
instance instIsTorsionFree {m n R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] : Module.IsTorsionFree R (Matrix m n M) :=
  inferInstanceAs (Module.IsTorsionFree R (m → n → M))

/-! ### Casts -/

variable {l m n : Type} [Fintype m]

/-- The product of an integer matrix and an integer vector commutes with the map from `ℤ` to any
ring. -/
theorem intCast_comp_mulVec {ι κ R : Type*} [Fintype ι] [Ring R] (A : Matrix κ ι ℤ) (a : ι → ℤ) :
    ((↑) ∘ (A *ᵥ a) : κ → R) = A.map (↑) *ᵥ ((↑) ∘ a) :=
  funext ((Int.castRingHom R).map_mulVec A a)

/-- The adjugate of an integer matrix commutes with the map from `ℤ` to any commutative ring. -/
theorem map_intCast_adjugate {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι ℤ) : A.adjugate.map ((↑) : ℤ → R) = (A.map (↑)).adjugate :=
  (Int.castRingHom R).map_adjugate A

/-- Two integer matrices have the same reduction modulo `N` if and only if they differ by `N` times
an integer matrix. -/
theorem map_zmod_eq_iff {ι κ : Type*} {Y Z : Matrix ι κ ℤ} {N : ℕ} :
    Y.map ((↑) : ℤ → ZMod N) = Z.map (↑) ↔ ∃ A, Z - Y = N • A := by
  simp only [← ext_iff, map_apply, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_def, Classical.skolem]
  rfl

/-- An integer matrix reduces to the identity modulo `N` if and only if it has the form
`1 + N A`. -/
theorem map_zmod_eq_one_iff {l : Type*} [DecidableEq l] {T : Matrix l l ℤ} {N : ℕ} :
    T.map ((↑) : ℤ → ZMod N) = 1 ↔ ∃ A, T = 1 + N • A := by
  simp only [← sub_eq_iff_eq_add', ← map_zmod_eq_iff]
  simp [eq_comm]

/-- An integer matrix that is divisible by arbitrarily large integers is zero. -/
theorem eq_zero_of_forall_exists_eq_nsmul {ι κ : Type*} {A : Matrix ι κ ℤ}
    (divisible : ∀ d : ℕ, ∃ N > d, ∃ Y, A = N • Y) : A = 0 := by
  ext i k
  obtain ⟨N, lt, Y, eq⟩ := divisible (A i k).natAbs
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨Y i k, congrFun₂ eq i k⟩ lt

/-! ### Cancellation -/

/-- A matrix that is injective on vectors can be cancelled on the left. -/
theorem mul_left_cancel_of_mulVec_injective {R : Type*} [Semiring R] {A : Matrix l m R}
    (injective : Function.Injective A.mulVec) {X Y : Matrix m n R} (mul_eq : A * X = A * Y) :
    X = Y :=
  ext_col fun j ↦ injective (funext fun i ↦ congrFun₂ mul_eq i j)

/-- An integer matrix with nonzero determinant is invertible over every field of characteristic
zero. -/
theorem isUnit_map_intCast [DecidableEq m] (K : Type) [Field K] [CharZero K] {G : Matrix m m ℤ}
    (det : G.det ≠ 0) : IsUnit (G.map (Int.cast : ℤ → K)) := by
  rwa [isUnit_iff_isUnit_det, ← Int.cast_det, isUnit_iff_ne_zero, Int.cast_ne_zero]

/-- A square integer matrix with nonzero determinant acts bijectively on real vectors. -/
theorem bijective_mulVec_map_intCast [DecidableEq m] {ψ : Matrix m m ℤ} (det_ne : ψ.det ≠ 0) :
    Function.Bijective (ψ.map (Int.cast : ℤ → ℝ)).mulVec :=
  have unit := isUnit_map_intCast ℝ det_ne
  ⟨mulVec_injective_of_isUnit unit, mulVec_surjective_iff_isUnit.mpr unit⟩

theorem natAbs_det_nsmul [DecidableEq m] (k : ℕ) (B : Matrix m m ℤ) :
    (k • B).det.natAbs = k ^ Fintype.card m * B.det.natAbs := by
  rw [← natCast_zsmul, det_smul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

/-- The image of a square integer matrix `B` with nonzero determinant has the index `|det B|` in the
group of integer vectors. -/
theorem natCard_quotient_range_mulVecLin [DecidableEq m] {B : Matrix m m ℤ} (det_ne : B.det ≠ 0) :
    Nat.card ((m → ℤ) ⧸ B.mulVecLin.range) = B.det.natAbs := by
  rw [← LinearMap.det_toLin' B]
  exact (B.mulVecLin.range.natAbs_det_equiv
    (LinearEquiv.ofInjective _ (mulVec_injective_of_det_ne_zero det_ne))).symm

variable [Fintype l]

/-- If an integer matrix `A` is injective on real vectors, then `B A = k` for some integer matrix
`B` and some integer `k > 0`. -/
theorem exists_mul_eq_smul_one_of_injective [DecidableEq m] {A : Matrix l m ℤ}
    (injective : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVec) :
    ∃ (k : ℕ) (_ : NeZero k) (B : Matrix m l ℤ), B * A = k • 1 := by
  have posDef : ((Aᵀ * A).map (Int.cast : ℤ → ℝ)).PosDef := by
    simpa [map_mul_intCast, transpose_map] using PosDef.conjTranspose_mul_self _ injective
  have det_pos : 0 < (Aᵀ * A).det := by
    simpa only [← Int.cast_det, Int.cast_pos] using posDef.det_pos
  refine ⟨(Aᵀ * A).det.natAbs, ⟨by positivity⟩, (Aᵀ * A).adjugate * Aᵀ, ?_⟩
  rw [Matrix.mul_assoc, adjugate_mul, ← natCast_zsmul, Int.natAbs_of_nonneg det_pos.le]

end Matrix

/-- **Siegel's lemma** for at most `n / 2` equations in `n ≥ 1` unknowns: if the coefficients are
integers of absolute value at most `U ≥ 1`, there is a nonzero integral solution with entries of
absolute value at most `n U`. -/
theorem Int.exists_dotProduct_eq_zero_norm_le {μ : Type} [Fintype μ] [Nonempty μ] {d : ℕ}
    {M : Fin d → μ → ℤ} (half : 2 * d ≤ Fintype.card μ) {U : ℝ} (hU : 1 ≤ U)
    (hM : ∀ j, ‖M j‖ ≤ U) :
    ∃ c ≠ 0, (∀ j, M j ⬝ᵥ c = 0) ∧ ‖c‖ ≤ Fintype.card μ * U := by
  set n := Fintype.card μ
  have hn : (1 : ℝ) ≤ n := mod_cast Fintype.card_pos
  obtain rfl | pos := d.eq_zero_or_pos
  · exact ⟨1, one_ne_zero, by simp, by simpa using by bound⟩
  obtain ⟨c, ne, zero, le⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le (.of M) (by simpa using by omega) (by simpa)
  have d_le : (d : ℝ) ≤ n - d := le_sub_iff_add_le.2 (mod_cast by omega)
  refine ⟨c, ne, congrFun zero, ?_⟩
  calc ‖c‖ ≤ (n * max 1 ‖M‖) ^ (d / (n - d) : ℝ) := by simpa using! le
    _ ≤ n * max 1 ‖M‖ := Real.rpow_le_self_of_one_le (by bound)
        (div_le_one_of_le₀ d_le (d.cast_nonneg.trans d_le))
    _ ≤ n * U := by grw [(pi_norm_le_iff_of_nonneg (by positivity)).2 hM, max_eq_right hU]

end

/- Original module Lib.LinearAlgebra.Denominator.Basic -/
@[expose] public section

/-!
# Denominators of rational numbers, vectors and matrices

This file has the elementary facts on clearing denominators over `ℚ`. The denominator `α.den` of a
rational matrix is the least common denominator of its entries. It divides `N` if and only if `N α`
is an integer matrix (`Matrix.den_dvd_iff_exists_map_intCast_eq_smul`). Clearing denominators also
shows that a vector outside a rational subspace is separated from it by a linear form with integer
coefficients (`Submodule.exists_int_dotProduct_ne_zero`), and that the real vectors `a / d` are
dense (`IsClosed.mem_of_forall_div_mem`).

Users include `Lib.LinearAlgebra.Denominator.Local` and `Lib.LinearAlgebra.Denominator.Projector`.
-/

/-! ### Numbers and vectors -/

namespace Rat

variable {x : ℚ} {N : ℕ}

/-- The denominator of a rational number `x` divides `N` if and only if `N x` is an integer. -/
theorem den_dvd_iff_exists_intCast_eq : x.den ∣ N ↔ ∃ z : ℤ, z = N * x := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c * x.num, by simp [mul_comm _ (c : ℚ), mul_assoc]⟩
  · rintro ⟨z, hz⟩
    have eq : N * x.num = x.den * z := by
      qify
      grind [x.mul_den_eq_num]
    exact_mod_cast x.isCoprime_num_den.symm.dvd_of_dvd_mul_right ⟨z, eq⟩

end Rat

variable {ι κ μ : Type*}

/-- Some positive integer multiple of a rational vector is an integer vector. -/
theorem Submodule.exists_intCast_eq_nsmul [Finite ι] (x : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : ι → ℤ, (↑) ∘ a = m • x := by
  obtain ⟨⟨d, hd⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) x
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hd)
  choose a ha using integral
  exact ⟨m, Int.natCast_pos.mp hd, a, funext fun i ↦ by simpa using ha i⟩

/-- A closed set that contains all rational vectors `a / d` contains all vectors. -/
theorem IsClosed.mem_of_forall_div_mem [Finite κ] {S : Set (κ → ℝ)} (closed : IsClosed S)
    (mem : ∀ (d : ℕ) [NeZero d] (a : κ → ℤ), (a · / (d : ℝ)) ∈ S) (x) : x ∈ S := by
  refine closure_minimal ?_ closed (DenseRange.piMap (fun _ => Rat.denseRange_cast) x)
  rintro _ ⟨q, rfl⟩
  obtain ⟨d, pos, a, eq⟩ := Submodule.exists_intCast_eq_nsmul q
  have point (s) : (a s / d : ℝ) = q s := by
    simpa [div_eq_iff, pos.ne', mul_comm] using congr((($eq s : ℚ) : ℝ))
  simpa only [point] using! @mem d ⟨pos.ne'⟩ a

open Matrix in
/-- If a rational vector `x` lies outside a subspace `W`, some linear form with integer coefficients
vanishes on `W` but not at `x`. -/
theorem Submodule.exists_int_dotProduct_ne_zero [Fintype ι] {W : Submodule ℚ (ι → ℚ)} {x : ι → ℚ}
    (hx : x ∉ W) : ∃ c : ι → ℤ, (↑) ∘ c ⬝ᵥ x ≠ 0 ∧ ∀ z ∈ W, (↑) ∘ c ⬝ᵥ z = 0 := by
  classical
  obtain ⟨f, ne_zero, le⟩ := exists_le_ker_of_notMem hx
  obtain ⟨a, rfl⟩ := (dotProductEquiv ℚ ι).surjective f
  obtain ⟨m, pos, c, hc⟩ := exists_intCast_eq_nsmul a
  have multiple (z : ι → ℚ) : (↑) ∘ c ⬝ᵥ z = 0 ↔ a ⬝ᵥ z = 0 := by
    rw [hc, smul_dotProduct, smul_eq_zero_iff_right pos.ne']
  exact ⟨c, (multiple x).not.2 ne_zero, fun z hz ↦ (multiple z).2 (le hz)⟩

/-! ### Matrices -/

namespace Matrix

variable {α : Matrix ι κ ℚ} {β : Matrix κ μ ℚ} {N : ℕ}

/-- A relation `A = N α` between an integer and a rational matrix remains true in every division
ring of characteristic zero. -/
theorem map_intCast_eq_smul_map {A : Matrix ι κ ℤ} (eq : A.map (↑) = (N : ℚ) • α) {K : Type*}
    [DivisionRing K] [CharZero K] : A.map ((↑) : ℤ → K) = (N : K) • α.map (↑) :=
  ext fun i j => by simpa using congr(($eq i j : K))

/-- The image of `1 + N A` in a ring `R` is `1 + N A`. -/
theorem map_one_add_nsmul {R : Type*} [DecidableEq ι] [Ring R] (N : ℕ) (A : Matrix ι ι ℤ) :
    (1 + N • A).map ((↑) : ℤ → R) = 1 + (N : R) • A.map (↑) := by
  ext i j
  simp [Matrix.one_apply]

/-- The inclusion of `GL ι ℤ` into `GL ι ℚ`, as a group homomorphism. -/
abbrev GeneralLinearGroup.toRat {ι : Type} [Fintype ι] [DecidableEq ι] : GL ι ℤ →* GL ι ℚ :=
  map (Int.castRingHom ℚ)

variable [Fintype ι] [Fintype κ] [Fintype μ]

/-- The denominator of a rational matrix is positive. -/
theorem den_pos (α : Matrix ι κ ℚ) : 0 < α.den := α.den_ne_zero.bot_lt

/-- The denominator of a rational matrix `α` divides `N` if and only if `N α` is an integer
matrix. -/
theorem den_dvd_iff_exists_map_intCast_eq_smul : α.den ∣ N ↔ ∃ A :
    Matrix ι κ ℤ, A.map (↑) = (N : ℚ) • α := by
  simp only [den_dvd_iff, Rat.den_dvd_iff_exists_intCast_eq, Classical.skolem]
  exact exists_congr fun _ ↦ ext_iff

/-- Let `N` be a common denominator of the rational matrices `α` and `β`, and let the integer matrix
`u` be congruent to `1` modulo `L N²`. Then `α u β = α β + L B` for an integer matrix `B`, in every
field of characteristic zero. -/
theorem exists_mul_mul_eq_add_smul [DecidableEq κ] {L : ℕ} (hα : α.den ∣ N) (hβ : β.den ∣ N)
    {u : Matrix κ κ ℤ} (congr : u.map ((↑) : ℤ → ZMod (L * N ^ 2)) = 1) :
    ∃ B : Matrix ι μ ℤ, ∀ (K : Type) [Field K] [CharZero K],
      α.map ((↑) : ℚ → K) * u.map ((↑) : ℤ → K) * β.map ((↑) : ℚ → K) =
        (α * β).map (↑) + (L : K) • B.map (↑) := by
  -- With `u = 1 + L N² A`, we have `α u β = α β + L (N α) A (N β)`.
  obtain ⟨α', hα'⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hα
  obtain ⟨β', hβ'⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hβ
  obtain ⟨A, rfl⟩ := map_zmod_eq_one_iff.1 congr
  refine ⟨α' * A * β', fun K _ _ ↦ ?_⟩
  simp only [map_one_add_nsmul, map_mul_intCast, map_mul_ratCast, map_intCast_eq_smul_map hα',
    map_intCast_eq_smul_map hβ', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul]
  module

end Matrix

end

/- Original module Lib.LinearAlgebra.Subspace.Avoidance -/
@[expose] public section

/-!
# Avoiding hypersurfaces and subspaces

This file chooses points in general position, with small integer coordinates where possible. Over a
domain in which `0, …, m` are distinct, a nonzero polynomial of degree `m` cannot vanish on a whole
grid `x + {0, …, m}^κ` (`MvPolynomial.exists_eval_add_natCast_ne_zero`). So in characteristic zero
`m` nonzero linear forms are all nonzero at some point with coordinates among `0, …, m`
(`Finset.exists_nat_sum_mul_ne_zero`). Over any infinite field, finitely many distinct linear maps
take distinct values at some point (`Set.Finite.exists_injOn_apply`).

The results give generic linear projections, specialisations and regular elements of tori.
-/

open Set

/-! ### Grids -/

section Grid

open MvPolynomial

variable {R ι κ : Type*} [CommRing R] [IsDomain R] {N : ℕ}

/-- Over a domain in which `0, …, N` are distinct, a nonzero polynomial of total degree at most `N`
is nonzero at some point `x + n` with all coordinates of `n` among `0, …, N`. -/
theorem MvPolynomial.exists_eval_add_natCast_ne_zero [Finite κ] {P : MvPolynomial κ R} (ne : P ≠ 0)
    (deg : P.totalDegree ≤ N) (inj : InjOn (Nat.cast : ℕ → R) (Iic N)) (x : κ → R) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ N) ∧ eval (fun j ↦ x j + n j) P ≠ 0 := by
  classical
  contrapose! ne with vanish
  refine eq_zero_of_eval_zero_at_prod_finset P (fun j ↦ (Finset.Iic N).image fun n : ℕ ↦ x j + n)
    (fun j ↦ ?_) fun y hy ↦ ?_
  · rw [Finset.card_image_of_injOn (by simpa [InjOn] using inj), Nat.card_Iic]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P j).trans deg)
  · choose n n_le eq using fun j ↦ Finset.mem_image.1 (hy j)
    exact _root_.funext eq ▸ vanish n fun j ↦ Finset.mem_Iic.1 (n_le j)

/-- Over a domain of characteristic zero, `m` nonzero linear forms (with coefficients `w i`, for
`i ∈ I`) are all nonzero at some vector with coordinates among `0, …, m`. -/
theorem Finset.exists_nat_sum_mul_ne_zero [CharZero R] [Fintype κ] (I : Finset ι) (w : ι → κ → R)
    (ne : ∀ i ∈ I, ∃ j, w i j ≠ 0) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ I.card) ∧ ∀ i ∈ I, ∑ j, n j * w i j ≠ 0 := by
  -- Avoid the zeros of the product of the forms.
  classical
  let form (i : ι) : MvPolynomial κ R := ∑ j, X j * C (w i j)
  have form_ne (i) (hi : i ∈ I) : form i ≠ 0 := fun zero ↦ by
    obtain ⟨j, hj⟩ := ne i hi
    exact hj (by simpa [form, Pi.single_apply] using congr(eval (Pi.single j 1) $zero))
  have linear (i) (_ : i ∈ I) : (form i).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans (by simp)
  have degree_le : (∏ i ∈ I, form i).totalDegree ≤ I.card := by
    grw [totalDegree_finsetProd, Finset.sum_le_card_nsmul _ _ _ linear, smul_eq_mul, mul_one]
  simpa [form, Finset.prod_eq_zero_iff] using exists_eval_add_natCast_ne_zero
    (Finset.prod_ne_zero_iff.2 form_ne) degree_le Nat.cast_injective.injOn 0

/-- Over a domain of characteristic zero, finitely many nonzero linear forms are all nonzero at
some point. -/
theorem Module.Dual.exists_forall_apply_ne_zero {M : Type*} [AddCommGroup M] [Module R M]
    [CharZero R] [Finite ι] (f : ι → Module.Dual R M) (ne : ∀ i, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  have := Fintype.ofFinite ι
  choose x hx using ne
  obtain ⟨n, -, hn⟩ :=
    Finset.univ.exists_nat_sum_mul_ne_zero (fun i j ↦ f i (x j)) fun i _ ↦ ⟨i, hx i⟩
  exact ⟨∑ j, n j • x j, by simpa using hn⟩

end Grid

/-! ### Infinite fields -/

section Infinite

variable {R M N : Type*} [Field R] [Infinite R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- Over an infinite field, finitely many distinct linear maps `g a`, `a ∈ S`, take distinct values
at some point. -/
theorem Set.Finite.exists_injOn_apply {α : Type*} {S : Set α} (hS : S.Finite) {g : α → M →ₗ[R] N}
    (distinct : S.InjOn g) : ∃ x : M, S.InjOn (g · x) := by
  have := hS.offDiag.to_subtype
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p : S.offDiag ↦ (g p.val.fst).eqLocus (g p.val.snd))
    fun ⟨_, ha, hb, ne⟩ top ↦ ne (distinct ha hb (LinearMap.eqLocus_eq_top.1 top))
  exact ⟨x, fun a ha b hb eq ↦ by_contra fun ne ↦ hx ⟨(a, b), ha, hb, ne⟩ eq⟩

variable (R) in
/-- Let `S` be a finite set of tuples `x` of vectors over an infinite field. There are scalars `u i`
such that `x ↦ ∑ u i • x i` is injective on `S`. -/
theorem Set.Finite.exists_injOn_sum_smul {ι : Type*} [Fintype ι] {S : Set (ι → N)} (hS : S.Finite) :
    ∃ u : ι → R, S.InjOn fun x ↦ ∑ i, u i • x i := by
  classical
  exact hS.exists_injOn_apply (g := Fintype.linearCombination R) fun x _ y _ eq ↦
    funext fun i ↦ by simpa using congr($eq (Pi.single i 1))

end Infinite

/-- A finite set in a rational vector space is mapped injectively into `ℤ` by some linear form. -/
theorem Set.Finite.exists_dual_injOn_intCast {V : Type*} [AddCommGroup V] [Module ℚ V] {S : Set V}
    (hS : S.Finite) : ∃ k : Module.Dual ℚ V, InjOn k S ∧ ∀ x ∈ S, ∃ m : ℤ, m = k x := by
  -- The points of `S`, as linear maps on the dual space, take distinct values at some form `f`.
  -- Multiply `f` by a common denominator `d` of these values.
  have := hS.to_subtype
  obtain ⟨f, injOn : InjOn f S⟩ := hS.exists_injOn_apply (Module.eval_apply_injective ℚ).injOn
  obtain ⟨d, pos, m, eq⟩ := Submodule.exists_intCast_eq_nsmul fun x : S ↦ f x
  exact ⟨d • f, (nsmul_right_injective pos.ne').comp_injOn injOn,
    fun x hx ↦ ⟨_, congrFun eq ⟨x, hx⟩⟩⟩

end

/- Original module Lib.WittJet.Weight -/
@[expose] public section

/-!
# Multiplicative families and weight filtrations on polynomial rings

This file is the calculus of weighted degrees and weighted orders of polynomials in several
variables, on which the weights of Witt coordinates rest (see `Lib.WittJet.Basic` for the folder).
Let `R` be a commutative semiring and let `w` give each variable a weight in an ordered monoid `M`;
the weight of a monomial is the sum of the weights of its factors. The polynomials all of whose
monomials have weight at most `c` form `weightLE R w c`, and those with weight at least `c` form
`weightGE R w c`. If `X` and `Y` have the weights `1` and `2`, then `X²Y + Y³` has weighted degree
`6` and weighted order `4`.

A family `𝒜 c` of submodules of an algebra is *multiplicative* if `1 ∈ 𝒜 0` and
`𝒜 c * 𝒜 c' ⊆ 𝒜 (c + c')` (Mathlib's `SetLike.GradedMonoid`), that is, if the sums `∑ 𝒜 c * t ^ c`
form a ring (`SetLike.reesRing`); the polynomials homogeneous of degree `c` and those of degree at
most `c` are examples. The main result is `eval₂_mem_of_mem_weightLE`: if `𝒜` is multiplicative and
increasing, with the coefficients in `𝒜 0`, then substituting elements of `𝒜 (w v)` for the
variables `v` maps `weightLE R w c` into `𝒜 c`. Bounds for different weights are compared by
`weightLE_le_weightLE_nsmul`. The file ends with the dimension count that produces auxiliary
polynomials (`exists_ne_zero_forall_eq_zero_of_card_lt`).
-/

/-! ### Multiplicative families -/

section Family

open SetLike

variable {K A B M : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] [AddCommMonoid M]
  {𝒜 : M → Submodule K A}

/-- The image of a multiplicative family under a homomorphism is multiplicative. -/
instance SetLike.GradedMonoid.map [CommSemiring B] [Algebra K B] [GradedMonoid 𝒜]
    (f : A →ₐ[K] B) : GradedMonoid fun c ↦ (𝒜 c).map f.toLinearMap where
  one_mem := ⟨1, one_mem_graded 𝒜, map_one f⟩
  mul_mem := by
    rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem_graded ha hb, map_mul f a b⟩

variable (𝒜) [GradedMonoid 𝒜]

/-- In a multiplicative family of submodules, the `m`-th power of the piece of weight `c` lies in
the piece of weight `m • c`. -/
theorem Submodule.graded_pow_le (c : M) (m : ℕ) : 𝒜 c ^ m ≤ 𝒜 (m • c) := by
  induction m with
  | zero => simpa using one_mem_graded 𝒜
  | succ m ih =>
    rw [succ_nsmul]
    exact mul_le.mpr fun _ hx _ hy => mul_mem_graded (ih hx) hy

/-- The Rees ring `∑ 𝒜 c * t ^ c` of a multiplicative family `𝒜`, where `t` is a formal variable:
the elements of the monoid algebra whose coefficient of `t ^ c` lies in `𝒜 c` for all `c`. -/
noncomputable def SetLike.reesRing : Subalgebra K (AddMonoidAlgebra A M) where
  carrier := {f | ∀ c, f.coeff c ∈ 𝒜 c}
  add_mem' hf hg c := add_mem (hf c) (hg c)
  mul_mem' hf hg c := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine sum_mem fun a _ => sum_mem fun b _ => ite_mem.mpr ⟨?_, fun _ => zero_mem _⟩
    rintro rfl
    exact mul_mem_graded (hf a) (hg b)
  algebraMap_mem' a := (Finsupp.comap_lsingle_submodule 𝒜 0).ge (algebraMap_mem_graded 𝒜 a)

theorem SetLike.single_mem_reesRing {c : M} {a : A} : .single c a ∈ reesRing 𝒜 ↔ a ∈ 𝒜 c :=
  SetLike.ext_iff.1 (Finsupp.comap_lsingle_submodule 𝒜 c) a

end Family

namespace MvPolynomial

variable {σ M R : Type*} [CommSemiring R] [AddCommMonoid M] {w : σ → M} {c c' : M}
  {f g : MvPolynomial σ R}

attribute [instance] WeightedHomogeneousSubmodule.gradedMonoid

/-! ### The filtrations -/

section Filtration

variable (R) [PartialOrder M]

/-- The polynomials of weighted degree at most `c`: all their monomials have weight at most `c`, for
the weights `w` of the variables. -/
noncomputable def weightLE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | Finsupp.weight w a ≤ c}

/-- The polynomials of weighted order at least `c` at the origin: all their monomials have weight at
least `c`, for the weights `w` of the variables. -/
noncomputable def weightGE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | c ≤ Finsupp.weight w a}

variable {R}

theorem mem_weightLE : f ∈ weightLE R w c ↔ ∀ a ∈ f.support, Finsupp.weight w a ≤ c :=
  mem_restrictSupport_iff R

theorem mem_weightGE : f ∈ weightGE R w c ↔ ∀ a ∈ f.support, c ≤ Finsupp.weight w a :=
  mem_restrictSupport_iff R

/-- When every variable has weight one, the weighted degree is the total degree. -/
theorem mem_weightLE_one_iff_totalDegree_le {d : ℕ} :
    f ∈ weightLE R (1 : σ → ℕ) d ↔ f.totalDegree ≤ d := by
  simp [mem_weightLE, totalDegree, Finsupp.weight_apply]

theorem monomial_mem_weightLE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightLE R w (Finsupp.weight w a) := by
  simp [weightLE]

theorem monomial_mem_weightGE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightGE R w (Finsupp.weight w a) :=
  monomial_mem_weightLE (M := Mᵒᵈ) a r

theorem X_mem_weightLE (v : σ) : X v ∈ weightLE R w (w v) := by
  simp [X, weightLE, Finsupp.weight_single]

theorem X_mem_weightGE (v : σ) : X v ∈ weightGE R w (w v) :=
  X_mem_weightLE (M := Mᵒᵈ) v

theorem weightLE_mono : Monotone (weightLE R w) :=
  fun _ _ h => restrictSupport_mono R fun _ ha => ha.trans h

/-- If the order on the weights is directed, every polynomial has a bound on its weighted degree. -/
theorem exists_mem_weightLE [IsDirectedOrder M] (w : σ → M) (f : MvPolynomial σ R) :
    ∃ c, f ∈ weightLE R w c :=
  (f.support.finite_toSet.image (Finsupp.weight w)).bddAbove.imp fun _ hc ↦
    mem_weightLE.2 fun a ha ↦ hc ⟨a, ha, rfl⟩

variable [IsOrderedAddMonoid M]

/-- **Change of weights.** Let `w'` be weights in the natural numbers, and let `w v ≤ w' v • c` for
each variable `v`, where `c ≥ 0`. A polynomial of `w'`-weight at most `d` has `w`-weight at most
`d • c`. -/
theorem weightLE_le_weightLE_nsmul {w' : σ → ℕ} {d : ℕ} (hc : 0 ≤ c) (le : ∀ v, w v ≤ w' v • c) :
    weightLE R w' d ≤ weightLE R w (d • c) :=
  restrictSupport_mono R fun a ha ↦ calc
    a.weight w ≤ a.weight w' • c := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, smul_assoc]
      grw [le]
    _ ≤ d • c := nsmul_le_nsmul_left hc ha

/-- A polynomial of total degree at most `d` has weighted degree at most `d • c` if all variables
have weight at most `c`, where `c ≥ 0`. -/
theorem mem_weightLE_of_totalDegree_le {d : ℕ} (hc : 0 ≤ c) (hf : f.totalDegree ≤ d)
    (hw : ∀ v, w v ≤ c := by simp) : f ∈ weightLE R w (d • c) :=
  weightLE_le_weightLE_nsmul hc (by simpa) (mem_weightLE_one_iff_totalDegree_le.2 hf)

/-! ### Products -/

/-- The weighted degree of a product is at most the sum of the weighted degrees. -/
instance gradedMonoid_weightLE (w : σ → M) : SetLike.GradedMonoid (weightLE R w) where
  one_mem := monomial_mem_weightLE 0 1
  mul_mem _ _ _ _ hf hg := restrictSupport_mono R
    (Set.add_subset_iff.2 fun _ ha _ hb ↦ (map_add ..).trans_le (add_le_add ha hb))
    ((restrictSupport_add ..).ge (Submodule.mul_mem_mul hf hg))

/-- The weighted order of a product is at least the sum of the weighted orders. -/
instance gradedMonoid_weightGE (w : σ → M) : SetLike.GradedMonoid (weightGE R w) :=
  gradedMonoid_weightLE (M := Mᵒᵈ) w

end Filtration

/-! ### Substitutions -/

section Substitution

variable {A τ : Type*} [CommSemiring A] [SetLike τ A] [AddSubmonoidClass τ A] (𝒜 : M → τ)
  [SetLike.GradedMonoid 𝒜] {φ : R →+* A} {x : σ → A}

/-- Let `𝒜` be a multiplicative family and `f` a polynomial that is homogeneous of weight `c`. If
the coefficients are mapped into `𝒜 0` and each variable `v` into `𝒜 (w v)`, then the value of `f`
lies in `𝒜 c`. -/
theorem IsWeightedHomogeneous.eval₂_mem (hf : f.IsWeightedHomogeneous w c) (hφ : ∀ r, φ r ∈ 𝒜 0)
    (hx : ∀ v, x v ∈ 𝒜 (w v)) : eval₂ φ x f ∈ 𝒜 c := by
  rw [eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hf (mem_support_iff.mp ha), ← zero_add (Finsupp.weight w a), Finsupp.weight_apply]
  exact SetLike.mul_mem_graded (hφ _) (SetLike.prod_pow_mem_graded 𝒜 w x a fun v _ => hx v)

/-- **Substitution respects weights.** Let `𝒜` be an increasing multiplicative family and `f` a
polynomial of weighted degree at most `c`. If the coefficients are mapped into `𝒜 0` and each
variable `v` into `𝒜 (w v)`, then the value of `f` lies in `𝒜 c`. For lower bounds on the weight,
apply this to `Mᵒᵈ`. -/
theorem eval₂_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone fun c ↦ (𝒜 c : Set A))
    (hφ : ∀ r, φ r ∈ 𝒜 0) (hx : ∀ v, x v ∈ 𝒜 (w v)) (hf : f ∈ weightLE R w c) :
    eval₂ φ x f ∈ 𝒜 c := by
  rw [f.as_sum, eval₂_sum]
  exact sum_mem fun a ha => mono (mem_weightLE.mp hf a ha)
    ((isWeightedHomogeneous_monomial w a _ rfl).eval₂_mem 𝒜 hφ hx)

variable [Algebra R A] (ℬ : M → Submodule R A) [SetLike.GradedMonoid ℬ]

/-- Let `ℬ` be a multiplicative family of submodules of an algebra. If `f` is homogeneous of weight
`c` and `x v ∈ ℬ (w v)` for each variable `v`, then `f(x) ∈ ℬ c`. -/
theorem IsWeightedHomogeneous.aeval_mem (hf : f.IsWeightedHomogeneous w c)
    (hx : ∀ v, x v ∈ ℬ (w v)) : aeval x f ∈ ℬ c :=
  hf.eval₂_mem ℬ (SetLike.algebraMap_mem_graded ℬ) hx

/-- Let `ℬ` be an increasing multiplicative family of submodules of an algebra. If `f` has weighted
degree at most `c` and `x v ∈ ℬ (w v)` for each variable `v`, then `f(x) ∈ ℬ c`. -/
theorem aeval_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone ℬ) (hx : ∀ v, x v ∈ ℬ (w v))
    (hf : f ∈ weightLE R w c) : aeval x f ∈ ℬ c :=
  eval₂_mem_of_mem_weightLE ℬ mono (SetLike.algebraMap_mem_graded ℬ) hx hf

end Substitution

/-! ### Counting dimensions -/

/-- **More unknowns than conditions.** Over a field, if a set `S` of monomials has more elements
than there are linear conditions `f c P = 0`, then some nonzero polynomial `P` with all its
monomials in `S` satisfies all the conditions. This is Siegel's lemma without heights. -/
theorem exists_ne_zero_forall_eq_zero_of_card_lt {σ K C : Type*} [Field K] {S : Set (σ →₀ ℕ)}
    (f : C → Module.Dual K (MvPolynomial σ K)) (fewer : ENat.card C < S.encard) :
    ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ ∀ c, f c P = 0 := by
  -- Otherwise the monomials have independent images in `C → K`.
  have : Finite C := ENat.card_lt_top.1 fewer.lt_top
  let Φ := LinearMap.pi f ∘ₗ (restrictSupport K S).subtype
  obtain ⟨P, solves, ne_zero⟩ := Φ.ker.ne_bot_iff.1 fun injective ↦ fewer.not_ge <| by
    have independent := (basisRestrictSupport K S).linearIndependent.map' Φ injective
    simpa [rank_pi] using Cardinal.toENat.monotone' independent.cardinal_lift_le_rank
  exact ⟨P, P.2, by simpa, congrFun solves⟩

end MvPolynomial

end

/- Original module Lib.Polynomial.Multivariate.TotalDegree -/
@[expose] public section

/-!
# The total degree of polynomials in several variables

This file collects elementary bounds that involve the total degree of polynomials in several
variables over a commutative semiring `R`. A polynomial of total degree at most `D` in `n` variables
has at most `(D + 1) ^ n` monomials, as each exponent is at most `D`
(`card_support_le_pow_of_totalDegree_le`). Substituting polynomials of degree at most `n` multiplies
the degree by at most `n` (`totalDegree_aeval_le_mul`), and a nonzero partial derivative lowers it
(`totalDegree_pderiv_lt`). Over a ring, the degree of a determinant is at most its order times a
bound for the degrees of its entries (`totalDegree_det_le`). These bounds are used throughout the
library, for instance in effective elimination (`Lib.Elimination`).
-/

namespace MvPolynomial

section Semiring

variable {R σ τ : Type*} [CommSemiring R]

open Classical in
/-- All exponents that occur in a polynomial of total degree at most `D` are at most `D`. -/
theorem support_subset_finsupp_range [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support ⊆ Finset.univ.finsupp fun _ ↦ Finset.range (D + 1) :=
  fun _ ha ↦ Finset.mem_finsupp_iff.2 ⟨Finset.subset_univ _, fun i _ ↦
    Finset.mem_range_succ_iff.2 <|
      (p.monomial_le_degreeOf i ha).trans ((p.degreeOf_le_totalDegree i).trans hD)⟩

/-- A polynomial of degree at most `D` in `n` variables has at most `(D + 1) ^ n` monomials. -/
theorem card_support_le_pow_of_totalDegree_le [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  simpa using Finset.card_le_card (support_subset_finsupp_range hD)

/-- The polynomials in `n` variables of total degree at most `κ` with all coefficients in the finite
set `C` lie in a set of at most `|C| ^ ((κ + 1) ^ n)` elements. -/
theorem exists_finset_card_le_of_totalDegree_le [Fintype σ] (C : Finset R) (κ : ℕ) :
    ∃ T : Finset (MvPolynomial σ R), T.card ≤ C.card ^ (κ + 1) ^ Fintype.card σ ∧
      ∀ f : MvPolynomial σ R, f.totalDegree ≤ κ → (∀ α, f.coeff α ∈ C) → f ∈ T := by
  classical
  let exponents : Finset (σ →₀ ℕ) := Finset.univ.finsupp fun _ => Finset.range (κ + 1)
  refine ⟨(exponents.finsupp fun _ => C).image AddMonoidAlgebra.ofCoeff,
    Finset.card_image_le.trans (by simp [exponents]), fun f degree_le coeff_mem => ?_⟩
  exact Finset.mem_image.2 ⟨f.coeff, Finset.mem_finsupp_iff.2
    ⟨support_subset_finsupp_range degree_le, fun α _ => coeff_mem α⟩, rfl⟩

/-- Substituting polynomials of degree at most `n` multiplies the degree by at most `n`. -/
theorem totalDegree_aeval_le_mul {S : Type*} [CommSemiring S] [Algebra R S]
    {f : σ → MvPolynomial τ S} {n : ℕ} (hf : ∀ i, (f i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * n := by
  -- Give each variable the weight `n`. The bounds on the total degree are multiplicative.
  have weighted : p ∈ weightLE R (fun _ ↦ n) (p.totalDegree * n) :=
    mem_weightLE_of_totalDegree_le n.zero_le le_rfl
  simp only [← mem_weightLE_one_iff_totalDegree_le] at hf ⊢
  exact eval₂_mem_of_mem_weightLE _ weightLE_mono
    (fun _ ↦ SetLike.algebraMap_mem_graded ..) hf weighted

/-- A polynomial in two variables has total degree at most `n` if and only if the two exponents of
each of its monomials have sum at most `n`. -/
theorem totalDegree_le_iff_fin_two {f : MvPolynomial (Fin 2) R} {n : ℕ} :
    f.totalDegree ≤ n ↔ ∀ e ∈ f.support, e 0 + e 1 ≤ n := by
  simp [totalDegree, Finsupp.sum_fintype]

/-- A change of the coefficients does not raise the total degree. -/
theorem totalDegree_map_le {S : Type*} [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

/-- A nonzero partial derivative of a polynomial has smaller total degree than the polynomial. -/
theorem totalDegree_pderiv_lt {i : σ} {p : MvPolynomial σ R} (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, top⟩ : ∃ m ∈ (pderiv i p).support, (pderiv i p).totalDegree = m.degree :=
    Finset.exists_mem_eq_sup _ (support_nonempty.2 hp) _
  rw [mem_support_iff, coeff_pderiv] at hm
  have le : (m + .single i 1).degree ≤ p.totalDegree :=
    le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  simpa [top] using le

/-- A partial derivative does not raise the total degree. -/
theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  obtain zero | ne := eq_or_ne (pderiv i p) 0
  · simp [zero]
  · exact (totalDegree_pderiv_lt ne).le

end Semiring

variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι (MvPolynomial σ R)} {D : ℕ}

/-- If the entries of an `n × n` matrix of polynomials have total degree at most `D`, then the
determinant has total degree at most `D n`. -/
theorem totalDegree_det_le (hA : ∀ i j, (A i j).totalDegree ≤ D) :
    A.det.totalDegree ≤ D * Fintype.card ι := by
  simpa [mem_weightLE_one_iff_totalDegree_le, mul_comm] using Matrix.det_mem_graded_sum_add_sum
    (weightLE R 1) (r := fun _ ↦ D) (c := 0) (by simpa [mem_weightLE_one_iff_totalDegree_le])

end MvPolynomial

end

/- Original module Lib.LinearAlgebra.Rank.Factorization -/
@[expose] public section

/-!
# Rank factorisations of matrices

This file writes a matrix as a product through a space whose dimension is its rank. Over a principal
ideal domain `R`, a matrix of rank at most `d` is a product `C D`, where `C` has `d` columns and `D`
has `d` rows (`exists_mul_eq_of_rank_le`): let the columns of `C` span the column space. An
integer matrix of size `n` and rank at most `n - k` modulo a prime `p` has a determinant divisible
by `p ^ k` (`pow_dvd_det_of_add_rank_le`).

Let `M = C D` be a matrix over a field with `M² = a M`, and let `C` have no more columns than the
rank of `M`. Then `D C = a` (`mul_eq_smul_one_of_card_le_rank`).
-/

namespace Matrix

variable {R K m n r : Type*} [CommRing R] [Field K] [Fintype n] [Fintype r] {d : ℕ}

omit [Fintype n] in
/-- One has `N = M A` for some `A` if and only if the columns of `N` lie in the image of `M`. -/
theorem exists_eq_mul_iff_forall_col_mem {M : Matrix m r R} {N : Matrix m n R} :
    (∃ A : Matrix r n R, N = M * A) ↔ ∀ j, N.col j ∈ M.mulVecLin.range := by
  constructor
  · rintro ⟨A, rfl⟩ j
    exact ⟨A.col j, rfl⟩
  · intro mem
    choose v hv using mem
    exact ⟨(of v)ᵀ, ext fun i j ↦ (congrFun (hv j) i).symm⟩

/-- If the column space of `N` lies in that of `M`, then `N = M A` for some `A`. -/
theorem exists_mul_eq_of_range_mulVecLin_le {M : Matrix m r R} {N : Matrix m n R}
    (le : N.mulVecLin.range ≤ M.mulVecLin.range) :
    ∃ A : Matrix r n R, M * A = N := by
  classical
  simpa only [eq_comm] using exists_eq_mul_iff_forall_col_mem.2 fun j ↦
    le ⟨Pi.single j 1, N.mulVec_single_one j⟩

variable [Fintype m] [IsDomain R] [IsPrincipalIdealRing R]

/-- An integer matrix that divides a nonzero scalar matrix is nonsingular. -/
theorem det_ne_zero_of_dvd_intCast [DecidableEq m] {C : Matrix m m ℤ} {a : ℤ} (ne : a ≠ 0)
    (dvd : C ∣ a) : C.det ≠ 0 :=
  ne_zero_of_dvd_ne_zero (by simp [← diagonal_intCast, ne]) (map_dvd detMonoidHom dvd)

/-- **Rank factorisation.** Over a principal ideal domain `R`, a matrix of rank at most `d` is a
product `C D` that factors through `R ^ d`. -/
theorem exists_mul_eq_of_rank_le {M : Matrix m n R} (hM : M.rank ≤ d) :
    ∃ (C : Matrix m (Fin d) R) (D : Matrix (Fin d) n R), C * D = M :=
  (exists_range_mulVecLin_eq_of_finrank_le (by simpa)).imp fun _ eq ↦
    exists_mul_eq_of_range_mulVecLin_le eq.ge

/-- If an integer matrix of size `n` has rank at most `n - k` over a field of characteristic `p`,
then `p ^ k` divides its determinant. -/
theorem pow_dvd_det_of_add_rank_le [DecidableEq n] {p k : ℕ} [Fact p.Prime] [CharP K p]
    {M : Matrix n n ℤ} (le : (M.map ((↑) : ℤ → K)).rank + k ≤ Fintype.card n) :
    (p : ℤ) ^ k ∣ M.det := by
  -- The rank `r` over the prime field is no larger. Lift a factorisation through `𝔽_p ^ r`.
  let r := (M.map ((↑) : ℤ → ZMod p)).rank
  have rank_le : r ≤ (M.map ((↑) : ℤ → K)).rank := by
    have minor := le_rank_iff_exists_submatrix_det_ne_zero.1 (le_refl r)
    rw [le_rank_iff_exists_submatrix_det_ne_zero]
    simpa only [submatrix_map, ← Int.cast_det, Ne, CharP.intCast_eq_zero_iff _ p] using minor
  obtain ⟨C, D, factor : C * D = M.map (↑)⟩ := exists_mul_eq_of_rank_le (le_refl r)
  let lift : ZMod p → ℤ := ZMod.cast
  have congruent (i j) : (M - C.map lift * D.map lift) i j ∈ Ideal.span {(p : ℤ)} := by
    rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [lift, Matrix.mul_apply, sub_eq_zero] using congr($factor i j).symm
  calc (p : ℤ) ^ k ∣ p ^ (Fintype.card n - r) := pow_dvd_pow _ (by omega)
    _ ∣ M.det := by
        simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
          det_mem_pow_of_sub_mul_mem congruent

variable [DecidableEq r]

/-- Over a field, let `C` be a left inverse of the matrix `F` with `d` columns. Then a matrix `B` of
the same size is `F` times an invertible matrix if and only if it has rank `d` and is fixed by the
projection `F C` onto the column space of `F`. -/
theorem exists_eq_mul_iff_of_leftInverse {C : Matrix (Fin d) m K} {F B : Matrix m (Fin d) K}
    (inverse : C * F = 1) :
    (∃ u : Matrix (Fin d) (Fin d) K, u.det ≠ 0 ∧ B = F * u) ↔ F * (C * B) = B ∧ B.rank = d := by
  -- Rank `d` means that `B` has a left inverse.
  have full : B.rank = d ↔ ∃ A : Matrix (Fin d) m K, A * B = 1 := by
    simpa using vecMul_surjective_iff_rank_eq_card.symm.trans
      (vecMul_surjective_iff_exists_left_inverse (A := B))
  rw [full]
  refine ⟨?_, fun ⟨fixed, A, left⟩ ↦ ⟨C * B, ?_, fixed.symm⟩⟩
  · -- `u⁻¹ C` is a left inverse of `F u`.
    rintro ⟨u, hu, rfl⟩
    have cancel : C * (F * u) = u := by simp [← C.mul_assoc, inverse]
    exact ⟨by rw [cancel], u⁻¹ * C, by simp [Matrix.mul_assoc, cancel, hu]⟩
  · -- `A F` is a left inverse of `C B`.
    exact det_ne_zero_of_left_inverse (B := A * F) (by rw [Matrix.mul_assoc, fixed, left])

/-- Let `M = C D` satisfy `M² = a M`, and let the number of columns of `C` be at most the rank of
`M`. Then `D C = a • 1`. -/
theorem mul_eq_smul_one_of_card_le_rank {C : Matrix m r K} {D : Matrix r m K} {a : K}
    (idem : C * D * (C * D) = a • (C * D)) (le : Fintype.card r ≤ (C * D).rank) :
      D * C = a • 1 := by
  -- `C` and `D` have full rank, so `C` has a left inverse and `D` has a right inverse.
  obtain ⟨A, left : A * C = 1⟩ := vecMul_surjective_iff_exists_left_inverse.1 <|
    vecMul_surjective_iff_rank_eq_card.2 <|
      C.rank_le_card_width.antisymm (le.trans (rank_mul_le_left C D))
  obtain ⟨B, right : D * B = 1⟩ := mulVec_surjective_iff_exists_right_inverse.1 <|
    mulVec_surjective_iff_rank_eq_card.2 <|
      D.rank_le_card_height.antisymm (le.trans (rank_mul_le_right C D))
  simpa [Matrix.mul_assoc, right, ← A.mul_assoc, left] using congr(A * $idem * B)

end Matrix

end

/- Original module Lib.LinearAlgebra.Determinant.Cramer -/
@[expose] public section

/-!
# Cramer's rule for systems of any rank

This file solves a homogeneous linear system `A x = 0` over a field by determinants in the entries
of the rectangular matrix `A`. All solutions are spanned by those that are a column of the adjugate
of a square matrix whose rows lie in any given set that contains the rows of `A` and the unit
vectors (`Matrix.isSpannedBy_adjugate_col`). Extend a basis among the rows of `A` to an invertible
such matrix `G`, and expand `det G • x`, for a solution `x`, in the columns of the adjugate.
For an invertible system that holds modulo a submodule there is `Matrix.mem_of_sum_smul_mem`. For
one relation between `n + 1` vectors in `Kⁿ` there is `Matrix.exists_det_succAbove_eq`.

The file is used to bound the solutions of linear systems, as in `Lib.Height.Linear` and
`Lib.LinearAlgebra.Small.Span`.

Reference: Cramer's rule; textbook.
-/

open Module Function

/-- A linear map that is nonzero at some element of the span of `s` is nonzero at some element of
`s`. -/
theorem Submodule.exists_apply_ne_zero_of_mem_span {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {s : Set M} {x : M} (hx : x ∈ span R s)
    (f : M →ₗ[R] N) (ne_zero : f x ≠ 0) : ∃ y ∈ s, f y ≠ 0 := by
  contrapose! ne_zero
  exact (span_le (p := f.ker)).2 ne_zero hx

namespace Matrix

variable {m n R : Type*} [CommRing R]

open scoped Matrix.Module in
/-- If `M` is invertible and the entries of `M v` lie in a submodule, then so do those of `v`. -/
theorem mem_of_sum_smul_mem [Fintype n] [DecidableEq n] {V : Type*} [AddCommGroup V] [Module R V]
    {N : Submodule R V} {M : Matrix n n R} (unit : IsUnit M.det) {v : n → V}
    (mem : ∀ i, ∑ k, M i k • v k ∈ N) (j) : v j ∈ N := by
  have image : (M⁻¹ • M • v) j ∈ N := sum_mem fun i _ ↦ N.smul_mem _ (mem i)
  rwa [smul_smul, nonsing_inv_mul M unit, one_smul] at image

/-- **Cramer's rule for kernels.** Let `T` be a set of vectors over a field that contains the rows
of `A` and the unit vectors. The solutions of `A x = 0` are spanned by those that are a column of
the adjugate of a square matrix with rows in `T`. -/
theorem isSpannedBy_adjugate_col {K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) {T : Set (n → K)} (rows : ∀ i, A i ∈ T) (units : ∀ i, Pi.single i 1 ∈ T) :
    A.mulVecLin.ker.IsSpannedBy
      fun v ↦ ∃ G : Matrix n n K, (∀ i, G i ∈ T) ∧ ∃ j, v = G.adjugate.col j := by
  intro x solves
  -- Extend a basis `s` among the rows of `A` to a basis in `T`, the rows of an invertible `G`.
  obtain ⟨s, among, spans, independent⟩ := exists_linearIndependent K (Set.range A.row)
  let e := Pi.basisFun K n
  obtain ⟨b, extended : s ⊆ Set.range b, mem : Set.range b ⊆ T⟩ :=
    e.exists_subset_range_subset independent (among.trans (Set.range_subset_iff.2 rows))
      (e.span_eq.ge.trans (Submodule.span_mono (by simpa [e, Set.range_subset_iff])))
  let G := of b
  have det_ne : G.det ≠ 0 := b.linearIndependent.det_ne_zero
  -- To solve `A v = 0` is to be orthogonal to `s`, which has the same span as the rows.
  have solves_iff {v} : A *ᵥ v = 0 ↔ ∀ y ∈ s, y ⬝ᵥ v = 0 := funext_iff.trans <| by
    simpa [mem_perp_span] using! congr(v ∈ perp 1 $spans).symm.to_iff
  -- Expand `x` in the columns of the adjugate.
  have expand := calc G.det • x
    _ = G.adjugate *ᵥ G *ᵥ x := by simp [adjugate_mul, smul_mulVec]
    _ = ∑ j, (b j ⬝ᵥ x) • G.adjugate.col j := by
      simpa only [op_smul_eq_smul] using! G.adjugate.mulVec_eq_sum _
  rw [← Submodule.smul_mem_iff _ det_ne, expand]
  refine sum_mem fun j _ ↦ ?_
  by_cases inside : b j ∈ s
  · -- The row `j` of `G` lies in `s`, so the coefficient is zero.
    simp [solves_iff.1 solves _ inside]
  -- The column `j` is orthogonal to the other rows of `G`, so to `s`.
  have solution : A *ᵥ G.adjugate.col j = 0 := solves_iff.2 fun y hy ↦ by
    obtain ⟨l, rfl⟩ := extended hy
    have other : l ≠ j := ne_of_apply_ne b (ne_of_mem_of_not_mem hy inside)
    simpa [other] using! congr($G.mul_adjugate l j)
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨solution, G, fun i ↦ mem ⟨i, rfl⟩, j, rfl⟩)

/-- **Cramer's rule for one relation.** Let `n + 1` vectors in `Kⁿ` satisfy a linear relation whose
coefficients `t` are not all zero. Then the determinant of the vectors other than the `l`-th is
`± t l * W`, with the same `W` for all `l`. -/
theorem exists_det_succAbove_eq {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → Fin n → K}
    {t : Fin (n + 1) → K} {o} (ho : t o ≠ 0) (relation : ∑ l, t l • r l = 0) :
    ∃ W, ∀ l : Fin (n + 1), (-1) ^ l.1 * (of (r ∘ l.succAbove)).det = t l * W := by
  -- Add a first column to get a square matrix `B` with `t B = (1, 0, …, 0)`. Then `t * det B` is
  -- the first row of the adjugate, which consists of these determinants.
  let B := of fun i ↦ vecCons (if i = o then (t o)⁻¹ else 0) (r i)
  have image : t ᵥ* B = Pi.single 0 1 := by
    refine funext (Fin.cases ?_ fun j ↦ ?_)
    · simp [B, vecMul, dotProduct, ho]
    · simpa [B, vecMul, dotProduct] using congrFun relation j
  have cramer : B.adjugate.row 0 = B.det • t := by
    simpa [mul_adjugate, vecMul_smul] using congr($image.symm ᵥ* B.adjugate)
  refine ⟨B.det, fun l ↦ ?_⟩
  simpa [adjugate_fin_succ_eq_det_submatrix, mul_comm (t l)] using! congrFun cramer l

end Matrix

end

/- Original module Lib.LinearAlgebra.Nilpotent.MatrixExponential -/
@[expose] public section

/-!
# The exponential of a matrix, applied to vectors

This file computes `exp A *ᵥ v` from the series `∑ Aᵏ v / k!`, for a square matrix `A` over a
complete normed field of characteristic zero. Mathlib gives a divergent series the sum zero, so the
hypothesis `IsUnit (exp A)` implies convergence; over `ℝ` and `ℂ` it always holds.

Under this hypothesis, if a subspace `W` is stable under `A` and contains `Aᵐ v`, then
`exp A *ᵥ v` is congruent modulo `W` to the sum of the first `m` terms (`exp_mulVec_sub_sum_mem`),
since `W` is closed and contains the others. Over `ℝ` and `ℂ` one has `exp (ad B) = Ad (exp B)`
(`exp_mul_map_eq_map_exp_mulVec_mul`), as both sides solve the same differential equation. For a
nilpotent element the series is a finite sum (`exp_eq_sum_of_pow_eq_zero`). These facts are used for
inner automorphisms of Lie algebras and for logarithms of `l`-adic matrices.

Reference: the formula `exp (ad x) = Ad (exp x)` is textbook material.
-/

open NormedSpace Finset
open scoped Nat

/-! ### The exponential series in an algebra -/

namespace NormedSpace

variable (𝕜 : Type*) {𝔸 : Type*} [Field 𝕜] [CharZero 𝕜] [Ring 𝔸] [Algebra 𝕜 𝔸]
  [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

/-- If `exp A` is a unit, then the exponential series of `A` converges to it. (A divergent series
has the sum zero by convention.) -/
theorem hasSum_exp_of_isUnit {A : 𝔸} (unit : IsUnit (exp A)) :
    HasSum (fun k : ℕ ↦ (k ! : 𝕜)⁻¹ • A ^ k) (exp A) := by
  rw [exp_eq_tsum 𝕜] at unit ⊢
  nontriviality 𝔸 using Subsingleton.eq_zero (α := 𝔸)
  exact Summable.hasSum (by_contra fun diverges ↦
    unit.ne_zero (tsum_eq_zero_of_not_summable diverges))

/-- One has `exp (P A P⁻¹) = P (exp A) P⁻¹` in a Hausdorff algebra: conjugation is a homeomorphism,
so it commutes with the sum of a series, convergent or not. -/
theorem exp_units_conj_of_t2Space [Algebra ℚ 𝔸] [T2Space 𝔸] (P : 𝔸ˣ) (A : 𝔸) :
    exp (P * A * P⁻¹.1) = P * exp A * P⁻¹.1 := by
  rw [exp_eq_tsum_rat]
  refine .trans ?_ (tsum_const_smul' (ConjAct.toConjAct P))
  simp [ConjAct.units_smul_def, Units.conj_pow]

/-- If `A ^ m = 0`, then `exp A` is the sum of the first `m` terms of its series. -/
theorem exp_eq_sum_of_pow_eq_zero {A : 𝔸} {m : ℕ} (zero : A ^ m = 0) :
    exp A = ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • A ^ k := by
  rw [exp_eq_tsum 𝕜]
  exact tsum_eq_sum fun k hk ↦ by rw [pow_eq_zero_of_le (by simpa using hk) zero, smul_zero]

end NormedSpace

namespace Matrix

variable {𝕜 ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Matrices whose exponential series converges -/

section Convergent

variable [NontriviallyNormedField 𝕜] [CharZero 𝕜] {A : Matrix ι ι 𝕜} {v : ι → 𝕜}
  {W : Submodule 𝕜 (ι → 𝕜)} (unit : IsUnit (exp A))
include unit

/-- If `exp A` is a unit, then the series `∑ Aᵏ v / k!` converges to `exp A *ᵥ v`. -/
theorem hasSum_exp_mulVec (v : ι → 𝕜) :
    HasSum (fun k : ℕ ↦ (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v) (exp A *ᵥ v) := by
  simpa [mulVec.addMonoidHomLeft, Function.comp_def, smul_mulVec] using
    (hasSum_exp_of_isUnit 𝕜 unit).map (mulVec.addMonoidHomLeft v)
      (continuous_id.matrix_mulVec continuous_const)

/-- An eigenvector of `A` with eigenvalue `c` is one of `exp A` with eigenvalue `exp c`, if both
series converge. -/
theorem exp_mulVec_eq_smul_of_isUnit {c : 𝕜} (unit' : IsUnit (exp c)) (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v := by
  have powers (k : ℕ) : A ^ k *ᵥ v = c ^ k • v := by
    simpa using aeval_mulVec_eq_eval_smul eigen (.X ^ k)
  refine (hasSum_exp_mulVec unit v).unique ?_
  simpa [powers, smul_smul] using (hasSum_exp_of_isUnit 𝕜 unit').smul_const v

variable [CompleteSpace 𝕜]

/-- Let `exp A` be a unit. If the subspace `W` is stable under `A` and contains `Aᵐ v`, then
`exp A *ᵥ v` is congruent modulo `W` to the sum of the first `m` terms of its series. -/
theorem exp_mulVec_sub_sum_mem (stable : ∀ w ∈ W, A *ᵥ w ∈ W) {m : ℕ} (mem : A ^ m *ᵥ v ∈ W) :
    exp A *ᵥ v - ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v ∈ W := by
  have tail (k : ℕ) : A ^ (k + m) *ᵥ v ∈ W := by
    simpa [pow_add, ← toLin'_pow] using
      Module.End.pow_apply_mem_of_forall_mem (f' := toLin' A) k stable _ mem
  rw [← ((hasSum_nat_add_iff' m).2 (hasSum_exp_mulVec unit v)).tsum_eq]
  exact tsum_mem W.isClosed_of_finiteDimensional fun k ↦ W.smul_mem _ (tail k)

/-- Let `exp A` be a unit. If the subspace `W` is stable under `A` and contains `A v`, then `exp A`
fixes `v` modulo `W`. -/
theorem exp_mulVec_sub_self_mem_of_mulVec_mem (stable : ∀ w ∈ W, A *ᵥ w ∈ W) (hv : A *ᵥ v ∈ W) :
    exp A *ᵥ v - v ∈ W := by
  simpa using exp_mulVec_sub_sum_mem unit stable (m := 1) (by simpa using hv)

end Convergent

/-! ### Real and complex matrices -/

variable [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- If `X A = B X` for real or complex matrices, then `X exp A = exp B X`. -/
theorem mul_exp_eq_exp_mul {B : Matrix κ κ 𝕜} {X : Matrix κ ι 𝕜} (intertwines : X * A = B * X) :
    X * exp A = exp B * X := by
  have left := (hasSum_exp_of_isUnit 𝕜 (isUnit_exp A)).map (addMonoidHomMulLeft X)
    (continuous_const.matrix_mul continuous_id)
  have right := (hasSum_exp_of_isUnit 𝕜 (isUnit_exp B)).map (addMonoidHomMulRight X)
    (continuous_id.matrix_mul continuous_const)
  exact left.unique
    (right.congr_fun fun k ↦ by simp [pow_mul_eq_mul_pow_of_mul_eq_mul intertwines.symm])

/-- An eigenvector of `A` with eigenvalue `c` is one of `exp A` with eigenvalue `exp c`. -/
theorem exp_mulVec_eq_smul {v : ι → 𝕜} {c : 𝕜} (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v :=
  exp_mulVec_eq_smul_of_isUnit (isUnit_exp A) (NormedSpace.isUnit_exp c) eigen

open scoped Norms.Operator in
/-- A form of `exp (ad B) = Ad (exp B)`. Let `f` be a linear map from vectors to matrices with
`f (A w) = B f(w) - f(w) B`. Then `f (exp A *ᵥ v)` is the conjugate of `f v` by `exp B`. -/
theorem exp_mul_map_eq_map_exp_mulVec_mul (f : (ι → 𝕜) →ₗ[𝕜] Matrix κ κ 𝕜) {B : Matrix κ κ 𝕜}
    (intertwines : ∀ w, f (A *ᵥ w) = B * f w - f w * B) (v : ι → 𝕜) :
    exp B * f v = f (exp A *ᵥ v) * exp B := by
  -- Let `u t = exp (t A) v`. The velocity of `f (u t)` is its commutator with `B`.
  let u (t : 𝕜) := exp (t • A) *ᵥ v
  have velocity (t : 𝕜) : HasDerivAt (fun t ↦ f (u t)) (B * f (u t) - f (u t) * B) t := by
    let g : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix κ κ 𝕜 := f ∘ₗ (mulVecBilin 𝕜 𝕜).flip v
    rw [← intertwines, mulVec_mulVec]
    exact g.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  -- Hence `exp ((1 - t) B) f (u t) exp (t B)` is constant. Compare `t = 0` and `t = 1`.
  have constant (t : 𝕜) : HasDerivAt (fun t ↦ exp ((1 - t) • B) * f (u t) * exp (t • B)) 0 t :=
    ((((hasDerivAt_exp_smul_const B (1 - t)).comp_const_sub 1 t).fun_mul (velocity t)).fun_mul
      (hasDerivAt_exp_smul_const' B t)).congr_deriv (by noncomm_ring)
  simpa [u] using is_const_of_deriv_eq_zero (fun t ↦ (constant t).differentiableAt)
    (fun t ↦ (constant t).deriv) 0 1

end Matrix

end

/- Original module Lib.LinearAlgebra.Small.EntryBound -/
@[expose] public section

/-!
# Bounds for products of matrices in terms of their entries

This file bounds real dot products and quadratic forms, linear combinations over a normed field and
operator norms over a seminormed ring by a bound for the entries times a power of a dimension.
Vectors carry the sup norm.

A dot product of two real vectors with `n` entries at most `a` and `b` is at most `n a b`, all in
absolute value (`Matrix.abs_dotProduct_le_card_mul`), by the triangle inequality. A matrix with `n`
columns and entries of norm at most `C` has operator norm at most `n C`
(`Matrix.linfty_opNorm_le_card_mul`). These crude bounds are used for lattice point counts, for
Hodge norms and in `Lib.LinearAlgebra.PositiveForm.WeaklyReduced`.
-/

/-- A linear combination of `n` vectors of norm at most `C` has norm at most `n C` times the sup
norm of its coefficients. -/
theorem norm_sum_smul_le_card_mul {ι 𝕜 E : Type*} [Fintype ι] [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {v : ι → E} {C : ℝ} (hv : ∀ j, ‖v j‖ ≤ C)
    (t : ι → 𝕜) : ‖∑ j, t j • v j‖ ≤ Fintype.card ι * C * ‖t‖ :=
  calc ‖∑ j, t j • v j‖ ≤ ∑ _j : ι, C * ‖t‖ := norm_sum_le_of_le _ fun j _ => by
        grw [norm_smul, norm_le_pi_norm t j, hv j, mul_comm]
    _ = Fintype.card ι * C * ‖t‖ := by simp [mul_assoc]

namespace Matrix

variable {ι κ R : Type*} [SeminormedRing R] {a b C : ℝ}

variable [Fintype ι] [Fintype κ]

/-- The dot product of two real vectors with `n` entries of absolute value at most `a` and `b`
respectively has absolute value at most `n a b`. -/
theorem abs_dotProduct_le_card_mul {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) := by
  simpa [dotProduct] using
    norm_sum_le_of_le (E := ℝ) Finset.univ fun k _ => norm_mul_le_of_le (hu k) (hv k)

/-- The sum of the squares of the `n` entries of a real vector is at most `n` times the square of
its sup norm. -/
theorem dotProduct_self_le_card_mul_norm_sq (v : ι → ℝ) : v ⬝ᵥ v ≤ Fintype.card ι * ‖v‖ ^ 2 :=
  sq ‖v‖ ▸ le_of_abs_le (abs_dotProduct_le_card_mul (norm_le_pi_norm v) (norm_le_pi_norm v))

open scoped Matrix.Norms.Operator in
/-- A matrix with `n` columns and entries of norm at most `C` has operator norm at most `n C` for
the sup norms. -/
theorem linfty_opNorm_le_card_mul {A : Matrix ι κ R} (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ Fintype.card κ * C := by
  lift C to NNReal using hC
  rw [linfty_opNorm_def]
  norm_cast
  exact Finset.sup_le fun i _ => by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => ‖A i j‖₊) C fun j _ => hA i j

open scoped Matrix.Norms.Operator in
/-- The identity matrix has operator norm at most `1` for the sup norm; the norm is `0` in dimension
zero. -/
theorem linfty_opNorm_one_le [NormOneClass R] [DecidableEq ι] : ‖(1 : Matrix ι ι R)‖ ≤ 1 := by
  grw [← diagonal_one, linfty_opNorm_diagonal, pi_norm_const_le, norm_one]

/-- Let a real `n × n` matrix and a vector have entries at most `C` and `a` in absolute value. Then
the value of the quadratic form at the vector is at most `(n a)² C`. -/
theorem dotProduct_mulVec_self_le {A : Matrix ι ι ℝ} {v : ι → ℝ} (hA : ∀ i j, |A i j| ≤ C)
    (hv : ∀ i, |v i| ≤ a) : v ⬝ᵥ A *ᵥ v ≤ (Fintype.card ι * a) ^ 2 * C := by
  have row_le (i) := abs_dotProduct_le_card_mul (hA i) hv
  exact (le_of_abs_le (abs_dotProduct_le_card_mul hv row_le)).trans_eq (by ring)

end Matrix


end

/- Original module Lib.LinearAlgebra.BlockMatrix.Diagonal -/
@[expose] public section

/-!
# Block diagonal matrices

This file computes the action of a block diagonal matrix on a vector. A real block diagonal
matrix with two blocks is positive definite if both blocks are (`PosDef.fromBlocks_zero`), and a
real block diagonal matrix is positive semidefinite if all blocks are.

Users include `Lib.Hermitian.Datum.Hom` and `Lib.Theta.Torus.Power`.
-/

namespace Matrix

variable {ι κ R : Type*} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} [Fintype ι] [Fintype κ]

/-! ### Two blocks -/

/-- A real block diagonal matrix with two positive semidefinite blocks is positive semidefinite. -/
theorem PosSemidef.fromBlocks_zero (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) fun v ↦ by
    simpa [fromBlocks_mulVec, dotProduct] using
      add_nonneg (hA.dotProduct_mulVec_nonneg (v ∘ .inl)) (hB.dotProduct_mulVec_nonneg (v ∘ .inr))

/-- A real block diagonal matrix with two positive definite blocks is positive definite. -/
theorem PosDef.fromBlocks_zero (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  -- It is semidefinite and invertible.
  classical
  simp [(hA.posSemidef.fromBlocks_zero hB.posSemidef).posDef_iff_isUnit, isUnit_fromBlocks_zero₂₁,
    hA.isUnit, hB.isUnit]

variable [DecidableEq ι]

/-! ### Blocks of one size -/

/-- A block diagonal matrix acts on the `j`-th block of a vector by its `j`-th block `A j`. -/
theorem blockDiagonal_mulVec_apply [Semiring R] (A : ι → Matrix κ κ R) (x : κ × ι → R) (a : κ)
    (j : ι) : (blockDiagonal A *ᵥ x) (a, j) = (A j *ᵥ fun b ↦ x (b, j)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

/-- A real block diagonal matrix with positive semidefinite blocks is positive semidefinite. -/
theorem PosSemidef.blockDiagonal {A : ι → Matrix κ κ ℝ} (hA : ∀ j, (A j).PosSemidef) :
    (blockDiagonal A).PosSemidef := by
  have symm : (Matrix.blockDiagonal A).IsHermitian := by
    simp only [IsHermitian, blockDiagonal_conjTranspose, (hA _).isHermitian.eq]
  refine .of_dotProduct_mulVec_nonneg symm fun x ↦ ?_
  simp only [dotProduct, Fintype.sum_prod_type_right, blockDiagonal_mulVec_apply]
  exact Finset.sum_nonneg fun j _ ↦ (hA j).dotProduct_mulVec_nonneg fun b ↦ x (b, j)

end Matrix

end

/- Original module Lib.LinearAlgebra.PositiveForm.Basic -/
@[expose] public section

/-!
# The quadratic form of a positive matrix

This file collects the basic inequalities for the form `Q(u, v) = u ⬝ᵥ Q *ᵥ v` of a positive
definite or semidefinite matrix `Q`, real unless said otherwise. The form of `Q⁻¹` is called the
dual form.

The Cauchy–Schwarz inequality (`PosSemidef.dotProduct_mulVec_sq_le`), applied to `Q` and its dual,
bounds the coordinates of a vector by its length, and gives `N(x, x) ≤ tr (Q⁻¹ N) Q(x, x)` for `Q`
definite and `N` semidefinite (`PosDef.dotProduct_mulVec_le_trace_mul`). So `tr (a b) > 0` if `b` is
the adjoint of `a ≠ 0` (`PosDef.trace_mul_adjoint_pos`). Positive definiteness on a subspace is an
open condition (`eventually_pos_on`), as the unit sphere is compact. Hence in a
connected family of nondegenerate symmetric forms on a subspace all are positive definite if one is
(`pos_of_isPreconnected`). The file is used in the geometry of numbers, for regulators, for Siegel
space and for Hodge forms.
-/

open Filter Topology
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- The value of `Aᵀ Q B` at `(u, v)` is `Q(A u, B v)`. For `A = B` it is the pull-back of `Q`. -/
theorem dotProduct_transpose_mul_mul_mulVec [CommSemiring R] (Q : Matrix m m R)
    (A B : Matrix m n R) (u v : n → R) : u ⬝ᵥ (Aᵀ * Q * B) *ᵥ v = A *ᵥ u ⬝ᵥ Q *ᵥ B *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- If `Aᵀ Q = Q A'`, then `Q(A u, v) = Q(u, A' v)`. -/
theorem mulVec_dotProduct_of_adjoint [CommSemiring R] {Q A A' : Matrix n n R}
    (adjoint : Aᵀ * Q = Q * A') (u v : n → R) : A *ᵥ u ⬝ᵥ Q *ᵥ v = u ⬝ᵥ Q *ᵥ A' *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, adjoint, mulVec_mulVec]

/-- For a symmetric matrix, `S(u - v, u - v) = S(u, u) - 2 S(v, u) + S(v, v)`. -/
theorem IsSymm.sub_dotProduct_mulVec_sub [CommRing R] {S : Matrix n n R} (hS : S.IsSymm)
    (u v : n → R) :
    (u - v) ⬝ᵥ S *ᵥ (u - v) = u ⬝ᵥ S *ᵥ u - 2 * (v ⬝ᵥ S *ᵥ u) + v ⬝ᵥ S *ᵥ v := by
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub,
    hS.dotProduct_mulVec_comm (x := u) (y := v)]
  ring

/-- A positive definite real matrix is positive definite as a complex matrix. -/
theorem PosDef.map_ofReal [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    (Y.map Complex.ofReal).PosDef := by
  refine (PosSemidef.posDef_iff_isUnit ?_).2 (hY.isUnit.map Complex.ofRealHom.mapMatrix)
  obtain ⟨U, rfl : Y = Uᴴ * U⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hY.posSemidef.nonneg
  convert posSemidef_conjTranspose_mul_self (U.map Complex.ofReal)
  ext i j
  simp [Matrix.mul_apply]

/-! ### The Cauchy–Schwarz inequality -/

section OrderedRing

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]

/-- **Cauchy–Schwarz** for a positive semidefinite matrix over an ordered ring such as `ℤ` or `ℝ`:
`Q(u, v)² ≤ Q(u, u) Q(v, v)`. -/
theorem PosSemidef.dotProduct_mulVec_sq_le {Q : Matrix n n R} (hQ : Q.PosSemidef) (u v : n → R) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  classical
  have symm : Q.toBilin'.IsSymm := isSymm_toBilin'_iff_isSymm.2 (by simpa using hQ.isHermitian)
  simpa only [toBilin'_apply'] using Q.toBilin'.apply_sq_le_of_symm
    (fun w ↦ by simpa [toBilin'_apply'] using hQ.dotProduct_mulVec_nonneg w)
    (LinearMap.BilinForm.isSymm_iff.1 symm) u v

/-- A bound for the diagonal of a positive semidefinite matrix bounds all its entries. -/
theorem PosSemidef.abs_apply_le {H : Matrix n n R} (hH : H.PosSemidef) {b : R}
    (diag_le : ∀ i, H i i ≤ b) (i j : n) : |H i j| ≤ b := by
  classical
  have schwarz : H i j ^ 2 ≤ H i i * H j j := by
    simpa using hH.dotProduct_mulVec_sq_le (Pi.single i 1) (Pi.single j 1)
  have nonneg := hH.diag_nonneg.trans (diag_le i)
  refine abs_le_of_sq_le_sq ?_ nonneg
  grw [schwarz, diag_le i, diag_le j, sq]
  exact hH.diag_nonneg

end OrderedRing

/-- For a positive semidefinite form, `Q(u + v, u + v) ≤ 2 (Q(u, u) + Q(v, v))`. -/
theorem PosSemidef.add_dotProduct_mulVec_add_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (u v : n → ℝ) : (u + v) ⬝ᵥ Q *ᵥ (u + v) ≤ 2 * (u ⬝ᵥ Q *ᵥ u + v ⬝ᵥ Q *ᵥ v) := by
  have nonneg := hQ.dotProduct_mulVec_nonneg (u - v)
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct] at nonneg ⊢
  linarith

/-! ### The dual form -/

section Inverse

variable [DecidableEq n] {Q : Matrix n n ℝ}

/-- For a positive definite matrix, `Q (Q⁻¹ v) = v`. -/
theorem PosDef.mulVec_inv_mulVec (hQ : Q.PosDef) (v : n → ℝ) : Q *ᵥ Q⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]

/-- **Cauchy–Schwarz** for a positive definite form and its dual: `(v ⬝ᵥ x)² ≤ Q⁻¹(v, v) Q(x,
x)`. -/
theorem PosDef.dotProduct_sq_le_inv_mul (hQ : Q.PosDef) (v x : n → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ Q⁻¹ *ᵥ v) * (x ⬝ᵥ Q *ᵥ x) := by
  simpa only [hQ.mulVec_inv_mulVec, dotProduct_comm _ v, mul_comm]
    using hQ.posSemidef.dotProduct_mulVec_sq_le x (Q⁻¹ *ᵥ v)

/-- For a positive definite form, the square of the coordinate `x i` is at most `Q⁻¹ i i` times
`Q(x, x)`. -/
theorem PosDef.sq_apply_le_inv_diag_mul_dotProduct_mulVec (hQ : Q.PosDef) (x : n → ℝ) (i : n) :
    x i ^ 2 ≤ Q⁻¹ i i * (x ⬝ᵥ Q *ᵥ x) := by
  simpa using hQ.dotProduct_sq_le_inv_mul (Pi.single i 1) x

/-- The ellipsoid `Q(v, v) ≤ b` of a positive definite form is compact. -/
theorem PosDef.isCompact_setOf_dotProduct_le (hQ : Q.PosDef) (b : ℝ) :
    IsCompact {v | v ⬝ᵥ Q *ᵥ v ≤ b} := by
  refine (isCompact_univ_pi fun i ↦ isCompact_closedBall (0 : ℝ) √(Q⁻¹ i i * b)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun v hv i _ ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact Real.abs_le_sqrt
    ((hQ.sq_apply_le_inv_diag_mul_dotProduct_mulVec v i).trans
      (mul_le_mul_of_nonneg_left hv hQ.inv.diag_pos.le))

/-- If `Q` is positive definite and `N` positive semidefinite, then `N(x, x) ≤ tr (Q⁻¹ N) Q(x,
x)`. -/
theorem PosDef.dotProduct_mulVec_le_trace_mul {N : Matrix n n ℝ} (hQ : Q.PosDef) (hN : N.PosSemidef)
    (x : n → ℝ) : x ⬝ᵥ N *ᵥ x ≤ (Q⁻¹ * N).trace * (x ⬝ᵥ Q *ᵥ x) := by
  -- `N` is a sum of squares of linear forms, and Cauchy–Schwarz bounds each of them.
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  calc x ⬝ᵥ (Bᵀ * B) *ᵥ x = ∑ i, (B i ⬝ᵥ x) ^ 2 := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp only [sq]
        rfl
    _ ≤ ∑ i, (B i ⬝ᵥ Q⁻¹ *ᵥ B i) * (x ⬝ᵥ Q *ᵥ x) := by grw [hQ.dotProduct_sq_le_inv_mul (B _) x]
    _ = (Q⁻¹ * (Bᵀ * B)).trace * (x ⬝ᵥ Q *ᵥ x) := by
        rw [← Finset.sum_mul, ← Matrix.mul_assoc, trace_mul_comm]
        rfl

/-- The Hilbert–Schmidt norm bounds the operator norm: if `b` is the adjoint of `a` as a map from
the space of `Q` to that of `R`, then `R(a x, a x) ≤ tr (a b) Q(x, x)`. -/
theorem PosDef.form_mulVec_le_trace_mul (hQ : Q.PosDef) {R : Matrix m m ℝ} (hR : R.PosSemidef)
    {a : Matrix m n ℝ} {b : Matrix n m ℝ} (adjoint : aᵀ * R = Q * b) (x : n → ℝ) :
    (a *ᵥ x) ⬝ᵥ R *ᵥ (a *ᵥ x) ≤ (a * b).trace * (x ⬝ᵥ Q *ᵥ x) := by
  have := hQ.isUnit.invertible
  have trace_eq : (a * b).trace = (Q⁻¹ * (aᵀ * R * a)).trace := by
    rw [adjoint, Matrix.mul_assoc, inv_mul_cancel_left_of_invertible, trace_mul_comm]
  rw [trace_eq, ← dotProduct_transpose_mul_mul_mulVec]
  exact hQ.dotProduct_mulVec_le_trace_mul (hR.conjTranspose_mul_mul_same a) x

/-- Taking adjoints is a positive involution: if `b` is the adjoint of `a ≠ 0` for a positive
definite form, then `tr (a b) > 0`. -/
theorem PosDef.trace_mul_adjoint_pos {a b : Matrix n n ℝ} (hQ : Q.PosDef) (adjoint : aᵀ * Q = Q * b)
    (ne : a ≠ 0) : 0 < (a * b).trace := by
  obtain ⟨x, moves⟩ : ∃ x, a *ᵥ x ≠ 0 := by simpa [ext_iff_mulVec] using ne
  -- We have `0 < Q(a x, a x) ≤ tr (a b) Q(x, x)`.
  have pos : 0 < (a * b).trace * (x ⬝ᵥ Q *ᵥ x) :=
    (hQ.dotProduct_mulVec_pos moves).trans_le (hQ.form_mulVec_le_trace_mul hQ.posSemidef adjoint x)
  exact pos_of_mul_pos_left pos (hQ.posSemidef.dotProduct_mulVec_nonneg x)

/-- Inversion reverses the order of positive definite forms: if `A ≤ c B` with `c ≥ 0`, then
`B⁻¹ ≤ c A⁻¹`. -/
theorem PosDef.dotProduct_inv_mulVec_le_mul {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (le : ∀ v, v ⬝ᵥ A *ᵥ v ≤ c * (v ⬝ᵥ B *ᵥ v)) (e : n → ℝ) :
    e ⬝ᵥ B⁻¹ *ᵥ e ≤ c * (e ⬝ᵥ A⁻¹ *ᵥ e) := by
  have nonneg : 0 ≤ e ⬝ᵥ A⁻¹ *ᵥ e := hA.inv.posSemidef.dotProduct_mulVec_nonneg e
  have schwarz : (e ⬝ᵥ B⁻¹ *ᵥ e) ^ 2 ≤ (e ⬝ᵥ A⁻¹ *ᵥ e) * (c * (e ⬝ᵥ B⁻¹ *ᵥ e)) := by
    grw [hA.dotProduct_sq_le_inv_mul e, le, hB.mulVec_inv_mulVec, dotProduct_comm _ e]
  nlinarith [mul_nonneg hc nonneg]

end Inverse

/-! ### Small perturbations -/

/-- A positive definite form is at least a positive multiple of the standard form. -/
theorem PosDef.exists_pos_mul_dotProduct_self_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
  classical
  obtain ⟨c, pos, small⟩ := exists_pos_mul_lt one_pos Q⁻¹.trace
  refine ⟨c, pos, fun v ↦ ?_⟩
  have le : v ⬝ᵥ v ≤ Q⁻¹.trace * (v ⬝ᵥ Q *ᵥ v) := by
    simpa using hQ.dotProduct_mulVec_le_trace_mul .one v
  grw [le, ← mul_assoc, mul_comm c, small, one_mul]
  exact hQ.posSemidef.dotProduct_mulVec_nonneg v

/-- To be positive definite on a subspace `V` is an open condition on a continuous family of real
bilinear forms. -/
theorem eventually_pos_on {X : Type*} [TopologicalSpace X] {A : X → Matrix n n ℝ} {x : X}
    {V : Submodule ℝ (n → ℝ)} (continuous : Continuous A)
    (pos : ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A x *ᵥ v) :
    ∀ᶠ z in 𝓝 x, ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A z *ᵥ v := by
  -- The unit sphere of `V` is compact.
  have form : Continuous fun p : X × (n → ℝ) ↦ p.2 ⬝ᵥ A p.1 *ᵥ p.2 := by fun_prop
  have compact := (isCompact_sphere 0 1).inter_right V.isClosed_of_finiteDimensional
  have near : ∀ᶠ z in 𝓝 x, ∀ v ∈ Metric.sphere 0 1 ∩ V, 0 < v ⬝ᵥ A z *ᵥ v :=
    compact.eventually_forall_of_forall_eventually fun v hv ↦
      (form.tendsto (x, v)).eventually_const_lt
        (pos v hv.2 (Metric.ne_of_mem_sphere hv.1 one_ne_zero))
  filter_upwards [near] with z pos v hv ne
  simpa [mulVec_smul, ne] using pos (‖v‖⁻¹ • v) ⟨by simp [norm_smul, ne], V.smul_mem _ hv⟩

/-- A positive definite form `Q` is at most twice the form of any matrix near `Q`, symmetric or
not. -/
theorem PosDef.eventually_le_two_mul {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∀ᶠ Q' in 𝓝 Q, ∀ v, v ⬝ᵥ Q *ᵥ v ≤ 2 * (v ⬝ᵥ Q' *ᵥ v) := by
  -- The form `2 Q' - Q` is positive definite at `Q' = Q`, hence nearby.
  have near : ∀ᶠ Q' in 𝓝 Q, ∀ v ∈ (⊤ : Submodule ℝ _), v ≠ 0 → 0 < v ⬝ᵥ ((2 : ℝ) • Q' - Q) *ᵥ v :=
    eventually_pos_on (by fun_prop) fun v _ ne ↦ by
      simpa [two_smul] using hQ.dotProduct_mulVec_pos ne
  filter_upwards [near] with Q' pos v
  obtain rfl | ne := eq_or_ne v 0
  · simp
  · simpa [sub_mulVec, smul_mulVec] using (pos v trivial ne).le

/-- Positive definiteness is an open condition on symmetric matrices. -/
theorem PosDef.eventually_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.PosDef := by
  filter_upwards [eventually_pos_on (V := ⊤) continuous_id fun v _ ↦ hA.dotProduct_mulVec_pos]
    with B pos hB using .of_dotProduct_mulVec_pos hB (pos · trivial)

/-- Let a continuous family of real bilinear forms over a connected set be symmetric and
nondegenerate on the subspace `V`. If one of them is positive definite on `V`, all are. -/
theorem pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {A : X → Matrix n n ℝ} {C : Set X}
    {V : Submodule ℝ (n → ℝ)} (connected : IsPreconnected C) (continuous : Continuous A)
    (symm : ∀ z ∈ C, ∀ u ∈ V, ∀ v ∈ V, u ⬝ᵥ A z *ᵥ v = v ⬝ᵥ A z *ᵥ u)
    (regular : ∀ z ∈ C, ∀ v ∈ V, (∀ u ∈ V, u ⬝ᵥ A z *ᵥ v = 0) → v = 0) {x y : X} (hx : x ∈ C)
    (hy : y ∈ C) (pos : ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A x *ᵥ v) :
    ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A y *ᵥ v := by
  -- To be definite is an open condition. It is also closed: a limit of definite forms is
  -- semidefinite, and by Cauchy–Schwarz its null vectors are orthogonal to `V`.
  let P := {z | ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A z *ᵥ v}
  have isOpen : IsOpen P := isOpen_iff_eventually.2 fun z ↦ eventually_pos_on continuous
  refine connected.subset_of_closure_inter_subset isOpen ⟨x, hx, pos⟩ ?_ hy
  rintro z ⟨limit, hz⟩ v hv ne
  have nonneg (u) (hu : u ∈ V) : 0 ≤ u ⬝ᵥ A z *ᵥ u := by
    obtain rfl | ne := eq_or_ne u 0
    · simp
    · exact continuousWithinAt_const.closure_le limit (by fun_prop) fun _ pos ↦ (pos u hu ne).le
  refine (nonneg v hv).lt_of_ne' fun null ↦ ne (regular z hz v hv fun u hu ↦ ?_)
  have schwarz : (u ⬝ᵥ A z *ᵥ v) ^ 2 ≤ (u ⬝ᵥ A z *ᵥ u) * (v ⬝ᵥ A z *ᵥ v) := by
    classical
    simpa [toBilin'_apply'] using ((A z).toBilin'.restrict V).apply_sq_le_of_symm
      (by simpa [toBilin'_apply']) ⟨by simpa [toBilin'_apply'] using symm z hz⟩ ⟨u, hu⟩ ⟨v, hv⟩
  simpa [null] using schwarz

end Matrix

end

/- Original module Lib.LinearAlgebra.PositiveForm.Determinant -/
@[expose] public section

/-!
# Determinants of positive matrices

This file proves two inequalities for determinants of positive semidefinite `n × n` matrices `N`.

A bound for the eigenvalues of a real symmetric matrix is a bound for its form
(`IsHermitian.dotProduct_mulVec_le_of_spectrum_le`). Inequalities for the eigenvalues give
`|det N| ≤ exp (tr N - n)` for complex `N` (`PosSemidef.norm_det_le_exp_trace_sub_card`) and
`N ≤ cⁿ |det N|` for real `N` with `c N ≥ 1`, `c ≥ 1`
(`PosSemidef.dotProduct_mulVec_le_pow_mul_det`). The results are used for volumes of lattices, for
theta functions and on bounded symmetric domains.

Reference: Horn, Johnson, Matrix Analysis, 2nd ed., 2012, §4.2 and §7.8.
-/

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive semidefinite complex `n × n` matrix satisfies `|det N| ≤ exp (tr N - n)`. This is
`x ≤ exp (x - 1)` for the eigenvalues. -/
theorem PosSemidef.norm_det_le_exp_trace_sub_card {N : Matrix n n ℂ} (hN : N.PosSemidef) :
    ‖N.det‖ ≤ Real.exp (N.trace.re - Fintype.card n) :=
  calc ‖N.det‖ = ∏ i, |hN.isHermitian.eigenvalues i| := by
        simp [hN.isHermitian.det_eq_prod_eigenvalues]
    _ ≤ ∏ i, Real.exp (hN.isHermitian.eigenvalues i - 1) := by
        gcongr with i
        linarith [abs_of_nonneg (hN.eigenvalues_nonneg i),
          Real.add_one_le_exp (hN.isHermitian.eigenvalues i - 1)]
    _ = _ := by simp [← Real.exp_sum, hN.isHermitian.trace_eq_sum_eigenvalues]

/-- If all eigenvalues of a real symmetric matrix `F` are at most `C`, then `F(v, v) ≤ C |v|²`, as
`C - F` is positive semidefinite. -/
theorem IsHermitian.dotProduct_mulVec_le_of_spectrum_le {F : Matrix n n ℝ} (hF : F.IsHermitian)
    {C : ℝ} (le : ∀ a ∈ spectrum ℝ F, a ≤ C) (v : n → ℝ) : v ⬝ᵥ F *ᵥ v ≤ C * (v ⬝ᵥ v) := by
  simpa [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec] using
    (le_iff.1 (le_algebraMap_of_spectrum_le le hF)).dotProduct_mulVec_nonneg v

/-- If the standard form is at most `c ≥ 1` times the real form `Q` in `n` variables, then `Q` is at
most `cⁿ |det Q|` times the standard form. -/
theorem PosSemidef.dotProduct_mulVec_le_pow_mul_det {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {c : ℝ}
    (one_le : 1 ≤ c) (le : ∀ v, v ⬝ᵥ v ≤ c * (v ⬝ᵥ Q *ᵥ v)) (v : n → ℝ) :
    v ⬝ᵥ Q *ᵥ v ≤ c ^ Fintype.card n * |Q.det| * (v ⬝ᵥ v) := by
  -- The eigenvalues `c μ j` of `c Q` are at least one, so each is at most the product of all.
  set μ := hQ.1.eigenvalues
  have large (j) : 1 ≤ c * μ j := by
    have unit : ⇑(hQ.1.eigenvectorBasis j) ⬝ᵥ hQ.1.eigenvectorBasis j = 1 :=
      (EuclideanSpace.inner_eq_star_dotProduct ..).symm.trans (hQ.1.eigenvectorBasis.inner_eq_one j)
    simpa [hQ.1.mulVec_eigenvectorBasis, unit] using le (hQ.1.eigenvectorBasis j)
  refine hQ.1.dotProduct_mulVec_le_of_spectrum_le ?_ v
  rw [hQ.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  calc μ i ≤ c * μ i := le_mul_of_one_le_left (hQ.eigenvalues_nonneg i) one_le
    _ ≤ ∏ j, c * μ j := by
        simpa using Finset.prod_mono_set_of_one_le₀ large (Finset.subset_univ {i})
    _ = c ^ Fintype.card n * Q.det := by
        simp [hQ.1.det_eq_prod_eigenvalues, Finset.prod_mul_distrib, μ]
    _ ≤ _ := by grw [← le_abs_self Q.det]

end Matrix

end

/- Original module Lib.LinearAlgebra.Determinant.MaximalMinors -/
@[expose] public section

/-!
# Maximal minors and Plücker coordinates

This file treats the maximal minors of a matrix `A` (`Matrix.maximalMinor`, one for each choice of
as many columns as there are rows), classically the Plücker coordinates of the span of its rows.
Over a field, they are not all zero if and only if the rows are independent
(`Matrix.maximalMinor_ne_zero_iff`), and up to a factor they depend only on the span
(`Matrix.exists_maximalMinor_eq_smul`).

For a point `y` and vectors `v₁, …, v_m`, `frameMinor y v` is the family of maximal minors of the
rows `y ∧ v₁, …, y ∧ v_m`: homogeneous coordinates of `m` tangent vectors of projective space at
`[y]`. It is used for heights of abelian varieties (`Lib.Theta.Height.ArakelovInequality`).

Reference: Plücker coordinates; textbook.
-/

open Matrix

variable {m n R S F K : Type*} [Fintype m] [DecidableEq m] [CommRing R] [CommRing S] [FunLike F R S]
  [RingHomClass F R S] (φ : F) [Field K]

namespace Matrix

/-- Maximal minors commute with ring homomorphisms. -/
theorem maximalMinor_map (A : Matrix m n R) : (A.map φ).maximalMinor = φ ∘ A.maximalMinor :=
  funext fun I ↦ ((φ : R →+* S).map_det (A.submatrix id I)).symm

/-- Multiplying a matrix with `r` rows by `c` multiplies its maximal minors by `c ^ r`. -/
theorem maximalMinor_smul (c : R) (A : Matrix m n R) :
    (c • A).maximalMinor = c ^ Fintype.card m • A.maximalMinor :=
  funext fun I ↦ det_smul (A.submatrix id I) c

variable {A A' : Matrix m n K}

/-- The rows of a matrix are independent if and only if some maximal minor is not zero. -/
theorem maximalMinor_ne_zero_iff : A.maximalMinor ≠ 0 ↔ LinearIndependent K A.row :=
  Function.ne_iff.trans linearIndependent_iff_exists_det_ne_zero.symm

open Set Submodule in
/-- If the rows of `A'` lie in the span of the rows of `A`, then the maximal minors of `A'` are
those of `A` times one common factor. -/
theorem exists_maximalMinor_eq_smul (mem : ∀ i, A'.row i ∈ span K (range A.row)) :
    ∃ c : K, A'.maximalMinor = c • A.maximalMinor := by
  -- Write `A' = C A`. The factor is `det C`.
  choose C eq using fun i ↦ (range_vecMulLinear A).ge (mem i)
  obtain rfl : of C * A = A' := funext eq
  exact ⟨(of C).det, funext fun I ↦ det_mul _ (A.submatrix id I)⟩

end Matrix

/-! ### A point and a frame -/

/-- The bilinear map `(y, v) ↦ y ∧ v`, with `y ∧ v` given by its coordinates `y i * v j - y j * v i`
for all pairs `(i, j)`. For `y ≠ 0` over a field, `y ∧ v` represents `v` modulo `y`, a tangent
vector of projective space at `[y]`. -/
def Matrix.wedge : (n → R) →ₗ[R] (n → R) →ₗ[R] n × n → R := by
  refine .mk₂ R (fun y v p ↦ y p.1 * v p.2 - y p.2 * v p.1) ?_ ?_ ?_ ?_
  all_goals
    intros
    ext
    simp
    ring

theorem Matrix.wedge_apply (y v : n → R) (p : n × n) :
    wedge y v p = y p.1 * v p.2 - y p.2 * v p.1 := rfl

/-- The wedge is alternating. -/
@[simp]
theorem Matrix.wedge_self (y : n → R) : wedge y y = 0 :=
  funext fun _ ↦ sub_eq_zero.2 (mul_comm ..)

/-- The minors of the frame `v` at the point `y`: the maximal minors of the matrix with the rows
`y ∧ v s`. For a choice of `m` pairs `(i, j)`, this is the determinant of the `m` forms
`y_i dy_j - y_j dy_i` evaluated on the `m` vectors `v s`. For one vector these are the
`y i * v j - y j * v i`. -/
def frameMinor (y : n → R) (v : m → n → R) : (m → n × n) → R :=
  (of fun s ↦ wedge y (v s)).maximalMinor

/-- The minors of a frame commute with ring homomorphisms. -/
theorem frameMinor_map (y : n → R) (v : m → n → R) :
    frameMinor (φ ∘ y) (fun s ↦ φ ∘ v s) = φ ∘ frameMinor y v := by
  rw [frameMinor, frameMinor, ← maximalMinor_map]
  congr 1
  ext s p
  simp [wedge_apply]

/-- If a linearly independent family `w` lies in the span of a family `v` with the same finite index
set, then `w i = ∑ j, g i j • v j` for a matrix `g` with nonzero determinant. -/
theorem LinearIndependent.exists_det_ne_zero_of_mem_span {V : Type*} [AddCommGroup V] [Module K V]
    {v w : m → V} (hw : LinearIndependent K w) (mem : ∀ i, w i ∈ Submodule.span K (Set.range v)) :
    ∃ g : Matrix m m K, g.det ≠ 0 ∧ ∀ i, ∑ j, g i j • v j = w i := by
  choose g hg using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).1 (mem i)
  have rows : LinearIndependent K g := .of_comp (Fintype.linearCombination K v) <| by
    simpa [Function.comp_def, Fintype.linearCombination_apply, hg] using hw
  exact ⟨of g, rows.det_ne_zero, hg⟩

end

/- Original module Lib.LinearAlgebra.BlockMatrix.TensorPower -/
@[expose] public section

/-!
# Tensor powers of matrices and Plücker coordinates

This file defines tensor products of matrices over a commutative ring and applies them to minors.
The tensor product `piKronecker V` of a family of matrices has as entries the products of entries
of the members; it is multiplicative (`piKronecker_mul`). The tensor power `tensorPower κ V` is the
case of a constant family. The Plücker vector `A.maximalMinor` of a matrix with `k` rows lists its
minors on all ordered `k`-tuples of columns. The tensor power of `g` takes it to the Plücker vector
of `A gᵀ` (`tensorPower_mulVec_maximalMinor`).

Users include `Lib.Combinatorics.FermionSplit`, `Lib.LinearAlgebra.PositiveForm.Comparable` and
`Lib.Pluricanonical.Moduli.ViehwegZuo`.
-/

open Function

namespace Matrix

variable {R : Type*} [CommRing R] {κ a b c : Type*} [Fintype κ]

/-- The tensor (Kronecker) product of a family of matrices indexed by `κ`. Its rows and columns are
indexed by tuples, and the entry at `(I, J)` is `∏ k, V k (I k) (J k)`. -/
def piKronecker (V : κ → Matrix a b R) : Matrix (κ → a) (κ → b) R :=
  of fun I J ↦ ∏ k, V k (I k) (J k)

variable (κ) in
/-- The tensor power of `V`: the tensor product of copies of `V` indexed by `κ`. -/
abbrev tensorPower (V : Matrix a b R) : Matrix (κ → a) (κ → b) R :=
  piKronecker fun _ ↦ V

variable [DecidableEq κ]

/-- Tensor products of matrices are multiplied factor by factor. -/
theorem piKronecker_mul [Fintype b] (V : κ → Matrix a b R) (W : κ → Matrix b c R) :
    (piKronecker fun k ↦ V k * W k) = piKronecker V * piKronecker W := by
  ext I J
  simp [piKronecker, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [DecidableEq κ] in
/-- A tensor product of identity matrices is the identity matrix. -/
theorem piKronecker_one [DecidableEq a] : (piKronecker fun _ : κ ↦ (1 : Matrix a a R)) = 1 := by
  ext I J
  simp [piKronecker, Matrix.one_apply, Fintype.prod_boole, funext_iff]

/-- The tensor product with no factors is the identity matrix of size one. -/
theorem piKronecker_zero [DecidableEq a] (V : Fin 0 → Matrix a a R) : piKronecker V = 1 := rfl

variable [Fintype a]

open scoped Kronecker in
variable (a R) in
/-- Tensor powers are iterated Kronecker products, up to an orthogonal change of coordinates: there
is a matrix `A` with `A Aᵀ = 1` and trivial kernel such that the `(r + 1)`-th tensor power of every
`g` is `Aᵀ (g ⊗ h) A`, where `h` is its `r`-th tensor power. -/
theorem exists_tensorPower_succ_eq_conj_kronecker [DecidableEq a] (r : ℕ) :
    ∃ A : Matrix (a × (Fin r → a)) (Fin (r + 1) → a) R, A * Aᵀ = 1 ∧ Injective A.mulVec ∧
      ∀ g : Matrix a a R, g.tensorPower (Fin (r + 1)) = Aᵀ * (g ⊗ₖ g.tensorPower (Fin r)) * A := by
  -- `A` is the permutation matrix of the bijection `e` that splits a tuple into head and tail.
  let e := (Fin.consEquiv fun _ : Fin (r + 1) ↦ a).symm
  refine ⟨submatrix 1 (Equiv.refl _) e, by simp, ?_, fun g ↦ ?_⟩
  · simpa [Injective, submatrix_mulVec_equiv] using e.symm.surjective.injective_comp_right
  · have reindex : g.tensorPower (Fin (r + 1)) = (g ⊗ₖ g.tensorPower (Fin r)).submatrix e e :=
      ext fun _ _ ↦ Fin.prod_univ_succ _
    rw [reindex, mul_submatrix_one, transpose_submatrix, transpose_one, one_submatrix_mul]
    rfl

/-- The tensor power of `g` sends the Plücker vector of `A` to that of `A gᵀ`, the matrix obtained
by applying `g` to each row of `A`. -/
theorem tensorPower_mulVec_maximalMinor (g : Matrix b a R) (A : Matrix κ a R) :
    g.tensorPower κ *ᵥ A.maximalMinor = (A * gᵀ).maximalMinor :=
  funext fun I ↦ (det_mul_eq_sum A (gᵀ.submatrix id I)).symm

end Matrix

end

/- Original module Lib.Combinatorics.FermionSplit -/
@[expose] public section

/-!
# Decomposing the tensor product of two identity matrices

This file writes the tensor product of two identity matrices as a sum of few terms, each of which
has small rank in two different ways. The first matrix is indexed by a set `A` that we may choose,
the second by the words of `n` bits. Given `0 < β ≤ 1`, for large `n` there are an `A` with
`log #A ≤ 24 n / β` and `(n + 1) ^ 4` terms, such that the ranks of each term and of its partial
transpose have product at most `#A ^ 2 * exp (β n)` (`eventually_exists_crossingDecomposition`).

For `A` we take the lists of `N = n` fermionic states of total energy at most `m`; a state says
which pairs of a bit (a *letter*) and a level `0, …, 2 M` are occupied, and its energy measures the
departure from occupying exactly the levels below `M` (`Lib.Combinatorics.Fermion`). A term is the
product of an operator that takes out a word and one that puts in a word (`createWord`). These
anticommute letter by letter, so either may act first, which bounds the two ranks
(`exists_rank_levelTerm_le`). The result is used for the convexity of functionals on tensors in
`New.Model.Geodesic.Convexity`.

Reference: compare Claude, A 2^{o(n)} time algorithm for 3-SAT, 2026, Theorem B and Appendix B (with
partitions), as in Majdoddin, arXiv 2610.41622, §§3.5, 4.7; for the form with fermions, Khoruzhii,
Lemmata 2611.00001.
-/

open Finset Real
open Fintype (card)

namespace Matrix

variable {α R : Type*}

/-- The partial transpose of a matrix indexed by pairs: the first indices of the row and of the
column are exchanged. -/
def partialTranspose {β : Type*} (T : Matrix (α × β) (α × β) R) : Matrix (α × β) (α × β) R :=
  of fun (a, b) (a', b') => T (a', b) (a, b')

end Matrix

open Matrix (piKronecker piKronecker_mul)
open scoped Matrix

namespace Fermion

variable {M N m : ℕ}

/-- The operator that puts the word `y` into a list of `N` fermionic states (`State`), one letter
into each state. A state has modes at the levels `0, …, 2 M`, and `createDifference j` fills the
mode at the level `j + 1` or, with a minus sign, at the level `j`. Take the tensor product of these
operators for levels `j i`, and sum over all choices with the total level `∑ i, j i = K`. Fixing `K`
nearly fixes the change of energy (`energy_mem_Icc_of_createWord_ne_zero`). -/
noncomputable def createWord (K : ℕ) (y : Fin N → Fin 2) :
    Matrix (Fin N → State M) (Fin N → State M) ℤ :=
  ∑ j : Fin N → Fin (2 * M) with ∑ i, (j i : ℕ) = K,
    piKronecker fun i => createDifference (j i) (y i)

/-- The operator `createWord K y` raises the energy by an amount between `K - N M` and
`K - N M + N`. -/
theorem energy_mem_Icc_of_createWord_ne_zero {K y} {g h : Fin N → State M}
    (ne : createWord K y g h ≠ 0) :
    ∑ i, energy (g i) + N * M ∈ Set.Icc (∑ i, energy (h i) + K) (∑ i, energy (h i) + K + N) := by
  rw [createWord, Matrix.sum_apply] at ne
  obtain ⟨j, level, entry⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain rfl : ∑ i, (j i : ℕ) = K := (mem_filter.1 level).2
  have step (i) : energy (g i) + M ∈ Set.Icc (energy (h i) + j i) (energy (h i) + j i + 1) :=
    energy_mem_Icc_of_createDifference_ne_zero (y := y i) fun zero =>
      entry (prod_eq_zero (mem_univ i) zero)
  constructor
  · simpa [sum_add_distrib] using sum_le_sum fun i (_ : i ∈ univ) => (step i).1
  · simpa [sum_add_distrib] using sum_le_sum fun i (_ : i ∈ univ) => (step i).2

variable (M N m) in
/-- The term of total level `K` (as in `createWord`) in the decomposition of the identity
(`sum_levelTerm`). Rows and columns are pairs of a list of `N` states of energy at most `m` and a
word of length `N`. The entry at `(g, x)`, `(h, y)` is the entry at `g`, `h` of the operator that
puts in the word `y` and then takes out the word `x`, one letter for each state. -/
noncomputable def levelTerm (K : ℕ) :
    Matrix (lowEnergyStates M N m × (Fin N → Fin 2)) (lowEnergyStates M N m × (Fin N → Fin 2)) ℤ :=
  .of fun (g, x) (h, y) =>
    (piKronecker (fun i => annihilateLetter M (x i)) * createWord (M := M) K y) g h

/-- The operators anticommute at each position, so the word may also be taken out first. -/
theorem levelTerm_eq_createWord_mul (K : ℕ) (g x h y) : levelTerm M N m K (g, x) (h, y) =
    (createWord (M := M) K y * piKronecker fun i => -annihilateLetter M (x i)) g h := by
  simp only [levelTerm, Matrix.of_apply, createWord, mul_sum, sum_mul, ← piKronecker_mul,
    annihilateLetter_mul_createDifference]

/-- If `m < M`, the terms of all levels add up to the identity matrix. The bound `D` exceeds every
total level. -/
theorem sum_levelTerm (low : m < M) {D : ℕ} (hD : N * (2 * M) < D) :
    ∑ K ∈ range D, levelTerm M N m K = 1 := by
  -- The sum over all levels is a product over the positions, and there each sum telescopes.
  have cheap (h : lowEnergyStates M N m) (i) : energy (h.1 i) < M :=
    calc _ ≤ ∑ i, energy (h.1 i) :=
          single_le_sum_of_canonicallyOrdered (f := fun i => energy (h.1 i)) (mem_univ i)
      _ < M := (mem_filter.1 h.2).2.trans_lt low
  have level_lt (j : Fin N → Fin (2 * M)) : ∑ i, (j i : ℕ) ∈ range D := by
    grw [mem_range, Fin.is_le']
    simpa
  ext ⟨g, x⟩ ⟨h, y⟩
  calc (∑ K ∈ range D, levelTerm M N m K) (g, x) (h, y)
      = ∏ i, ∑ j : Fin (2 * M),
          (annihilateLetter M (x i) * createDifference j (y i)) (g.1 i) (h.1 i) := by
        simp only [levelTerm, createWord, mul_sum, ← piKronecker_mul, Matrix.sum_apply,
          Matrix.of_apply, Fintype.prod_sum]
        exact sum_fiberwise_of_maps_to (fun j _ => level_lt j) _
    _ = ∏ i, if h.1 i = g.1 i ∧ x i = y i then 1 else 0 :=
        prod_congr rfl fun i _ =>
          sum_annihilateLetter_mul_createDifference (cheap g i) (cheap h i) (x i) (y i)
    _ = _ := by
        simp only [Fintype.prod_boole, forall_and, ← funext_iff, Matrix.one_apply, Prod.ext_iff,
          Subtype.ext_iff, eq_comm]

/-- Let the nonzero matrix `T` have the entries `(P x * Q y) g h` for lists `g`, `h` of energy at
most `m`, where `Q y` raises the energy by at most `c - a`. Then the rank of `T` is at most the
number of lists of energy at most `e = m + c - a`, and this difference is not negative. -/
theorem exists_rank_le_card_lowEnergyStates {W : Type} [Fintype W] {a c : ℕ}
    {T : Matrix (lowEnergyStates M N m × W) (lowEnergyStates M N m × W) ℤ} (ne : T ≠ 0)
    {P Q : W → Matrix (Fin N → State M) (Fin N → State M) ℤ}
    (eq : ∀ g x h y, T (g, x) (h, y) = (P x * Q y) g h)
    (shift : ∀ y b h, Q y b h ≠ 0 → ∑ i, energy (b i) + a ≤ ∑ i, energy (h i) + c) :
    ∃ e, e + a = m + c ∧ T.rank ≤ #(lowEnergyStates M N e) := by
  let V : Matrix _ (lowEnergyStates M N m × W) ℤ := .of fun b (h, y) => Q y b h
  obtain rfl : T = Matrix.of (fun r => P r.2 r.1) * V := Matrix.ext fun _ _ => eq ..
  have support : ∀ b s, V b s ≠ 0 → ∑ i, energy (b i) + a ≤ m + c := fun b (h, y) ne => by
    grw [shift y b h ne, (mem_filter.1 h.2).2]
  -- The matrix passes through some list, so `a ≤ m + c`.
  obtain ⟨b, s, entry⟩ : ∃ b s, V b s ≠ 0 := by
    contrapose! ne
    rw [show V = 0 from Matrix.ext ne, Matrix.mul_zero]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right (support b s entry))
  -- The rank is at most the number of nonzero rows of the second factor.
  refine ⟨e, he.symm, (Matrix.rank_mul_le_right _ V).trans
    (V.rank_le_card_of_support_subset _ fun b ne => ?_)⟩
  obtain ⟨s, ne⟩ := Function.ne_iff.1 ne
  simpa [he] using support b s ne

/-- **Each term has small rank in two ways.** The rank of `levelTerm K` is at most the number of
lists of `N` states of energy at most `e`, and that of its partial transpose is at most the number
of lists of energy at most `e'`. The energies `e` and `e'` add up to `2 m + N`, whatever `K` is. -/
theorem exists_rank_levelTerm_le (K : ℕ) : ∃ e e', e + e' = 2 * m + N ∧
    (levelTerm M N m K).rank ≤ #(lowEnergyStates M N e) ∧
    (levelTerm M N m K).partialTranspose.rank ≤ #(lowEnergyStates M N e') := by
  obtain zero | ne := eq_or_ne (levelTerm M N m K) 0
  · rw [zero]
    exact ⟨_, 0, rfl, by simp, Matrix.rank_zero.trans_le (Nat.zero_le _)⟩
  -- Creation acts first, by the definition of the term.
  obtain ⟨e, first : e + N * M = m + (K + N), rank_le⟩ :=
    exists_rank_le_card_lowEnergyStates ne (fun _ _ _ _ => rfl)
      fun y b h (ne : createWord K y b h ≠ 0) =>
        (energy_mem_Icc_of_createWord_ne_zero ne).2.trans_eq (add_assoc ..)
  -- Creation acts last: in the partial transpose, read this product backwards.
  have backwards (h x g y) : (levelTerm M N m K).partialTranspose (h, x) (g, y) =
      ((piKronecker fun i => -annihilateLetter M (x i))ᵀ * (createWord (M := M) K y)ᵀ) h g := by
    rw [← Matrix.transpose_mul]
    exact levelTerm_eq_createWord_mul K g x h y
  -- The partial transpose is an involution that fixes `0`.
  have ne' : (levelTerm M N m K).partialTranspose ≠ 0 :=
    fun zero => ne (congrArg Matrix.partialTranspose zero)
  obtain ⟨e', last : e' + K = m + N * M, rank_le'⟩ :=
    exists_rank_le_card_lowEnergyStates ne' backwards
      fun y b g (ne : createWord K y g b ≠ 0) => (energy_mem_Icc_of_createWord_ne_zero ne).1
  -- The level `K` cancels.
  exact ⟨e, e', by lia, rank_le, rank_le'⟩

/-- **Splitting a crossing.** A *crossing* is the tensor product of two identity matrices, drawn as
two wires that cross; it is split into terms of small rank in two directions, which gives the
convexity of functionals on tensors.

Let `0 < β ≤ 1`. For all large `n` there is a set `A` with `log #A ≤ 24 n / β` such that the
identity matrix on the pairs of an element of `A` and a word of `n` bits is a sum of `(n + 1) ^ 4`
integer matrices `T i`, where the ranks of `T i` and of its partial transpose have product at most
`#A ^ 2 * exp (β n)`. The numeral `24` comes from the count of states in
`exists_log_card_lowEnergyStates_le`; of the number of terms only the polynomial growth matters. -/
theorem eventually_exists_crossingDecomposition {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    ∀ᶠ n in .atTop, ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (T : Fin ((n + 1) ^ 4) → Matrix (A × (Fin n → Fin 2)) (A × (Fin n → Fin 2)) ℤ),
      log (card A) ≤ n * (24 / β) ∧ ∑ i, T i = 1 ∧
      ∀ i, log (T i).rank + log (T i).partialTranspose.rank ≤ 2 * log (card A) + β * n := by
  filter_upwards [(Filter.eventually_gt_atTop (24 / β / β)).natCast_atTop] with N long
  -- Take `M = N ^ 2`, which exceeds the energy `m` that maximises `log #lowEnergyStates - β m` up
  -- to `2 M + N`.
  let M := N * N
  obtain ⟨m, ⟨lower, upper⟩, largest⟩ :=
    exists_log_card_lowEnergyStates_le M N hβ (2 * M + N)
  have low : (m : ℝ) < N * N :=
    calc (m : ℝ) ≤ 24 / β / β * N := by
          grw [(le_div_iff₀' hβ.1).2 (lower.trans upper)]
          exact le_of_eq (by ring)
      _ < N * N := mul_lt_mul_of_pos_right long (long.trans_le' (by positivity [hβ.1]))
  norm_cast at low
  refine ⟨lowEnergyStates M N m, inferInstance, inferInstance,
    (lowEnergyStates_nonempty m).to_subtype, fun K => levelTerm M N m K,
    ?alphabet, ?total, fun K => ?ranks⟩
  case alphabet => simpa only [Fintype.card_coe] using upper
  case total =>
    -- A total level is at most `2 N M < (N + 1) ^ 4`.
    exact (sum_range _).symm.trans (sum_levelTerm low (by grind))
  -- The energies `e`, `e'` add up to `2 m + N ≤ 2 M + N`, so the maximality of `m` bounds the two
  -- ranks.
  obtain ⟨e, e', energies, rank_le, rank_le'⟩ :=
    exists_rank_levelTerm_le (M := M) (N := N) (m := m) K
  rw [Fintype.card_coe]
  linear_combination log_natCast_le_log_natCast rank_le + log_natCast_le_log_natCast rank_le' +
    largest e (by lia) + largest e' (by lia) + β * (mod_cast energies : (e + e' : ℝ) = 2 * m + N)

end Fermion

end

/- Original module Lib.Topology.CompactMinimal -/
@[expose] public section

/-!
# Minimal elements of compact sets

This file provides minimal elements by compactness. Let `α` be a topological space with a preorder
in which every set `{x | x ≤ a}` is closed. Then each element of a compact subset lies above a
minimal element of that subset (`IsCompact.exists_le_minimal`). This follows from Zorn's lemma,
since compactness gives each chain a lower bound. It is used for the choice of minimal
objects in `New.Model` and `New.Seed.Tensor.Duality`.
-/

/-- In a preorder whose sets `Set.Iic a` are closed, each element of a compact set `s` lies above a
**minimal element** of `s`. -/
theorem IsCompact.exists_le_minimal {α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIicTopology α] {s : Set α} (hs : IsCompact s) {x : α} (hx : x ∈ s) :
    ∃ m ≤ x, Minimal (· ∈ s) m := by
  -- By Zorn's lemma it is enough to bound a chain below. The parts of `s` below the elements of a
  -- chain are nested nonempty compact sets, so they have a common point.
  refine zorn_ge_nonempty₀ s (fun c subset chain y hy => ?_) x hx
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have directed : Directed (· ≥ ·) fun x : c => x.1 := chain.directedOn.directed_val
  obtain ⟨b, hb, le⟩ := hs.inter_iInter_nonempty (fun x : c => Set.Iic x.1) (fun _ => isClosed_Iic)
    fun u => (directed.finset_le u).elim fun b le => ⟨b.1, subset b.2, Set.mem_iInter₂.2 le⟩
  exact ⟨b, hb, fun x hx => Set.mem_iInter.1 le ⟨x, hx⟩⟩

end

/- Original module New.Seed.Tensor.Hull -/
@[expose] public section

/-!
# Hulls of images of tensors

This is the first file of the folder `Tensor`, the language of steps 1 (Seed) and 2, and has its
glossary. The plan of the folder is in `Functional`.

It defines `ImagesInHull δ e p B`, a refined form of "lies in the span of few", which
`AsymptoticRestriction` applies to Kronecker powers to define `≼`. `K` is a ring with a
non-archimedean absolute value `abv` and a ring seminorm `‖·‖`; for `ℤ` these are the trivial and
the usual absolute value. An *image* of a tensor results from applying 0-1 matrices to its legs. The
definition is best read in four stages; only the last is stated in Lean.

1. *A span.* Over a field, each image `S` of `p` lies in the span of at most `exp e` images `R j` of
   members of `B`. That is, a linear form `φ` that vanishes on the `R j` vanishes on `S`.
2. *Log bounds.* Now `p` carries a real number `x`, and `R j` the number `y j` of the member it
   comes from. Only the `R j` with `y j ≤ x + e` count.
3. *Mass*, over rings of integers. Let `φ` have mass (sum of the seminorms of the coefficients) at
   most `exp c ≥ 1`. Then `φ S = 0` if `φ (R j) = 0` for all `j` with `y j ≤ x + e + δ c`, so less
   is asked of large forms: `S` is in the span of few, as far as forms of small height can tell.
   Compare the extrapolation in transcendence proofs, where a form of small height with known zeros
   gets another zero. For the trivial absolute value this is the whole definition
   (`forall_abv_lt_exp_iff`), and step 1 uses only this case.
4. *Absolute values*, for bounds at a prime in step 2. The condition becomes
   `|φ S| / exp x ≤ exp (e + δ c) * max |φ (R j)| / exp (y j)`.

The *hull* of the `R j` is the set of such `S`, not a convex hull. The relation is transitive;
exponents `δ` and losses `e` add (`ImagesInHull.trans`). It persists under the Kronecker product
with a fixed tensor (`add_right`) and holds for short linear combinations
(`sum_smul`). So every tensor lies in the hull of the scalar `1` at a bounded loss
(`eventually_singleton_zero`).

## Glossary

* *tensor* `(κ, μ)` on a set of points: weights `μ` on a finite set of samples and, for each point
  `v`, a partition `κ v` of the samples (`Partitions`). The parts at a point index its leg, the
  point *knows* the part of a sample, and an entry is the weight of an intersection of parts. A
  matrix `M` has the samples `(i, j)` with the weights `M i j`; one point knows `i`, the other `j`.
  Merging legs changes only the partitions.
* *image* (`Tensor.images`): the result of applying a 0-1 matrix at each point; the family of
  these matrices is a *box* `E` (`IsBox`). The images of a matrix `M` are the `P M Q` with 0-1
  matrices `P` and `Q`.
* *class* (`TensorClass K V`, `classOf κ μ`): a tensor up to a renaming of the samples. Here `+` is
  the Kronecker product, `k • a` a Kronecker power, `0` the scalar `1`, `push f` moves the leg at
  `v` to `f v` and merges legs that meet, and `≤` is inclusion of the sets of images after any
  merging. The class `ghz A` is the unit tensor `∑ i : A, eᵢ ⊗ ⋯ ⊗ eᵢ` with a leg at every point.
* *mass* (`mass`, `TensorClass.mass`): the sum of the seminorms of the weights of a tensor or of
  the coefficients of a form.
* *log bound*: the number `x` in a pair `(a, x)`, which stands for `a / exp x` and for the
  proposed bound `F a ≤ exp x`. The pair `0` is the scalar `1` with the log bound `0`.
* *exponent `δ`*, *loss `e`* (`ImagesInHull`): a form of mass at most `exp c ≥ 1` is allowed the
  factor `exp (δ c)`; at most `exp e` terms and a factor `exp e` are allowed.
* *asymptotic restriction* `p ≼ B`, "`p` lies below `B`" (`IsAsympRestriction`; `rel` in names),
  between a pair and a set of pairs: the `k`-th power of `p` lies in the hull, with any positive
  exponent and a loss `o(k)`, of products of `k` out of finitely many members of `B`.
* *implied bound*: a monoid `U` of pairs, the *given bounds*, implies the bound `x` for `a` if
  `(a, x) ≼ U`.
* *functional* (`Functional`): a multiplicative function `F ≥ 0` of classes, monotone for `≼`.
* *GHZ rate* (`Functional.ghzRate`): the exponent `g` in the value `m ^ g` of the unit tensor with
  `m` indices.
* *wire*, *wire metric* (`TensorClass.wire`, `Functional.dist`): an identity matrix, by default 2×2,
  with its legs at two points; the GHZ rate of two points, a pseudometric.
-/

open Finset Filter Real NumberField
open Fintype (card)
open scoped NNReal

namespace Tensor

open TensorClass Partitions

variable {K : Type} [ValuedSeminormedRing K] {V W Ω : Type} [Fintype Ω]
  {δ δ' e e' x : ℝ} {a : TensorClass K V} {p q u : TensorClass K V × ℝ}
      {B C : Set (TensorClass K V × ℝ)}
  {B' : Set (TensorClass K W × ℝ)} {κ : Partitions V Ω} [κ.HasFiniteSupport] {μ : Ω → K}

/-- A bounded form of restriction of tensors, built up in stages in the head of the file: each image
of `p` is bounded by few images of members of `B`. Here `p` and the members of `B` are pairs
`(a, x)` of a class of tensors and a log bound, read as `a / exp x`. Merge the legs along
any map `g` and apply a 0-1 matrix to each new leg; the result is an array, a vector indexed by a
finite set `A` in which the parts of `τ w` give the index at `w` (`TensorClass.images`). The
condition: for each array `S` obtained from `p` in this way there are at most `exp e` arrays `R j`
obtained from members `q j` of `B`, which may depend on `S`, with
`|φ S| exp (-p.2) ≤ exp e * ‖φ‖ ^ δ * max |φ (R j)| exp (-(q j).2)` for all linear forms `φ`. Here
`‖φ‖ = exp c ≥ 1` bounds the sum of the seminorms of the coefficients. The Lean text avoids the
maximum, which may be zero or empty: `a ≤ max b j` says that `a < exp t` whenever all `b j < exp t`.
We call `δ` the exponent and `e` the loss. Example: an image `P Q` of the
2×2 identity matrix is a sum of two 0-1 matrices of rank at most one, which are images of the scalar
`1`. So the identity matrix lies in the hull of `{0}` with the exponent `0` and the loss `log 2`,
all log bounds being `0`.

For the trivial absolute value of a domain the inequality holds if and only if `φ S = 0` whenever
`φ` vanishes on the `R j` with log bounds at most `p.2 + e + δ c` (`forall_abv_lt_exp_iff`, stated
for rings of integers). For `δ = 0`
this puts `S` in their span over the fraction field. For `δ > 0` less is asked of large
forms. Over `ℤ` no form `φ ≠ 0` of mass less than `M` vanishes on `R = (1, M)`, so every `S` in `ℤ²`
passes the test against `R` with its own log bound and two basis vectors with log bounds larger by
`δ log M`.

What this buys: as only 0-1 matrices are applied, a small form has a value of small
norm on an image (`norm_dotProduct_le_exp`), so the value is zero if it is small at some
primes; this is Liouville's argument in step 2. What it costs: in step 1 the test gives combinations
only modulo a large integer and up to small errors, by a transference theorem
(`Uncrossing.ThinCycles`). -/
def ImagesInHull (δ e : ℝ) (p : TensorClass K V × ℝ) (B : Set (TensorClass K V × ℝ)) : Prop :=
  -- For each image `S` of `p`, after merging along `g` and with the indices `τ`,
  ∀ ⦃W A : Type⦄ [Fintype A] (g : V → W) (τ : Partitions W A),
  ∀ S ∈ (TensorClass.push g p.1).images τ,
    -- there are few images `R j` of members `q j` of `B`
    ∃ (J : Type) (_ : Fintype J) (q : J → TensorClass K V × ℝ) (R : J → A → K),
      card J ≤ exp e ∧
      (∀ j, q j ∈ B) ∧
      (∀ j, R j ∈ (TensorClass.push g (q j).1).images τ) ∧
      -- such that, for each form `φ` of log mass at most `c` and each threshold `t`,
      ∀ (φ : A → K) (c : ℝ≥0), mass φ ≤ exp c → ∀ t : ℝ,
        -- if `φ` is small on all `R j`, then it is small on `S`.
        (∀ j, abv K (φ ⬝ᵥ R j) < exp ((q j).2 + t)) →
          abv K (φ ⬝ᵥ S) < exp (p.2 + e + δ * c + t)

/-- At most `exp e` families of at most `exp e'` terms have at most `exp (e + e')` terms. -/
theorem card_sigma_le_exp {J : Type} [Fintype J] {J' : J → Type} [∀ j, Fintype (J' j)]
    (few : card J ≤ exp e) (few' : ∀ j, card (J' j) ≤ exp e') :
    card (Σ j, J' j) ≤ exp (e + e') := by
  grw [Fintype.card_sigma, Nat.cast_sum, few', sum_const, card_univ, nsmul_eq_mul, few, exp_add]

namespace ImagesInHull

/-- One term suffices for a larger class with a log bound that is not larger. -/
theorem of_le (le : p.1 ≤ u.1) (cheap : u.2 ≤ p.2) (mem : u ∈ B) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ImagesInHull δ e p B := by
  -- An image `S` of `p` is an image of `u`; test it against itself.
  intro _ _ _ g τ S hS
  refine ⟨Unit, inferInstance, fun _ => u, fun _ => S, by simpa, fun _ => mem,
    fun _ => le g τ hS, fun φ c _ t small => ?_⟩
  calc abv K (φ ⬝ᵥ S) < exp (u.2 + t) := small ()
    _ ≤ exp (p.2 + e + δ * c + t) := by
      grw [cheap, ← hδ, ← he]
      simp

/-- **Transitivity.** If `p` lies in the hull of `B`, and each member of `B` in the hull of `C`,
then `p` lies in the hull of `C`; the exponents add up, and so do the losses. -/
theorem trans (h : ImagesInHull δ e p B) (h' : ∀ q ∈ B, ImagesInHull δ' e' q C) :
    ImagesInHull (δ + δ') (e + e') p C := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  choose J' _ q' R' few' mem' image' bound' using fun j => h' _ (mem j) g τ _ (image j)
  refine ⟨Σ j, J' j, inferInstance, (q' _ ·.2), (R' _ ·.2), card_sigma_le_exp few few',
    (mem' _ ·.2), (image' _ ·.2), fun φ c hφ t small => ?_⟩
  have middle (j) : abv K (φ ⬝ᵥ R j) < exp ((q j).2 + (e' + δ' * c + t)) := by
    simpa only [add_assoc] using bound' j φ c hφ t (small ⟨j, ·⟩)
  exact (bound φ c hφ _ middle).trans_eq (by ring_nf)

/-- Exponent, loss and the set `B` may grow, as each member of `B` lies in the hull of itself. -/
theorem mono (h : ImagesInHull δ e p B) (hδ : δ ≤ δ') (he : e ≤ e') (subset : B ⊆ C) :
    ImagesInHull δ' e' p C := by
  simpa using h.trans fun q hq =>
    of_le le_rfl le_rfl (subset hq) (sub_nonneg.2 hδ) (sub_nonneg.2 he)

/-- The class of the pair may be lowered, as the images of the smaller class are among its
images. -/
theorem mono_left (h : ImagesInHull δ e p B) (le : a ≤ p.1) : ImagesInHull δ e (a, p.2) B :=
  fun _ _ _ g τ S hS => h g τ S (le g τ hS)

/-- **Common factors.** Take the Kronecker product (the sum of classes) of `p` and of all members of
`B` with a tensor `u` of mass at most `exp m`. Then `ImagesInHull` persists, with the loss raised by
`δ m`. -/
theorem add_right (h : ImagesInHull δ e p B) (hδ : 0 ≤ δ) {m : ℕ}
    (hu : u.1.mass ≤ exp m) : ImagesInHull δ (e + δ * m) (p + u) ((· + u) '' B) := by
  -- Let `u` be the class of `U`. An image of a product with `U` is a contraction `Φ R` of an image
  -- `R` with the weights of `U`, and a form on `Φ R` is a form on `R`, of a larger mass.
  obtain ⟨b, z⟩ := u
  obtain ⟨U, rfl⟩ := b.exists_classOf_eq
  intro W A _ g τ S hS
  let Φ (R : A × U.Ω → K) (x) := ∑ s, U.weight s * R (x, s)
  have pull (φ R) : φ ⬝ᵥ Φ R = (φ ⊠ U.weight) ⬝ᵥ R := by
    simp [Φ, dotProduct, Fintype.sum_prod_type, mul_sum, mul_assoc]
  have curry (b) : (TensorClass.push g (b + classOf U.partitions U.weight)).images τ =
      Φ '' (TensorClass.push g b).images (τ.prod (U.partitions.push g)) := by
    rw [map_add, push_classOf_eq, images_add]
  obtain ⟨S', hS', rfl⟩ := (curry _).le hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g _ S' hS'
  -- So `S = Φ S'` is to be bounded by the `Φ (R j)`, images of the products of the `q j` with `u`.
  refine ⟨J, inferInstance, fun j => q j + (classOf U.partitions U.weight, z), fun j => Φ (R j),
    by grw [few, ← hδ, zero_mul, add_zero], fun j => ⟨q j, mem j, rfl⟩,
    fun j => (curry _).ge ⟨R j, image j, rfl⟩, fun φ c hφ t small => ?_⟩
  -- Test with the form `φ ⊠ U`, of log mass `c + m`, at the threshold `z + t`.
  have mass_le : mass (φ ⊠ U.weight) ≤ exp (c + m) := mass_kron_le_exp hφ hu
  have small' (j) : abv K ((φ ⊠ U.weight) ⬝ᵥ R j) < exp ((q j).2 + (z + t)) := by
    simpa only [pull, Prod.snd_add, add_assoc] using small j
  calc (abv K (φ ⬝ᵥ Φ S') : ℝ)
    _ = abv K ((φ ⊠ U.weight) ⬝ᵥ S') := by rw [pull]
    _ < exp (p.2 + e + δ * (c + m) + (z + t)) := bound _ (c + m) mass_le _ small'
    _ = exp (p.2 + z + (e + δ * m) + δ * c + t) := by ring_nf

/-- Points at which the tensor has no leg may be moved differently for each member of `B'`. Let
`ImagesInHull` hold for `push f a` (the class `a` with each leg `v` moved to `f v`) and `B'`.
Suppose each `(b, y) ∈ B'` has a map `r` with `r ∘ f = g` and `(push r b, y') ∈ C` for some
`y' ≤ y`; so `r` is prescribed on the range of `f` and free elsewhere. Then `ImagesInHull` holds for
`push g a` and `C`. For example, if `a` is a wire from `0` to `2` and `b` the product of wires from
`0` to `1` and from `1` to `2`, then `r` may put the relay point `1` anywhere. -/
theorem reposition {W' : Type} {f : V → W} {g : V → W'} {C : Set (TensorClass K W' × ℝ)}
    (h : ImagesInHull δ e (.push f a, x) B')
    (placed : ∀ q ∈ B', ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ C) :
    ImagesInHull δ e (.push g a, x) C := by
  -- Let `S` be an image after merging along `k`. The map `r` will depend on the term, so treat all
  -- `r` at once: merge the points `w` along the map `all` to the functions `r ↦ k (r w)`.
  intro U A _ k τ S hS
  let Maps := {r // r ∘ f = g}
  let all (w : W) (r : Maps) : U := k (r.1 w)
  -- The constant function `u` knows what `u` knows, and the other functions know nothing.
  let τ' : Partitions (Maps → U) A := τ.push (Function.const Maps)
  -- The legs of `a` go to constant functions, so `S` is also an image for `all`.
  have embed :
      (TensorClass.push k (.push g a)).images τ ⊆ (TensorClass.push all (.push f a)).images τ' := by
    have constant : Function.const Maps ∘ k ∘ g = all ∘ f :=
      funext₂ fun v r => congrArg k (congrFun r.2 v).symm
    simpa only [TensorClass.push_push, ← constant] using
      images_subset (a := .push (k ∘ g) a) (Function.const Maps)
  -- Evaluation at `r` merges the functions further, and it turns `all` into `k ∘ r`.
  have evaluate (b : TensorClass K W) (r : Maps) :
      (TensorClass.push all b).images τ' ⊆ (TensorClass.push k (.push r.1 b)).images τ := by
    -- It undoes the passage to constant functions.
    have back : τ'.push (Function.eval r) = τ := (Partitions.push_push ..).trans Partitions.push_id
    simpa only [TensorClass.push_push, ← back] using!
      images_subset (a := .push all b) (τ := τ') (Function.eval r)
  -- So the vectors `R j` that approximate `S` are images of the moved classes, which lie in `C`.
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h all τ' S (embed hS)
  choose r eq y cheap moved using fun j => placed (q j) (mem j)
  exact ⟨J, inferInstance, _, R, few, moved, fun j => evaluate _ ⟨r j, eq j⟩ (image j),
    fun φ c hφ t small => bound φ c hφ t fun j => by grw [small j, ← cheap j]⟩

/-- **Linear combinations.** A combination of few tensors with small coefficients is bounded by its
terms (`ImagesInHull`, with no allowance for the mass of the form). Take at most `exp e` tensors
`(κ, ν j)`, whose images are images of members `(b j, y j)` of `B`, and scalars with
`|c j| ≤ exp (x + e - y j)`. Then `∑ c j ν j` with the log bound `x` lies in the hull of `B`. -/
theorem sum_smul {J : Type} {s : Finset J} {c : J → K} {ν : J → Ω → K} (few : #s ≤ exp e)
    (below : ∀ j ∈ s, ∃ q ∈ B, classOf κ (ν j) ≤ q.1 ∧ abv K (c j) ≤ exp (x + e - q.2)) :
    ImagesInHull 0 e (classOf κ (∑ j ∈ s, c j • ν j), x) B := by
  -- An image is given by a box `E`, a 0-1 matrix for each leg. Apply the same `E` to each term.
  rintro W A _ g τ _ ⟨E, box, rfl⟩
  choose q mem le small using fun j : s => below j j.2
  let R (j) : A → K := fibreSum E (ν j)
  have image (j : s) : R j ∈ (TensorClass.push g (q j).1).images τ := le j g τ ⟨E, box, rfl⟩
  refine ⟨s, inferInstance, q, (R ·), by simpa, mem, image, fun φ _ _ t lt => ?_⟩
  -- Let a form `φ` be below `exp (y j + t)` on the images of the `ν j`. Then it is below
  -- `exp (x + e + t)` on each term, and so on the sum by the ultrametric inequality.
  have term (j : s) : abv K (c j * φ ⬝ᵥ R j) < exp (x + e + t) := by
    grw [map_mul, NNReal.coe_mul, small, lt, ← exp_add, ← add_assoc, sub_add_cancel]
  have sum : abv K (∑ j ∈ s, c j * φ ⬝ᵥ R j) < exp (x + e + t) := by
    simp only [← lt_toNNReal_iff_coe_lt] at term ⊢
    exact (abv K).map_sum_lt (by simp [exp_pos]) (term ⟨·, ·⟩)
  have linear : φ ⬝ᵥ fibreSum E (∑ j ∈ s, c j • ν j) = ∑ j ∈ s, c j * φ ⬝ᵥ R j := by
    simp only [R, map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simpa only [linear, zero_mul, add_zero] using sum

/-- **Few samples.** A tensor is a linear combination of single samples of weight one, each below
the scalar `1`, whose class is `0`. So with at most `exp e` samples, weights `|μ s| ≤ exp (x + e)`
and the log bound `x` it lies in the hull of the scalar `1`. -/
theorem singleton_zero_of_card_le (few : card Ω ≤ exp e) (small : ∀ s, abv K (μ s) ≤ exp (x + e)) :
    ImagesInHull 0 e (classOf κ μ, x) {0} := by
  classical
  rw [pi_eq_sum_univ' μ]
  exact sum_smul few fun s _ => ⟨0, rfl, IsSimulatedBy.single .., by simpa using small s⟩

/-- **Dropping a factor.** At all large losses the images of the scalar `1` approximate those of a
given tensor. -/
theorem eventually_singleton_zero (p : TensorClass K V × ℝ) :
    ∀ᶠ e in atTop, ImagesInHull 0 e p {0} := by
  obtain ⟨_, x⟩ := p
  obtain ⟨T, rfl⟩ := TensorClass.exists_classOf_eq ‹_›
  have small (s) : ∀ᶠ e in atTop, abv K (T.weight s) ≤ exp (x + e) :=
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ x tendsto_id)).eventually_ge_atTop _
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (card T.Ω), eventually_all.2 small]
    with e few small using singleton_zero_of_card_le few small

variable (K V) in
/-- The map that multiplies the log bound of a class by `t`. -/
noncomputable abbrev _root_.Tensor.scaleLogBound (t : ℝ) :
    TensorClass K V × ℝ →+ TensorClass K V × ℝ :=
  (AddMonoidHom.id _).prodMap (.mulLeft t)

/-! ### The trivial absolute value -/

variable {K : Type} [Field K] [NumberField K] {p : TensorClass (𝓞 K) V × ℝ}
  {B : Set (TensorClass (𝓞 K) V × ℝ)}

/-- Over the ring of integers of a number field, with its trivial absolute value, only the order of
the log bounds counts. So all log bounds may be multiplied by `t ≥ 0`. This multiplies the exponent
by `t`. The new loss `e'` is at least `t e`, and at least `e`, as it also bounds the number of
terms. -/
theorem scale {t} (h : ImagesInHull δ e p B) (ht : 0 ≤ t) (he : e ≤ e') (he' : t * e ≤ e') :
    ImagesInHull (t * δ) e' (scaleLogBound (𝓞 K) V t p) (scaleLogBound (𝓞 K) V t '' B) := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  refine ⟨J, inferInstance, _, R, by grw [few, he], fun j => ⟨q j, mem j, rfl⟩, image,
    fun φ c hφ => forall_abv_lt_exp_iff.2 fun vanishes => ?_⟩
  -- A term within the old bound is within the new one. So `φ` vanishes on it, and hence on `S`.
  refine forall_abv_lt_exp_iff.1 (bound φ c hφ) fun j (cheap : (q j).2 ≤ p.2 + e + δ * c) =>
    vanishes j (?_ : t * (q j).2 ≤ t * p.2 + e' + t * δ * c)
  linarith [mul_le_mul_of_nonneg_left cheap ht]

end ImagesInHull

end Tensor

end

/- Original module New.Seed.Tensor.AsymptoticRestriction -/
@[expose] public section

/-!
# Asymptotic restriction of tensors with log bounds

This file defines *asymptotic restriction* `≼`, read "lies below", on which steps 1 and 2 rest:
functionals (`Tensor.Functional`) are the multiplicative functions of tensors that are monotone for
it. An *image* of a tensor results from applying 0-1 matrices to its legs, and images are compared
after any merging of legs, the same on both sides. The relation is that of `Hull` for `k`-th powers,
with a loss `o(k)`. The stages in the head of `Hull` become the following.

* *Field, trivial absolute value, seminorm zero.* `S ≼ T` says that each image of the Kronecker
  power `Sᵏ` lies in the span of `exp o(k)` images of `Tᵏ`. For matrices this gives
  `(rank S)ᵏ ≤ exp o(k) (rank T)ᵏ`, so `rank S ≤ rank T`.
* *Alternatives and log bounds.* The powers of an entrywise sum of `S` and `T` expand into mixed
  products. So the right side is a set `B` of pairs `(T, y)`, whose members are multiplied `k` at a
  time, and the left side is a pair `(S, x)`. In the span only products whose *log bounds* `y` have
  a sum at most `k x + o(k)` may be used. So `≼` is not an order but an implication: `F T ≤ exp y`
  for all `(T, y) ∈ B` gives `F S ≤ exp x`.
* *Mass and absolute values.* "In the span" becomes
  `|φ S'| / exp (k x) ≤ exp o(k) * ‖φ‖ ^ ε * max |φ R| / exp y` for each `ε > 0` and all linear
  forms `φ` of mass at most `‖φ‖ ≥ 1`, where `S'` is the image of `Sᵏ` and the `R` are those of the
  products. Forms of mass `exp O(k)` are tested fully, much larger ones hardly at all. Liouville's
  argument proves no more, as the archimedean term of the product formula grows with `φ`; it first
  gives a fixed exponent `δ` in place of `ε` (`Geodesic.ValuedPoints.AdelicLogBounds`).

In Lean, `ImagesInHull` is the inequality for one `k`, and `IsAsympRestriction δ B C` the asymptotic
form for two sets and the exponent `δ`. The notation `p ≼ C` is its case `δ = 0`, `B = {p}`. Pairs
are written additively: `p + u` is the Kronecker product, with log bounds added, `m • p` a power,
`0` the scalar `1` with the log bound `0`, and `k • B` the set of products of `k` members of `B`.
Main results: the five laws on which the duality of `Duality` rests.

1. If `S ≤ T` (images of `S` are images of `T`) and `y ≤ x`, then `(S, x) ≼ {(T, y)}`
(`isAsympRestriction_of_le`).
2. If `p ≼ C` and `q ≼ C'` for all `q ∈ C`, then `p ≼ C'` (`IsAsympRestriction.trans`).
3. If `p ≼ B`, then `p + u ≼ B + u` (`IsAsympRestriction.add_right`).
4. If `m > 0`, then `p ≼ {0, m • p}` (`isAsympRestriction_zero_nsmul`), so bounds pass from a power
to its root.
5. If `p ≼ B`, then `p ≼ B'` for some finite `B' ⊆ B` (`IsAsympRestriction.exists_finite`) and for
each `B' ⊇ B` (`IsAsympRestriction.mono`).
-/

open Finset Filter Real NumberField
open scoped Pointwise

/-! ### Sums of `k` members of a set

For classes of tensors these sums are Kronecker products. -/

section Sumsets

variable {M : Type*} [AddCommMonoid M] {B U : Set M} {n : ℕ} {p : M}

theorem Set.Finite.nsmul (hB : B.Finite) (n : ℕ) : (n • B).Finite := by
  induction n <;> simp [succ_nsmul, Set.Finite.add, *]

/-- A sum of `n` members of `B ∪ U` is a sum of `k` members of `B` and `n - k` members of `U`. -/
theorem Set.exists_mem_add_of_mem_nsmul_union (hp : p ∈ n • (B ∪ U)) :
    ∃ k j, k + j = n ∧ p ∈ k • B + j • U := by
  classical
  obtain ⟨f, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 hp
  refine ⟨_, _, (card_filter_add_card_filter_not (f · ∈ B)).trans (card_fin n), ?_⟩
  rw [← sum_filter_add_sum_filter_not _ (f · ∈ B), ← sum_const, ← sum_const]
  exact Set.add_mem_add (Set.finsetSum_mem_finsetSum _ _ _ (by simp))
    (Set.finsetSum_mem_finsetSum _ _ _ fun l hl => (mem l).resolve_left (mem_filter.1 hl).2)

/-- Conversely, a sum of `k` members of `B` and `j` members of `U` is a sum of `k + j` members of
`B ∪ U`. -/
theorem Set.nsmul_add_nsmul_subset {k j : ℕ} : k • B + j • U ⊆ (k + j) • (B ∪ U) := by
  grw [add_nsmul]
  gcongr <;> simp

end Sumsets

namespace Tensor

open TensorClass

variable {K : Type} [ValuedSeminormedRing K] {V W : Type} {δ δ' ε x : ℝ} {m : ℕ}
  {a : TensorClass K V} {p q : TensorClass K V × ℝ} {B C C' U U' : Set (TensorClass K V × ℝ)}

/-! ### Asymptotic restriction of products -/

variable (δ B C) in
/-- The set `B` is an *asymptotic restriction* of `C`, with the exponent `δ`. The members of `B` and
`C` are pairs of a class of tensors and a log bound, and `k • B` is the set of all products of `k`
members of `B`, log bounds being added. The condition: there is a finite subset `C'` of `C` such
that the images of each member of `k • B` lie in the hull (`ImagesInHull`) of images of members of
`k • C'`, with any exponent above `δ` and a loss `o(k)`. For `δ = 0` and `B = {p}` this is `p ≼ C`;
positive exponents come from the product formula (`AdelicLogBounds`). -/
def IsAsympRestriction : Prop := ∃ C' ⊆ C, C'.Finite ∧
  ∀ ε > 0, ∃ D, ∀ k : ℕ, ∀ p ∈ k • B, ImagesInHull (δ + ε) (ε * k + D) p (k • C')

/-- **Asymptotic restriction** `p ≼ B`, after Strassen, with log bounds and alternatives; the head
of the file builds it up in stages. The relation `(S, x) ≼ B` says: there is a finite subset of `B`
such that for each `ε > 0` there is `D` such that each image `S'` of each power `Sᵏ` has at most
`exp (ε k + D)` images `R` of products of `k` members of this subset, with log bounds of sum `y`,
and

`|φ S'| / exp (k x) ≤ exp (ε k + D) * ‖φ‖ ^ ε * max |φ R| / exp y`

for all linear forms `φ`, where `‖φ‖ ≥ 1` bounds the mass (`IsAsympRestriction`). Take a field with
the trivial absolute value and seminorm zero, and the 2×2 identity matrix `I` on two points. For no
`x` is `(I, x) ≼ {0}`, as `Iᵏ` needs `2 ^ k` matrices of rank one. And `(I, x) ≼ {0, (I, 1)}` holds
if and only if `x ≥ 1`: for `x < 1` the products allowed have rank about `2 ^ (k x)` at most. -/
scoped notation:50 p:51 " ≼ " B:51 => IsAsympRestriction 0 {p} B

namespace IsAsympRestriction

theorem exists_forall_imagesInHull (h : IsAsympRestriction δ B C) (hε : 0 < ε) :
    ∃ D, ∀ k : ℕ, ∀ p ∈ k • B, ImagesInHull (δ + ε) (ε * k + D) p (k • C) :=
  h.elim fun _ ⟨subset, _, hull⟩ => (hull ε hε).imp fun _ hull k p hp =>
    (hull k p hp).mono le_rfl le_rfl (Set.nsmul_subset_nsmul_left subset)

theorem mono (h : IsAsympRestriction δ B C) (subset : C ⊆ C') : IsAsympRestriction δ B C' :=
  h.imp fun _ => .imp_left (·.trans subset)

/-- **Finiteness.** A finite subset of `C` suffices. -/
theorem exists_finite (h : IsAsympRestriction δ B C) :
    ∃ C' ⊆ C, C'.Finite ∧ IsAsympRestriction δ B C' :=
  h.imp fun C' ⟨subset, finite, hull⟩ => ⟨subset, finite, C', le_rfl, finite, hull⟩

/-- If `B` is an asymptotic restriction of a finite set `C` with each positive exponent, it is so
with the exponent zero. -/
theorem of_forall_pos (finite : C.Finite) (h : ∀ δ > 0, IsAsympRestriction δ B C) :
    IsAsympRestriction 0 B C := by
  refine ⟨C, le_rfl, finite, fun ε hε => ?_⟩
  obtain ⟨D, hull⟩ := (h _ (half_pos hε)).exists_forall_imagesInHull (half_pos hε)
  exact ⟨D, fun k p hp => (hull k p hp).mono (by simp) (by grw [half_le_self hε.le]) le_rfl⟩

/-- **Transitivity for sets.** The exponents add up. -/
theorem trans_add (h : IsAsympRestriction δ B C) (h' : IsAsympRestriction δ' C C') :
    IsAsympRestriction (δ + δ') B C' := by
  obtain ⟨C₀, subset, finite, second⟩ := h'
  refine ⟨C₀, subset, finite, fun ε hε => ?_⟩
  obtain ⟨D, first⟩ := h.exists_forall_imagesInHull (half_pos hε)
  obtain ⟨D', second⟩ := second _ (half_pos hε)
  exact ⟨D + D', fun k p hp =>
    ((first k p hp).trans (second k)).mono (by linarith) (by linarith) le_rfl⟩

/-- Points at which the tensor has no leg may be moved differently for each product
(`ImagesInHull.reposition` has an example). Let `push f a` (the class `a` with each leg `v` moved to
`f v`) be an asymptotic restriction of `B`. For each product `q` of `k` members of `B` let some map
`r` with `r ∘ f = g`, so free outside the range of `f`, move the class of `q` to that of a product
of `k` members of the finite set `C` whose log bound is not larger. Then `push g a` is an asymptotic
restriction of `C`. In step 2 the points are random points, `f` gives the constant ones, and `r`
reads them at an outcome chosen for `q` (`Geodesic.RandomPoint`). -/
theorem reposition {W' : Type} {f : V → W} {g : V → W'} {B C}
    (h : IsAsympRestriction δ {(.push f a, x)} B) (finite : C.Finite)
    (placed : ∀ k : ℕ, ∀ q ∈ k • B, ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ k • C) :
    IsAsympRestriction δ {(.push g a, x)} C := by
  refine ⟨C, le_rfl, finite, fun ε hε => (h.exists_forall_imagesInHull hε).imp fun D => ?_⟩
  simp only [Set.nsmul_singleton, Set.mem_singleton_iff, forall_eq, Prod.smul_mk, ← map_nsmul]
  exact fun hull k => (hull k).reposition (placed k)

/-- **Roots.** Let `m > 0`. If the power `m • p` is an asymptotic restriction of the products of `m`
members of a finite set `C`, then `p` is an asymptotic restriction, with the same exponent `δ`, of
`C` together with `0`, the scalar `1` with the log bound `0`. -/
theorem of_nsmul_of_finite (h : IsAsympRestriction δ {m • p} (m • C)) (hm : 0 < m)
    (finite : C.Finite) : IsAsympRestriction δ {p} (insert 0 C) := by
  -- Write `k = m j + r` with `r < m`. Drop the factor `r • p`, and fill up with `r` factors `1`.
  obtain ⟨d, dropped⟩ : ∃ d, ∀ r < m, ImagesInHull 0 d (r • p) {0} :=
    ((Set.finite_lt_nat m).eventually_all.2
      fun r _ => ImagesInHull.eventually_singleton_zero (r • p)).exists
  refine ⟨_, le_rfl, finite.insert 0, fun ε hε => ?_⟩
  obtain ⟨D, hull⟩ := h.exists_forall_imagesInHull hε
  refine ⟨d + D, fun k => ?_⟩
  suffices ImagesInHull (0 + (δ + ε)) (d + (ε * k + D)) (k • p) (k • insert 0 C) by
    simpa [add_left_comm]
  let j := k / m
  obtain ⟨n, mass_le⟩ : ∃ n : ℕ, (j • m • p).1.mass ≤ exp n :=
    (tendsto_exp_atTop.eventually_ge_atTop _).natCast_atTop.exists
  -- Multiply `dropped` by `j • m • p`. At the exponent zero its mass costs nothing.
  have rounded : ImagesInHull 0 d (k • p) {j • m • p} := by
    simpa [j, ← mul_nsmul, ← add_nsmul, Nat.mod_add_div] using
      (dropped (k % m) (k.mod_lt hm)).add_right le_rfl mass_le
  have filled : j • m • C ⊆ k • insert 0 C :=
    mul_nsmul C .. ▸ Set.nsmul_subset_nsmul (C.subset_insert 0) (.inl rfl) (k.mul_div_le m)
  have power : ImagesInHull (δ + ε) (ε * k + D) (j • m • p) (k • insert 0 C) :=
    (hull j _ (by simp)).mono le_rfl (by grw [← k.div_le_self m]) filled
  -- By transitivity, the exponents and the losses add up.
  exact rounded.trans (by simpa)

/-- **Common factors.** Let `B` be an asymptotic restriction of `C`, with the exponent zero. This
persists if the members of `B` and of `C` get a factor from a finite set `U` (the Kronecker product
is written `+`), and if a finite set `U'` is adjoined to both sides. -/
theorem add_union (h : IsAsympRestriction 0 B C) (hU : U.Finite) (hU' : U'.Finite) :
    IsAsympRestriction 0 (B + U ∪ U') (C + U ∪ U') := by
  -- The factors from `U` and `U'` join the form. Each has a log mass at most `m`, so start with a
  -- rate `η < ε / (m + 1)`.
  obtain ⟨C, subset, finite, h⟩ := h
  refine ⟨C + U ∪ U', by gcongr, (finite.add hU).union hU', fun ε hε => ?_⟩
  obtain ⟨m, mass_le⟩ := ((hU.union hU').eventually_all.2
    fun u _ => tendsto_exp_atTop.eventually_ge_atTop u.1.mass).natCast_atTop.exists
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (m + 1)
  refine (h η hη).imp fun D hull n _ mem => ?_
  -- Split a product into `k` factors from `B`, which are replaced, and the rest `u`, which stays.
  obtain ⟨k, j, rfl, split⟩ := Set.exists_mem_add_of_mem_nsmul_union mem
  rw [nsmul_add, add_assoc] at split
  obtain ⟨p, hp, u, hu : u ∈ k • U + j • U', rfl⟩ := split
  have light : u.1.mass ≤ exp ↑((k + j) * m) := by
    obtain ⟨f, hf, rfl⟩ := Set.mem_nsmul_iff_sum.1 (Set.nsmul_add_nsmul_subset hu)
    simpa [Prod.fst_sum] using mass_sum_le_exp fun l => mass_le _ (hf l)
  have loss : η * k + D + η * ((k + j) * m) ≤ ε * (k + j) + D := by
    grw [← small]
    linarith [mul_nonneg hη.le j.cast_nonneg]
  have exponent : 0 + η ≤ 0 + ε := by nlinarith
  refine ((hull k p hp).add_right (by positivity) light).mono exponent (by simpa using loss) ?_
  calc (· + u) '' (k • C) ⊆ k • C + (k • U + j • U') := Set.image_subset_image2_left hu
    _ = k • (C + U) + j • U' := by rw [nsmul_add, add_assoc]
    _ ⊆ _ := Set.nsmul_add_nsmul_subset

/-- **Common factor.** Both sides may be multiplied by a common factor `u`. -/
theorem add_right (h : p ≼ B) (u) : p + u ≼ (· + u) '' B := by
  simpa using h.add_union (Set.finite_singleton u) Set.finite_empty

/-- **Unions.** A finite set may be adjoined to both sides. -/
theorem union_right (h : IsAsympRestriction 0 B C) (hU : U.Finite) :
    IsAsympRestriction 0 (B ∪ U) (C ∪ U) := by simpa using h.add_union Set.finite_zero hU

/-- **Reflexivity.** A finite set is an asymptotic restriction of each set that contains it. -/
theorem of_subset (hB : B.Finite) (subset : B ⊆ C) : IsAsympRestriction 0 B C :=
  ⟨B, subset, hB, fun ε hε =>
    ⟨0, fun k p mem => .of_le le_rfl le_rfl mem (by positivity) (by positivity)⟩⟩

/-- If each member of a finite set is an asymptotic restriction of `C`, so is the set. -/
theorem of_forall (hB : B.Finite) (h : ∀ q ∈ B, q ≼ C) : IsAsympRestriction 0 B C := by
  induction B, hB using Set.Finite.induction_on with
  | empty => exact of_subset Set.finite_empty C.empty_subset
  | @insert q B _ hB ih =>
    obtain ⟨new, others⟩ := Set.forall_mem_insert.1 h
    obtain ⟨C₀, subset, finite, new⟩ := new.exists_finite
    -- Replace first the factors `q`, then the others.
    have first : IsAsympRestriction 0 ({q} ∪ B) (B ∪ C₀) :=
      (new.union_right hB).mono (Set.union_comm ..).le
    have second : IsAsympRestriction 0 (B ∪ C₀) C :=
      ((ih others).union_right finite).mono (Set.union_subset le_rfl subset)
    simpa using first.trans_add second

/-- **Transitivity.** If `B` is an asymptotic restriction of `C`, and `q ≼ C'` for each member `q`
of `C`, then `B` is an asymptotic restriction of `C'` with the same exponent. -/
theorem trans (h : IsAsympRestriction δ B C) (h' : ∀ q ∈ C, q ≼ C') :
    IsAsympRestriction δ B C' := by
  obtain ⟨C₀, subset, finite, first⟩ := h.exists_finite
  simpa using first.trans_add (of_forall finite fun q hq => h' q (subset hq))

/-- If for each `k` the `k`-th power of `p` lies in the hull of the products of `k` members of a
finite set `C`, with the exponent zero and the loss `log ((k + 1) ^ d)`, that is, with polynomially
many terms, then `p ≼ C`. -/
theorem of_polynomial (finite : C.Finite) (d : ℕ)
    (h : ∀ k : ℕ, ImagesInHull 0 (log ((k + 1) ^ d : ℕ)) (k • p) (k • C)) : p ≼ C := by
  refine ⟨C, le_rfl, finite, fun ε hε => ⟨ε + ε⁻¹ * d ^ 2, fun k => ?_⟩⟩
  have loss : log ((k + 1) ^ d : ℕ) ≤ ε * k + (ε + ε⁻¹ * d ^ 2) := by
    simpa [add_mul, add_assoc, mul_comm ε] using
      mul_log_le_div_add k.cast_add_one_pos.le d.cast_nonneg (inv_pos.2 hε)
  simpa using (h k).mono hε.le loss le_rfl

/-- Over the integers of a number field, where the absolute value `abv` is trivial, let `{p}` be an
asymptotic restriction of `B` with the exponent `δ`. This persists if the log bounds of `p` and of
all members of `B` are multiplied by `t ≥ 0` (`scaleLogBound`), with any exponent `δ' ≥ t δ`. -/
theorem scale {K : Type} [Field K] [NumberField K] {p : TensorClass (𝓞 K) V × ℝ} {B t}
    (h : IsAsympRestriction δ {p} B) (ht : 0 ≤ t) (le : t * δ ≤ δ') :
    IsAsympRestriction δ' {scaleLogBound (𝓞 K) V t p} (scaleLogBound (𝓞 K) V t '' B) := by
  obtain ⟨C, subset, finite, hull⟩ := h
  refine ⟨_, Set.image_mono subset, finite.image _, fun ε hε => ?_⟩
  -- Start with a rate `η` such that `η` and `t η` are at most `ε`.
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (1 + t)
  have ⟨η_le, mul_le⟩ : η ≤ ε ∧ t * η ≤ ε := by constructor <;> nlinarith
  obtain ⟨D, hull⟩ := hull η hη
  refine ⟨max D (t * D), fun k => ?_⟩
  have loss : η * k + D ≤ ε * k + max D (t * D) := by grw [η_le, ← le_max_left]
  have scaled : t * (η * k + D) ≤ ε * k + max D (t * D) := by
    grw [← mul_le, ← le_max_right, mul_add, mul_assoc]
  simp only [← Set.image_singleton, ← Set.image_nsmul, Set.forall_mem_image]
  exact fun q hq => ((hull k q hq).scale ht loss scaled).mono (by linarith) le_rfl le_rfl

end IsAsympRestriction

/-- **Monotony.** A pair lies below each pair whose class is at least as large and whose log bound
is at most as large. -/
theorem isAsympRestriction_of_le (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) : p ≼ {q} := by
  refine .of_polynomial (Set.finite_singleton q) 0 fun k => ?_
  exact .of_le (nsmul_le_nsmul_right le k) (nsmul_le_nsmul_right le' k) (u := k • q) (by simp)
    le_rfl (by simp)

theorem isAsympRestriction_of_mem (hp : p ∈ B) : p ≼ B :=
  .of_subset (Set.finite_singleton p) (by simpa)

/-- **Roots.** For `m > 0` a pair lies below its `m`-th power and the scalar `1`: the bound
`F a ^ m ≤ exp (m x)` gives `F a ≤ exp x`. -/
theorem isAsympRestriction_zero_nsmul (hm : 0 < m) : p ≼ {0, m • p} :=
  have power : m • p ∈ m • ({0, m • p} : Set _) := Set.subset_nsmul (by simp) hm.ne' (by simp)
  ((isAsympRestriction_of_mem power).of_nsmul_of_finite hm (by simp)).mono (by simp)

/-- A relation `q ≼ B` remains true if the class of `q` is lowered and its log bound is raised. -/
theorem isAsympRestriction_mono (h : q ≼ B) (le : p.1 ≤ q.1) (le' : q.2 ≤ p.2) : p ≼ B :=
  (isAsympRestriction_of_le le le').trans (by simpa)

/-- Relations multiply: replace first `p` and then `q`. -/
theorem IsAsympRestriction.add (hp : p ≼ B) (hq : q ≼ C) : p + q ≼ B + C := by
  refine (hp.add_right q).trans (Set.forall_mem_image.2 fun u hu => ?_)
  rw [add_comm, add_comm B]
  exact (hq.add_right u).mono (Set.image_subset_image2_left hu)

/-! ### Moving legs -/

/-- Let `ρ : V → W` be a map of points, so that `push ρ` moves the leg at `v` to `ρ v`. Let
`(a, x) ≼ B`, where `p = (a, x)`, and let `C` contain `(push ρ b, y)` for each `(b, y) ∈ B`. Then
`(push ρ a, x) ≼ C`. -/
theorem isAsympRestriction_push {ρ : V → W} {C} (h : p ≼ B)
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : (.push ρ p.1, p.2) ≼ C := by
  -- Apply `reposition` with `f = id`, and move the legs of all products along the same map `ρ`.
  obtain ⟨B₀, subset, finite, h⟩ := h.exists_finite
  let move := (TensorClass.push ρ (K := K)).prodMap (.id ℝ)
  have unmoved : (.push id p.1, p.2) ≼ B₀ := by simpa
  have placed (k : ℕ) (q) (hq : q ∈ k • B₀) :
      ∃ r, r ∘ id = ρ ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ k • move '' B₀ :=
    ⟨ρ, rfl, q.2, le_rfl, (Set.image_nsmul ..).le ⟨q, hq, rfl⟩⟩
  have moved : (.push ρ p.1, p.2) ≼ move '' B₀ := unmoved.reposition (finite.image _) placed
  exact moved.mono (Set.image_subset_iff.2 (subset.trans maps))

end Tensor

end

/- Original module New.Seed.Tensor.Sums -/
@[expose] public section

/-!
# Sums of tensors and vectors at one point

This file proves the first instances of the relation `≼` (`AsymptoticRestriction`) for steps 1 and
2; `Functional` turns them into the rules for the values of scalars, sums and unit tensors. Let `K`
be a ring with a non-archimedean absolute value and a seminorm (`ValuedSeminormedRing`). A tensor
`(κ, μ)` is given by weights `μ` on a finite set `Ω` of samples and a partition `κ v` of `Ω` for
each point `v : V`. The parts index the leg at `v`, and `v` *knows* the part of a sample. Finer
partitions are smaller: `⊥` is the partition into singletons, and `κ v ≤ ker m` says that `v` knows
the value of `m`. On weights `∑` is the entrywise sum, while on classes `+` is the Kronecker
product, and the pair `0` is the scalar `1` with the log bound `0`.

Main result (`classOf_sum_isAsympRestriction`): `∑ Tᵢ ≼ {Tᵢ ⊗ GHZ_N}` for a sum of `N` tensors and
the unit tensor `GHZ_N = ∑ eᵢ ⊗ ⋯ ⊗ eᵢ` with `N` indices and a leg at every point of a finite,
nonempty `V`. So `F (∑ Tᵢ) ≤ F GHZ_N * max F Tᵢ` for functionals, in place of the subadditivity of
the rank. Indeed, by the method of types the `k`-th power of the direct sum splits into at most `(k
+ 1) ^ N` summands, one for each vector of multiplicities of the terms, and each is one product of
`k` terms times a unit tensor with at most `N ^ k` indices (`isSimulatedBy_pow_ite_rearrangements`).
A vector with entries `|a| ≤ exp ρ`, as a tensor with one leg, has `(μ, ρ) ≼ {0}`
(`single_isAsympRestriction_scalar_one`). So a point has the wire distance `0` from itself.
-/

open Finset Real Discrete MulAction NumberField
open scoped Pointwise

namespace Tensor

open TensorClass Partitions

variable {K : Type} [ValuedSeminormedRing K] {V W Ω : Type} [Fintype Ω]
  {κ : Partitions V Ω}

/-- **Scalars.** If `|γ| ≤ exp x`, then `γ / exp x` lies below the scalar `1` for `≼`. -/
theorem scalar_isAsympRestriction {γ : K} {x} (small : abv K γ ≤ exp x) :
    ((scalar γ : TensorClass K V), x) ≼ {0} := by
  -- The `k`-th power has one sample, of weight `γ ^ k`.
  refine .of_polynomial (by simp) 0 fun k => ?_
  rw [Set.nsmul_singleton, nsmul_zero, Prod.smul_mk, ← classOf_pow]
  refine .singleton_zero_of_card_le (by simp) fun _ => ?_
  simpa [exp_nat_mul] using pow_le_pow_left₀ (by simp) small k

section Words

variable {ι : Type} [Fintype ι] [Finite V] {μ : ι → Ω → K}

omit [Finite V] in
open Classical in
/-- **One type of a power.** The direct sum of the tensors `Tᵢ = (κ, μ i)` has the samples `(s, i)`
and the partitions `κ.prod ⊥`, so that all points know the index `i`. Its `k`-th Kronecker power
(`pi`) is the direct sum of the products `T_{w 1} ⊗ ⋯ ⊗ T_{w k}` over all words `w` of indices. Keep
the words of the *type* of `v`, its rearrangements, in which each index occurs as often as in `v`;
these are the weights `ν'`. This tensor simulates, and is simulated by, the direct sum `ν` of copies
of `T_{v 1} ⊗ ⋯ ⊗ T_{v k}`, one for each such word (`rearrangements v`). For `k = 2` and
`v = (1, 2)` the summand `T₁ T₂ ⊕ T₂ T₁` is two copies of `T₁ T₂`. -/
theorem isSimulatedBy_pow_ite_rearrangements {k} (v : Fin k → ι) :
    let ν (z : (Fin k → Ω) × rearrangements v) := ∏ l, μ (v l) (z.1 l)
    let ν' (s : Fin k → Ω × ι) :=
      if rearrangements (Prod.snd ∘ s) = rearrangements v then ∏ l, μ (s l).2 (s l).1 else 0
    IsSimulatedBy ((pi fun _ => κ).prod ⊥) ν (pi fun _ => κ.prod ⊥) ν' ∧
      IsSimulatedBy (pi fun _ => κ.prod ⊥) ν' ((pi fun _ => κ).prod ⊥) ν := by
  -- Write each rearrangement `w` as `σ w • v`, and reorder the positions of the copy `w` by `σ w`.
  intro ν ν'
  choose σ (hσ : ∀ w, σ w • v = w.1) using fun w : rearrangements v => w.2
  let f : (Fin k → Ω) × rearrangements v → Fin k → Ω × ι := fun (x, w) l => ((σ w • x) l, w.1 l)
  -- This keeps any relation `r` that holds at all positions within one copy.
  have related (r : Ω → Ω → Prop) (x x' : Fin k → Ω) (w w' : rearrangements v) :
      (∀ l, r ((σ w • x) l) ((σ w' • x') l) ∧ w.1 l = w'.1 l) ↔ (∀ l, r (x l) (x' l)) ∧ w = w' := by
    rw [forall_and, ← funext_iff, Subtype.val_inj, and_congr_left_iff]
    rintro rfl
    exact (σ w)⁻¹.forall_congr_right (q := fun l => r (x l) (x' l))
  have injective : f.Injective := fun (x, w) (x', w') eq => by
    simpa [f, funext_iff, related Eq] using eq
  -- A sample `s` of nonzero weight has a rearrangement `w` as its word; undo the reordering.
  have support (s) (ne : ν' s ≠ 0) : s ∈ Set.range f := by
    let w : rearrangements v := ⟨Prod.snd ∘ s, orbit_eq_iff.1 (ite_ne_right_iff.1 ne).1⟩
    exact ⟨((σ w)⁻¹ • Prod.fst ∘ s, w), by simp [f, w]⟩
  -- Reordering the factors does not change the weight.
  have weight (x w) := calc ν (x, w)
    _ = ∏ l, μ ((σ w • v) l) ((σ w • x) l) :=
        (Equiv.prod_comp (σ w)⁻¹ fun l => μ (v l) (x l)).symm
    _ = ν' (f (x, w)) := by simp [ν', f, hσ, Function.comp_def, orbit_eq_iff.2 w.2]
  -- The partitions correspond, by `related` for the partition at the point `p`.
  exact IsSimulatedBy.and_of_injective injective support (Prod.forall.2 weight)
    fun p (x, w) (x', w') _ _ => related (κ p) x x' w w'

/-- **Sums.** Take an entrywise sum of tensors `(κ, μ i)` with the same partitions on finitely many
points. It is an asymptotic restriction (`≼`) of the Kronecker products (written `+`) of a term and
the unit (GHZ) tensor with one index for each term and a leg at every point. So if a functional is
at most `exp x` on all these products, it is at most `exp x` on the sum. -/
theorem classOf_sum_isAsympRestriction [Nonempty V] (x : ℝ) :
    (classOf κ (∑ i, μ i), x) ≼ Set.range fun i => (classOf κ (μ i) + ghz ι, x) := by
  -- The sum arises from the direct sum by forgetting the index.
  classical
  let ν (s : Ω × ι) := μ s.2 s.1
  set B := Set.range fun i => (classOf κ (μ i) + ghz ι, x)
  suffices rel : (classOf (κ.prod ⊥) ν, x) ≼ B from
    isAsympRestriction_mono rel (IsSimulatedBy.sum μ ⊥) le_rfl
  refine .of_polynomial (Set.toFinite _) (Fintype.card ι) fun k => ?_
  -- Split the `k`-th power of the direct sum by the type of the word of indices.
  let part (n) (s : Fin k → Ω × ι) := if rearrangements (Prod.snd ∘ s) = n then ∏ l, ν (s l) else 0
  let types := univ.image (rearrangements : (Fin k → ι) → _)
  have sum_eq : (fun s => ∏ l, ν (s l)) = ∑ n ∈ types, (1 : K) • part n :=
    funext fun s => by simp [part, types]
  have few : #types ≤ (k + 1) ^ Fintype.card ι := card_image_le_of_smul orbit_smul
  -- A part lies below the product of the terms along a word `ω`, each with its unit tensor.
  let b (ω : Fin k → ι) (l) := classOf κ (μ (ω l))
  have below (ω) := calc classOf (pi fun _ => κ.prod ⊥) (part (rearrangements ω))
    _ ≤ ∑ l, b ω l + ghz (rearrangements ω) := by
        rw [← classOf_pi, ghz, ← classOf_prod, kron_one]
        exact (isSimulatedBy_pow_ite_rearrangements ω).2.classOf_le
    _ ≤ ∑ l, b ω l + ghz (Fin k → ι) := by
        gcongr
        exact ghz_mono (set_fintype_card_le_univ _)
    _ = ∑ l, (b ω l + ghz ι) := by simp [sum_add_distrib, nsmul_ghz]
  have product (ω) : (∑ l, (b ω l + ghz ι), k • x) ∈ k • B :=
    Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨ω l, rfl⟩, by simp [b, ← prod_mk_sum]⟩
  -- So the power is a sum of few parts, each below a member of `k • B`.
  rw [Prod.smul_mk, ← classOf_pow, sum_eq]
  exact .sum_smul (by grw [few, ← le_exp_log]) (forall_mem_image.2 fun ω _ =>
    ⟨_, product ω, below ω, by simpa using log_natCast_nonneg ((k + 1) ^ Fintype.card ι)⟩)

end Words

variable {μ : Ω → K}

/-- **Binary digits.** The vector `(1, …, 1)` of length less than `2 ^ N`, a unit tensor with one
leg, is simulated by the vector `(1, 2, 4, …, 2 ^ (N - 1))`. -/
theorem ghz_unit_le_two_pow {N : ℕ} (short : Fintype.card Ω < 2 ^ N) :
    ghz Ω ≤ classOf (⊥ : Partitions Unit (Fin N)) fun i => (2 ^ i.1 : K) := by
  rw [ghz]
  refine IsSimulatedBy.of_forall_exists_sum_eq fun F => ?_
  obtain ⟨digit, eq⟩ := finFunctionFinEquiv.surjective ⟨#F, (card_le_univ F).trans_lt short⟩
  have expansion : ∑ i, (digit i).1 * 2 ^ i.1 = #F := congrArg Fin.val eq
  refine ⟨univ.filter (digit · = 1), ?_⟩
  have term (d : Fin 2) (a : K) : (if d = 1 then a else 0) = d.1 * a := by fin_cases d <;> simp
  simp [sum_filter, term, ← expansion]

/-- **Vectors of ones.** The unit tensor with a single leg and the index set `Ω`, that is the vector
`(1, …, 1)` with one entry for each member of `Ω`, lies below the scalar `1`, whose class is `0`,
for `≼`, with the log bound `0`; so its value is at most one for every functional. -/
theorem ghz_unit_isAsympRestriction_scalar_one : ((ghz Ω : TensorClass K Unit), 0) ≼ {0} := by
  -- Its `k`-th power is a vector of `d ^ k` ones. Replace it by a vector of `d k + 1` integers.
  let d := Fintype.card Ω
  refine .of_polynomial (by simp) d fun k => ?_
  set e := log ((k + 1) ^ d : ℕ)
  have short : Fintype.card (Fin k → Ω) < 2 ^ (d * k + 1) := by
    grw [← Nat.pow_lt_pow_succ one_lt_two, pow_mul, ← d.lt_two_pow_self, Fintype.card_pi_const]
  have few : Fintype.card (Fin (d * k + 1)) ≤ exp e := by
    grw [← le_exp_log]
    simpa [add_comm] using one_add_mul_le_pow (a := (k : ℝ)) (by linarith) d
  have integral (i : Fin (d * k + 1)) : abv K (2 ^ i.1) ≤ exp (0 + e) :=
    le_trans (mod_cast abv_intCast_le_one (K := K) (2 ^ i.1)) (one_le_exp (by positivity))
  rw [Set.nsmul_singleton, nsmul_zero, Prod.smul_mk, nsmul_ghz, nsmul_zero]
  exact (ImagesInHull.singleton_zero_of_card_le few integral).mono_left (ghz_unit_le_two_pow short)

/-- **Vectors.** Let the tensor `(κ, μ)` have weights `μ` of absolute value at most `exp ρ`. Send
all points to one point `w` (`κ.push`): this point knows what any point knew in `κ`, and the tensor
becomes a vector, with its one leg at `w`. Then this vector over `exp ρ` lies below the scalar `1`,
whose class is `0`, for `≼`; so its value is at most `exp ρ` for every functional. -/
theorem single_isAsympRestriction_scalar_one [κ.HasFiniteSupport] {ρ : ℝ}
    (small : ∀ s, abv K (μ s) ≤ exp ρ) (w : W) : (classOf (κ.push fun _ => w) μ, ρ) ≼ {0} := by
  -- The vector is a sum of multiples of basis vectors, which have the log bound `ρ`. The unit
  -- tensor with one leg lies below `1`.
  classical
  let κ' := κ.push fun _ => ()
  let term (s) := classOf κ' (Pi.single s (μ s))
  have entry (s) : (term s, ρ) ≼ {0} :=
    isAsympRestriction_mono (scalar_isAsympRestriction (small s)) (IsSimulatedBy.single ..) le_rfl
  have labelled (s) : (term s + ghz Ω, ρ) ≼ {0} := by
    simpa using (entry s).add (ghz_unit_isAsympRestriction_scalar_one (Ω := Ω))
  have vector : (classOf κ' μ, ρ) ≼ {0} := by
    rw [← univ_sum_single μ]
    exact (classOf_sum_isAsympRestriction ρ).trans (Set.forall_mem_range.2 labelled)
  simpa [κ', push_classOf_eq] using! isAsympRestriction_push (ρ := fun _ => w)
    (C := {0}) vector (by simp)

/-- For each class `a` there is `ρ` such that `a / exp ρ`, with all its legs merged into one leg
at the point `w`, lies below the scalar `1`, whose class is `0`, for `≼`. -/
theorem TensorClass.exists_push_const_rel_scalar_one (a : TensorClass K V) (w : W) :
    ∃ ρ, (push (fun _ => w) a, ρ) ≼ {0} := by
  -- The entries have a bound `b`.
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨b, bound⟩ := Finite.exists_le fun s => (abv K (T.weight s) : ℝ)
  exact ⟨log b, single_isAsympRestriction_scalar_one (fun s => (bound s).trans (le_exp_log b)) w⟩

/-- Over the ring of integers of a number field, with its trivial absolute value, a class with all
its legs merged into one lies below the scalar `1`, whose class is `0`, for `≼`. -/
theorem TensorClass.push_const_isAsympRestriction_scalar_one {K : Type} [Field K] [NumberField K]
    (a : TensorClass (𝓞 K) V) (w : W) : (push (fun _ => w) a, 0) ≼ {0} := by
  classical
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  exact single_isAsympRestriction_scalar_one
    (fun _ => by simpa using! Valuation.one_apply_le_one _) w

end Tensor

end

/- Original module New.Seed.Tensor.Functional -/
@[expose] public section

/-!
# Functionals on tensors with legs at points of a set

This file defines functionals and states the theorem of step 1 (Seed), `HasNonTreeFunctional` (at
the end), which `New.Seed.Main` proves and from which step 2 starts. The folder `Tensor` rests on
`Lib.AsymptoticSpectrum.Tensor` (tensors, images, classes, mass). `Hull` (with the glossary) and
`AsymptoticRestriction` define the relation `≼`, `Sums` gives its first instances, and `Duality`
has the main theorem, a duality between `≼` and functionals.

Let `K` be a ring with a non-archimedean absolute value and a seminorm (`ValuedSeminormedRing`):
for `K = ℤ` the first is trivial, and the second, the usual absolute value, measures coefficients of
linear forms. A tensor `(κ, μ)` with legs at points of a set `P` is given by weights `μ` on finitely
many samples and a partition `κ p` of these for each point. The parts index the leg, and the entry
at a choice of parts is the sum of `μ` over their intersection; the identity matrix has one sample
of weight `1` for each row, known to both points. The *class* `classOf κ μ` forgets the names of the
samples. On classes `+` is the Kronecker product, so that `log F` below is additive, `0` is the
scalar `1`, and `a ≤ b` says that after any merging of legs all *images* of `a` under 0-1 matrices
are images of `b`.

A `Functional` `F ≥ 0` on classes has `F (a + b) = F a * F b`, `F 0 = 1`, and is *asymptotically
monotone*: monotone for asymptotic restriction `≼`, like the rank of a matrix. Let `B` be a set of
pairs `(b, y)` of a class and a real number. For `K = ℤ`, `(a, x) ≼ B` says: each image `S` of the
power `aᵏ` has `exp o(k)` images `R` of products of `k` members of `B` such that an integral linear
form of size `exp O(k)` vanishes on `S` if it vanishes on the `R` whose `y` have a sum at most
`k x + o(k)`; of larger forms less is asked (`AsymptoticRestriction`). Monotone means that
`F b ≤ exp y` for all `(b, y) ∈ B` gives `F a ≤ exp x`; so `a ≤ b` gives `F a ≤ F b`. A tensor `T`
on another set `V` is placed by a map `y : V → P` (`push y`), and then has the value `F.comap y T`.

The rules: a scalar has at most its absolute value as value (`apply_scalar_le`), and the unit (GHZ)
tensor with `m` indices has `m ^ ghzRate y` (`comap_ghz`). For two legs this rate is a pseudometric
`d` on `P`, the *wire metric* (`dist_triangle`), for which `log F` is Lipschitz in `y`
(`exists_le_mul_exp_sum_dist`). The value of an entrywise sum of `N` tensors is at most the largest
value of a term times `N ^ ghzRate y` (`apply_sum_le`).

Reference: Strassen, The asymptotic spectrum of tensors, 1988; Wigderson, Zuiddam, Asymptotic
spectra: theory, applications and extensions, draft Oct 2023, §3.4; wire metric: Claude, VP≠VNP over
every field, Nov 2026.
-/

open Finset Real NumberField

namespace Tensor

section IsAsympMonotone

variable {K : Type} [ValuedSeminormedRing K] {P : Type} {g : TensorClass K P → ℝ}

variable (g) in
/-- The function `g ≥ 0` of classes is *asymptotically monotone*, that is, monotone for the relation
`≼`, read as an implication between bounds: if `(a, x) ≼ B` and `g b ≤ exp y` for all `(b, y) ∈ B`,
then `g a ≤ exp x`. For example, `wire p r ≤ wire p q + wire q r` gives
`g (wire p r) ≤ g (wire p q + wire q r)` (`IsAsympMonotone.monotone`). -/
structure IsAsympMonotone : Prop where
  nonneg (a) : 0 ≤ g a
  le_exp : ∀ {p B}, p ≼ B → (∀ q ∈ B, g q.1 ≤ exp q.2) → g p.1 ≤ exp p.2

/-- All bounds may be multiplied by the same `t ≥ 0`, as all log bounds may be raised alike. -/
theorem IsAsympMonotone.le_mul_exp (h : IsAsympMonotone g) {p B} (rel : p ≼ B) {t} (ht : 0 ≤ t)
    (le : ∀ q ∈ B, g q.1 ≤ t * exp q.2) : g p.1 ≤ t * exp p.2 := by
  refine le_mul_exp_of_forall_lt_exp ht fun x lt => ?_
  have raised (q) (hq : q ∈ B) : g q.1 ≤ exp (q.2 + x) := by grw [le q hq, lt, exp_add, mul_comm]
  simpa using h.le_exp (rel.add_right (0, x)) (Set.forall_mem_image.2 (by simpa using raised))

theorem IsAsympMonotone.monotone (h : IsAsympMonotone g) : Monotone g := fun a b le => by
  simpa using h.le_mul_exp (isAsympRestriction_of_le (p := (a, 0)) (q := (b, 0)) le le_rfl)
    (h.nonneg b)

/-- It suffices to test the relations `p ≼ B` with `B` finite and with strict bounds on `B`. -/
theorem IsAsympMonotone.of_lt (nonneg : ∀ a, 0 ≤ g a) (h : ∀ p B, B.Finite → p ≼ B →
    (∀ q ∈ B, g q.1 < exp q.2) → g p.1 ≤ exp p.2) : IsAsympMonotone g := by
  -- Raise all log bounds a little.
  refine ⟨nonneg, fun {p B} rel le => le_of_forall_lt_exp (exp_nonneg _) fun x lt => ?_⟩
  obtain ⟨B', subset, finite, rel⟩ := (rel.add_right (0, x - p.2)).exists_finite
  have strict : ∀ q ∈ (· + (0, x - p.2)) '' B, g q.1 < exp q.2 :=
    Set.forall_mem_image.2 fun q hq => by simpa using (le q hq).trans_lt (by simpa using lt)
  simpa using h _ B' finite rel fun q hq => strict q (subset hq)

/-- Pointwise limits of asymptotically monotone functions are asymptotically monotone. -/
theorem isClosed_setOf_isAsympMonotone :
    IsClosed {g : TensorClass K P → ℝ | IsAsympMonotone g} := by
  -- Finitely many strict bounds for the limit `f` hold eventually along the filter.
  refine isClosed_iff_forall_filter.2 fun f l _ mem limit => ?_
  have obey : ∀ᶠ g in l, IsAsympMonotone g := Filter.le_principal_iff.1 mem
  have value (a) : Filter.Tendsto (· a) l (nhds (f a)) := tendsto_pi_nhds.1 limit a
  refine .of_lt (fun a => ge_of_tendsto (value a) (obey.mono (fun _ h => h.nonneg a)))
    fun p B finite rel lt => le_of_tendsto (value p.1) ?_
  filter_upwards [obey, finite.eventually_all.2 fun q hq =>
    (value q.1).eventually_le_const (lt q hq)] with g hg le using hg.le_exp rel le

end IsAsympMonotone

/-- A functional is a real function `F ≥ 0` of classes of tensors over `K` with legs at points of
`P`, a size like the rank of a matrix. It is multiplicative under Kronecker products, that is,
`F (a + b) = F a * F b` and `F 0 = 1`. It does not increase when 0-1 matrices are applied
to the legs (`≤`), nor under the asymptotic form `≼` of this (`IsAsympMonotone`). Little is lost by
0-1 matrices: the `k`-th Kronecker power of any matrix has only polynomially many different entries,
so it is a sum of polynomially many multiples of 0-1 matrices. Hence `F` does not increase under
matrices with entries of absolute value `abv` at most one either, over `ℤ` all integer matrices;
this remark is not stated in Lean. A functional imitates the points of Strassen's asymptotic
spectrum, which are also additive under direct sums; here `apply_sum_le` takes the place of this.

Examples, which the proof does not use and which are not formalised. The function that is `1` on
nonzero tensors over `ℤ` and `0` on zero tensors is a functional, with all distances `0`. Let `P`
have two points, which divide the legs into rows and columns. Over a field with the trivial absolute
value and seminorm zero the rank is a functional. Over `ℤ` the rank over `ℚ` is one too, although
only small forms are tested. For if `rank S = ρ > exp x`, the `R` allowed for `Sᵏ` have entries
`exp O(k)` and ranks of sum exponentially less than `ρ ^ k`. So by Siegel's lemma they kill a vector
`v ≠ 0` with entries `0`, `±1` on `ρ ^ k` independent columns of `Sᵏ`, and a coordinate of `M ↦ M v`
is a small form that does not vanish on `Sᵏ`. These examples and their powers give tree metrics. The
functionals of the proof come from duality (`Duality`). -/
structure Functional (K P : Type) [ValuedSeminormedRing K]
    extends AddChar (TensorClass K P) ℝ where
  /-- The values are nonnegative, and if `(a, x) ≼ B`, the bounds `F b ≤ exp y` for `(b, y) ∈ B`
  imply `F a ≤ exp x`. -/
  isAsympMonotone' : IsAsympMonotone toAddChar

namespace Functional

open TensorClass Partitions

variable {K : Type} [ValuedSeminormedRing K] {P Q V Ω : Type} [Fintype V]
  [Fintype Ω] (F : Functional K P)

instance : FunLike (Functional K P) (TensorClass K P) ℝ where
  coe F := F.toAddChar
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by simpa using h

/-- The class `0` is that of the scalar `1`. -/
@[simp] theorem apply_zero : F 0 = 1 := F.map_zero_eq_one

/-- Functionals are multiplicative under the Kronecker product, which is written `+`. -/
@[simp] theorem apply_add (a b) : F (a + b) = F a * F b := F.map_add_eq_mul a b

@[simp] theorem apply_nsmul (n : ℕ) (a) : F (n • a) = F a ^ n := F.map_nsmul_eq_pow n a

/-- The value of a Kronecker product of several classes. For entrywise sums see `apply_sum_le`. -/
@[simp] theorem apply_sum {ι : Type} (s : Finset ι) (a : ι → TensorClass K P) :
    F (∑ i ∈ s, a i) = ∏ i ∈ s, F (a i) := map_prod F.toMonoidHom ..

theorem isAsympMonotone : IsAsympMonotone F := F.isAsympMonotone'

@[bound, simp] theorem nonneg (a) : 0 ≤ F a := F.isAsympMonotone.nonneg a

/-- If `a`, with the log bound zero, lies below the scalar `1` for `≼`, then `F a ≤ 1`. -/
theorem le_one_of_rel {a} (rel : (a, 0) ≼ {0}) : F a ≤ 1 := by
  simpa using F.isAsympMonotone.le_exp rel

/-- The pull-back of `F` along a map `f` of sets of points: a leg at `q` is placed at `f q`, and
legs at the same point are merged. -/
def comap (f : Q → P) : Functional K Q where
  __ := F.compAddMonoidHom (push f)
  isAsympMonotone'.nonneg _ := F.nonneg _
  isAsympMonotone'.le_exp rel le :=
    (F.isAsympMonotone.le_exp
      (isAsympRestriction_push (C := {q | F q.1 ≤ exp q.2}) rel le) fun _ => id :)

@[simp] theorem apply_push_eq_comap (f : Q → P) (a) : F (push f a) = F.comap f a := rfl

@[simp] theorem comap_id : F.comap id = F := DFunLike.ext _ _ fun a => congrArg F (push_id a)

@[simp] theorem comap_id' : F.comap (fun p => p) = F := F.comap_id

@[simp] theorem comap_comap {V : Type} (f : Q → P) (y : V → Q) :
    (F.comap f).comap y = F.comap (f ∘ y) :=
  DFunLike.ext _ _ fun a => congrArg F (push_push y f a)

/-- The GHZ rate of the points `y v`: the logarithm to the base two of the value of the unit tensor
with two indices and legs at `y`. With `m` indices the value is `m` to this power (`comap_ghz`). -/
noncomputable def ghzRate (y : V → P) : ℝ := logb 2 (F.comap y (ghz Bool))

/-- The wire metric: the GHZ rate of two points. An `m × m` identity matrix with legs at `p` and `q`
(a *wire*, `TensorClass.wire`) has the value `m ^ dist p q`. It is a pseudometric on `P`. For the
rank on two points their distance is `1`. -/
noncomputable def dist (p q : P) : ℝ := F.ghzRate ![p, q]

/-- The wire metric of a pull-back is the pull-back of the wire metric. -/
@[simp] theorem dist_comap (f : Q → P) (p q : Q) : (F.comap f).dist p q = F.dist (f p) (f q) :=
  congrArg (fun a => logb 2 (F a)) (push_wire f p q)

/-! ### Scalars -/

/-- The value of a scalar is at most its absolute value. -/
theorem apply_scalar_le (γ : K) : F (scalar γ) ≤ abv K γ :=
  le_of_forall_lt_exp
    (by simp) fun _ lt => (F.isAsympMonotone.le_exp (scalar_isAsympRestriction lt.le) (by simp) :)

/-! ### GHZ tensors -/

theorem one_le_apply_ghz [Finite P] [Nonempty P] (A : Type) [Fintype A] [Nonempty A] :
    1 ≤ F (ghz A) := by
  simpa [ghz] using F.isAsympMonotone.monotone (ghz_mono (A := Unit) (B := A) Fintype.card_pos)

theorem apply_ghz_pos [Finite P] [Nonempty P] (A : Type) [Fintype A] [Nonempty A] :
    0 < F (ghz A) := one_pos.trans_le (F.one_le_apply_ghz A)

variable [Nonempty V]

theorem ghzRate_nonneg (y : V → P) : 0 ≤ F.ghzRate y :=
  logb_nonneg one_lt_two (one_le_apply_ghz ..)

/-- The GHZ tensor with indices in `A` has the value `#A ^ ghzRate y`. -/
theorem comap_ghz (A : Type) [Fintype A] [Nonempty A] (y : V → P) :
    F.comap y (ghz A) = exp (F.ghzRate y * log (Fintype.card A)) := by
  -- Powers of the values compare as the powers of the numbers of indices.
  let f (A : Type) [Fintype A] := F.comap y (ghz A)
  have powers {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (k j : ℕ)
      (h : Fintype.card A ^ k ≤ Fintype.card B ^ j) : k * log (f A) ≤ j * log (f B) := by
    simpa [f, ← nsmul_ghz] using log_le_log (apply_ghz_pos ..)
      ((F.comap y).isAsympMonotone.monotone (ghz_mono (A := Fin k → A) (B := Fin j → B) (by simpa)))
  -- So the logarithms of the values for `A` and `Bool` are in the ratio `log #A : log 2`.
  have ratio : log (f A) * log 2 = log (f Bool) * log (Fintype.card A) :=
    mul_log_eq_mul_log_of_pow_le_pow Fintype.card_pos one_lt_two
      (powers (A := A) (B := Bool)) (powers (A := Bool) (B := A))
  calc f A = exp (log (f A)) := (exp_log (apply_ghz_pos _ A)).symm
    _ = exp (log (f Bool) / log 2 * log (Fintype.card A)) := by
      rw [div_mul_eq_mul_div, ← ratio, mul_div_cancel_right₀ _ (by positivity)]

/-- The GHZ rate is monotone in the set of points at which the legs lie. -/
theorem ghzRate_mono {V' : Type} [Fintype V'] {y : V → P} {y' : V' → P}
    (h : Set.range y ⊆ Set.range y') : F.ghzRate y ≤ F.ghzRate y' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp h
  refine logb_le_logb_of_le one_lt_two (apply_ghz_pos ..) ?_
  simpa using (F.comap y').isAsympMonotone.monotone (push_ghz_le (A := Bool) f)

/-- A wire, the identity matrix on `A` between two points, has the value `#A ^ dist p q`. -/
@[simp] theorem apply_wire (A : Type) [Fintype A] [Nonempty A] (p q : P) :
    F (wire K p q A) = exp (F.dist p q * log (Fintype.card A)) :=
  F.comap_ghz A ![p, q]

/-! ### The wire metric -/

theorem dist_nonneg (p q : P) : 0 ≤ F.dist p q := F.ghzRate_nonneg _

/-- A point has wire distance 0 from itself. -/
@[simp] theorem dist_self (p : P) : F.dist p p = 0 := by
  -- With both legs at one point, the wire is a vector of ones.
  have merged : ![p, p] = fun _ => p := by simp [funext_iff]
  have vector : F (wire K p p) ≤ 1 := by
    rw [wire, merged]
    exact F.le_one_of_rel (single_isAsympRestriction_scalar_one (by simp) p)
  exact (F.dist_nonneg p p).antisymm' (logb_nonpos one_lt_two (nonneg ..) vector)

theorem dist_comm (p q : P) : F.dist p q = F.dist q p :=
  congrArg (fun a => logb 2 (F a)) (wire_comm p q)

/-- The wire metric satisfies the triangle inequality. -/
theorem dist_triangle (p q r : P) : F.dist p r ≤ F.dist p q + F.dist q r := by
  simpa [← exp_add, ← add_mul, log_pos] using F.isAsympMonotone.monotone (wire_le_add_wire K p q r)

/-- The Gromov product `(a | b)_o` of `a` and `b` at `o` for the wire metric: half the length of the
detour through `o` on the way from `a` to `b`. In a tree it is the distance from `o` to the branch
point of `o`, `a` and `b`. -/
noncomputable def gromovProduct (o a b : P) : ℝ := (F.dist o a + F.dist o b - F.dist a b) / 2

theorem gromovProduct_nonneg (o a b : P) : 0 ≤ F.gromovProduct o a b := by
  rw [gromovProduct]
  linarith [F.dist_triangle a o b, F.dist_comm o a]

variable (P) in
/-- The logarithm of a functional is Lipschitz in the positions of the legs: for each class there
are finitely many legs `v ∈ Q` and `c ≥ 0` such that moving the legs from `y` to `y'` raises it by
at most the sum of the `c * dist (y v) (y' v)`, whatever the functional. -/
theorem exists_le_mul_exp_sum_dist {V : Type} (a : TensorClass K V) :
    ∃ Q : Finset V, ∃ c ≥ 0, ∀ (F : Functional K P) y y',
      F.comap y' a ≤ F.comap y a * exp (∑ v : Q, c * F.dist (y v) (y' v)) := by
  obtain ⟨Q, n, moved⟩ := a.exists_push_le_push_add_sum_wire
  refine ⟨Q, n * log 2, by positivity, fun F y y' => ?_⟩
  simpa [exp_sum, exp_nat_mul, mul_assoc, mul_comm (log 2)] using
    F.isAsympMonotone.monotone (moved y y')

/-- Metric betweenness at the fraction `r`: the point `c` divides the wire distance from `p` to `q`
in the ratio `r : 1 - r`, as a point on a geodesic does. Step 2 reads convexity of
functionals along such points. -/
@[mk_iff] structure IsBetween (r : ℝ) (p c q : P) : Prop where
  /-- The distance from `p` to `c` is the fraction `r` of the whole. -/
  left : F.dist p c = r * F.dist p q
  /-- The distance from `c` to `q` is the remaining fraction. -/
  right : F.dist c q = (1 - r) * F.dist p q

/-! ### Sums -/

/-- **Value of a sum.** Let the tensors `(κ, μ i)` for `i ∈ s` have the same partitions and their
legs at `y`. If each has the value at most `b ≥ 0`, their entrywise sum has the value at most
`b * exp (ghzRate y * log #s)`. For `s ≠ ∅` the second factor is the value of the unit (GHZ) tensor
with `#s` indices and legs at `y`. -/
theorem apply_sum_le {ι : Type} (y : V → P) (s : Finset ι) {κ : Partitions V Ω} {μ : ι → Ω → K}
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ s, F.comap y (classOf κ (μ i)) ≤ b) :
    F.comap y (classOf κ (∑ i ∈ s, μ i)) ≤ b * exp (F.ghzRate y * log #s) := by
  -- The sum lies below its terms, each times a unit tensor.
  set x := F.ghzRate y * log #s
  have rel : (classOf κ (∑ i : s, μ i), x) ≼ Set.range fun i : s => (classOf κ (μ i) + ghz s, x) :=
    classOf_sum_isAsympRestriction x
  have labelled (i : s) : F.comap y (classOf κ (μ i) + ghz s) ≤ b * exp x := by
    have : Nonempty s := ⟨i⟩
    simpa [x, comap_ghz, exp_pos] using h i i.2
  rw [← sum_coe_sort]
  exact ((F.comap y).isAsympMonotone.le_mul_exp rel hb (Set.forall_mem_range.2 labelled) :)

/-! ### Rings of integers

Over the integers of a number field the absolute value is trivial, so the positive powers `F ^ c` of
a functional are functionals (`scale`). -/

section Integers

variable {K : Type} [Field K] [NumberField K] (F : Functional (𝓞 K) P)

/-- The functional `a ↦ F a ^ c` for `c > 0`, over the integers `𝓞 K` of a number field. There the
absolute value is trivial, so `≼` persists when all log bounds are divided by `c`. Over a ring with
a unit `γ` of absolute value `≠ 1` this fails: `apply_scalar_le` for `γ` and `γ⁻¹` gives the scalar
`γ` the value `|γ|` under every functional. -/
noncomputable def scale {c : ℝ} (hc : 0 < c) : Functional (𝓞 K) P where
  toFun a := F a ^ c
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [mul_rpow]
  isAsympMonotone'.nonneg a := rpow_nonneg (F.nonneg a) c
  isAsympMonotone'.le_exp rel := by
    -- Divide all log bounds by `c`.
    have root (a x) : F a ≤ exp (c⁻¹ * x) ↔ F a ^ c ≤ exp x := by
      rw [mul_comm, exp_mul, le_rpow_inv_iff_of_pos (F.nonneg a) (exp_nonneg x) hc]
    simpa [root, -Prod.forall, -Prod.exists] using
      F.isAsympMonotone.le_exp (rel.scale (inv_pos.2 hc).le (by simp))

variable {c : ℝ} (hc : 0 < c)

@[simp] theorem scale_apply (a : TensorClass (𝓞 K) P) : F.scale hc a = F a ^ c := rfl

@[simp] theorem comap_scale (f : Q → P) : (F.scale hc).comap f = (F.comap f).scale hc := rfl

@[simp] theorem dist_scale (p q : P) : (F.scale hc).dist p q = c * F.dist p q := by
  simp [dist, ghzRate, logb_rpow_eq_mul_logb_of_pos, apply_ghz_pos]

end Integers

end Functional

/-- **The statement of step 1.** Some functional over `𝓞 K` on four points has a wire metric that
violates the four-point condition of tree metrics: `d(0,2) + d(1,3)` exceeds both `d(0,1) + d(2,3)`
and `d(0,3) + d(1,2)`. The condition says that the largest of these three sums occurs twice. Four
points of any functional that break it can be numbered so that the first sum is the largest
(`comap`); hence the negation says that all wire metrics satisfy the condition. `New.Seed.Main`
proves the statement for every number field. Step 2 magnifies such a metric to a normed plane, which
no tree contains. Its norm has `ν (t, 1) = 1 + t² + o(t²)`, and the term `t²` becomes the exponent
of the Gaussians of step 3.

The rank across a cut of the points gives the distance `1` across the cut and `0` otherwise, a tree
with one edge. The product of the ranks across the cuts
`{0, 1} | {2, 3}` and `{0, 3} | {1, 2}` of a square would have sides `1` and diagonals `2`, but it
is not a functional. Take `m × m` identity matrices on the sides `0 1` and `1 2`, with basis vectors
at the remaining legs. Their ranks across the two cuts are `1, m` and `m, 1`, with the product `m`.
Their entrywise sum has both ranks at least `m - 1`, and `(m - 1) ^ 2` is more than the bound `4 m`
of `apply_sum_le` if `m ≥ 6`. -/
def HasNonTreeFunctional (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : Functional (𝓞 K) (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3

end Tensor

end

/- Original module New.Seed.Tensor.Duality -/
@[expose] public section

/-!
# Implied bounds and duality for functionals on tensors

This file proves the main theorem of the folder `Tensor` of step 1 (Seed), a duality of Hahn–Banach
type as in Strassen's theory of asymptotic spectra. Step 1 uses it to turn an inequality that holds
for all functionals into a relation `≼` between tensors (`Uncrossing.ThinCycles`), and step 2 to
build functionals below prescribed bounds (`New.Model.Geodesic`).

`K` is a ring with a non-archimedean absolute value and a seminorm (`ValuedSeminormedRing`), and
`TensorClass K P` is the monoid of tensors with legs at points of `P`; `+` is the Kronecker product,
and `push ρ` moves the leg at `v` to `ρ v`. A pair `(a, x)` of a class and a real number, its log
bound, stands for the bound `F a ≤ exp x` on a functional `F`. A monoid `U` of such pairs, the
*given bounds*, *implies the bound* `x` for `a` if `(a, x) ≼ U`; then `F a ≤ exp x` for every `F`
that obeys the given bounds. For example, given bounds `x` and `y` for the wires from `p` to `q` and
from `q` to `r` imply the bound `x + y` for the wire from `p` to `r`.

Main result, **duality** (`rel_of_forall_lt`): if `F a < exp x` for all functionals `F` that obey
the given bounds, then `U` implies the bound `x` for `a`, provided that it implies some bound for
every class; for this, given bounds for the 2×2 identity matrices (wires) from one point to all
points suffice (`exists_rel_of_wire_le`). In step 1, `U` is generated by the bound `1` for each pair
of opposite sides of a square of wires, and `a` is the pair of diagonals. A sharper form tests only
the `F` that meet a monoid `D` of given bounds with equality, and yields the bound `x + z` for
`a + e` with some `(e, z) ∈ D` (`exists_add_rel_of_forall_lt`); another
extends a functional to more points or more scalars (`Functional.exists_comp_eq`). The proof is that
of the Hahn–Banach theorem by minimal sublinear functions. The infimum of the `exp x` over the
implied bounds `x` is submultiplicative and asymptotically monotone, that is, monotone for `≼`
(`IsSubfunctional`). So is the translate `inf_n c (a dⁿ) / (c d)ⁿ` of such a function `c` with
`c d > 0`, which lies below `c`. Among those that keep a given positive lower bound at one class, a
minimal one, which exists by compactness, equals its translates, so it is multiplicative.

Reference: Fritz, Abstract Vergleichsstellensätze for preordered semifields and semirings I, arXiv
2003.13835, Thms 7.15 and 7.17; Strassen, The asymptotic spectrum of tensors, 1988; Wigderson,
Zuiddam, Asymptotic spectra: theory, applications and extensions, draft Oct 2023, Thm 3.22, Cor.
3.23, Thm 4.16.
-/

open Finset Real Filter

namespace Tensor

open TensorClass

variable {K P V : Type} [ValuedSeminormedRing K]
  {U D : AddSubmonoid (TensorClass K P × ℝ)} {a : TensorClass K P} {p : TensorClass K P × ℝ}

/-- The bounds that `F` obeys, as a monoid: the pairs `(a, x)` with `F a ≤ exp x`. So
`U ≤ F.logBounds` says that `F` obeys the given bounds `U`. -/
def Functional.logBounds (F : Functional K P) : AddSubmonoid (TensorClass K P × ℝ) where
  carrier := {q | F q.1 ≤ exp q.2}
  zero_mem' := by simp
  add_mem' hp hq := by simpa [exp_add] using mul_le_mul hp hq (F.nonneg _) (exp_nonneg _)

@[simp] theorem Functional.mem_logBounds {F : Functional K P} {q} :
    q ∈ F.logBounds ↔ F q.1 ≤ exp q.2 := .rfl

/-- Let each wire (2×2 identity matrix) from some point `o` to a point `p` be simulated (`≤`) by a
class of tensors for which `U` gives a bound. Then `U` implies a bound for every class, which
duality requires. -/
theorem exists_rel_of_wire_le (o : P) (wired : ∀ p, ∃ q ∈ U, wire K o p ≤ q.1)
    (a : TensorClass K P) : ∃ x, (a, x) ≼ U := by
  -- Move all legs along wires from `o`, where the tensor is a vector and has a bound. The
  -- product `u` of given bounds pays for the wires.
  choose q given wired using wired
  obtain ⟨Q, n, moved⟩ := a.exists_push_le_push_add_sum_wire
  obtain ⟨ρ, gathered⟩ := a.exists_push_const_rel_scalar_one o
  let u := ∑ v : Q, n • q v
  have mem : u ∈ U := sum_mem fun v _ => nsmul_mem (given v) n
  have total : (push (fun _ => o) a, ρ) + u ≼ U := (gathered.add_right u).mono (by simpa)
  have le : a ≤ push (fun _ => o) a + u.1 := calc
    a ≤ push (fun _ => o) a + ∑ v : Q, n • wire K o v := by simpa using moved (fun _ => o) id
    _ ≤ push (fun _ => o) a + ∑ v : Q, n • (q v).1 := by grw [wired]
    _ = _ := by simp [u, Prod.fst_sum]
  exact ⟨_, isAsympRestriction_mono total le le_rfl⟩

/-! ### Subfunctionals -/

open Topology

/-- The analogue of a sublinear function in the Hahn–Banach theorem: `c` is asymptotically monotone
and submultiplicative. Examples are functionals, and the infimum of the `exp x` over the bounds `x`
that a monoid implies, if it implies one for every class. -/
@[mk_iff] structure IsSubfunctional (c : TensorClass K P → ℝ) : Prop extends IsAsympMonotone c where
  apply_zero_le : c 0 ≤ 1
  add_le (a b) : c (a + b) ≤ c a * c b

/-- **The infimum of the implied bounds.** Let `U` imply some bound for every class. The infimum
`c a` of the `exp x` with `(a, x) ≼ U` is a subfunctional that obeys the bounds `U`, and each `x`
with `c a < exp x` is an implied bound for `a`. -/
theorem exists_isSubfunctional (finite : ∀ a : TensorClass K P, ∃ x, (a, x) ≼ U) :
    ∃ c, IsSubfunctional c ∧ (∀ p ∈ U, c p.1 ≤ exp p.2) ∧ ∀ p, c p.1 < exp p.2 → p ≼ U := by
  let c (a : TensorClass K P) := sInf (exp '' {x | (a, x) ≼ U})
  have nonneg (a) : 0 ≤ c a := sInf_nonneg (by simp [exp_nonneg])
  have c_le (p) (hp : p ≼ U) : c p.1 ≤ exp p.2 :=
    csInf_le ⟨0, by simp [lowerBounds, exp_nonneg]⟩ ⟨_, hp, rfl⟩
  have implied (p : TensorClass K P × ℝ) (lt : c p.1 < exp p.2) : p ≼ U := by
    obtain ⟨_, ⟨x, cost, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (.image _ (by exact finite _)) lt
    exact isAsympRestriction_mono cost le_rfl (exp_le_exp.1 lt.le)
  have obeys : IsAsympMonotone c := .of_lt nonneg fun p B _ rel lt =>
    c_le p (rel.trans fun q hq => implied q (lt q hq))
  have add_le (a b) : c (a + b) ≤ c a * c b := le_mul_of_forall_lt₀ fun x hx y hy => by
    obtain ⟨x, rfl⟩ := range_exp.ge ((nonneg a).trans_lt hx)
    obtain ⟨y, rfl⟩ := range_exp.ge ((nonneg b).trans_lt hy)
    have sum : (a, x) + (b, y) ≼ U :=
      ((implied (a, x) hx).add (implied (b, y) hy)).mono U.coe_add_self_eq.le
    simpa [exp_add] using c_le _ sum
  have below (p) (hp : p ∈ U) : c p.1 ≤ exp p.2 := c_le p (isAsympRestriction_of_mem hp)
  exact ⟨c, ⟨obeys, by simpa using below 0 (zero_mem U), add_le⟩, below, implied⟩

namespace IsSubfunctional

variable {c : TensorClass K P → ℝ} (h : IsSubfunctional c) {M : Type*} [AddCommMonoid M]
  {ι : M →+ TensorClass K P} {χ : AddChar M ℝ} {t : ℝ}
include h

/-- **Powers.** A subfunctional is supermultiplicative on the positive powers of one class, as `≼`
passes from a power to its root. With `add_le` it is therefore multiplicative on them. -/
theorem pow_succ_le (a) (n : ℕ) : c a ^ (n + 1) ≤ c ((n + 1) • a) := by
  refine le_of_forall_lt_exp (h.nonneg _) fun x lt => ?_
  obtain ⟨y, rfl⟩ := mul_left_surjective₀ n.cast_add_one_ne_zero x
  have rel : (a, y) ≼ {0, (n + 1) • (a, y)} := isAsympRestriction_zero_nsmul n.succ_pos
  have root : c a ≤ exp y := (h.le_exp rel (by simpa using ⟨h.apply_zero_le, lt.le⟩) :)
  grw [root, ← exp_nat_mul, n.cast_succ]
  exact h.nonneg a

/-- **Translation.** Let `c d ≤ t` with `t > 0`. The function `ψ a = inf_n c (a + n • d) / t ^ n` is
a subfunctional. It is the analogue of `inf_s (p (x + s d) - s p d)` for a sublinear function
`p`. -/
theorem exists_isGLB_add_nsmul {d} (pos : 0 < t) (le : c d ≤ t) : ∃ ψ, IsSubfunctional ψ ∧
    ∀ a, IsGLB (Set.range fun n : ℕ => c (a + n • d) / t ^ n) (ψ a) := by
  -- The functions `f n` are asymptotically monotone, as `n • d` is a common factor. They decrease
  -- to `ψ`.
  let f (n : ℕ) (a) := c (a + n • d) / t ^ n
  have obeys (n) : IsAsympMonotone (f n) := by
    refine ⟨fun _ => div_nonneg (h.nonneg _) (by positivity), fun rel le => ?_⟩
    simp only [f, div_le_iff₀' (pow_pos pos n)] at le ⊢
    simpa using h.le_mul_exp (rel.add_right (n • d, 0)) (by positivity)
      (Set.forall_mem_image.2 (by simpa using le))
  have antitone (a) : Antitone (f · a) := antitone_nat_of_succ_le fun n => by
    unfold f
    grw [succ_nsmul, ← add_assoc, h.add_le, le, pow_succ, mul_div_mul_right _ _ pos.ne']
    exact h.nonneg _
  let ψ (a) := ⨅ n, f n a
  have glb (a) : IsGLB (Set.range (f · a)) (ψ a) :=
    isGLB_ciInf ⟨0, by simp [lowerBounds, (obeys _).nonneg]⟩
  have limit (a) : Tendsto (f · a) atTop (𝓝 (ψ a)) := tendsto_atTop_isGLB (antitone a) (glb a)
  have product (a b n) : ψ (a + b) ≤ f n a * f n b := by
    grw [(glb _).1 ⟨n + n, rfl⟩]
    simp only [f]
    grw [add_nsmul, add_add_add_comm, h.add_le, pow_add, mul_div_mul_comm]
  exact ⟨ψ, ⟨isClosed_setOf_isAsympMonotone.mem_of_tendsto (tendsto_pi_nhds.2 limit)
    (.of_forall obeys),
    ((glb 0).1 ⟨0, by simp [f]⟩).trans h.apply_zero_le,
    fun a b => ge_of_tendsto' ((limit a).mul (limit b)) (product a b)⟩, glb⟩

/-- An extension theorem of Hahn–Banach type. Let `c` be a subfunctional, `ι` an additive map from a
commutative monoid `M` to the classes, and `χ` a real function on `M` with `χ 0 = 1` and
`χ (e + e') = χ e * χ e'`. Let `a` be a class and `t > 0`, with `c (ι e) ≤ χ e` and
`t * χ e ≤ c (a + ι e)` for all `e`. Then some functional `F ≤ c` has `F ∘ ι = χ` and `t ≤ F a`.
For `a = 0`, `t = 1` the two hypotheses say that `χ = c ∘ ι`. -/
theorem exists_functional (pos : 0 < t) (upper : ∀ e, c (ι e) ≤ χ e)
    (lower : ∀ e, t * χ e ≤ c (a + ι e)) :
    ∃ F : Functional K P, (∀ b, F b ≤ c b) ∧ (∀ e, F (ι e) = χ e) ∧ t ≤ F a := by
  -- The subfunctionals below `c` with these lower bounds form a compact set. Let `φ` be minimal.
  have closed : IsClosed {φ | IsSubfunctional φ ∧ ∀ e, t * χ e ≤ φ (a + ι e)} := by
    simp only [isSubfunctional_iff, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_setOf_isAsympMonotone.inter (.inter ?_ ?_)).inter ?_ <;>
      repeat refine isClosed_iInter fun _ => ?_
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨φ, le, minimal⟩ := ((isCompact_Icc (a := 0)).inter_right closed).exists_le_minimal
    (x := c) ⟨⟨h.nonneg, le_rfl⟩, h, lower⟩
  obtain ⟨-, sub, lower⟩ := minimal.prop
  -- If the translate `ψ ≤ φ` by a class `d` keeps the lower bounds, it is `φ` itself.
  have factor {d r} (small : φ d ≤ r)
      (keeps : ∀ e (n : ℕ), t * χ e * r ^ n ≤ φ (a + ι e + n • d)) (b) :
      φ b * r ≤ φ (b + d) := by
    obtain rfl | pos := ((sub.nonneg d).trans small).eq_or_lt
    · simp [sub.nonneg]
    obtain ⟨ψ, hψ, glb⟩ := sub.exists_isGLB_add_nsmul pos small
    have lowered : ψ ≤ φ := fun b => (glb b).1 ⟨0, by simp⟩
    have kept (e) : t * χ e ≤ ψ (a + ι e) :=
      (glb _).2 (by simpa [lowerBounds, le_div_iff₀, pos] using keeps e)
    have same : φ ≤ ψ := minimal.le_of_le ⟨⟨hψ.nonneg, lowered.trans le⟩, hψ, kept⟩ lowered
    simpa [le_div_iff₀ pos] using (same b).trans ((glb b).1 ⟨1, rfl⟩)
  -- This applies to `d = ι e`, as `χ` is multiplicative.
  have pins (e) : ∀ b, φ b * χ e ≤ φ (b + ι e) := factor ((le _).trans (upper e)) fun e' n =>
    calc _ = t * χ (e' + n • e) := by rw [χ.map_add_eq_mul, χ.map_nsmul_eq_pow, mul_assoc]
      _ ≤ _ := by simpa only [map_add, map_nsmul, add_assoc] using lower (e' + n • e)
  -- So it applies to each `d` whose powers multiply the value at `a` as they should.
  have large : t ≤ φ a := by simpa using lower 0
  have step (d) (powers : ∀ n : ℕ, φ d ^ n * φ a ≤ φ (n • d + a)) :
      ∀ b, φ b * φ d ≤ φ (b + d) := factor le_rfl fun e n =>
    have χ_nonneg : 0 ≤ χ e := (h.nonneg _).trans (upper e)
    calc _ = φ d ^ n * t * χ e := by ring
      _ ≤ φ d ^ n * φ a * χ e := by gcongr; exact pow_nonneg (sub.nonneg d) n
      _ ≤ φ (n • d + a + ι e) := by grw [powers, pins]
      _ = _ := by rw [add_rotate]
  -- Take first `d = a`, and then any `d`.
  have self : ∀ b, φ b * φ a ≤ φ (b + a) :=
    step a (by simpa only [succ_nsmul, pow_succ] using sub.pow_succ_le a)
  have all (d) : ∀ b, φ b * φ d ≤ φ (b + d) := step d fun
    | 0 => by simp
    | n + 1 => (mul_le_mul_of_nonneg_right (sub.pow_succ_le d n) (sub.nonneg a)).trans (self _)
  have one : φ 0 = 1 :=
    sub.apply_zero_le.antisymm (by simpa [pos.trans_le large] using sub.add_le a 0)
  have value (e) : φ (ι e) = χ e :=
    ((le _).trans (upper e)).antisymm (by simpa [one] using pins e 0)
  exact ⟨⟨⟨φ, one, fun b d => (sub.add_le b d).antisymm (all d b)⟩, sub.toIsAsympMonotone⟩, le,
    value, large⟩

end IsSubfunctional

/-! ### Duality

From here on every theorem assumes that `U` implies some bound for each class (`finite`: the
infimum of the implied bounds is finite). -/

variable (finite : ∀ a : TensorClass K P, ∃ x, (a, x) ≼ U)
include finite

/-- **Duality with equations.** Let `U` imply some bound for every class, and let `D` be a monoid of
given bounds. Let `F a < exp x` for all functionals `F` that obey the bounds `U`, with equality on
`D`. Then `U` implies the bound `x + z` for `a + e`, for some `(e, z) ∈ D`. Here `p = (a, x)`. -/
theorem exists_add_rel_of_forall_lt (given : D ≤ U) (h : ∀ F : Functional K P,
    U ≤ F.logBounds → (∀ e ∈ D, F e.1 = exp e.2) → F p.1 < exp p.2) : ∃ e ∈ D, p + e ≼ U := by
  -- Otherwise the infimum `c` of the implied bounds has `c (a + e) ≥ exp (x + z)` on `D`.
  obtain ⟨c, sub, below, implied⟩ := exists_isSubfunctional finite
  by_contra! none
  let χ : AddChar D ℝ := ⟨fun e => exp e.1.2, exp_zero, fun _ _ => exp_add ..⟩
  have lower (e : D) : exp p.2 * χ e ≤ c (p + e).1 :=
    calc _ = exp (p + e).2 := (exp_add ..).symm
      _ ≤ _ := le_of_not_gt fun lt => none e e.2 (implied _ lt)
  -- So below `c` lies a functional with equality on `D` and too large a value at `a`.
  obtain ⟨F, le, eq, large : exp p.2 ≤ F p.1⟩ := sub.exists_functional
    (ι := .comp (.fst ..) D.subtype) (exp_pos _) (fun e => below e (given e.2)) lower
  have obeys : U ≤ F.logBounds := fun q hq => (le _).trans (below q hq)
  exact large.not_gt (h F obeys (eq ⟨·, ·⟩))

/-- **Duality.** Let `U` imply some bound for every class. If `F a < exp x` for all functionals `F`
that obey the bounds `U`, then `U` implies the bound `x` for `a`, where `p = (a, x)`. So the infimum
of the `exp x` over the implied bounds `x` for `a` is the supremum of the values `F a`. -/
theorem rel_of_forall_lt (h : ∀ F : Functional K P, U ≤ F.logBounds → F p.1 < exp p.2) : p ≼ U := by
  simpa using exists_add_rel_of_forall_lt finite bot_le fun F obeys _ => h F obeys

/-- **Extension of a functional** `F` along an additive map `ι` of tensor classes. In step 2, `ι`
adds points (`push f`, in `Geodesic.RandomPoint`); in step 3 it extends scalars
(`ProductFormula.LocalFunctional`). Let `U` imply some bound for every class (`finite`), contain the
bounds that `F` obeys, moved along `ι` (`given`), and imply no others on the range of `ι`
(`least`). Then some functional `G` obeys the bounds `U` and has `G ∘ ι = F`. -/
theorem Functional.exists_comp_eq {O : Type} [ValuedSeminormedRing O]
    (F : Functional O V) (ι : TensorClass O V →+ TensorClass K P)
    (given : ∀ q ∈ F.logBounds, (ι q.1, q.2) ∈ U) (least : ∀ b y, (ι b, y) ≼ U → F b ≤ exp y) :
    ∃ G : Functional K P, U ≤ G.logBounds ∧ ∀ b, G (ι b) = F b := by
  obtain ⟨c, sub, below, implied⟩ := exists_isSubfunctional finite
  have upper (b) : c (ι b) ≤ F b :=
    le_of_forall_lt_exp (F.nonneg b) fun y lt => below (_, y) (given (b, y) lt.le)
  have lower (b) : F b ≤ c (ι b) :=
    le_of_forall_lt_exp (sub.nonneg _) fun y lt => least b y (implied (_, y) lt)
  obtain ⟨G, le, eq, -⟩ := sub.exists_functional (a := 0) one_pos upper (by simpa using! lower)
  exact ⟨G, fun q hq => (le _).trans (below q hq), eq⟩

end Tensor

end
