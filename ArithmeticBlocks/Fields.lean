module
public import ArithmeticBlocks.Analysis
public import New.Model.Adelic.Defs
public import Mathlib
public import ArithmeticBlocks.Foundations

/- Derived from abc-lean 6b1a33c. Imports grouped and file scopes isolated.
   See LICENSE, NOTICE and the provenance manifest. -/

/- Original module New.Model.Geodesic.RandomPoint -/
@[expose] public section

/-!
# Random points and geodesics

This file adds points so that any two given points are joined by a geodesic; step 2 (plan in
`Geodesic.Main`) needs geodesics for convexity, polar coordinates and midpoints. A functional `F`
gives a value to each tensor over `K` with legs at points of a set `P`. Here `K` is any ring with an
absolute value and a seminorm (`ValuedSeminormedRing`), such as a ring of integers. Moving each
leg `v` of `a` to `y v` gives the tensor `a.push y`, of value `F.comap y a = F (a.push y)`. The
`2 × 2` identity matrix with legs at `p`, `q` (a wire) has the value `2 ^ F.dist p q`.

A random point `X` is a simple function (measurable, with finitely many values) of a number `ω`
drawn uniformly from `[0, 1)`, with values in `P`. A tensor `a` with legs at random points has at
each `ω` an outcome `a ω`: the leg at `X` goes to `X ω`. Main results: `F` extends from the
constants to a functional `G` on random points with `log (G a)` at most the mean of `log (F (a ω))`
(`exists_isMeanExtension`, for `Convexity`); so `G.dist X Y` is at most the mean of
`F.dist (X ω) (Y ω)`. The points `along p q r`, equal to `q` for `ω < r` and else to `p`, form a
geodesic from `p` to `q` (`isBetween_along` and `dist_along_le`, for `NormedPlane.Existence` and
`ValuedPoints.ExactMetric`). The extension comes from a theorem of Hahn–Banach type
(`exists_comp_eq` in `New.Seed.Tensor.Duality`): `F` extends under prescribed upper bounds, if these
contain the bounds that `F` obeys, imply some bound for each tensor, and imply none below the value
of `F` for a tensor on `P` (`le_exp_of_rel_meanLogBounds`, by `IsAsympRestriction.of_outcomes`,
which also serves `ValuedPoints.Segments`).

Reference: Wigderson, Zuiddam, Asymptotic spectra: theory, applications and extensions, draft Oct
2023, Thm 4.16 (extension of points); geodesic wire metric: Claude, VP≠VNP over every field, Nov
2026.
-/

open Filter MeasureTheory Real

namespace Tensor

variable {K : Type} [ValuedSeminormedRing K] {P : Type}

open scoped Pointwise in
/-- From mean bounds on a set `W` of functions `Ω → P` back to bounds on `P`, for a probability
measure `μ` on `Ω`. A bound is a pair of a tensor and a proposed bound for its log value.
`IsAsympRestriction δ {(s, x)} C` says that the bounds in `C` imply the bound `x` for `s`, where a
linear form `φ` is allowed a factor of about `‖φ‖ ^ δ`; for `δ = 0` this is `≼`. Think of `diag p`
as the constant function `p` and of `ev ω` as evaluation at `ω`, which takes it back to `p`
(`undo`). Let each member `(b, z)` of `B` have `z` as the mean of a function `y`, such that the
pairs of `b` evaluated at `ω` and `y ω`, its *outcomes*, are finitely many members of `C` (`read`).
If `B` implies the bound `x` for `s` placed at the constant functions, then `C` implies it for `s`,
with the same `δ`. -/
theorem IsAsympRestriction.of_outcomes {W Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {diag : P → W} {ev : Ω → W → P} {s : TensorClass K P} {x δ B C}
    (h : IsAsympRestriction δ {(.push diag s, x)} B) (undo : ∀ ω, ev ω ∘ diag = id)
    (read : ∀ q ∈ B, ∃ y, Integrable y μ ∧ ∫ ω, y ω ∂μ = q.2 ∧
      (∀ ω, (q.1.push (ev ω), y ω) ∈ C) ∧ (Set.range fun ω => (q.1.push (ev ω), y ω)).Finite) :
    IsAsympRestriction δ {(s, x)} C := by
  -- A finite part `Z` of `B` suffices. Each `ev ω` takes the placed tensor to `s`, so each product
  -- of members `q l` of `Z` may be evaluated at an `ω` of its own.
  obtain ⟨Z, subset, hZ, h⟩ := h.exists_finite
  choose! y integrable eq mem finite using fun q (hq : q ∈ Z) => read q (subset hq)
  let outcomes := ⋃ q ∈ Z, Set.range fun ω => (q.1.push (ev ω), y q ω)
  -- By `reposition` we need, for each product of `k` members, an `ω` at which it is a product of
  -- `k` outcomes with no larger bound.
  suffices placed : ∀ k : ℕ, ∀ b ∈ k • Z, ∃ ω, ∃ z ≤ b.2, (b.1.push (ev ω), z) ∈ k • outcomes by
    have approximated : IsAsympRestriction δ {(s.push id, x)} outcomes :=
      h.reposition (hZ.biUnion finite) fun k b hb =>
        have ⟨ω, evaluated⟩ := placed k b hb
        ⟨ev ω, undo ω, evaluated⟩
    have valid : outcomes ⊆ C := Set.iUnion₂_subset fun q hq => Set.range_subset_iff.2 (mem q hq)
    simpa using approximated.mono valid
  intro k b hb
  obtain ⟨q, hq, rfl⟩ := Set.mem_nsmul_iff_sum.1 hb
  -- The sum of the bounds of the outcomes has the mean `∑ (q l).2`; take `ω` where it is no larger.
  obtain ⟨ω, le⟩ : ∃ ω, ∑ l, y (q l) ω ≤ (∑ l, q l).2 := by
    have each (l) (_ : l ∈ Finset.univ) : Integrable (y (q l)) μ := integrable _ (hq l)
    simpa [integral_finsetSum _ each, eq, hq, Prod.snd_sum] using
      exists_le_integral (integrable_finsetSum _ each)
  -- The product of the outcomes at `ω` is the product of the members, evaluated at `ω`.
  have product : ∑ l, ((q l).1.push (ev ω), y (q l) ω) ∈ k • outcomes :=
    Set.mem_nsmul_iff_sum.2 ⟨_, fun l => Set.mem_biUnion (hq l) ⟨ω, rfl⟩, rfl⟩
  exact ⟨ω, _, le, by simpa [← prod_mk_sum, Prod.fst_sum] using product⟩

/-- A random point of `P`: a measurable function on `[0, 1)` with finitely many values in `P`, to
be read at a number drawn uniformly. -/
abbrev RandomPoint (P : Type) : Type := SimpleFunc (Set.Ico (0 : ℝ) 1) P

attribute [local instance] Measure.Subtype.measureSpace

namespace RandomPoint

instance : IsProbabilityMeasure (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
  ⟨by simp [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet]⟩

/-- The point `p` of `P` as a constant random point. -/
def of (p : P) : RandomPoint P := .const _ p

@[simp] theorem of_apply (p : P) (ω) : of p ω = p := rfl

/-- The random point that is `b` on `[0, r)` and `a` on `[r, 1)`, so `b` with probability `r` for
`0 ≤ r ≤ 1`. -/
noncomputable def along (a b : P) (r : ℝ) : RandomPoint P :=
  .piecewise {ω | ω.1 < r} (by measurability) (of b) (of a)

theorem along_apply (a b : P) (r ω) : along a b r ω = if ω.1 < r then b else a := by
  simp [along, Set.piecewise]

@[simp] theorem along_zero (a b : P) : along a b 0 = of a :=
  SimpleFunc.ext fun ⟨_, nonneg, _⟩ => by simp [along_apply, nonneg]

@[simp] theorem along_one (a b : P) : along a b 1 = of b :=
  SimpleFunc.ext fun ⟨_, _, lt_one⟩ => by simp [along_apply, lt_one]

@[simp] theorem along_self (a : P) (r) : along a a r = of a := SimpleFunc.piecewise_same ..

/-- A random number is integrable; its mean is `∫ ω, x ω`. -/
@[simp] theorem integrable (x : RandomPoint ℝ) : Integrable x := x.integrable_of_isFiniteMeasure

/-- The random number `along s t r`, which is `t` on `[0, r)` and `s` on `[r, 1)`, has the mean
`(1 - r) s + r t` for the uniform distribution on `[0, 1)`. -/
theorem integral_along (s t : ℝ) {r} (hr : r ∈ Set.Icc 0 1) :
    ∫ ω, along s t r ω = (1 - r) * s + r * t := by
  -- The event `A` that `ω < r` has the probability `r`. Integrate over `A` and its complement.
  classical
  let A : Set (Set.Ico (0 : ℝ) 1) := (↑) ⁻¹' Set.Iio r
  have hA : MeasurableSet A := by measurability
  have chance : volume.real A = r := by
    simp [A, measureReal_def, volume_preimage_coe, Set.inter_comm, hr.1, hr.2]
  calc _ = (∫ _ in A, t) + ∫ _ in Aᶜ, s :=
        integral_piecewise hA integrableOn_const integrableOn_const
    _ = _ := by simp [chance, probReal_compl_eq_one_sub hA, add_comm]

end RandomPoint

namespace Functional

open RandomPoint

variable {F : Functional K P} {r u w : ℝ}

/-! ### Extension to random points -/

variable (F) in
/-- `G` extends `F` from the constants to all random points, and is at most the geometric mean of
the values of `F` at the outcomes. -/
structure IsMeanExtension (G : Functional K (RandomPoint P)) : Prop where
  /-- At constant random points `G` is `F`. -/
  comap_eq : G.comap of = F
  /-- If `exp (x ω)` bounds the value `F.comap (· ω) a` of `a` with each leg `X` placed at `X ω`,
  the exponential of the mean of `x` bounds the value for `G`. -/
  le_exp_mean (a) (x : RandomPoint ℝ) : (∀ ω, F.comap (· ω) a ≤ exp (x ω)) → G a ≤ exp (∫ ω, x ω)

/-- Let the legs of the tensor `a` lie at random points `X`, and move each leg from `X` to `X ω`.
There are finitely many outcomes, as `a` has finitely many legs. -/
theorem _root_.Tensor.TensorClass.finite_range_push (a : TensorClass K (RandomPoint P)) :
    (Set.range fun ω => a.push (· ω)).Finite := by
  -- The outcome depends only on the places `X ω` of the finitely many legs `X ∈ Q`.
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  have places : (Set.range fun ω (X : Q) => X.1 ω).Finite :=
    (Set.Finite.pi' fun X : Q => X.1.finite_range).subset (by grind)
  simpa only [TensorClass.push_push, ← Set.range_comp, Function.comp_def] using
    places.image (TensorClass.push · (classOf T.partitions T.weight))

variable (F) in
/-- The bounds that an extension `G` of `F` to random points has to obey: if the random number `x`
bounds the logarithm of the value of the tensor `a` at each outcome, then the pair of `a` and the
mean of `x` is a member, read as `G a ≤ exp (∫ ω, x ω)`. -/
def meanLogBounds : AddSubmonoid (TensorClass K (RandomPoint P) × ℝ) where
  carrier :=
    {q | ∃ x : RandomPoint ℝ, ∫ ω, x ω = q.2 ∧ ∀ ω, (q.1.push (· ω), x ω) ∈ F.logBounds}
  zero_mem' := ⟨0, by simp⟩
  add_mem'
    | ⟨x, eq, le⟩, ⟨y, eq', le'⟩ => ⟨x + y, by simp [integral_add, eq, eq'], fun ω => by
      simpa using add_mem (le ω) (le' ω)⟩

/-- If the mean bounds imply the bound `x` for a tensor `b` on `P`, placed at constant random
points, then `F b ≤ exp x`, as their outcomes are bounds that `F` obeys. -/
theorem le_exp_of_rel_meanLogBounds {b : TensorClass K P} {x}
    (cost : (b.push of, x) ≼ F.meanLogBounds) : F b ≤ exp x := by
  suffices rel : (b, x) ≼ F.logBounds from (F.isAsympMonotone.le_exp rel fun _ bound => bound :)
  -- Evaluate random points at `ω`, which undoes `of`. A mean bound `(a, ∫ y)` is then the mean
  -- of the bounds `(a.push (· ω), y ω)` for `F`, and these are finitely many.
  refine cost.of_outcomes volume (ev := fun ω X => X ω) (fun _ => rfl)
    fun ⟨a, _⟩ ⟨y, mean, bound⟩ => ⟨y, y.integrable, mean, bound, ?_⟩
  exact (a.finite_range_push.prod y.finite_range).subset (Set.range_pair_subset ..)

variable (F) in
/-- **Extension to random points.** Every functional `F` on `P` extends to a functional on the
random points whose value on a tensor is at most the geometric mean over `ω` of the values of `F`
with each leg `X` placed at `X ω`, in the sense of `IsMeanExtension`. -/
theorem exists_isMeanExtension : ∃ G, F.IsMeanExtension G := by
  -- Extend `F` under the mean bounds by `exists_comp_eq`, the Hahn–Banach theorem for functionals.
  -- Its hypotheses: each tensor has some bound (`finite`), the bounds of `F` are mean bounds
  -- (`old`), and no smaller bound is implied on `P` (`least`). The first two use constant bounds.
  have const {a x} (h : ∀ ω, F.comap (· ω) a ≤ exp x) : (a, x) ∈ F.meanLogBounds :=
    ⟨of x, by simp, h⟩
  have finite (a : TensorClass K (RandomPoint P)) : ∃ x, (a, x) ≼ F.meanLogBounds := by
    -- There are finitely many outcomes, so their values have an upper bound `b`.
    obtain ⟨b, upper⟩ : BddAbove (F '' Set.range fun ω => a.push (· ω)) :=
      (a.finite_range_push.image F).bddAbove
    have le (ω) : F.comap (· ω) a ≤ b := upper ⟨_, ⟨ω, rfl⟩, rfl⟩
    exact ⟨log b, isAsympRestriction_of_mem (const fun ω => (le ω).trans (le_exp_log b))⟩
  have old (q) (le : q ∈ F.logBounds) : (.push of q.1, q.2) ∈ F.meanLogBounds :=
    const (by simpa [Function.comp_def])
  have least (b x) : (.push of b, x) ≼ F.meanLogBounds → F b ≤ exp x := le_exp_of_rel_meanLogBounds
  obtain ⟨G, obeys, keeps⟩ : ∃ G : Functional K (RandomPoint P),
      F.meanLogBounds ≤ G.logBounds ∧ ∀ b, G (b.push of) = F b :=
    F.exists_comp_eq finite (TensorClass.push of) old least
  exact ⟨G, {
    comap_eq := DFunLike.ext _ _ keeps
    le_exp_mean a x h := obeys (x := (a, _)) ⟨x, rfl, h⟩ }⟩

/-! ### Values and distances of the extension

`F.IsBetween r p c q` says that `dist p c = r * dist p q` and `dist c q = (1 - r) * dist p q`. -/

namespace IsMeanExtension

variable {G : Functional K (RandomPoint P)} (hG : F.IsMeanExtension G)
include hG

/-- At constant random points `G` has the distances of `F`. -/
theorem dist_of (a b : P) : G.dist (of a) (of b) = F.dist a b := by rw [← hG.comap_eq, dist_comap]

/-- The distance of two random points is at most the mean of the distances of their outcomes. -/
theorem dist_le_mean {X Y} {x : RandomPoint ℝ} (h : ∀ ω, F.dist (X ω) (Y ω) ≤ x ω) :
    G.dist X Y ≤ ∫ ω, x ω := by
  have bound : G (.wire K X Y) ≤ exp (∫ ω, (log 2 • x) ω) :=
    hG.le_exp_mean _ _ (by simpa [mul_comm (log 2), log_pos] using h)
  simpa [integral_mul_const, mul_comm (log 2), log_pos] using bound

/-- Let each leg `v` of the tensor `x` be at `c v` with probability `r` and else at `a v`, all at
the same time. If `s` and `t` bound the logarithms of the values at the placements `a` and `c`,
their mean `(1 - r) s + r t` is such a bound. -/
theorem comap_along_le (hr : r ∈ Set.Icc 0 1) {V : Type} {a c : V → P} {x s t}
    (ha : F.comap a x ≤ exp s) (hc : F.comap c x ≤ exp t) :
    G.comap (fun v => along (a v) (c v) r) x ≤ exp ((1 - r) * s + r * t) := by
  rw [← integral_along s t hr]
  refine hG.le_exp_mean (.push _ x) _ fun ω => ?_
  by_cases ω.1 < r <;> simp [along_apply, Function.comp_def, *]

/-- Two points on paths from `q`, at the fraction `u` of the way to `a` and at the fraction `w` of
the way to `b`, are no further apart than twice the distance of `a` and `b` plus the difference of
the ways gone. So the path `along q b` has at most the speed `dist q b`. -/
theorem dist_along_le (hu : u ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) (q a b : P) :
    G.dist (along q a u) (along q b w) ≤ 2 * F.dist a b + |w * F.dist q b - u * F.dist q a| := by
  wlog le : u ≤ w generalizing u w a b
  · rw [G.dist_comm, F.dist_comm a, abs_sub_comm]
    exact this hw hu b a (le_of_not_ge le)
  -- The outcomes are `a`, `b` for `ω < u`, then `q`, `b` for `ω < w`, and else `q`, `q`.
  calc _ ≤ ∫ ω, (along 0 (F.dist a b - F.dist q b) u + along 0 (F.dist q b) w) ω := by
        refine hG.dist_le_mean fun ω => ?_
        simp only [add_apply, along_apply]
        grind [dist_self]
    _ = u * (F.dist a b - F.dist q b) + w * F.dist q b := by
        simp [integral_add, integral_along, hu, hw]
    _ ≤ _ := by
        -- Use `dist q a - dist q b ≤ dist a b` and `u ≤ 1`.
        grw [← le_abs_self]
        nlinarith [F.dist_triangle q b a, F.dist_comm a b, F.dist_nonneg a b, hu.1, hu.2]

/-- **Geodesics.** The random point `along a b r` divides the distance from `a` to `b` in the ratio
`r : 1 - r`. -/
theorem isBetween_along (hr : r ∈ Set.Icc 0 1) (a b : P) :
    G.IsBetween r (of a) (along a b r) (of b) := by
  -- Upper bounds for the two parts suffice, by the triangle inequality.
  have left : G.dist (of a) (along a b r) ≤ r * F.dist a b := by
    simpa [abs_of_nonneg, hr.1, F.dist_nonneg] using hG.dist_along_le (u := 0) (by simp) hr a b b
  have right : G.dist (along a b r) (of b) ≤ (1 - r) * F.dist a b := by
    simpa [← one_sub_mul, abs_of_nonneg, hr.2, F.dist_nonneg] using
      hG.dist_along_le (w := 1) hr (by simp) a b b
  have triangle := G.dist_triangle (of a) (along a b r) (of b)
  constructor <;> rw [hG.dist_of] at * <;> linarith

end IsMeanExtension

end Functional

end Tensor


end

/- Original module New.Model.Geodesic.Convexity -/
@[expose] public section

/-!
# Functionals are convex along geodesics

This file proves the convexity on which the plane geometry of step 2 rests (plan in
`Geodesic.Main`): the value of a tensor is a log-convex function of the positions of its legs. `F`
is a functional on tensors with legs at points of `P`, over any ring `K` with a non-archimedean
absolute value and a seminorm (`ValuedSeminormedRing`), such as a ring of integers. A wire is an
identity matrix with its legs at two points (`wire`); its value is its size raised to the distance
`F.dist`.

Main results. If each leg moves the fraction `r` along a geodesic, the value is at most the
geometric mean, with weights `1 - r` and `r`, of the values at the ends (`comap_le_of_isBetween`).
So the metric is Busemann convex (`dist_le_of_isBetween`), which makes geodesics line up into a
normed plane. Approximate midpoints are as close as in a Hilbert space, up to a constant
(`uniform_convexity`), which excludes metrics like `ℓ¹` and makes the unit circle curved. Proof:
extend `F` to random points. At the random point `m` that is `q` with probability `r` and else `p`,
convexity holds by construction. A point `c` at the fraction `r` from `p` to `q` has distance 0 from
`m`: in the product of a small wire from `c` to `m` and a large one across it, the small one can
almost be removed. This splitting is an identity between integer matrices, proved in full in
`Lib.Combinatorics.FermionSplit`; no claim of the references is used. Used in `Basic`.

Reference: Claude, VP≠VNP over every field, Nov 2026 (convexity of the wire metric, over a field);
splitting: Claude, A 2^{o(n)} time algorithm for 3-SAT, Oct 2026, Thm B (both at second hand).
-/

open Finset Filter Real
open Fintype (card)

namespace Tensor.Functional

open TensorClass Partitions RandomPoint

variable {K : Type} [ValuedSeminormedRing K] {P : Type} {r : ℝ} {F : Functional K P}
    {p c c' q : P}

/-! ### The product of two wires

Let `c` be nearly between `p` and `q`, and let `m` be `q` with probability `r` and else `p`. Take a
small wire, the identity matrix on the set `W` of words of `n` bits, with the leg `1` at `m` and the
leg `3` at `c`. Take a large one, on a finite set `A`, whose legs `0`, `2` are at `p`, `c` if `m` is
`p` and at `c`, `q` if `m` is `q`. They are the diagonals of a square, whose corners fall on two
points only:
```
  leg 0   leg 1        p   p        c   q
       ╲ ╱              ╲ ╱          ╲ ╱
       ╱ ╲              ╱ ╲    or    ╱ ╲
  leg 3   leg 2        c   c        c   q
                    chance 1 - r   chance r
```
So a tensor with these four legs is read as a matrix in two ways: from the legs `0`, `1` to `2`,
`3`, and from `2`, `1` to `0`, `3` (the partial transpose). The product of the wires is the identity
matrix on `A × W` and has the rank `#A * 2 ^ n` in both ways. This bounds `dist c m` only by about
the mean of `dist c p` and `dist c q`.

**Splitting** (`Fermion.eventually_exists_crossingDecomposition`): let `0 < β ≤ 1` be a free error
parameter and `n` large. For some `A` with `α = log #A ≤ 24 n / β` the product is a sum of
`(n + 1) ^ 4` integer matrices `T i`, and the logarithms of the two ranks of a term add up to at
most `2 α + β n`, in place of `2 α + 2 n log 2`. So on average over the two readings the small wire
costs almost nothing.

**The count.** Let `dist p c ≤ r d` and `dist c q ≤ (1 - r) d`. With the weights `1 - r` and `r` of
the two outcomes both logarithms of ranks get the factor `r (1 - r) d`, so a term has the log value
at most `r (1 - r) d (2 α + β n)`. The product has the log value `α ℓ + n δ log 2`, where `ℓ` and
`δ` are the lengths of the wires. Go from `p` to `q` through the legs `0` and `2`:
`dist p q ≤ r ^ 2 d + ℓ + (1 - r) ^ 2 d`, so `ℓ ≥ 2 r (1 - r) d - (d - dist p q)`. The terms in `α`
cancel up to `α (d - dist p q)`, and this bounds `δ` (`dist_along_mul_log_two_le`).

The smallest case. Let the *states* be the four subsets of two letters, let the `4 × 4` matrix
`a† y` put the letter `y` into a state and `a x` take `x` out, with signs such that
`a x * a† y + a† y * a x = δ x y` (fermionic creation and annihilation). With rows `(g, x)` and
columns `(h, y)` this writes the `8 × 8` identity as a sum of two terms. The first factors through
the three nonempty states, so it has rank at most `3`; the second does so through the three states
that are not full after a partial transpose. Operators on several levels give terms that factor in
both readings.

The splitting serves for all functionals and does not make them trees: the large wire may have
`24 / β` nats for each bit of the small one, so the gain survives only if `c` lies nearly on a
geodesic from `p` to `q`. It gives convexity, not the four-point condition.

Notation (`Lib.AsymptoticSpectrum.Tensor.Classes`): `classOf κ μ` is the tensor with weights `μ` on
a finite set of samples, whose leg `v` is indexed by the blocks of the partition `κ v`; in
`single X v` only the leg `v` has an index; `+` is the Kronecker product; `S ≤ T` says that all that
arises from `S` by merging legs and applying 0-1 matrices arises from `T`, as for a subtensor. -/

section Crossing

variable {A W : Type} [Fintype A] [Fintype W]

variable (K) in
/-- An integer matrix indexed by `A × W`, as a tensor over `K` with four legs: the two indices of
the row (legs `0` and `1`) and the two indices of the column (legs `2` and `3`). -/
noncomputable abbrev fourLegs (M : Matrix (A × W) (A × W) ℤ) : TensorClass K (Fin 4) :=
  classOf (((single A 0).prod (single W 1)).prod ((single A 2).prod (single W 3)))
    fun z => M z.1 z.2

variable (F)

/-- The Kronecker product (`+`) of the identity matrix on `A` with the legs `0`, `2` and that on `W`
with the legs `1`, `3` is simulated (`≤`, see `IsSimulatedBy`) by the identity matrix on `A × W`,
read as a tensor with row indices at the legs `0`, `1` and column indices at `2`, `3`. -/
theorem wire_add_wire_le_fourLegs_one [DecidableEq A] [DecidableEq W] :
    wire K 0 2 A + wire K 1 3 W ≤ fourLegs K (1 : Matrix (A × W) _ ℤ) := by
  -- Send a sample `a` of the wires to the diagonal entry `(a, a)`. The weights agree there, the
  -- identity has no other entries, and each leg reads the same index on both sides.
  have diagonal (a a' : A × W) (ne : ((1 : Matrix _ _ ℤ) a a' : K) ≠ 0) : a = a' := by
    by_contra off
    simp [Matrix.one_apply_ne off] at ne
  simp only [wire, ghz]
  refine IsSimulatedBy.of_injective (h := fun a => (a, a)) (fun _ _ => congrArg Prod.fst)
    ?weights (fun z ne _ => ⟨z.1, Prod.ext rfl (diagonal _ _ ne)⟩) ?legs
  case weights => simp
  case legs => simp +contextual

/-- The partial transpose exchanges the legs `0` and `2`, so it has the same value if their points
are exchanged too. -/
theorem comap_fourLegs_partialTranspose (M : Matrix (A × W) (A × W) ℤ) (p q m c : P) :
    F.comap ![p, m, q, c] (fourLegs K M) =
      F.comap ![q, m, p, c] (fourLegs K M.partialTranspose) := by
  let swap : Function.End ((A × W) × A × W) := fun ((a, w), a', w') => ((a', w), a, w')
  have involutive : Function.Involutive swap := fun _ => rfl
  refine congrArg F (classOf_congr involutive.toPerm (fun _ => rfl) ?_)
  simp [swap, Fin.forall_fin_succ, and_left_comm]

/-- **Matrices of small rank.** Read an integer matrix `M` as a tensor (`fourLegs`) with both
indices of the row at the point `p` and both of the column at `c`. Its value for `F` is at most
`rank M ^ dist p c`, the value of the identity matrix of that size. -/
theorem comap_fourLegs_le (M : Matrix (A × W) (A × W) ℤ) :
    F.comap ![p, p, c, c] (fourLegs K M) ≤ exp (F.dist p c * log M.rank) := by
  -- It is a sum of `rank M` products of two integer vectors, and these have value at most one.
  obtain ⟨u, w, factor⟩ := M.exists_mul_eq_of_rank_le le_rfl
  have eq : (fun z => (M z.1 z.2 : K)) = ∑ b, (u · b : _ → K) ⊠ (w b ·) :=
    funext fun z => by simpa [Matrix.mul_apply] using congr(($factor.symm z.1 z.2 : K))
  let G := F.comap ![p, c]
  let κ : Partitions (Fin 2) _ := (single (A × W) 0).prod (single (A × W) 1)
  have vector (v) (μ : A × W → ℤ) : G (classOf (single _ v) (μ ·)) ≤ 1 :=
    G.le_one_of_rel (single_isAsympRestriction_scalar_one (by simp) v)
  have rank_one (b) : G (classOf κ ((u · b) ⊠ (w b ·))) ≤ 1 := by
    grw [classOf_prod, apply_add, vector, one_mul, vector]
    exact G.nonneg _
  calc _ = G (classOf κ fun z => M z.1 z.2) := by
        -- Two legs at one point are one leg.
        refine congrArg F (classOf_congr (.refl _) (by simp) ?_)
        simp [κ, Prod.ext_iff, imp_and, and_assoc, Fin.forall_fin_succ]
    _ ≤ 1 * exp (F.dist p c * log (card (Fin M.rank))) := by
        -- The sum rule charges this factor for the number of terms.
        rw [eq]
        exact F.apply_sum_le ![p, c] univ zero_le_one fun b _ => rank_one b
    _ = _ := by simp

end Crossing

/-! ### Convexity -/

/-- Let `G` extend the functional `F` from the points of `P` to random points (`IsMeanExtension`);
each has its wire metric `dist`. Let `c` be within `r d` of `p` and within `(1 - r) d` of `q`, and
call `d - dist p q ≥ 0` the detour. Let `δ` be the distance of `c` from `along p q r`, the random
point that is `q` with probability `r` and else `p`. If the detour is small, so is `δ`:
`δ log 2 ≤ (24 / β) detour + β d` for all `0 < β ≤ 1`. The number `24` comes from
`Fermion.eventually_exists_crossingDecomposition`; `uniform_convexity` chooses `β`. -/
theorem IsMeanExtension.dist_along_mul_log_two_le {G} (hG : F.IsMeanExtension G)
    (hr : r ∈ Set.Icc 0 1) {d β : ℝ} (left : F.dist p c ≤ r * d) (right : F.dist c q ≤ (1 - r) * d)
    (hβ : β ∈ Set.Ioc 0 1) :
    G.dist (of c) (along p q r) * log 2 ≤ 24 / β * (d - F.dist p q) + β * d := by
  -- Take a wire of size `2 ^ n` from `c` to the random point, and across it one of size `exp α` and
  -- length `ℓ`. Their product has the log value `α ℓ + n δ log 2`. Each term of the splitting has
  -- the log value at most `r (1 - r) d (2 α + β n)`, and `α ≤ 24 n / β`.
  set δ := G.dist (of c) (along p q r)
  have detour : 0 ≤ d - F.dist p q := by linarith [F.dist_triangle p c q]
  have nonneg : 0 ≤ d := by linarith [F.dist_nonneg p q]
  obtain ⟨hr₀, hr₁, hβ₀⟩ : 0 ≤ r ∧ 0 ≤ 1 - r ∧ 0 < β := by simp [hr.1, hr.2, hβ.1]
  -- The legs are at `y v`. The ends of the large wire are on the way from `p` through `c` to `q`.
  let y (v) := along (![p, p, c, c] v) (![c, q, q, c] v) r
  let ℓ := G.dist (y 0) (y 2)
  have long := calc F.dist p q
    _ ≤ G.dist (of p) (y 0) + ℓ + G.dist (y 2) (of q) := by
        grw [← G.dist_triangle, ← G.dist_triangle, hG.dist_of]
    _ = r * F.dist p c + ℓ + (1 - r) * F.dist c q := by
        simp [y, (hG.isBetween_along hr ..).left, (hG.isBetween_along hr ..).right, hG.dist_of]
    _ ≤ r * (r * d) + ℓ + (1 - r) * ((1 - r) * d) := by gcongr
  -- As `r ^ 2 + 2 r (1 - r) + (1 - r) ^ 2 = 1`, it is `2 r (1 - r) d` long, up to the detour.
  have deficit : 2 * (r * (1 - r)) * d - ℓ ≤ d - F.dist p q := by linear_combination long
  -- For large `n` write the product of the wires as a sum of the `T i`. We show `n` times the
  -- claim, up to a multiple of `log (n + 1)`.
  refine le_of_frequently_nat_mul_le_add_log (c := 0) (d := G.ghzRate y * 4)
    ((Fermion.eventually_exists_crossingDecomposition hβ).frequently.mono ?_)
  intro n ⟨A, _, _, _, T, heavy, sum_eq, thin⟩
  set α := log (card A)
  replace heavy : α ≤ n * (24 / β) := heavy
  replace thin (i) : log (T i).rank + log (T i).partialTranspose.rank ≤ 2 * α + β * n := thin i
  -- The two ranks of a term bound its values at the two outcomes.
  have term (i) : G.comap y (fourLegs K (T i)) ≤ exp (r * (1 - r) * d * (2 * α + β * n)) := by
    have first : F.comap ![p, p, c, c] (fourLegs K (T i)) ≤ exp (r * d * log (T i).rank) := by
      grw [← left, comap_fourLegs_le]
    have last : F.comap ![c, q, q, c] (fourLegs K (T i)) ≤
        exp ((1 - r) * d * log (T i).partialTranspose.rank) := by
      grw [← right, comap_fourLegs_partialTranspose, comap_fourLegs_le, F.dist_comm]
    -- With the weights `1 - r` and `r` both logarithms of ranks get the factor `r (1 - r) d`.
    refine (hG.comap_along_le hr first last).trans (exp_le_exp.2 ?_)
    linear_combination r * (1 - r) * d * thin i
  -- The product of the wires lies below the sum of the `(n + 1) ^ 4` terms (`sum_eq`).
  have total : ℓ * α + δ * (n * log 2) ≤
      r * (1 - r) * d * (2 * α + β * n) + G.ghzRate y * 4 * log (n + 1) := exp_le_exp.1 <| calc
    _ = G.comap y (wire K 0 2 A + wire K 1 3 (Fin n → Fin 2)) := by
        simp [y, ℓ, δ, α, G.dist_comm (of c), exp_add]
    _ ≤ G.comap y (fourLegs K (∑ i, T i)) := by
        rw [sum_eq]
        exact (G.comap y).isAsympMonotone.monotone wire_add_wire_le_fourLegs_one
    _ ≤ exp _ * exp (G.ghzRate y * log (card (Fin _))) := by
        simpa only [fourLegs, sum_fn, Matrix.sum_apply, Int.cast_sum] using!
          G.apply_sum_le y univ (exp_nonneg _) fun i _ => term i
    _ = _ := by simp [← exp_add, mul_assoc]
  -- So the terms in `α` cancel up to `α` times the detour.
  set error := G.ghzRate y * 4 * log (n + 1)
  calc n * (δ * log 2)
    _ ≤ (2 * (r * (1 - r)) * d - ℓ) * α + r * (1 - r) * (β * d * n) + error := by
        linear_combination total
    _ ≤ (d - F.dist p q) * (n * (24 / β)) + 1 * (β * d * n) + error := by
        -- Use `deficit`, `heavy` and `r (1 - r) ≤ 1`.
        gcongr
        bound
    _ = _ := by ring

/-- **Uniform convexity.** Let `c` and `c'` both be within `r d` of `p` and within `(1 - r) d` of
`q`. Then the square of their distance is at most a constant times `d (d - dist p q)`, as in a
Hilbert space. So exact midpoints have distance 0, unlike the midpoints `(1, 0)` and `(0, 1)` of
`(0, 0)` and `(1, 1)` in the `ℓ¹` plane. The constant exceeds `192 / (log 2 - 1 / 2)`; it is
crude. -/
theorem uniform_convexity (hr : r ∈ Set.Icc 0 1) {d : ℝ}
    (hc : F.dist p c ≤ r * d ∧ F.dist c q ≤ (1 - r) * d)
    (hc' : F.dist p c' ≤ r * d ∧ F.dist c' q ≤ (1 - r) * d) :
    F.dist c c' ^ 2 ≤ 32 ^ 2 * d * (d - F.dist p q) := by
  -- The ways through `p` and through `q` show that this distance `δ` is at most `d`.
  set δ := F.dist c c'
  have detour : 0 ≤ d - F.dist p q := by linarith [F.dist_triangle p c q]
  have near : δ ≤ d := by
    linarith [F.dist_triangle c p c', F.dist_triangle c q c', F.dist_comm c p, F.dist_comm q c']
  obtain zero | pos : δ = 0 ∨ 0 < δ := (F.dist_nonneg ..).eq_or_lt'
  · simpa [zero] using mul_nonneg (by linarith : 0 ≤ 32 ^ 2 * d) detour
  -- Both points are close to the random point `m`. Take `β = δ / (4 d)`.
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m := along p q r
  have hd : 0 < d := by linarith
  let β := δ / (4 * d)
  have hβ : β ∈ Set.Ioc 0 1 := ⟨by positivity, by bound⟩
  have bound := calc δ * log 2
    _ ≤ (G.dist (of c) m + G.dist (of c') m) * log 2 := by
        grw [G.dist_comm (of c'), ← G.dist_triangle, hG.dist_of]
    _ ≤ 2 * (24 / β * (d - F.dist p q) + β * d) := by
        linarith [hG.dist_along_mul_log_two_le hr hc.1 hc.2 hβ,
          hG.dist_along_mul_log_two_le hr hc'.1 hc'.2 hβ]
    _ = 192 * d * (d - F.dist p q) / δ + δ / 2 := by
        simp only [β]
        field
  -- Multiply by `δ` and use `log 2 - 1 / 2 ≥ 192 / 32 ^ 2`.
  rw [← sub_le_iff_le_add, le_div_iff₀ pos] at bound
  nlinarith [log_two_gt_d9, sq_nonneg δ]

variable (F)

/-- **Convexity along geodesics.** Let `a`, `e`, `c` be three placements of the legs of a tensor `x`
such that each `e v` lies at the fraction `r` between `a v` and `c v` for `F.dist` (`IsBetween`;
here `e` is the middle placement). Then the value of `F` on `x` at `e` is at most the geometric
mean, with the weights `1 - r` and `r`, of the values at `a` and at `c`. -/
theorem comap_le_of_isBetween {V : Type} (x : TensorClass K V) {a e c : V → P}
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.comap e x ≤ F.comap a x ^ (1 - r) * F.comap c x ^ r := by
  -- For the extension `G` both `e v` and the random point `m v` lie at the fraction `r` between
  -- `a v` and `c v`. So their distance is 0, by uniform convexity of `G`.
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m (v) := along (a v) (c v) r
  have same (v) : G.dist (m v) (of (e v)) = 0 := by
    obtain ⟨left, right⟩ := hG.isBetween_along hr (a v) (c v)
    simpa using uniform_convexity hr ⟨left.le, right.le⟩
      (by simp [hG.dist_of, (h v).left, (h v).right])
  -- The value changes by a factor that is bounded by the distances the legs move.
  obtain ⟨Q, b, moved⟩ : ∃ Q : Finset V, ∃ b, ∀ y y',
      G.comap y' x ≤ G.comap y x * exp (∑ v : Q, b * G.dist (y v) (y' v)) :=
    (exists_le_mul_exp_sum_dist _ x).imp fun _ => .imp fun _ h => h.2 G
  have constant (y) : F.comap y x = G.comap (of ∘ y) x := by rw [← hG.comap_eq, comap_comap]
  obtain zero | value : F.comap e x = 0 ∨ 0 < F.comap e x := (nonneg ..).eq_or_lt'
  · exact zero.trans_le (by bound)
  -- So if the value at `e` is not zero, no value is. And it is at most the value at `m`.
  have pos (y) : 0 < F.comap y x := by
    rw [constant] at value ⊢
    exact pos_of_mul_pos_left (value.trans_le (moved ..)) (exp_nonneg _)
  calc F.comap e x ≤ G.comap m x := by simpa [constant, same] using moved m (of ∘ e)
    _ ≤ exp ((1 - r) * log (F.comap a x) + r * log (F.comap c x)) :=
        hG.comap_along_le hr (le_exp_log _) (le_exp_log _)
    _ = _ := by simp [rpow_def_of_pos, pos, exp_add, mul_comm]

/-- The GHZ rate is convex along geodesics. -/
theorem ghzRate_le_of_isBetween {V : Type} [Fintype V] [Nonempty V] {a e c : V → P}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.ghzRate e ≤ (1 - r) * F.ghzRate a + r * F.ghzRate c := by
  simpa [comap_ghz, ← exp_mul, ← exp_add, mul_right_comm _ (log 2), ← add_mul, log_pos, mul_comm r,
    mul_comm (1 - r)] using F.comap_le_of_isBetween (ghz Bool) hr h

/-! ### Geodesics of the wire metric -/

/-- The wire metric is convex in the sense of Busemann: if `c` and `c'` lie at the fraction `r`
between `p`, `q` and between `p'`, `q'`, their distance is at most the weighted mean of the
distances of the ends. -/
theorem dist_le_of_isBetween {p c q p' c' q' : P} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : F.IsBetween r p c q) (h' : F.IsBetween r p' c' q') :
    F.dist c c' ≤ (1 - r) * F.dist p p' + r * F.dist q q' :=
  F.ghzRate_le_of_isBetween hr (Fin.forall_fin_two.2 ⟨h, h'⟩)

end Tensor.Functional

end

/- Original module New.Model.Geodesic.Compactness -/
@[expose] public section

/-!
# Compactness in the space of functionals

This is the first file of step 2 (geodesic functional), whose plan is in `Geodesic.Main`; it
provides limits of functionals. A functional `F` is a rank function of tensors whose legs sit at
points of a set; an `m × m` identity matrix with legs at `p`, `q` has the value `m ^ F.dist p q` for
a pseudometric `F.dist` (`New.Seed.Tensor.Functional`). `K` is a ring with a non-archimedean
absolute value and a seminorm. Main result (`isCompact_of_dist_le`): for pointwise convergence, a
closed set `C` of functionals is compact if for some `z` and each `p` the distance `F.dist z p` is
bounded over all `F ∈ C`. Two bounds of the folder `New.Seed.Tensor` give this. Moving the legs `v`
of a tensor from `y v` to `y' v` multiplies its value by at most `exp (c ∑ dist (y v) (y' v))`,
where `c` does not depend on `F` (`exists_le_mul_exp_sum_dist`), and its values with all legs at `z`
have a common bound (`exists_push_const_rel_scalar_one`). So the values are bounded
(`exists_apply_le_of_dist_le`), and Tychonoff's theorem applies. Used in `Basic`, `NormedPlane` and
`ValuedPoints.ExactMetric`.

Reference: Wigderson, Zuiddam, Asymptotic spectra: theory, applications and extensions, draft Oct
2023, Lemma 3.32 (the spectrum is compact); routine.
-/

open Topology

namespace Tensor.Functional

variable {K : Type} [ValuedSeminormedRing K] {P : Type}

/-- The topology of pointwise convergence of the values on the tensor classes with legs indexed by
`P`. -/
noncomputable instance : TopologicalSpace (Functional K P) :=
  .induced (⇑) inferInstance

/-- The value on a tensor class depends continuously on the functional. -/
@[fun_prop] protected theorem continuous_apply (a : TensorClass K P) :
    Continuous fun F : Functional K P => F a :=
  (continuous_apply a).comp continuous_induced_dom

/-- The wire distance of two points depends continuously on the functional. -/
@[fun_prop] theorem continuous_dist (p q : P) : Continuous fun F : Functional K P => F.dist p q :=
  ((Functional.continuous_apply _).log fun F => by simp [comap_ghz]).div_const _

/-- Sending a functional to its function of values is a closed embedding into the real functions on
the tensor classes, both sides with the topology of pointwise convergence. -/
theorem isClosedEmbedding_coe : IsClosedEmbedding ((⇑) : Functional K P → TensorClass K P → ℝ) := by
  refine ⟨DFunLike.coe_injective.isEmbedding_induced, ?_⟩
  -- The range is the intersection of two closed sets: the functions that obey the bounds, and the
  -- multiplicative functions.
  convert isClosed_setOf_isAsympMonotone.inter
    (MonoidHom.isClosed_range_coe (Multiplicative (TensorClass K P)) ℝ) using 1
  apply subset_antisymm
  · rintro _ ⟨F, rfl⟩
    exact ⟨F.isAsympMonotone, F.toMonoidHom, rfl⟩
  · rintro _ ⟨obeys, χ, rfl⟩
    exact ⟨⟨AddChar.toMonoidHomEquiv.symm χ, obeys⟩, rfl⟩

/-- The values on a tensor class have a common bound for all functionals that keep each point `p`
within the wire distance `b p` of the point `z`. -/
theorem exists_apply_le_of_dist_le (a : TensorClass K P) (z : P) (b : P → ℝ) :
    ∃ M, ∀ F : Functional K P, (∀ p, F.dist z p ≤ b p) → F a ≤ M := by
  -- Move all legs to `z`.
  obtain ⟨x, rel⟩ := a.exists_push_const_rel_scalar_one z
  obtain ⟨Q, c, hc, moved⟩ := exists_le_mul_exp_sum_dist P a
  refine ⟨.exp x * .exp (∑ p : Q, c * b p), fun F near => ?_⟩
  have gathered : F.comap (fun _ => z) a ≤ .exp x := by simpa using F.isAsympMonotone.le_exp rel
  grw [← near, ← gathered]
  simpa using moved F (fun _ => z) id

/-- **Compactness.** A closed set `C` of functionals is compact if for each point `p` the wire
distance `F.dist z p` has a bound, which may depend on `p`, for all `F ∈ C`. -/
theorem isCompact_of_dist_le {C : Set (Functional K P)} (hC : IsClosed C) (z : P)
    (h : ∀ p, ∃ b, ∀ F ∈ C, F.dist z p ≤ b) : IsCompact C := by
  -- The values on each tensor are bounded, so `C` lies in a product of compact intervals.
  choose b hb using h
  choose M bounded using fun a : TensorClass K P => exists_apply_le_of_dist_le a z b
  have box : IsCompact {F : Functional K P | ⇑F ∈ Set.Icc 0 M} :=
    isClosedEmbedding_coe.isCompact_preimage isCompact_Icc
  exact box.of_isClosed_subset hC fun F hF => ⟨F.nonneg, fun a => bounded a F (hb · F hF)⟩

end Tensor.Functional


end

/- Original module New.Model.Geodesic.Basic -/
@[expose] public section

/-!
# Geodesic functionals

This file defines the object that step 2 constructs (plan in `Geodesic.Main`): a rank function of
tensors with legs at points of the plane, whose geometry is that of a normed plane. `K` is a ring
with a non-archimedean absolute value and a seminorm. For a functional `F` (`Tensor.Functional`),
`F.comap y a` is the value of the tensor class `a : TensorClass K V` with each leg `v` placed at `y
v`, and an `m × m` identity matrix with legs at `p`, `q` has the value `m ^ F.dist p q` (wire
metric).

A `GeodesicFunctional` is one on `ℝ²` with `dist p q = ν (q - p)` for a norm `F.norm`, written `ν`
in the comments. So straight segments are geodesics, and by `Convexity` it is log-convex in the
positions of the legs. Along parallel geodesics its values are also bounded, hence constant
(*sliding*, `HasSpeedAlong.comap_add_smul`), so it is invariant under translation
(`comap_add_const`). Step 2 ends with an `F` that is `IsHomogeneous` (dilating by `t` raises values
to the power `t`) and `IsCurved` (`ν (t, 1) = 1 + t² + o(t²)`; the plane is flat, its unit circle is
curved). Main result (`curvature_pos`): if `e ≠ 0` and `ν (x e + y u) = y + κ x² / y + o(1 / y)` for
each `x` as `y → ∞`, then `κ > 0`. For large `y` the points `± e` are approximate midpoints of
`± y u`, so a multiple of `κ` bounds the square of their distance (`uniform_convexity`). Used in
`NormedPlane`, `ValuedPoints` and `Gaussian.Layout.GHZRate`.
-/

open Finset Filter Topology

/-- The plane `ℝ²`, the set of points at which legs of tensors are placed. Mathlib's norm on it is
the sup norm; the distances of a functional come from another norm
(`Tensor.GeodesicFunctional.norm`). -/
abbrev Plane : Type := ℝ × ℝ

namespace Tensor

variable {K : Type} [ValuedSeminormedRing K] {V : Type}

/-! ### Parallel geodesics -/

namespace Functional

variable {f : Functional K Plane} {v : Plane} {σ : ℝ}

variable (f v σ) in
/-- Every line `s ↦ p + s v` is a geodesic of the speed `σ` for the wire metric. -/
def HasSpeedAlong : Prop := ∀ p (s : ℝ), f.dist p (p + s • v) = |s| * σ

/-- On such a line, the point at the fraction `r` of a segment divides the wire distance of its ends
in the ratio `r : 1 - r`. -/
theorem HasSpeedAlong.isBetween (h : f.HasSpeedAlong v σ) (p) (a b : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    f.IsBetween r (p + a • v) (p + ((1 - r) * a + r * b) • v) (p + b • v) := by
  have line (a b : ℝ) : f.dist (p + a • v) (p + b • v) = |b - a| * σ := by
    simpa [add_assoc, ← add_smul] using h (p + a • v) (b - a)
  have first : (1 - r) * a + r * b - a = r * (b - a) := by ring
  have last : b - ((1 - r) * a + r * b) = (1 - r) * (b - a) := by ring
  simp [isBetween_iff, line, first, last, abs_of_nonneg, hr.1, hr.2, mul_assoc]

/-- **Sliding.** Let the lines along `v` be geodesics, and let the distance from `p` to `p + w` have
a bound `b w` that does not depend on `p`. Then translating all legs of a tensor along `v` keeps its
value. -/
theorem HasSpeedAlong.comap_add_smul (h : f.HasSpeedAlong v σ) {b : Plane → ℝ}
    (bounded : ∀ p w, f.dist p (p + w) ≤ b w) (s : ℝ) : f.comap (· + s • v) = f :=
  DFunLike.ext _ _ fun a => by
    -- The value of the translate by `s v` is a convex and bounded function of `s`, so constant.
    have convex : ConvexOn ℝ .univ fun s : ℝ => f.comap (· + s • v) a := by
      refine ⟨convex_univ, fun x _ y _ r' r hr' hr sum => ?_⟩
      obtain rfl : r' = 1 - r := eq_sub_of_add_eq sum
      have mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hr'⟩
      exact (f.comap_le_of_isBetween a mem fun p => h.isBetween p x y mem).trans
        (Real.geom_mean_le_arith_mean2_weighted hr' hr (nonneg ..) (nonneg ..) sum)
    obtain ⟨M, le⟩ := exists_apply_le_of_dist_le a 0 b
    have upper (s : ℝ) : f.comap (· + s • v) a ≤ M :=
      le _ fun p => by simpa [add_comm] using bounded (s • v) p
    simpa using convex.eq_of_forall_le upper s 0

end Functional

/-! ### Functionals on a normed plane -/

variable (K) in
/-- A functional on a normed plane: its wire metric comes from a norm on `ℝ²`. So straight segments
are geodesics (`GeodesicFunctional.isBetween`). -/
structure GeodesicFunctional extends Functional K Plane where
  /-- The norm that gives the wire distances. -/
  norm : Seminorm ℝ Plane
  norm_pos : ∀ p ≠ 0, 0 < norm p
  dist_eq_norm_sub (p q) : toFunctional.dist p q = norm (q - p)

namespace GeodesicFunctional

open Functional

/-- `F a` is the value of the underlying functional on the tensor class `a`. -/
noncomputable instance : CoeFun (GeodesicFunctional K) fun _ => TensorClass K Plane → ℝ :=
  ⟨(·.toFunctional)⟩

variable (F : GeodesicFunctional K)

/-- All straight lines are geodesics. -/
theorem hasSpeedAlong (v : Plane) : F.HasSpeedAlong v (F.norm v) := fun p s => by
  simp [F.dist_eq_norm_sub, map_smul_eq_mul]

/-- Straight segments are geodesics: the point `c = (1 - r) p + r q` has `dist p c = r * dist p q`
and `dist c q = (1 - r) * dist p q`. -/
theorem isBetween (p q : Plane) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    F.IsBetween r p ((1 - r) • p + r • q) q := by
  convert (F.hasSpeedAlong (q - p)).isBetween p 0 1 hr using 1 <;> module

/-- The value of a tensor class is a log-convex function of the positions of its legs. -/
theorem comap_le_rpow_mul_rpow (a : TensorClass K V) (y y' : V → Plane) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hsr : s + r = 1) :
    F.comap (s • y + r • y') a ≤ F.comap y a ^ s * F.comap y' a ^ r := by
  obtain rfl : s = 1 - r := eq_sub_of_add_eq hsr
  have r_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.mp hs⟩
  exact F.comap_le_of_isBetween a r_mem fun v => F.isBetween _ _ r r_mem

/-- **Invariance under translation.** The values of `F` on tensors do not change when all legs are
translated by the same vector. -/
theorem comap_add_const (y : V → Plane) (c : Plane) : F.comap (y · + c) = F.comap y := by
  have slide : F.comap (· + (1 : ℝ) • c) = F.toFunctional :=
    (F.hasSpeedAlong c).comap_add_smul (b := F.norm) (by simp [F.dist_eq_norm_sub]) 1
  simpa using! congrArg (comap · y) slide

/-- Balls of `F.norm` are bounded: it is at least a positive multiple of the sup norm `‖p‖`, as it
has a positive minimum on the unit sphere of the sup norm. -/
theorem exists_mul_norm_le : ∃ c > 0, ∀ p, c * ‖p‖ ≤ F.norm p := by
  obtain ⟨q, hq, least⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn (by simp)
    F.norm.convexOn.locallyLipschitz.continuous.continuousOn
  refine ⟨F.norm q, F.norm_pos q (ne_zero_of_mem_unit_sphere ⟨q, hq⟩), fun p => ?_⟩
  obtain rfl | ne := eq_or_ne p 0
  · simp
  · simpa [map_smul_eq_mul, le_inv_mul_iff₀', ne] using
      least (a := ‖p‖⁻¹ • p) (by simp [norm_smul, ne])

/-- Dilating the positions of the legs by `t > 0` raises the value of every tensor to the power `t`,
not only that of wires. Over the integers of a number field minimal geodesic functionals have this
property (`NormedPlane.Minimal`). It serves in the proof of Liouville's inequality, and in step 3 to
compare a set with its dilates (`Gaussian.Layout.GHZRate`). -/
class IsHomogeneous : Prop where
  comap_smul {V : Type} (y : V → Plane) (a : TensorClass K V) {t : ℝ} (ht : 0 < t) :
    F.comap (t • y) a = F.comap y a ^ t

/-! ### Curvature of the unit circle -/

/-- **The unit circle is curved.** Let `ν = F.norm`. If `e ≠ 0`, `u` is a unit vector and, for each
`x`, `ν (x e + y u) = y + κ x ^ 2 / y + o(1 / y)` as `y → ∞`, then `κ > 0`. In the axes `e`, `u` the
unit circle of `ν` osculates the parabola `y = 1 - κ x ^ 2` at `u`. The Euclidean norm has
`κ = 1 / 2` in an orthonormal basis; the sup norm has `κ = 0` in the standard basis and does not
occur. Every norm has such an expansion for suitable vectors (`Seminorm.exists_tendsto_mul_sub`). -/
theorem curvature_pos {e u : Plane} {κ : ℝ} (ne : e ≠ 0) (unit : F.norm u = 1)
    (expansion : ∀ x, Tendsto (fun y => y * (F.norm (x • e + y • u) - y)) atTop (𝓝 (κ * x ^ 2))) :
    0 < κ := by
  -- The points `± e` are within `d = y + k y / y` of `± y u`, where `k y → κ`. By uniform
  -- convexity the square of their distance is at most a constant times `d (d - y) → κ`.
  let k (y : ℝ) := max (y * (F.norm (e + y • u) - y)) (y * (F.norm (y • u - e) - y))
  have limit : Tendsto k atTop (𝓝 κ) := by
    simpa [neg_add_eq_sub] using (expansion 1).max (expansion (-1))
  have close : ∀ᶠ y in atTop, F.dist (-e) e ^ 2 ≤ 64 ^ 2 * (k y + (k y / y) ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    set d := y + k y / y
    have near : F.norm (e + y • u) ≤ d ∧ F.norm (y • u - e) ≤ d := by
      simp [d, k, ← sub_le_iff_le_add', le_div_iff₀' hy]
    have height : F.dist (-(y • u)) (y • u) = 2 * y := by
      simp [F.dist_eq_norm_sub, ← two_smul ℝ, map_smul_eq_mul, abs_of_pos hy, unit]
    calc _ ≤ 32 ^ 2 * (2 * d) * (2 * d - F.dist (-(y • u)) (y • u)) := by
          apply F.uniform_convexity (r := 1 / 2) <;>
            norm_num [F.dist_eq_norm_sub, neg_add_eq_sub, add_comm _ e, near, ← mul_assoc]
      _ = _ := by
          simp only [height, d]
          field
  have apart : 0 < F.dist (-e) e :=
    F.dist_eq_norm_sub .. ▸ F.norm_pos _ (by simpa [← two_smul ℝ])
  have square : Tendsto (fun y => (k y / y) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    (limit.div_atTop tendsto_id).pow 2
  linarith [ge_of_tendsto ((limit.add square).const_mul _) close, pow_pos apart 2]

/-- The norm `ν = F.norm` is normalised so that `ν (x, y) = y + x ^ 2 / y + o(1 / y)` as `y → ∞`,
like `√(2 x ^ 2 + y ^ 2)`; by homogeneity this says `ν (t, 1) = 1 + t ^ 2 + o(t ^ 2)` as `t → 0`.
Any coefficient `κ > 0` of the square becomes one if the first axis is rescaled by `√κ`. Step 3 uses
the square: for large `r`, `r'` the way from `(0, r)` through `0` to `-(x, r')` is longer than the
distance of its ends by about `x² / r' - x² / (r + r')`, and such terms give the exponent of a
Gaussian (`Gaussian.Rank.Edge`). -/
class IsCurved : Prop where
  /-- The second axis has unit speed. -/
  norm_zero_one : F.norm (0, 1) = 1
  /-- A tall vector `(x, y)` is longer than its height by about `x ^ 2 / y`. -/
  tendsto_mul_norm_sub (x) : Tendsto (fun y => y * (F.norm (x, y) - y)) atTop (𝓝 (x ^ 2))

@[simp] theorem norm_zero_mk [F.IsCurved] (y : ℝ) : F.norm (0, y) = |y| := by
  simpa [IsCurved.norm_zero_one] using map_smul_eq_mul F.norm y (0, 1)

end GeodesicFunctional

end Tensor

end

/- Original module New.Model.Gaussian.Layout.GHZRate -/
@[expose] public section

/-!
# The GHZ rate of a compact set of the plane

This file opens the folder `Layout`, which prepares step 3 (the Gaussian model): it extends the
functional of step 2 from tensors with legs at finitely many points to tensors whose legs fill
regions of the plane. The folder `Rank` then draws the rows of a matrix along one segment and the
columns along another, and takes the value as a rank. Read `GHZRate` (the rate `V(S)` of a compact
set), `Basic` (layouts, which are such tensors, and their values, called sizes), `Comparison` (three
tools), `TwistedProduct` and `RateAdditivity` (`V` is additive), then `Sums`, the main file: for
layouts on a region `S`, `size ^ (1 / V(S))` has the laws of a matrix rank.

A geodesic functional `F` (`GeodesicFunctional`) gives a real value, multiplicative under Kronecker
products and log-convex in the positions, to each tensor over `K` whose legs (factors) sit at points
of ℝ². The unit or GHZ (Greenberger–Horne–Zeilinger) tensor `∑ i < m, e i ⊗ ⋯ ⊗ e i` with legs at
points `y` has the value `m ^ g`, and `g` is the GHZ rate of `y`. For two points `p`, `q` this is
the `m × m` identity matrix, and `g = F.norm (q - p)` for a norm `F.norm` (the wire metric).
`V(S) = ghzRateOn S` is the supremum over the finite sequences in `S`. Think of half the perimeter
of the convex hull; this is proved for two points and, in `Rank.Edge`, for two segments that point
to `0`, if `F` is homogeneous and `K` the integers of a number field. `V(S)` depends
only on the convex hull of `S` (`ghzRateOn_le_of_subset_convexHull`) and is convex for Minkowski
means, so continuous (`continuous_ghzRateOn`); for homogeneous `F` it scales and is subadditive for
Minkowski sums (`ghzRateOn_add_le`). The supremum norm of `ℝ × ℝ` serves only for the topology.
-/

open Real TopologicalSpace NonemptyCompacts Metric

namespace Tensor.GeodesicFunctional

variable {K : Type} [ValuedSeminormedRing K] {ι : Type} [Fintype ι] [Nonempty ι]
  (F : GeodesicFunctional K) {S T : NonemptyCompacts Plane} {y : ι → Plane}

/-- The GHZ rate is a convex function of the family of points: it is convex along geodesics of the
wire metric `F.dist` (`ghzRate_le_of_isBetween`), and straight segments are geodesics. -/
theorem convexOn_ghzRate : ConvexOn ℝ Set.univ fun y : ι → Plane => F.ghzRate y := by
  refine ⟨convex_univ, fun y _ y' _ s r hs hr sum => ?_⟩
  obtain rfl : s = 1 - r := eq_sub_of_add_eq sum
  have mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hs⟩
  exact F.ghzRate_le_of_isBetween mem fun v => F.isBetween _ _ r mem

/-- A family of points in the convex hull of `C` has at most the GHZ rate of some family in `C`, as
the rate is convex. -/
theorem exists_ghzRate_le {C : Set Plane} (h : ∀ v, y v ∈ convexHull ℝ C) :
    ∃ z : ι → Plane, (∀ v, z v ∈ C) ∧ F.ghzRate y ≤ F.ghzRate z := by
  simpa using F.convexOn_ghzRate.exists_ge_of_mem_convexHull (t := Set.univ.pi fun _ => C) (by simp)
    (by simpa [convexHull_pi] using h)

/-- The GHZ rate `V(S)` of a nonempty compact set `S ⊆ ℝ²`: the supremum of the GHZ rates of the
finite sequences of its points. So `m ^ V(S)` is the supremum of the values of `F` on the unit
tensors `∑ i < m, e i ⊗ ⋯ ⊗ e i` with factors at points of `S`. It imitates half the perimeter of
the convex hull. For two points it is their distance (`ghzRateOn_pair`); on a triangle it is at most
half the perimeter (`two_mul_ghzRateOn_triangle_le`); for homogeneous `F` it is subadditive for
Minkowski sums (`ghzRateOn_add_le`), and additive if `K` is the ring of integers of a number field
(`ghzRateOn_add`). -/
noncomputable def ghzRateOn (S : NonemptyCompacts Plane) : ℝ :=
  ⨆ y : Σ n, Fin (n + 1) → S, F.ghzRate fun i => (y.2 i : Plane)

@[bound] theorem ghzRateOn_nonneg (S) : 0 ≤ F.ghzRateOn S :=
  Real.iSup_nonneg fun _ => F.ghzRate_nonneg _

/-- A finite family of points of `S` has at most the rate of `S`. The proof shows that the supremum
in `ghzRateOn` is finite. -/
theorem ghzRate_le_ghzRateOn (h : ∀ v, y v ∈ S) : F.ghzRate y ≤ F.ghzRateOn S := by
  -- The rates are bounded by that of the corners `C` of a polygon around `S`.
  obtain ⟨C, around, -⟩ := (convex_convexHull ℝ _)
    |>.exists_subset_interior_convexHull_finset_of_isCompact S.isCompact.convexHull Filter.univ_mem
  have polygon : ↑S ⊆ convexHull ℝ (C : Set Plane) :=
    (subset_convexHull ..).trans (around.trans interior_subset)
  have bound (z : Σ n, Fin (n + 1) → S) :
      F.ghzRate (z.2 · : _ → Plane) ≤ F.ghzRate fun c : C => c :=
    have ⟨_, corners, le⟩ := F.exists_ghzRate_le fun i => polygon (z.2 i).2
    le.trans (F.ghzRate_mono (by simpa [Set.range_subset_iff] using corners))
  -- Number the family `y`.
  let e := Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := ι))).symm
  refine le_ciSup_of_le ⟨_, Set.forall_mem_range.2 bound⟩ ⟨_, fun i => ⟨_, h (e.symm i)⟩⟩ ?_
  exact F.ghzRate_mono (e.symm.surjective.range_comp y).ge

/-- A subset of the convex hull of `T` has at most the rate of `T`. -/
theorem ghzRateOn_le_of_subset_convexHull (h : ↑S ⊆ convexHull ℝ (T : Set Plane)) :
    F.ghzRateOn S ≤ F.ghzRateOn T :=
  ciSup_le fun z =>
    have ⟨_, mem, le⟩ := F.exists_ghzRate_le fun i => h (z.2 i).2
    le.trans (F.ghzRate_le_ghzRateOn mem)

@[gcongr] theorem ghzRateOn_mono (h : S ≤ T) : F.ghzRateOn S ≤ F.ghzRateOn T :=
  F.ghzRateOn_le_of_subset_convexHull (.trans h (subset_convexHull ..))

/-- The rate of two points is their distance. -/
theorem ghzRateOn_pair (p q : Plane) : F.ghzRateOn {p, q} = F.dist p q := by
  refine le_antisymm (ciSup_le fun z => F.ghzRate_mono ?_) (F.ghzRate_le_ghzRateOn (by simp))
  rw [Matrix.range_cons_cons_empty]
  exact Set.range_subset_iff.2 fun i => (z.2 i).2

@[simp] theorem ghzRateOn_singleton (p : Plane) : F.ghzRateOn {p} = 0 := by
  simpa [insert] using F.ghzRateOn_pair p p

@[simp] theorem ghzRateOn_zero : F.ghzRateOn 0 = 0 := F.ghzRateOn_singleton 0

/-- Sets of bounded rate have bounded diameter. -/
theorem exists_forall_diam_le (l : ℝ) :
    ∃ d, ∀ S, F.ghzRateOn S ≤ l → diam (S : Set Plane) ≤ d := by
  -- The rate of two points is their distance in `F.norm`, which is at least `c` times the usual
  -- one.
  obtain ⟨c, pos, normed⟩ := F.exists_mul_norm_le
  refine ⟨l / c, fun S rate =>
    diam_le_of_forall_dist_le_of_nonempty S.nonempty fun p hp q hq => (le_div_iff₀' pos).2 ?_⟩
  calc c * dist p q ≤ F.ghzRateOn {p, q} := by
        grw [dist_eq_norm', normed, F.ghzRateOn_pair, F.dist_eq_norm_sub]
    _ ≤ F.ghzRateOn S := F.ghzRateOn_mono (Set.pair_subset hp hq)
    _ ≤ l := rate

/-- **Convexity.** The Minkowski mean `a S + b T` has at most the mean of the rates. -/
theorem convexOn_ghzRateOn : ConvexOn ℝ .univ F.ghzRateOn := by
  refine ⟨convex_univ, fun S _ T _ a b ha hb sum => ciSup_le fun x => ?_⟩
  choose y hy z hz eq using fun i => mem_smul_add_smul.1 (x.2 i).2
  grw [← funext eq, ← F.ghzRate_le_ghzRateOn hy, ← F.ghzRate_le_ghzRateOn hz]
  exact F.convexOn_ghzRate.2 trivial trivial ha hb sum

/-- **Continuity.** The rate is continuous for the Hausdorff distance. -/
@[fun_prop] theorem continuous_ghzRateOn : Continuous F.ghzRateOn :=
  continuous_of_convexOn F.ghzRateOn_nonneg (fun _ _ => F.ghzRateOn_mono) F.convexOn_ghzRateOn

/-! ### Dilates and sums

From here on `F` is homogeneous (`IsHomogeneous`): moving the legs of a tensor from `y` to `t • y`,
`t > 0`, raises its value to the power `t`. The functional of step 2 has this property
(`exists_obeysLiouville`). On nonempty compact sets `S + T` is the Minkowski sum, with `0 = {0}`,
and `t • S` is the dilate (`Lib.Topology.MinkowskiSum`). -/

variable [F.IsHomogeneous] (S T)

/-- Dilating the points by `t > 0` multiplies the GHZ rate by `t`. -/
theorem ghzRate_smul (y : ι → Plane) {t : ℝ} (ht : 0 < t) :
    F.ghzRate (t • y) = t * F.ghzRate y := by
  rw [Functional.ghzRate, IsHomogeneous.comap_smul y _ ht,
    logb_rpow_eq_mul_logb_of_pos (by simp [F.comap_ghz, exp_pos])]
  rfl

/-- Dilating a compact set `S` by `t ≥ 0` multiplies its GHZ rate by `t`: `V(t S) = t V(S)`. -/
theorem ghzRateOn_smul {t : ℝ} (ht : 0 ≤ t) : F.ghzRateOn (t • S) = t * F.ghzRateOn S := by
  -- The dilates `t y` of the finite families in `S` lie in `t S`. Apply this to `t` and to `t⁻¹`.
  have ge (S) {t : ℝ} (pos : 0 < t) : t * F.ghzRateOn S ≤ F.ghzRateOn (t • S) := by
    rw [ghzRateOn, mul_iSup_of_nonneg pos.le]
    exact ciSup_le fun y => (F.ghzRate_smul _ pos).ge.trans <|
      F.ghzRate_le_ghzRateOn fun i => Set.smul_mem_smul_set (y.2 i).2
  obtain rfl | pos := ht.eq_or_lt
  · simp
  refine le_antisymm ?_ (ge S pos)
  simpa [pos.ne', inv_mul_le_iff₀ pos] using ge (t • S) (inv_pos.2 pos)

/-- **Subadditivity.** The rate of a Minkowski sum `S + T` is at most the sum of the rates, as
`S + T` is the mean of `2 S` and `2 T`. Equality, over the integers of a number field, is
`ghzRateOn_add`. -/
theorem ghzRateOn_add_le : F.ghzRateOn (S + T) ≤ F.ghzRateOn S + F.ghzRateOn T := by
  have mean : F.ghzRateOn ((2⁻¹ : ℝ) • (2 : ℝ) • S + (2⁻¹ : ℝ) • (2 : ℝ) • T) ≤ _ :=
    F.convexOn_ghzRateOn.2 trivial trivial (by simp) (by simp) (by norm_num)
  simpa [F.ghzRateOn_smul, smul_smul] using mean

/-- The rate is invariant under translation: by subadditivity no translation raises it. -/
@[simp] theorem ghzRateOn_singleton_add (c : Plane) : F.ghzRateOn ({c} + S) = F.ghzRateOn S := by
  have le (S c) : F.ghzRateOn ({c} + S) ≤ F.ghzRateOn S := by simpa using F.ghzRateOn_add_le {c} S
  have back : S ≤ {-c} + ({c} + S) := fun p hp => by simpa
  exact (le S c).antisymm ((F.ghzRateOn_mono back).trans (le ..))

end Tensor.GeodesicFunctional


end

/- Original module New.Model.Gaussian.Layout.Basic -/
@[expose] public section

/-!
# Layouts and their size

This file, in step 3 (the Gaussian model), extends a functional to tensors whose legs fill a region
of the plane. The folder `Rank` draws labelled matrices in the plane and takes these sizes as their
ranks. `Gaussian.Main` has the reading order of step 3 and what it needs from step 2. Notation of
steps 1 and 2: `TensorClass K V` holds the classes of tensors with legs at points of `V`, `classOf`
is the class of weighted samples with partitions, `push g` moves legs along `g`, and `+` is the
Kronecker product, as logarithms of values add.

Let `K` be a ring with a non-archimedean absolute value (`ValuedSeminormedRing`) and `F` a
geodesic functional (`GeodesicFunctional`): a multiplicative, monotone real function of tensors over
`K` with legs at points of the plane, like a point of Strassen's asymptotic spectrum. A *layout* on
a finite set `Ω` of samples gives a partition of `Ω` at each point, trivial outside a compact set,
the *support* `L.support`. With weights `μ : Ω → K`, a finite set of points carries the tensor
whose leg at `p` is indexed by the classes at `p`; `Layout.size` is the supremum of `F` over these
(in this folder "size" has no other sense). Main results, marked in bold below: the size does not
grow if indices are dropped or identified (`size_le_of_isSimulatedBy`), it is multiplicative
(`size_prod`) and log-convex in the positions (`size_le_rpow_mul_rpow`). Let `V` be the GHZ rate
(`ghzRateOn`): the discrete partition on `S`, with `Ω` nonempty and all weights one, has size
`#Ω ^ V(S)` (`size_discreteOn`), and a sum of `m` terms has at most `m ^ V(L.support)` times the
largest size (`size_sum_le_mul_exp_rate_of_size_le`).
-/

open Finset Tensor Partitions Filter Topology TopologicalSpace Real
open Fintype (card)

noncomputable section

namespace Gaussian

/-- A layout: a partition of the samples `Ω` at every point of the plane, trivial outside a compact
set. Picture: the partition at `p` says which samples an observer at `p` can tell apart. The point
`p` *knows* a function `c` of the sample if `c` is constant on the classes at `p`, in Lean
`L.partitionAt p ≤ .ker c` (for partitions `≤` means finer). Example: an `m × n` matrix is a family
of weights on the layout on pairs `(i, j)` in which one point knows `i`, another `j`,
and the others nothing. -/
structure Layout (Ω : Type) : Type where
  /-- The support: a compact set of points of the plane (not places of a field) outside which all
  partitions are trivial. -/
  support : NonemptyCompacts Plane
  /-- The equivalence relation on the samples at a point. -/
  partitionAt : Partitions Plane Ω
  /-- Outside `support` all samples are equivalent. -/
  partitionAt_of_notMem {p : Plane} (hp : p ∉ support) (s t : Ω) : partitionAt p s t

namespace Layout

variable {Ω Θ W : Type} (L : Layout Ω) (S : NonemptyCompacts Plane)

/-! ### Constructions -/

/-- The layout with partition `Y p` at each point `p` of `S`, trivial elsewhere. -/
@[simps] def on (Y : Plane → Setoid Ω) : Layout Ω where
  support := S
  partitionAt p :=
    ⟨fun s t => p ∈ S → Y p s t, fun _ _ => (Y p).refl' _, fun h hp => (Y p).symm' (h hp),
    fun h h' hp => (Y p).trans' (h hp) (h' hp)⟩
  partitionAt_of_notMem hp _ _ := (absurd · hp)

/-- The layout that is discrete at the points of `S` and trivial elsewhere: a sample in `Ω` shared
by the points of `S`. With all weights one its tensors are unit (GHZ) tensors. -/
abbrev discreteOn (Ω : Type) : Layout Ω := on S fun _ => ⊥

/-- The pointwise common refinement of two layouts, on the union of their supports. -/
@[simps support] def commonRefinement (L L' : Layout Ω) : Layout Ω where
  support := L.support ⊔ L'.support
  partitionAt := L.partitionAt ⊓ L'.partitionAt
  partitionAt_of_notMem hp s t :=
    ⟨L.partitionAt_of_notMem (hp <| .inl ·) s t, L'.partitionAt_of_notMem (hp <| .inr ·) s t⟩

/-- The layout on `Θ` whose partitions are the pullbacks of those of `L` along `f : Θ → Ω`. -/
@[simps support] def comap (f : Θ → Ω) : Layout Θ :=
  { L with
    partitionAt p := (L.partitionAt p).comap f
    partitionAt_of_notMem hp _ _ := L.partitionAt_of_notMem hp _ _ }

/-- The layout `L` refined, at the points of `S`, by the fibres of a function `c` of the sample: the
points of `S` are *told* the value of `c`, and then know it. -/
abbrev refineByFibres (c : Ω → Θ) (S : NonemptyCompacts Plane) : Layout Ω :=
  L.commonRefinement ((discreteOn S Θ).comap c)

/-- The layout on pairs of samples with the product partition at each point. -/
abbrev prod (L' : Layout Θ) : Layout (Ω × Θ) :=
  (L.comap Prod.fst).commonRefinement (L'.comap Prod.snd)

/-- The layout on `n`-tuples of samples with the `n`-th power of the partition at each point. -/
@[simps support] def pow (n : ℕ) : Layout (Fin n → Ω) :=
  { L with
    partitionAt := .pi fun _ => L.partitionAt
    partitionAt_of_notMem hp _ _ _ := L.partitionAt_of_notMem hp _ _ }

section Knowledge

variable {L} {p : Plane}

@[simp] theorem partitionAt_commonRefinement {L' : Layout Ω} {s t} :
    (L.commonRefinement L').partitionAt p s t ↔ L.partitionAt p s t ∧ L'.partitionAt p s t := .rfl

@[simp] theorem partitionAt_comap {f : Θ → Ω} {s t} :
    (L.comap f).partitionAt p s t ↔ L.partitionAt p (f s) (f t) := .rfl

@[simp] theorem partitionAt_pow {n s t} :
    (L.pow n).partitionAt p s t ↔ ∀ l, L.partitionAt p (s l) (t l) := .rfl

/-- The points that are told `c` know it. -/
theorem refineByFibres_le_ker {c : Ω → Θ} {S} (hp : p ∈ S) :
    (L.refineByFibres c S).partitionAt p ≤ .ker c :=
  fun _ _ known => known.2 hp

/-- To show that two samples are equivalent at `p`, one may assume that `p` lies in the support. -/
theorem partitionAt_of_mem_imp {s t} (h : p ∈ L.support → L.partitionAt p s t) :
    L.partitionAt p s t :=
  (em _).elim h (L.partitionAt_of_notMem · s t)

end Knowledge

/-! ### The size

Notation from `Lib.AsymptoticSpectrum.Tensor`. For `κ : Partitions W Ω`, a partition of `Ω` for each
leg `w : W`, and weights `μ`, the tensor is `classOf κ μ : TensorClass K W`; `HasFiniteSupport` says
that almost all partitions are trivial. On `TensorClass` the Kronecker product is written `+`, and
`μ ⊠ ν` are its weights. `F.comap y T` is the value of `T` with the leg `w` placed at `y w`.
`abv K` is the absolute value. -/

variable {K : Type} [ValuedSeminormedRing K] [Fintype Ω] [Fintype Θ]

/-- The tensor `∑ s, μ s • ⨂ p ∈ P, (class of s at p)` that the layout and the weights `μ`
define on a finite set `P` of points. -/
abbrev tensorOn (μ : Ω → K) (P : Finset Plane) : TensorClass K Plane :=
  classOf (L.partitionAt.restrict P) μ

/-- The size of the layout with weights `μ`: the supremum, over finite sets `P` of points, of the
values of `F` on the tensors on `P`. It extends `F` to tensors whose legs fill a region. The
supremum is finite (`apply_tensorOn_le_mul_exp`). Example: `m` samples of weight one, told apart at
`p` and `q` only, form the `m × m` identity matrix, of size `m ^ F.norm (q - p)` (`size_discreteOn`,
`ghzRateOn_pair`). -/
def size (F : GeodesicFunctional K) (μ : Ω → K) : ℝ := ⨆ P, F (L.tensorOn μ P)

variable {L S} {L' L'' : Layout Ω} {X : Layout Θ} (F : GeodesicFunctional K) {μ : Ω → K} {ν : Θ → K}
  {P : Finset Plane} {b : ℝ}

@[bound] theorem size_nonneg (L : Layout Ω) (μ : Ω → K) : 0 ≤ L.size F μ :=
  iSup_nonneg fun _ => F.nonneg _

/-! ### The size as a limit -/

/-- The value of the tensor on `P` grows with the set of the points of `P` in the support. -/
theorem apply_tensorOn_mono {Q : Finset Plane} (h : ∀ p ∈ P, p ∈ L.support → p ∈ Q) :
    F (L.tensorOn μ P) ≤ F (L.tensorOn μ Q) :=
  F.isAsympMonotone.monotone <| IsSimulatedBy.of_le fun p _ _ known => restrict_apply.2 fun hp =>
    partitionAt_of_mem_imp fun mem => restrict_apply.1 known (h p hp mem)

/-- The sum rule (`apply_sum_le`) for the tensors of a layout. Let `F` be at most `b ≥ 0` on the
tensors that the weights `μ i`, `i ∈ s`, define on finite sets of points. Then it is at most
`b * exp (V log #s)` on those of the sum of the `μ i`, for the GHZ rate `V = F.ghzRateOn L.support`.
The bound is `b * #s ^ V` for nonempty `s`, and `b` for empty `s`, as `log 0 = 0`. -/
theorem apply_tensorOn_sum_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ∀ Q, F (L.tensorOn (μ i) Q) ≤ b) (P : Finset Plane) :
    F (L.tensorOn (∑ i ∈ s, μ i) P) ≤ b * exp (F.ghzRateOn L.support * log #s) := by
  -- Pass to a nonempty finite subset `Q` of the support, and use the sum rule there.
  classical
  obtain ⟨o, ho : o ∈ L.support⟩ := L.support.nonempty
  let Q := insert o {p ∈ P | p ∈ L.support}
  have : Nonempty Q := (insert_nonempty ..).to_subtype
  have inside : ∀ p ∈ Q, p ∈ L.support := by simp [Q, ho]
  calc _ ≤ F (L.tensorOn (∑ i ∈ s, μ i) Q) := apply_tensorOn_mono F (by simp +contextual [Q])
    _ ≤ b * exp (F.ghzRate ((↑) : Q → Plane) * log #s) := F.apply_sum_le _ s hb (h · · Q)
    _ ≤ _ := by grw [F.ghzRate_le_ghzRateOn fun p : Q => inside p p.2]

/-- If the weights have absolute value at most `b`, every tensor of the layout has the value at
most `b * #Ω ^ V`, for the rate `V` of `L.support`. -/
theorem apply_tensorOn_le_mul_exp (L : Layout Ω) {b : NNReal} (le : ∀ s, abv K (μ s) ≤ b) (P) :
    F (L.tensorOn μ P) ≤ b * exp (F.ghzRateOn L.support * log (card Ω)) := by
  -- The tensor is a sum of single samples, each below a scalar in the order `≤` of classes.
  classical
  rw [← univ_sum_single μ]
  refine apply_tensorOn_sum_le F univ _ b.coe_nonneg (fun s _ Q => ?_) P
  grw [F.isAsympMonotone.monotone (IsSimulatedBy.single ..).classOf_le, F.apply_scalar_le, le]

/-- With weights of absolute value at most one the size is at most `#Ω ^ V`, for the rate `V` of
`L.support`. -/
theorem size_le_exp (L : Layout Ω) (integral : ∀ s, abv K (μ s) ≤ 1) :
    L.size F μ ≤ exp (F.ghzRateOn L.support * log (card Ω)) :=
  ciSup_le (by simpa using apply_tensorOn_le_mul_exp F L integral)

/-- The tensors of a layout have bounded values, so each is at most the size. -/
theorem apply_tensorOn_le_size (P : Finset Plane) : F (L.tensorOn μ P) ≤ L.size F μ :=
  have ⟨_, le⟩ := Finite.exists_le (abv K ∘ μ)
  le_ciSup ⟨_, Set.forall_mem_range.2 (apply_tensorOn_le_mul_exp F L le)⟩ P

/-- Multiplying the weights by `c` multiplies the size at most by the absolute value of `c`. -/
theorem size_smul_le (L : Layout Ω) (c : K) (μ : Ω → K) :
    L.size F (c • μ) ≤ abv K c * L.size F μ := ciSup_le fun P => by
  grw [tensorOn, classOf_smul, F.apply_add, F.apply_scalar_le, apply_tensorOn_le_size]
  bound

/-- The values of the tensors tend to the size of the layout as the finite set of points grows. -/
theorem tendsto_size (L : Layout Ω) (μ : Ω → K) :
    Tendsto (fun P => F (L.tensorOn μ P)) atTop (𝓝 (L.size F μ)) :=
  tendsto_atTop_ciSup (fun _ _ le => apply_tensorOn_mono F fun _ hp _ => le hp)
    ⟨_, Set.forall_mem_range.2 (apply_tensorOn_le_size F)⟩

/-! ### Simulation

An *image* of a tensor is obtained by applying a matrix with entries `0` and `1` to each leg; for a
matrix `M` the images are the `P M Q`. The tensor `(κ, ν)` is *simulated* by `(κ', μ)`, in Lean
`IsSimulatedBy κ ν κ' μ`, if after any merging of legs each image of the first is an image
of the second. This holds if the first arises from the second by matrices with entries `0`, `1` and
at most one `1` for each old index, that is, by dropping or identifying indices on each leg.
Example: the matrix with the rows `(a b)`, `(c d)` simulates `(a b)` and `(a + c, b + d)`. -/

/-- A finite set `Ω` has finitely many partitions. -/
instance : Finite (Setoid Ω) := .of_injective (fun Y => Y.r) fun _ _ => Setoid.eq_iff_rel_eq.2

/-- Take a tensor with the weights `ν` and the partitions `κ`, trivial at all but finitely many
points of the plane. Let the layout `L` with the weights `μ` simulate it (`IsSimulatedBy`): after
any merging of legs, whatever arises from the tensor by 0-1 matrices arises from `L` and `μ`. Then
the value of `F` on the tensor is at most the size of the layout. -/
theorem le_size_of_isSimulatedBy {κ : Partitions Plane Θ} [κ.HasFiniteSupport]
    (h : IsSimulatedBy κ ν L.partitionAt μ) : F (classOf κ ν) ≤ L.size F μ := by
  -- Let `Q` hold the points `P` that carry legs of `κ` and one point for each partition that occurs
  -- in `L`. Send each other point to the point of `Q` chosen for its partition.
  classical
  obtain ⟨P, support⟩ := κ.exists_restrict_eq
  let Q := P ∪ (Set.finite_range L.partitionAt.invFun).toFinset
  let r (p : Plane) := if p ∈ Q then p else L.partitionAt.invFun (L.partitionAt p)
  have same (p) : r p ∈ Q ∧ L.partitionAt (r p) = L.partitionAt p := by
    unfold r
    split <;> simp_all [Q, Function.apply_invFun_apply]
  -- Merging points along `r` refines `κ`, as `r` fixes `P`. It makes `L` coarser than its
  -- restriction to `Q`, as `r p ∈ Q` has the partition of `p`.
  have fixed : κ.push r ≤ κ.restrict P :=
    le_push_iff.2 fun p _ _ known => push_apply.1 known p (by simp [r, Q])
  have restricted : L.partitionAt.restrict Q ≤ L.partitionAt.push r :=
    le_push_iff.2 fun p _ _ known => (same p).2.le (restrict_apply.1 known (same p).1)
  -- So `κ` is simulated by `κ.push r`, this by the merged `L`, and this by `L` on `Q`.
  have simulated : IsSimulatedBy κ ν (L.partitionAt.restrict Q) μ :=
    .trans (.of_le (fixed.trans_eq support)) (.trans (h.push r) (.of_le restricted))
  exact (F.isAsympMonotone.monotone simulated.classOf_le).trans (apply_tensorOn_le_size F Q)

/-- **Monotonicity.** The size is monotone for simulation. So it does not grow if samples are
renamed or identified, partitions are coarsened, or the weights are set to zero outside a union of
classes at one point. -/
theorem size_le_of_isSimulatedBy (h : IsSimulatedBy X.partitionAt ν L.partitionAt μ) :
    X.size F ν ≤ L.size F μ :=
  ciSup_le fun _ => le_size_of_isSimulatedBy F (.trans (.of_le le_restrict) h)

/-- Place the legs of a tensor at points `y v` where `L` refines their partitions. Its value is at
most the size of the layout. -/
theorem comap_le_size {κ : Partitions W Ω} [κ.HasFiniteSupport] {y : W → Plane}
    (h : ∀ v, L.partitionAt (y v) ≤ κ v) : F.comap y (classOf κ μ) ≤ L.size F μ :=
  le_size_of_isSimulatedBy F (.of_le (le_push_iff.2 h))

/-- If at every point the partition of `L` refines that of `L'`, the size of `L'` is at most that of
`L`. -/
theorem size_le_of_partitionAt (h : ∀ p s t, L.partitionAt p s t → L'.partitionAt p s t) :
    L'.size F μ ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.of_le h)

/-- Let `f` be injective, with all samples with `μ ≠ 0` in its image, and `ν = μ ∘ f`. If on the
samples with `ν ≠ 0` the partitions of `X` are the pull-backs of those of `L`, the two sizes are
equal. -/
theorem size_eq_of_injective {f : Θ → Ω} (hf : f.Injective)
    (support : ∀ s, μ s ≠ 0 → s ∈ Set.range f) (coeff : ∀ t, ν t = μ (f t))
    (known : ∀ p s t, ν s ≠ 0 → ν t ≠ 0 → (L.partitionAt p (f s) (f t) ↔ X.partitionAt p s t)) :
    L.size F μ = X.size F ν :=
  have ⟨le, ge⟩ := IsSimulatedBy.and_of_injective hf support coeff known
  (size_le_of_isSimulatedBy F ge).antisymm (size_le_of_isSimulatedBy F le)

/-- Restricting the weights to an event that is a union of classes at one point does not
increase the size. -/
theorem size_ite_le_of_le_ker {E : Ω → Prop} [DecidablePred E] {p : Plane}
    (hE : L.partitionAt p ≤ .ker E) :
    L.size F (fun s => if E s then μ s else 0) ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.ite hE)

/-! ### Products and convexity -/

/-- **Products.** The size is multiplicative for products of layouts and weights. -/
theorem size_prod (L : Layout Ω) (X : Layout Θ) (μ : Ω → K) (ν : Θ → K) :
    (L.prod X).size F (μ ⊠ ν) = L.size F μ * X.size F ν := by
  have product (P) : (L.prod X).tensorOn (μ ⊠ ν) P = L.tensorOn μ P + X.tensorOn ν P :=
    classOf_congr (.refl _) (by simp) (by simp [imp_and])
  refine tendsto_nhds_unique (tendsto_size F _ (μ ⊠ ν)) ?_
  simpa [product] using (tendsto_size F L μ).mul (tendsto_size F X ν)

/-- The size is multiplicative for finite products. Here the samples of `X` correspond by `e` to
tuples of samples of the layouts `L i`, and at each point `X` has the product partition. -/
theorem size_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (L : ∀ i, Layout (Ω i)) (μ : ∀ i, Ω i → K) (e : Θ ≃ ∀ i, Ω i)
    (known : ∀ p s t, X.partitionAt p s t ↔ ∀ i, (L i).partitionAt p (e s i) (e t i)) :
    X.size F (fun s => ∏ i, μ i (e s i)) = ∏ i, (L i).size F (μ i) := by
  have product (P) : X.tensorOn (fun s => ∏ i, μ i (e s i)) P = ∑ i, (L i).tensorOn (μ i) P :=
    (classOf_congr e (by simp) (by simp [known, forall_comm (α := ι)])).trans (classOf_pi ..)
  refine tendsto_nhds_unique (tendsto_size ..) ?_
  simpa [product] using tendsto_finsetProd _ fun i _ => tendsto_size F (L i) (μ i)

theorem size_pow (L : Layout Ω) (μ : Ω → K) (n : ℕ) :
    (L.pow n).size F (fun s => ∏ l, μ (s l)) = L.size F μ ^ n :=
  (size_eq_prod F (fun _ : Fin n => L) (fun _ => μ) (.refl _) fun _ _ _ => .rfl).trans (by simp)

section Mean

omit [Fintype Ω] [Fintype Θ]
variable {θ θ' : ℝ} {M M' : Layout Θ}

variable (θ θ' L L') in
/-- The *mean* of `L` and `L'` in the proportions `θ`, `θ'`: the point `p` knows what both `L` knows
at `a` and `L'` at `b`, for all pairs with `θ a + θ' b = p`. The join `⊔` is the finest partition
that both refine. Example: if `L`, `L'` have the partition `Y` on `S`, `S'` and the trivial one
elsewhere, the mean has `Y` on `θ S + θ' S'`. -/
@[instance_reducible]
def mean : Partitions Plane Ω :=
  push (fun v : Plane × Plane => L.partitionAt v.1 ⊔ L'.partitionAt v.2) fun v => θ • v.1 + θ' • v.2

/-- If `L` at `a` and `L'` at `b` refine `Y`, so does the mean at `θ a + θ' b`. -/
theorem mean_le {a b p Y} (eq : θ • a + θ' • b = p) (ha : L.partitionAt a ≤ Y)
    (hb : L'.partitionAt b ≤ Y) : L.mean L' θ θ' p ≤ Y :=
  fun _ _ known => sup_le ha hb (push_apply.1 known (a, b) eq)

/-- Let the mean of `L` and `L'` refine `L''`. If `M` and `M'` refine the pullbacks of `L` and `L'`,
their mean refines the pullback of `L''`. -/
theorem mean_le_comap (h : L.mean L' θ θ' ≤ L''.partitionAt) (f : Θ → Ω)
    (left : M.partitionAt ≤ (L.comap f).partitionAt)
    (right : M'.partitionAt ≤ (L'.comap f).partitionAt) :
    M.mean M' θ θ' ≤ (L''.comap f).partitionAt := by
  -- For `θ a + θ' b = p`, both `M` at `a` and `M'` at `b` refine the pullback of the join.
  refine fun p _ _ known => h p (push_apply.2 fun (a, b) eq => ?_)
  exact mean_le eq ((left a).trans (Setoid.comap_monotone f le_sup_left))
    ((right b).trans (Setoid.comap_monotone f le_sup_right)) known

end Mean

/-- **Log-convexity.** Let `θ, θ' ≥ 0` have sum one. If the mean of `L` and `L'` refines `L''`, then
`size L'' ≤ size L ^ θ * size L' ^ θ'`. -/
theorem size_le_rpow_mul_rpow {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (h : L.mean L' θ θ' ≤ L''.partitionAt) : L''.size F μ ≤ L.size F μ ^ θ * L'.size F μ ^ θ' := by
  -- Put a leg at `p ∈ P` for each partition that `L` and `L'` refine at two points with the mean
  -- `p`. Together these legs determine the class at `p`, and the value of their tensor is
  -- log-convex in their positions.
  refine ciSup_le fun P => ?_
  let Leg := {v : P × Setoid Ω //
    ∃ a b, θ • a + θ' • b = (v.1 : Plane) ∧ L.partitionAt a ≤ v.2 ∧ L'.partitionAt b ≤ v.2}
  choose a b centre left right using fun v : Leg => v.2
  let T := classOf (fun v : Leg => v.1.2) μ
  have sees : L''.tensorOn μ P ≤ T.push (θ • a + θ' • b) := by
    refine IsSimulatedBy.of_le fun p s t same => ?_
    -- For each pair of points with the mean `p`, the join of the two partitions is a leg at `p`.
    refine restrict_apply.2 fun hp => h p (push_apply.2 fun (x, y) eq => ?_)
    let join : Leg :=
      ⟨(⟨p, hp⟩, L.partitionAt x ⊔ L'.partitionAt y), x, y, eq, le_sup_left, le_sup_right⟩
    exact push_apply.1 same join (centre join)
  calc _ ≤ F.comap (θ • a + θ' • b) T := F.isAsympMonotone.monotone sees
    _ ≤ F.comap a T ^ θ * F.comap b T ^ θ' := F.comap_le_rpow_mul_rpow T a b hθ hθ' add_eq
    _ ≤ _ := by grw [comap_le_size F left, comap_le_size F right] <;> bound

/-! ### Sums and shared samples -/

/-- **Sums.** If `m` families of weights give sizes at most `b`, their sum gives a size at most
`b * m ^ V`, for the rate `V` of `L.support`. -/
theorem size_sum_le_mul_exp_rate_of_size_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, L.size F (μ i) ≤ b) :
    L.size F (∑ i ∈ s, μ i) ≤ b * exp (F.ghzRateOn L.support * log #s) :=
  ciSup_le <| apply_tensorOn_sum_le F s μ hb fun i hi Q =>
    (apply_tensorOn_le_size F Q).trans (h i hi)

/-- If all points of `S` tell all samples apart, the size for the weights one is at least
`#Ω ^ V`, for the rate `V = F.ghzRateOn S`. -/
theorem exp_le_size [Nonempty Ω] (discrete : ∀ p ∈ S, L.partitionAt p ≤ ⊥) :
    exp (F.ghzRateOn S * log (card Ω)) ≤ L.size F (1 : Ω → K) := by
  -- Each finite sequence of points of `S` carries a GHZ tensor.
  have carried (y : Σ n, Fin (n + 1) → S) :
      exp (F.ghzRate (y.2 · : _ → Plane) * log (card Ω)) ≤ L.size F 1 :=
    (F.comap_ghz ..).ge.trans (comap_le_size F fun i => discrete _ (y.2 i).2)
  have pos : 0 < L.size F 1 := (exp_pos _).trans_le (carried (Classical.arbitrary _))
  rw [← le_log_iff_exp_le pos, GeodesicFunctional.ghzRateOn, iSup_mul_of_nonneg (by positivity)]
  exact ciSup_le fun y => (le_log_iff_exp_le pos).2 (carried y)

/-- **Shared samples.** The discrete partition on `S`, with all weights one, has the size
`#Ω ^ V`, for the rate `V = F.ghzRateOn S`: its tensors are unit (GHZ) tensors. -/
theorem size_discreteOn [Nonempty Ω] (S) :
    (discreteOn S Ω).size F 1 = exp (F.ghzRateOn S * log (card Ω)) :=
  (size_le_exp F _ (by simp)).antisymm (exp_le_size F fun _ hp _ _ known => known hp)

/-- A further index in `Θ`, shared by the points of `S`, multiplies the size by
`#Θ ^ F.ghzRateOn S`. -/
theorem size_prod_discreteOn [Nonempty Θ] (L : Layout Ω) (μ : Ω → K) (S) :
    (L.prod (discreteOn S Θ)).size F (fun s => μ s.1) =
      L.size F μ * exp (F.ghzRateOn S * log (card Θ)) := by
  rw [← size_discreteOn, ← size_prod, kron_one]

end Layout

end Gaussian

end
end

/- Original module New.Model.Gaussian.Layout.Comparison -/
@[expose] public section

/-!
# Rules for the size of a layout: dilation, types, degeneration

This file, in step 3 (the Gaussian model), gives three tools for comparing sizes of layouts; the
size itself is defined in `Layout.Basic`. A layout `L` is a partition of a finite set `Ω` of
samples at each point of `ℝ²`, trivial outside the support `L.support`; a point *knows* a function
that is constant on its classes. The size `L.size F μ` is the supremum of a geodesic functional `F`
over the tensors that weights `μ : Ω → K` define on finite sets of points, and `V` is the GHZ rate
(`ghzRateOn`).

* Dilation (`rpow_le_size_of_smul_add`): for homogeneous `F` the dilate of `L` by `t > 0` has at
  least the size `size L ^ t`. `TwistedProduct` uses this to shrink a layout towards a point.
* Types (`size_le_of_types`): cut the `n`-th power of the tensor into parts that permutations of
  the `n` factors preserve. If all parts have size at most `b ^ n`, for all `n`, the size is at
  most `b`. It computes the size of a direct sum (`size_indexed`) and serves `Rank.MatrixLayout`.
* Degeneration (`size_ite_le_of_sum_nonneg`): if points know integers whose sum is nonnegative,
  keeping only the samples with the sum zero does not raise the size; so the diagonal of a
  triangular matrix has at most the size of the matrix. This is combinatorial degeneration
  (Christandl–Vrana–Zuiddam 2017, Prop. 4.10). `Sums` uses it for the rate of three points and
  for block triangular tensors.
-/

open Finset Tensor Real Filter Topology Discrete
open Fintype (card)

namespace Gaussian.Layout

variable {K Ω ι : Type} [ValuedSeminormedRing K] [Fintype Ω]
    (F : GeodesicFunctional K)
  {L L' : Layout Ω} {μ : Ω → K} {b : ℝ}

/-- **Dilation.** Let `F` be homogeneous: dilating the positions of the legs by `t > 0` raises the
value of a tensor to the power `t`. If `L'` at `t p + c` refines `L` at `p` for all `p`, then
`size L ^ t ≤ size L'`. -/
theorem rpow_le_size_of_smul_add [F.IsHomogeneous] {t : ℝ} (ht : 0 < t) (c : Plane)
    (h : ∀ p, L'.partitionAt (t • p + c) ≤ L.partitionAt p) : L.size F μ ^ t ≤ L'.size F μ := by
  -- Move the tensor on each finite set `P` of points.
  refine le_of_tendsto' ((tendsto_size F L μ).rpow_const (.inr ht.le)) fun P => ?_
  calc F (L.tensorOn μ P) ^ t = F.comap (t • · + c) (L.tensorOn μ P) := by
        simpa [F.comap_add_const] using!
          (GeodesicFunctional.IsHomogeneous.comap_smul (F := F) id _ ht).symm
    _ ≤ _ := comap_le_size F fun p => (h p).trans (Partitions.le_restrict p)

/-- If `F` is homogeneous and `L'` at `p + c` refines `L` at `p` for all `p`, then
`size L ≤ size L'`. -/
theorem size_le_of_add [F.IsHomogeneous] (c : Plane)
    (h : ∀ p, L'.partitionAt (p + c) ≤ L.partitionAt p) : L.size F μ ≤ L'.size F μ := by
  simpa using rpow_le_size_of_smul_add F one_pos c (by simpa using h)

/-- **Convexity.** Let the layouts `L x` depend on a parameter, and let the mean of `L x` and `L y`
refine the layout at the mean of `x` and `y`, for all real proportions with the sum one. Then the
size is a convex function of `x`. -/
theorem convexOn_size {E : Type} [AddCommMonoid E] [SMul ℝ E] {L : E → Layout Ω}
    (h : ∀ x y θ θ', θ + θ' = 1 → (L x).mean (L y) θ θ' ≤ (L (θ • x + θ' • y)).partitionAt) :
    ConvexOn ℝ .univ fun x => (L x).size F μ :=
  ⟨convex_univ, fun x _ y _ θ θ' hθ hθ' sum =>
    (size_le_rpow_mul_rpow F hθ hθ' sum (h x y θ θ' sum)).trans
      (geom_mean_le_arith_mean2_weighted hθ hθ' (size_nonneg ..) (size_nonneg ..) sum)⟩

/-! ### Sums and types

Both lemmas come from the bound for sums in `Layout.Basic`. The first serves
`Spreading.CutTightSet`. -/

/-- If the weights `μ` and their part off an event `E` give sizes at most `b`, the part on `E` gives
a size at most `b * 2 ^ V`, where `V` is the GHZ rate (`ghzRateOn`) of the support. -/
theorem size_ite_le_of_compl {E : Ω → Prop} [DecidablePred E] (all : L.size F μ ≤ b)
    (rest : L.size F (fun s => if E s then 0 else μ s) ≤ b) :
    L.size F (fun s => if E s then μ s else 0) ≤ b * exp (F.ghzRateOn L.support * log 2) := by
  -- The part on `E` is a sum of two terms of size at most `b`: `μ` and minus the part `ν` off `E`.
  set ν := fun s => if E s then 0 else μ s
  have negative : L.size F ((-1 : K) • ν) ≤ b :=
    (size_smul_le F L (-1) ν).trans (by simpa using rest)
  calc _ = L.size F (∑ i, ![μ, (-1 : K) • ν] i) :=
        congrArg _ (funext fun s => by by_cases h : E s <;> simp [ν, h])
    _ ≤ _ := size_sum_le_mul_exp_rate_of_size_le F _ _ ((size_nonneg ..).trans all)
        fun i _ => by fin_cases i <;> assumption

variable [Fintype ι]

/-- **Bounds by types.** A *word* is a tuple `s : Fin n → Ω` of samples; the `n`-th power of the
tensor gives it the weight `∏ l, μ (s l)`. Let `τ` be a function of words that is invariant under
permutation of the positions, such as the *type* in the sense of information theory (how often each
sample occurs). If for every `n` the part of the power on each nonempty fibre of `τ` has size at
most `b ^ n`, then the size is at most `b`. Example: for two samples the type cuts the power into
`n + 1` parts, as in the binomial theorem. -/
theorem size_le_of_types {T : ℕ → Type} [∀ n, DecidableEq (T n)]
    (τ : ∀ {n : ℕ}, (Fin n → Ω) → T n)
    (hτ : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Ω), τ (σ • s) = τ s) (hb : 0 ≤ b)
    (h : ∀ n (w : Fin n → Ω),
      (L.pow n).size F (fun s => if τ s = τ w then ∏ l, μ (s l) else 0) ≤ b ^ n) :
    L.size F μ ≤ b := by
  -- There are only polynomially many fibres, and a polynomial factor is lost in the `n`-th root.
  refine le_of_forall_pow_le_pow_mul_exp (c := 0)
    (d := F.ghzRateOn L.support * card Ω) hb fun n _ => ?_
  let types := univ.image (τ (n := n))
  have few : log #types ≤ card Ω * log (n + 1) := by
    simpa using log_natCast_le_log_natCast (card_image_le_of_smul hτ)
  -- The power is the sum of its parts on the fibres.
  calc L.size F μ ^ n
    _ = (L.pow n).size F (∑ i ∈ types, fun s => if τ s = i then ∏ l, μ (s l) else 0) := by
        simp [types, sum_fn, size_pow]
    _ ≤ b ^ n * exp (F.ghzRateOn L.support * log #types) :=
        size_sum_le_mul_exp_rate_of_size_le F _ _ (by positivity) (by simpa [types] using h n)
    _ ≤ _ := by
        grw [few, zero_add, mul_assoc]
        bound

/-! ### Degeneration -/

/-- **Degeneration.** Let points `p i` know integer-valued functions `f i` whose sum is nonnegative
where `μ ≠ 0`. Restricting `μ` to the event that the sum vanishes does not increase the size,
although no single point may know this event. Example: one point knows the row `i` and another the
column `j` of an upper triangular matrix; with `-i` and `j` the restriction is its diagonal. -/
theorem size_ite_le_of_sum_nonneg {p : ι → Plane} {f : ι → Ω → ℤ}
    (knows : ∀ i, L.partitionAt (p i) ≤ .ker (f i)) (nonneg : ∀ s, μ s ≠ 0 → 0 ≤ ∑ i, f i s) :
    L.size F (fun s => if ∑ i, f i s = 0 then μ s else 0) ≤ L.size F μ := by
  -- In a power the event says that the totals of the `f i` along a word add up to zero (below).
  -- Fix each total to be that of a word `w` (bound by types); the point `p i` can check its own.
  classical
  let total {n} (s : Fin n → Ω) (i) := ∑ l, f i (s l)
  refine size_le_of_types F total (fun σ s => funext fun i => Equiv.sum_comp σ⁻¹ (f i ∘ s))
    (size_nonneg ..) fun n w => ?_
  -- On a word with a nonzero weight the sums at the positions are nonnegative. So all of them
  -- vanish if and only if the totals add up to zero.
  have power (s : Fin n → Ω) : ∏ l, (if ∑ i, f i (s l) = 0 then μ (s l) else 0) =
      if ∑ i, total s i = 0 then ∏ l, μ (s l) else 0 := by
    by_cases zero : ∏ l, μ (s l) = 0
    · simp [Fintype.prod_ite_zero, zero]
    rw [sum_comm, Fintype.prod_ite_zero]
    simp [sum_eq_zero_iff_of_nonneg fun l hl => nonneg (s l) (zero <| prod_eq_zero hl ·)]
  -- Each `p i` checks its own total, so the points can cut the part out of the power of `μ`. Let
  -- the word `t` be equivalent, at each point `q`, to a word `s q` with a nonzero weight in
  -- the part. The claim is that `t` has there its full weight `∏ l, μ (t l)`.
  simp only [power, ← size_pow]
  refine size_le_of_isSimulatedBy F (.of_eq fun t near => ?_)
  choose s support same using near
  have kept (q) : total (s q) = total w ∧ ∑ i, total w i = 0 := by
    grind [Function.mem_support.1 (support q)]
  have passes : total t = total w := funext fun i =>
    (sum_congr rfl fun l _ => knows i (same (p i) l)).trans (congrFun (kept _).1 i)
  simp [passes, (kept 0).2]

end Gaussian.Layout

end

/- Original module New.Model.Gaussian.Layout.TwistedProduct -/
@[expose] public section

/-!
# Twisted products, and telling a function to more points

This file, in step 3 (the Gaussian model), bounds how the size of a layout changes when more points
learn a function of the sample. A layout `L` is a partition of a finite set `Ω` of samples at each
point of `ℝ²`; its size `Z(L)`, for given weights, is the supremum of the values of a geodesic
functional `F`, a kind of rank, on the tensors that it defines on finite sets of points
(`Layout.Basic`). A point *knows* `c : Ω → M` if `c` is
constant on its classes; to *tell* `c` to a set `A` is to refine the partitions on `A` by the fibres
of `c` (`refineByFibres`). An index with `m` values known exactly on `S` has the size `m ^ V(S)`,
where `V` is the GHZ rate. `F` is homogeneous: dilating by `t` raises values to the power `t`. It
is the functional of step 2, over a ring of integers `𝓞 K` with the trivial absolute value.

* `continuous_size_refineByFibres`: `Z(L with c told to S)` is continuous in `S`, for any `F`.
* `size_mul_size_le_twisted`, the tool for the next two. Sizes of products multiply. In a *twisted
  product* of `L` and `X` the partitions of the second factor depend on the value of a function `c`
  known at one point of `L`, and refine `X` for each fixed value. Example: for bits, a set knows
  `x + c` in place of `x`. Still `Z(L) Z(X) ≤ Z(twisted product)`.
* `size_refineByFibres_le_mul_exp_sub`: if all points of `A ⊆ B` know `c`, then
  `Z(L with c told to B) ≤ Z(L) #M ^ (V(B) - V(A))`. It gives submodularity (`RateAdditivity`).
* `size_mul_exp_le_size_refineByFibres_of_smul`: let `B` contain the support, let some point know
  `c`, and let a group of symmetries permute the values of `c` transitively. Then
  `Z(L) #M ^ (V(B ∪ A) - V(B)) ≤ Z(L with c told to A)`.

The folder `Spreading` uses all four. In Lean `≤` means finer for partitions, so
`L.partitionAt o ≤ .ker c` says that `o` knows `c`; `B ⊔ A` is the union.
-/

open Tensor Real MulAction Partitions TopologicalSpace NonemptyCompacts NumberField
open Fintype (card)

namespace Gaussian.Layout

variable {K Ω M Γ : Type} [Field K] [NumberField K] [Fintype Ω]
  (F : GeodesicFunctional (𝓞 K)) {L : Layout Ω} {μ : Ω → 𝓞 K} {c : Ω → M} {o : Plane}
  {A B : NonemptyCompacts Plane}

/-- **Continuity.** The size of `L` with `c` told to `S` is continuous in `S` for the Hausdorff
distance, as it is monotone and convex for Minkowski means. -/
@[fun_prop] theorem continuous_size_refineByFibres :
    Continuous fun S => (L.refineByFibres c S).size F μ := by
  -- For convexity, the mean of the layouts for `S` and `T` refines the layout for `a S + b T`: it
  -- refines `L` (case `old`), and at the points of `a S + b T` it knows `c` (case `told`).
  refine continuous_of_convexOn (fun _ => size_nonneg ..) (fun S T le => ?monotone)
    (convexOn_size F fun S T a b sum p s t known => ⟨?old, fun hp => ?told⟩)
  case monotone =>
    exact size_le_of_partitionAt F fun _ _ _ known => ⟨known.1, fun hp => known.2 (le hp)⟩
  case old => exact mean_le (Convex.combo_self sum p) inf_le_left inf_le_left known
  case told =>
    obtain ⟨x, hx, y, hy, eq⟩ := mem_smul_add_smul.1 hp
    exact mean_le (Y := .ker c) eq (refineByFibres_le_ker hx) (refineByFibres_le_ker hy) known

variable [F.IsHomogeneous]

/-! ### Twisted products -/

omit [Fintype Ω] in
variable (L c) in
/-- The product of `L` with a layout that depends on the value of `c`: on pairs `(s, x)`, the common
refinement of `L` at `s` and `Y` at `(c s, x)`. -/
abbrev twistedProd {Θ : Type} (Y : Layout (M × Θ)) : Layout (Ω × Θ) :=
  (L.comap Prod.fst).commonRefinement (Y.comap (.map c id))

section Twisted

variable (knows : L.partitionAt o ≤ .ker c) {Θ : Type} [Fintype Θ] {X : Layout Θ}
  {Y : Layout (M × Θ)} (slice : ∀ p a x y, Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y)
  (μ : Ω → 𝓞 K) (ν : Θ → 𝓞 K)
include knows slice

/-- The case of `size_mul_size_le_twisted` from which it follows as `θ → 0`. Let `Y` be at least as
fine as `X` for each value of `c` (`slice`). Let `c` be known in `L` at `o` and at all points
`θ q + (1 - θ) o`, `q` in the support of `X`: the support shrunk towards `o` by `0 < θ ≤ 1`. Then
the twisted product has, with product weights, at least the size of `L` times that of `X`. -/
theorem size_mul_size_le_twisted_of_shrunk {θ : ℝ} (pos : 0 < θ) (le_one : θ ≤ 1)
    (near : ∀ p ∈ θ • X.support + (1 - θ) • {o}, L.partitionAt p ≤ .ker c) :
    L.size F μ * X.size F ν ≤ (L.twistedProd c Y).size F (μ ⊠ ν) := by
  -- Let `X'` be `X` shrunk by `θ`. The product of `L` and `X'`, of size at least `Z(L) Z(X) ^ θ`,
  -- is refined by the mean (`mean`) of the twisted product `T` and the product of `L` with a vector
  -- at `o`, of size at most `Z(L)`. By log-convexity, `Z(L) Z(X) ^ θ ≤ Z(L) ^ (1 - θ) Z(T) ^ θ`.
  set T := L.twistedProd c Y
  obtain zero | L_pos := (size_nonneg F L μ).eq_or_lt'
  · simp [zero, size_nonneg]
  let shrink (q : Plane) := θ • q + (1 - θ) • o
  let X' := on (θ • X.support + (1 - θ) • {o}) (X.partitionAt.push shrink)
  have dilated : X.size F ν ^ θ ≤ X'.size F ν :=
    rpow_le_size_of_smul_add F pos _ fun q x y known => partitionAt_of_mem_imp fun hq =>
      push_apply.1 (known (mem_smul_add_smul.2 ⟨q, hq, o, rfl, rfl⟩)) q rfl
  let vector := discreteOn {o} Θ
  have free : vector.size F ν ≤ 1 := by
    -- A point has rate zero, and the absolute value is trivial.
    classical
    simpa [vector] using size_le_exp F vector fun _ => Valuation.one_apply_le_one _
  -- Both layouts refine `L`, and they refine `Y` at `q`, the second from `o`, which knows
  -- `(c s, x)`.
  have at_centre (q) : (L.prod vector).partitionAt o ≤ (Y.comap (.map c id)).partitionAt q :=
    fun _ _ ⟨old, same⟩ => bot_le (a := Y.partitionAt q) (Prod.ext (knows old) (same rfl))
  have refines : (L.prod vector).mean T (1 - θ) θ ≤ (L.prod X').partitionAt := by
    intro p (s, x) (t, y) known
    have first : (L.comap Prod.fst).partitionAt p (s, x) (t, y) :=
      mean_le (by module) inf_le_left inf_le_left known
    have second (q) (eq : shrink q = p) : Y.partitionAt q (c s, x) (c t, y) :=
      mean_le ((add_comm ..).trans eq) (at_centre q) inf_le_right known
    exact ⟨first, fun hp => push_apply.2 fun q eq => slice q _ x y (near p hp first ▸ second q eq)⟩
  have convex := calc L.size F μ ^ (1 - θ) * (L.size F μ * X.size F ν) ^ θ
    _ = L.size F μ * X.size F ν ^ θ := by
        simp [mul_rpow, size_nonneg, ← mul_assoc, ← rpow_add L_pos]
    _ ≤ (L.prod X').size F (μ ⊠ ν) := by grw [size_prod, dilated]
    _ ≤ (L.prod vector).size F (μ ⊠ ν) ^ (1 - θ) * T.size F (μ ⊠ ν) ^ θ :=
        size_le_rpow_mul_rpow F (sub_nonneg.2 le_one) pos.le (sub_add_cancel ..) refines
    _ ≤ L.size F μ ^ (1 - θ) * T.size F (μ ⊠ ν) ^ θ := by
        grw [size_prod, free, mul_one] <;> bound
  -- Cancel and take the root.
  rwa [mul_le_mul_iff_right₀ (by positivity), rpow_le_rpow_iff (by bound) (by bound) pos] at convex

/-- **Twisted products.** Let the point `o` know the function `c : Ω → M` in `L`. Let the layout `Y`
on pairs `(a, x)` be at least as fine as `X` for each fixed `a ∈ M` (`slice`); between different `a`
it is arbitrary. On pairs `(s, x)` take `L` at `s` and `Y` at `(c s, x)` (`twistedProd`).
For a homogeneous functional it has, with product weights, at least the size of `L` times that of
`X`. Example: `a` and `x` are bits, in `X` a set `A` knows `x`, and in `Y` it knows only `x + a`.
For constant `c` this is the product (`size_prod`). -/
theorem size_mul_size_le_twisted :
    L.size F μ * X.size F ν ≤ (L.twistedProd c Y).size F (μ ⊠ ν) := by
  -- Tell `c` to the shrunk support of `X`. As `θ → 0` it tends to `o`, which knows `c` already.
  let small (θ : ℝ) := θ • X.support + (1 - θ) • {o}
  let told (S) := ((L.twistedProd c Y).refineByFibres (c ·.1) S).size F (μ ⊠ ν)
  have shrunk (θ) (hθ : θ ∈ Set.Ioc 0 1) := calc L.size F μ * X.size F ν
    _ ≤ (L.refineByFibres c (small θ)).size F μ * X.size F ν :=
        mul_le_mul_of_nonneg_right (size_le_of_partitionAt F fun _ _ _ => And.left) (size_nonneg ..)
    _ ≤ ((L.refineByFibres c (small θ)).twistedProd c Y).size F (μ ⊠ ν) :=
        size_mul_size_le_twisted_of_shrunk F (inf_le_left.trans knows) slice μ ν hθ.1 hθ.2
          fun _ => refineByFibres_le_ker
    _ ≤ told (small θ) :=
        size_le_of_partitionAt F fun _ _ _ ⟨⟨old, twist⟩, new⟩ => ⟨⟨old, new⟩, twist⟩
  calc _ ≤ told {o} := by
        simpa [small] using
          ContinuousWithinAt.closure_le (x := 0) (by simp) (by fun_prop) (by fun_prop) shrunk
    _ ≤ _ := size_le_of_partitionAt F fun _ _ _ known => ⟨known, by rintro rfl; exact knows known.1⟩

end Twisted

/-- **Telling a larger set.** Let `c : Ω → M` be constant on the classes of `L` at all points of a
subset `A` of `B`. For a homogeneous functional, refining the partitions on `B` by the fibres of `c`
(telling `c` to `B`) multiplies the size by at most `#M ^ (V(B) - V(A))`, for the GHZ rate
`V = F.ghzRateOn`. There is equality for the discrete partition of `M` on `A`, all weights one and
`c = id`. -/
theorem size_refineByFibres_le_mul_exp_sub [Fintype M] [Nonempty M]
    (knows : ∀ p ∈ A, L.partitionAt p ≤ .ker c) (le : A ≤ B) : (L.refineByFibres c B).size F μ ≤
      L.size F μ * exp ((F.ghzRateOn B - F.ghzRateOn A) * log (card M)) := by
  -- Make `M` a group, and tell `B` the sum `a + c s` with an index `a` known on `A`. For fixed `a`
  -- the sum tells `c s`, so this layout `N` is a twisted product.
  let := (Fintype.equivFin M).addCommGroup
  let index (S) := discreteOn S M
  let Y := (L.comap Prod.snd).refineByFibres (fun (a, s) => a + c s) B
  have slice (p a s t) : Y.partitionAt p (a, s) (a, t) → (L.refineByFibres c B).partitionAt p s t :=
    .imp_right fun sum hp => add_left_cancel (sum hp)
  let N := (index A).twistedProd id Y
  -- The sum is an independent index on `B`, from which the points of `A` recover `a`.
  let add : M × Ω ≃ M × Ω := .prodCongrLeft (.addRight <| c ·)
  have finer (p) : ∀ z z', ((index B).prod L).partitionAt p (add z) (add z') →
      N.partitionAt p z z' := by
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨sum : p ∈ B → a + c s = b + c t, old⟩
    exact ⟨fun hp => by simpa [show c s = c t from knows p hp old] using sum (le hp), old, sum⟩
  have sizes := calc (index A).size F 1 * (L.refineByFibres c B).size F μ
    _ ≤ N.size F (1 ⊠ μ) := size_mul_size_le_twisted F (L := index A)
        (fun _ _ known => known A.nonempty.some_mem) slice ..
    _ ≤ ((index B).prod L).size F (1 ⊠ μ) :=
        size_le_of_isSimulatedBy F (.of_equiv add (fun _ => rfl) finer)
    _ = (index B).size F 1 * L.size F μ := size_prod ..
  rwa [size_discreteOn, size_discreteOn, ← le_div_iff₀' (exp_pos _), mul_div_right_comm, ← exp_sub,
    ← sub_mul, mul_comm] at sizes

/-! ### Telling a symmetric function -/

variable [Group Γ] [MulAction Γ M] [IsPretransitive Γ M]

variable (Γ) in
/-- **Orbit–stabiliser**, for all points of a transitive action at once: the map `u ↦ u • a` is the
first projection of a bijection between `Γ` and `M × H`, with one stabiliser `H` for all `a`. -/
theorem exists_equiv_smul_eq (a₀ a : M) :
    ∃ e : M × stabilizer Γ a₀ ≃ Γ, ∀ z, e z • a = z.1 := by
  -- Take `a` to `a₀` first.
  obtain ⟨g, rfl⟩ := exists_smul_eq Γ a a₀
  let all := Equiv.subtypeUnivEquiv (p := (· ∈ orbit Γ (g • a))) (by simp [orbit_eq_univ])
  let e := (orbitProdStabilizerEquivGroup Γ (g • a)).symm.trans (all.prodCongr (.refl _))
  have first (u) : (e u).1 = u • g • a := rfl
  exact ⟨e.symm.trans (.mulRight g), fun z => by simp [mul_smul, ← first]⟩

/-- **Telling a symmetric function.** Let `F` be homogeneous, and let a finite group `Γ` act on the
samples, preserving all partitions and the weights, and transitively on `M`, with `c : Ω → M`
equivariant. Let `B` contain `L.support` (`places`), and let some point `o` know `c`.
Then refining the partitions on `A` by the fibres of `c` (telling `c` to `A`) multiplies the size by
at least `#M ^ (V(B ∪ A) - V(B))`, for the GHZ rate `V = F.ghzRateOn`. There is equality for the
discrete partition of `M` on `B` and `c = id`. -/
theorem size_mul_exp_le_size_refineByFibres_of_smul [Fintype M] [Nonempty M] [Fintype Γ]
    [MulAction Γ Ω] {c : Ω →[Γ] M} (knows : L.partitionAt o ≤ .ker c) (places : L.support ≤ B)
    (knownAt_smul : ∀ (g : Γ) p s t, L.partitionAt p s t ↔ L.partitionAt p (g • s) (g • t))
    (coeff_smul : ∀ (g : Γ) s, μ (g • s) = μ s) :
    L.size F μ * exp ((F.ghzRateOn (B ⊔ A) - F.ghzRateOn B) * log (card M)) ≤
      (L.refineByFibres c A).size F μ := by
  -- Add a random key `u ∈ Γ`, as in a one-time pad. Tell it to `B`, and tell `u • c` to `A`. For
  -- each value `a` of `c` the key is a pair of independent indices, `u • a` on `B ∪ A` and an
  -- element of a stabiliser `H` on `B`: a twisted product of `L` with a layout `X` of unit tensors.
  classical
  inhabit M
  let H := stabilizer Γ (default : M)
  choose e first using exists_equiv_smul_eq Γ (default : M)
  let key (z : Ω × M × H) := e (c z.1) z.2
  let X := (discreteOn (B ⊔ A) M).prod (discreteOn B H)
  -- On `(a, b, h)` the set `A` knows `b`, and `B` knows the key, which gives `(b, h)` if `a` is
  -- fixed.
  let Y := ((discreteOn A M).comap fun (_, b, _) => b).refineByFibres (fun (a, x) => e a x) B
  have slice (p a x y) : Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y := by
    simp +contextual [X, Y, or_imp]
  -- Pass from `s` to `u • s`, where `c` has the value `u • c s`. Now `A` is told `c` itself, so
  -- the product `P` of the refined `L` with the key on `B` is at least as fine.
  let move : Ω × M × H ≃ Ω × Γ :=
    ((Equiv.refl Ω).prodShear (e <| c ·)).trans (.prodCongrLeft toPerm)
  let N := L.twistedProd c Y
  let P := (L.refineByFibres c A).prod (discreteOn B Γ)
  have finer (p z z') : P.partitionAt p (move z) (move z') → N.partitionAt p z z' := by
    rintro ⟨⟨moved : L.partitionAt p (key z • z.1) (key z' • z'.1),
      label : p ∈ A → c (key z • z.1) = c (key z' • z'.1)⟩, same : p ∈ B → key z = key z'⟩
    simp only [key, map_smul, first] at label
    refine ⟨partitionAt_of_mem_imp fun place => ?_, label, same⟩
    rwa [same (places place), ← knownAt_smul] at moved
  have sizes := calc L.size F μ * (exp (F.ghzRateOn (B ⊔ A) * log (card M)) *
        exp (F.ghzRateOn B * log (card H)))
    _ = L.size F μ * X.size F (1 ⊠ 1) := by
        rw [← size_discreteOn, ← size_discreteOn, size_prod]
    _ ≤ N.size F (μ ⊠ (1 ⊠ 1)) := size_mul_size_le_twisted F knows slice ..
    _ ≤ P.size F (μ ·.1) := size_le_of_isSimulatedBy F <|
        .of_equiv move (fun z => by simpa using! (coeff_smul (key z) z.1).symm) finer
    _ = (L.refineByFibres c A).size F μ * exp (F.ghzRateOn B * log (card (M × H))) :=
        Fintype.card_congr (e default) ▸ size_prod_discreteOn ..
  -- Cancel the factor `#H ^ V(B)`.
  rw [sub_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  simpa [log_mul, mul_add, exp_add, ← mul_assoc, exp_pos] using sizes

end Gaussian.Layout


end

/- Original module New.Model.Gaussian.Layout.RateAdditivity -/
@[expose] public section

/-!
# Additivity of the GHZ rate

This file shows that the GHZ rate of compact plane sets is additive under Minkowski sums, like half
the perimeter of the convex hull; step 3 (the Gaussian model) computes rates of sums by it. Let `F`
be a geodesic functional (`GeodesicFunctional`), a multiplicative real function of tensors over the
integers `𝓞 K` of a number field whose legs sit at points of `ℝ²`, and let it be homogeneous:
dilating by `t` raises values to the power `t`. For a nonempty compact `S ⊆ ℝ²` the rate
`V(S) = F.ghzRateOn S` is such that `m ^ V(S)` is the supremum of `F` on the unit (GHZ) tensors
`∑_{i < m} eᵢ ⊗ ⋯ ⊗ eᵢ` with legs at points of `S`; for two points it is their distance `F.dist`.
On compact sets `+` is the Minkowski sum and `⊔` the union.

Main result (`ghzRateOn_add`): `V(S + T) = V(S) + V(T)`. The inequality `≤` is `ghzRateOn_add_le`.
For `≥` the tool is submodularity, `V(S ∪ T) + V(I) ≤ V(S) + V(T)` for `I ⊆ S ∩ T`
(`ghzRateOn_submodular`). The sets `T` that add their rate to every `S` include the points and are
closed under limits. As finite sets are dense, it suffices to treat a union `Q = T ∪ T'` of two
such sets. The sets `S + Q + T` and `S + Q + T'` have the union `S + Q + Q` and contain
`S + T + T'`, of rate `V(S) + V(T) + V(T')`. So `V(S + Q + Q) + V(S) ≤ 2 V(S + Q)` for all `S`, and
by induction `V(S + n Q) ≤ V(S) + n (V(S + Q) - V(S))`. The left side is at least `n V(Q)`, as
`S + n Q` contains a translate of the dilate `n Q`. Read by `Rank.Edge` and the folders `Spreading`
and `ProductFormula`.
-/

open Real Gaussian Layout TopologicalSpace NonemptyCompacts NumberField
open Fintype (card)

namespace Tensor.GeodesicFunctional

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous] (S T : NonemptyCompacts Plane)

variable {S T} in
/-- **Submodularity.** For a nonempty compact `I ⊆ S ∩ T` (so `S` and `T` meet) the GHZ rate `V` has
`V(S ∪ T) + V(I) ≤ V(S) + V(T)`. -/
theorem ghzRateOn_submodular {I} (left : I ≤ S) (right : I ≤ T) :
    F.ghzRateOn (S ⊔ T) + F.ghzRateOn I ≤ F.ghzRateOn S + F.ghzRateOn T := by
  -- Take a bit that is known on `S`, so on `I ⊆ T`, and refine the partitions on `T` by it.
  let bit := discreteOn S Bool
  have le := calc exp (F.ghzRateOn (S ⊔ T) * log (card Bool))
    _ ≤ (bit.refineByFibres id T).size F 1 :=
        exp_le_size F fun _ mem _ _ ⟨old, new⟩ => mem.elim old new
    _ ≤ bit.size F 1 * exp ((F.ghzRateOn T - F.ghzRateOn I) * log (card Bool)) :=
        size_refineByFibres_le_mul_exp_sub F (fun _ mem _ _ known => known (left mem)) right
  simpa [bit, size_discreteOn, ← exp_add, ← add_mul, log_pos, ← add_sub_assoc,
    le_sub_iff_add_le] using le

/-- Let `V(S + Q + Q) - V(S + Q) ≤ V(S + Q) - V(S)` for all `S`: adding `Q` a second time never
raises the GHZ rate more than the first time. Then `V(S) + V(Q) ≤ V(S + Q)`. -/
theorem add_ghzRateOn_le_of_concave {Q : NonemptyCompacts Plane}
    (second : ∀ S, F.ghzRateOn (S + Q + Q) + F.ghzRateOn S ≤ 2 * F.ghzRateOn (S + Q)) :
    F.ghzRateOn S + F.ghzRateOn Q ≤ F.ghzRateOn (S + Q) := by
  -- Adding `Q` up to `n` times raises the rate by at most `n` times the first step.
  set V := F.ghzRateOn
  have steps (n : ℕ) (S) : V (S + (n : ℝ) • Q) ≤ V S + n * (V (S + Q) - V S) := by
    induction n generalizing S with
    | zero => simp
    | succ n ih =>
      have split : S + (1 + n : ℝ) • Q ≤ S + Q + (n : ℝ) • Q := by
        grw [add_smul_le, one_smul, add_assoc]
      rw [n.cast_succ, add_comm _ (1 : ℝ)]
      linear_combination F.ghzRateOn_mono split + ih (S + Q) + (n : ℝ) * second S
  -- The result contains a translate of `n Q`, whose rate is `n V(Q)`.
  obtain ⟨p, hp⟩ := S.nonempty
  have contains (n : ℕ) : n * V Q ≤ V (S + (n : ℝ) • Q) := by
    grw [← F.ghzRateOn_smul Q n.cast_nonneg, ← F.ghzRateOn_singleton_add _ p, singleton_le_iff.2 hp]
  exact le_of_forall_nat_mul_le_add (c := V S) fun n => by linarith [steps n S, contains n]

/-- **Additivity.** The GHZ rate of a Minkowski sum is the sum of the rates:
`V(S + T) = V(S) + V(T)`. -/
theorem ghzRateOn_add : F.ghzRateOn (S + T) = F.ghzRateOn S + F.ghzRateOn T := by
  -- The sets `T` that add their rate to all `S` form a closed family that holds the points.
  set V := F.ghzRateOn
  induction T using induction_of_isClosed generalizing S with
  | closed => simpa only [Set.ofPred_forall] using
      isClosed_iInter fun S => isClosed_eq (by fun_prop) (by fun_prop)
  | point => simp [V, add_comm S]
  | union T hT T' hT' =>
    -- Let `Q = T ∪ T'`. It suffices that `V(S + Q + Q) + V(S) ≤ 2 V(S + Q)` for all `S`. This is
    -- submodularity, after the rates of `T` and `T'` are cancelled.
    set Q := T ⊔ T'
    refine (F.ghzRateOn_add_le S Q).antisymm (F.add_ghzRateOn_le_of_concave S fun S => ?_)
    have submodular : V (S + Q + Q) + V (S + T + T') ≤ V (S + Q + T) + V (S + Q + T') := by
      have left : S + T + T' ≤ S + Q + T := by grw [add_right_comm, show T' ≤ Q from le_sup_right]
      have right : S + T + T' ≤ S + Q + T' := by grw [show T ≤ Q from le_sup_left]
      exact add_sup (S + Q) T T' ▸ F.ghzRateOn_submodular left right
    simp only [hT, hT'] at submodular
    linarith

end Tensor.GeodesicFunctional

end

/- Original module New.Model.Gaussian.Layout.Sums -/
@[expose] public section

/-!
# Triangles, and sizes of sums

This is the main file of the folder `Layout`, in step 3 (the Gaussian model): it shows that a power
of the size has the laws of a matrix rank. A layout `L` is a partition of a finite set `Ω` of
samples at each point of `ℝ²`, trivial outside the support `L.support`; a point *knows* a function
constant on its classes, and `L.size F μ` extends the geodesic functional `F` to weights `μ`
(`Layout.Basic`). An index with `m` values known exactly on `S` has the size `m ^ V(S)`, where `V`
is the GHZ rate `F.ghzRateOn`.

Main results. Let `V = V(L.support) > 0` and `r(μ) = L.size F μ ^ (1 / V)`; an index known on the
whole support has `r = m`, the rank of the `m × m` identity matrix. Then `r (⨁ μᵢ) = ∑ r μᵢ`
(`size_indexed`), `r (∑ μᵢ) ≤ ∑ r μᵢ` (`size_sum_le`), and `∑ r μₘ ≤ r μ` for the diagonal blocks
`μₘ` of a block triangular `μ`, if one point knows the row block, one knows the column block, and
each point of the support knows one of the two (`rpow_sum_le_size_of_triangular`). `Rank.Existence`
gets two laws of a `GaussianRank` from the last two. The tools are the bound by types and
degeneration (`size_ite_le_of_sum_nonneg`): if points know integers whose sum is nonnegative,
keeping only the samples with the sum zero does not raise the size.

The file opens with an independent result: on a triangle `V` is at most half the perimeter
(`two_mul_ghzRateOn_triangle_le`), by a known degeneration (Strassen 1987; Vrana–Christandl 2017,
§2). `Rank.Edge` needs it for the thin triangle on which matrices are drawn.
-/

open Finset Tensor Real Discrete Gaussian Layout TopologicalSpace MulAction
open Fintype (card)

variable {K Ω ι : Type} [ValuedSeminormedRing K] (F : GeodesicFunctional K)

/-! ### Triangles -/

namespace Tensor.GeodesicFunctional

/-- The rate of three points is at most half the perimeter, for `F.dist`, of their triangle
(Strassen's degeneration of three edges to a unit tensor). -/
theorem two_mul_ghzRateOn_triangle_le (p q r : Plane) :
    2 * F.ghzRateOn {p, q, r} ≤ F.dist p q + F.dist q r + F.dist r p := by
  -- The ends of the sides `p q`, `q r`, `r p` know numbers `x`, `y`, `z` of `n`, `n`, `n + 1` bits,
  -- so each corner knows two of them. Restricting to `z = x + y` does not raise the size
  -- (degeneration), and there each corner knows all three: a unit tensor with `2 n` bits.
  refine le_of_mul_le_mul_right
    (le_of_forall_nat_mul_le_add (c := F.dist r p * log 2) fun n => exp_le_exp.1 ?_)
    (log_pos one_lt_two)
  let A (n : ℕ) := Fin (2 ^ n)
  let side (p q : Plane) (n : ℕ) := discreteOn {p, q} (A n)
  let L := ((side p q n).prod (side q r n)).prod (side r p (n + 1))
  let solve (w : A n × A n) : _ × A (n + 1) := (w, ⟨w.1 + w.2, by omega⟩)
  -- The square `(z - (x + y)) ^ 2` is a sum of three terms, each known at one corner.
  let f : Fin 3 → (A n × A n) × A (n + 1) → ℤ := ![fun ((x, _), z) => z * (z - 2 * x),
    fun ((x, y), _) => (x + y) ^ 2, fun ((_, y), z) => -2 * y * z]
  have square (x y z) : ∑ i, f i ((x, y), z) = (z - (x + y)) ^ 2 := by
    simp [f, Fin.sum_univ_three]
    ring
  have knows (i) : L.partitionAt (![p, q, r] i) ≤ .ker (f i) := by
    fin_cases i <;> simp +contextual [f, L, side, Setoid.le_def]
  calc exp (n * (2 * F.ghzRateOn {p, q, r} * log 2))
    _ = (discreteOn {p, q, r} (A n × A n)).size F 1 := by
        simp [A, size_discreteOn, ← sq]
        ring
    _ = L.size F fun s => if ∑ i, f i s = 0 then 1 else 0 := by
        -- The solutions are the `solve w`, and any two of the numbers determine `w`.
        refine .symm (size_eq_of_injective F (f := solve)
          (fun _ _ => congrArg Prod.fst) ?_ ?_ ?_) <;>
          simp [A, L, side, solve, square, Fin.ext_iff] <;> grind
    _ ≤ L.size F 1 := size_ite_le_of_sum_nonneg F (p := ![p, q, r]) knows
        fun _ _ => square .. ▸ sq_nonneg _
    _ = (side p q n).size F 1 * (side q r n).size F 1 * (side r p (n + 1)).size F 1 := by
        simp only [← size_prod, kron_one]
        rfl
    _ = _ := by
        simp [A, side, size_discreteOn, F.ghzRateOn_pair, ← exp_add]
        ring

end Tensor.GeodesicFunctional

/-! ### The laws of a rank -/

namespace Gaussian.Layout

variable [Fintype Ω] [Fintype ι] {L : Layout Ω} {μ : Ω → K} {b : ℝ}

variable (L ι) in
/-- The layout `L` with an index in `ι` that all points of the support know. With the weight
`μ i s` on the sample `(s, i)` it is the direct sum of the tensors with the weights `μ i`. -/
abbrev indexed : Layout (Ω × ι) := L.prod (discreteOn L.support ι)

/-- **Direct sums.** Let the region `L.support` of the legs have the GHZ rate `V > 0`. Then the
`V`-th root of the size, the value of `F`, is additive: for the direct sum (`indexed`) of the
tensors with the weights `μ i` it is the sum of the roots for the terms. -/
theorem size_indexed (pos : 0 < F.ghzRateOn L.support) (μ : ι → Ω → K) :
    (L.indexed ι).size F (fun s => μ s.2 s.1) =
      (∑ i, L.size F (μ i) ^ (F.ghzRateOn L.support)⁻¹) ^ F.ghzRateOn L.support := by
  classical
  set V := F.ghzRateOn L.support
  let D := L.indexed ι
  let a (i) := L.size F (μ i) ^ V⁻¹
  have nonneg (i) : 0 ≤ a i := rpow_nonneg (size_nonneg ..) _
  -- In a power keep the words of indices that rearrange `v`. This part is the direct sum of copies
  -- of the product of the terms along `v`, one for each of the `N` rearrangements. On finitely many
  -- points of the support, which all know the indices, this is an identity of tensors.
  let part {n} (v : Fin n → ι) (s : Fin n → Ω × ι) :=
    if rearrangements (Prod.snd ∘ s) = rearrangements v then ∏ l, μ (s l).2 (s l).1 else 0
  have copies {n} (v : Fin n → ι) : (D.pow n).size F (part v) =
      ((L.pow n).indexed (rearrangements v)).size F fun z => ∏ l, μ (v l) (z.1 l) := by
    -- Both layouts are tensors on the support of `L`, where all points know the index.
    let κ : Partitions L.support Ω := fun p => L.partitionAt p
    have power : (D.pow n).partitionAt = (Partitions.pi fun _ => κ.prod ⊥).push Subtype.val :=
      Partitions.eq_push_val (fun _ hp => partitionAt_of_notMem _ (by simpa [D] using hp))
        (by simp +contextual [D, κ])
    have sum : ((L.pow n).indexed (rearrangements v)).partitionAt =
        ((Partitions.pi fun _ => κ).prod ⊥).push Subtype.val :=
      Partitions.eq_push_val (fun _ hp => partitionAt_of_notMem _ (by simpa using hp))
        (by simp +contextual [κ])
    obtain ⟨ge, le⟩ := isSimulatedBy_pow_ite_rearrangements (κ := κ) (μ := μ) v
    apply le_antisymm <;> apply size_le_of_isSimulatedBy <;> rw [power, sum]
    · exact le.push _
    · exact ge.push _
  -- So the root of its size is one term `N ∏ a (v l)` of the expansion of `(∑ a i) ^ n`.
  have type {n} (v : Fin n → ι) :
      (D.pow n).size F (part v) ^ V⁻¹ = card (rearrangements v) * ∏ l, a (v l) :=
    calc _ = ((∏ l, L.size F (μ (v l))) * exp (V * log (card (rearrangements v)))) ^ V⁻¹ := by
          rw [copies, ← size_eq_prod (X := L.pow n) F _ _ (.refl _) fun _ _ _ => .rfl,
            ← size_prod_discreteOn]
          rfl
      _ = _ := by
          rw [mul_comm, mul_comm V, exp_mul, exp_log (by positivity)]
          simp [a, mul_rpow, prod_nonneg, size_nonneg, finsetProd_rpow, rpow_nonneg, pos.ne']
  have sum_nonneg := sum_nonneg fun i (_ : i ∈ univ) => nonneg i
  apply le_antisymm
  · -- It suffices to bound each type of a power by `((∑ a i) ^ n) ^ V`.
    refine size_le_of_types F (fun s => rearrangements (Prod.snd ∘ s))
      (fun σ s => orbit_smul σ (Prod.snd ∘ s)) (by positivity) fun n s => ?_
    have root : (D.pow n).size F (part (Prod.snd ∘ s)) ^ V⁻¹ ≤ (∑ i, a i) ^ n :=
      (type _).trans_le (rearrangements.card_mul_prod_le _ nonneg)
    rwa [rpow_pow_comm sum_nonneg, ← rpow_inv_le_iff_of_pos (by bound) (by positivity) pos]
  -- It suffices to bound each term of the expansion by the `n`-th power of the root of the size.
  rw [← le_rpow_inv_iff_of_pos sum_nonneg (size_nonneg ..) pos]
  refine sum_le_of_card_mul_prod_le (by bound) fun n v => ?_
  let Z := D.size F fun s => μ s.2 s.1
  have part_le : (D.pow n).size F (part v) ≤ Z ^ n := by
    -- One point knows the word of indices, hence the type.
    have knows : (D.pow n).partitionAt L.support.nonempty.some ≤ .ker (Prod.snd ∘ ·) :=
      fun _ _ known => funext fun l => (known l).2 L.support.nonempty.some_mem
    rw [← size_pow]
    exact size_ite_le_of_le_ker F fun _ _ known => congrArg (rearrangements · = _) (knows known)
  calc _ = (D.pow n).size F (part v) ^ V⁻¹ := (type v).symm
    _ ≤ (Z ^ n) ^ V⁻¹ := rpow_le_rpow (size_nonneg ..) part_le (by positivity)
    _ = (Z ^ V⁻¹) ^ n := (rpow_pow_comm (size_nonneg ..) ..).symm

/-- **Sums.** If the support has the rate `V > 0`, then `size ^ (1 / V)` is subadditive: a sum
arises from the direct sum by forgetting the index. -/
theorem size_sum_le (pos : 0 < F.ghzRateOn L.support) (μ : ι → Ω → K) : L.size F (∑ i, μ i) ≤
    (∑ i, L.size F (μ i) ^ (F.ghzRateOn L.support)⁻¹) ^ F.ghzRateOn L.support := by
  rw [← size_indexed F pos]
  exact size_le_of_isSimulatedBy F (.sum μ (discreteOn L.support ι).partitionAt)

/-- **Triangular tensors.** The rank of a block triangular matrix is at least the sum of the ranks
of the diagonal blocks; here `size` takes the place of the rank. Think of a sample `s` as an entry,
in the row block of number `c s` and the column block of number `c' s`. A point *knows* a function
that is constant on the parts of its partition. Let `p` know `c`, let `q` know `c'`, and let each
point of `L.support`, the region of the legs, know one of them. Let this region have the GHZ rate
`V > 0`, and let `c' s ≤ c s` whenever `μ s ≠ 0`. Then `size ^ (1 / V)` is at least the sum of its
values on the diagonal blocks `c = c' = m`. The simplest case is a matrix with its rows at `p` and
its columns at `q`. In `Rank.Existence` the region is the union of two segments, one from `p` that
knows the row and one from `q` that knows the column. -/
theorem rpow_sum_le_size_of_triangular {n : ℕ} {c c' : Ω → Fin n} {p q : Plane}
    (hc : L.partitionAt p ≤ .ker c) (hc' : L.partitionAt q ≤ .ker c')
    (either : ∀ z ∈ L.support, L.partitionAt z ≤ .ker c ∨ L.partitionAt z ≤ .ker c')
    (triangular : ∀ s, μ s ≠ 0 → c' s ≤ c s) (pos : 0 < F.ghzRateOn L.support) :
    (∑ m, L.size F (fun s => if c s = m ∧ c' s = m then μ s else 0) ^ (F.ghzRateOn L.support)⁻¹) ^
      F.ghzRateOn L.support ≤ L.size F μ := by
  -- Degenerate: the diagonal blocks are the samples with `c s - c' s = 0`.
  classical
  let f : Fin 2 → Ω → ℤ := ![(c ·), (-c' ·)]
  have numbers : ∀ i, L.partitionAt (![p, q] i) ≤ .ker (f i) := Fin.forall_fin_two.2
    ⟨fun _ _ same => congr(($(hc same) : ℤ)), fun _ _ same => congr(-($(hc' same) : ℤ))⟩
  let ν (s : Ω) : K := if c s = c' s then μ s else 0
  have degenerate : L.size F ν ≤ L.size F μ := by
    simpa [f, add_neg_eq_zero, Fin.val_inj] using
      size_ite_le_of_sum_nonneg F numbers (by simpa [f] using triangular)
  -- The direct sum of the blocks lives on the graph of `c`, where the index is no news.
  have diagonal {s} (ne : ν s ≠ 0) : c s = c' s := (ite_ne_right_iff.1 ne).1
  have knows (z) (hz : z ∈ L.support) {s t} (hs : ν s ≠ 0) (ht : ν t ≠ 0)
      (known : L.partitionAt z s t) : c s = c t :=
    (either z hz).elim (· known) fun le => (diagonal hs).trans ((le known).trans (diagonal ht).symm)
  -- The left side is the size of this direct sum, which is `ν` along `s ↦ (s, c s)`.
  rw [← size_indexed F pos]
  refine (size_eq_of_injective F (f := fun s => (s, c s)) (fun _ _ => congrArg Prod.fst)
    ?support ?coeff fun z s t hs ht => ?known).trans_le degenerate
  case support => grind -- A nonzero entry `s` of the block `m` has `c s = m`.
  case coeff => grind -- In the block `c s` the entry `s` has the weight `ν s`.
  case known => exact and_iff_left_of_imp fun known hz => knows z hz hs ht known

end Gaussian.Layout

end

/- Original module New.Model.Gaussian.Rank.Edge -/
@[expose] public section

/-!
# Two segments in a thin triangle

This file has the plane geometry behind the Gaussian factor `exp ((s - t)² / 2)` in the matrix ranks
of step 3 (Gaussian model); it comes from the second-order term of a norm on `ℝ²`. A geodesic
functional `F` (`GeodesicFunctional`) gives each compact set `S` a *rate* `V(S)`: the unit tensor
`∑_{i < m} eᵢ ⊗ ⋯ ⊗ eᵢ` with factors (legs) all over `S` has the value `m ^ V(S)`. If `F` is
homogeneous (`IsHomogeneous`) and over the integers of a number field, as in this file, `V` is
submodular for sets that meet, additive under Minkowski sums, and on triangles at
most half the perimeter for `F.norm`. So adding a point raises `V` by at most half a detour
(`ghzRateOn_insert_le`). An `edge` is an initial part of the segment from a point towards `0`, and
`⊔` is the union. The rate of two edges from `A` and `B` is half the perimeter of the triangle
`0 A B` less the Gromov product at `0` of their ends `r A`, `r' B` (`ghzRateOn_edge_sup_edge`).

Let `‖(x, 1)‖ = 1 + x² + o(x²)` (`IsCurved`), and let the triangle have a small width `φ` (drawn at
`Stage.columnStart`). The Gromov product is then about `φ² r r' / (r + r')`, which is
`φ² (r + r' - (r - r')² / (r + r')) / 4`. Main result (`tendsto_netRate`): put `r = 1 - ε - ε² t`,
`r' = 1 - ε - ε² s`, so that `(r - r')² = ε⁴ (s - t)²`. Subtracting from the rate the mean of the
cases `s, s` and `t, t` removes every term of the form `f(s) + f(t)`, and only the square remains.
Multiply by the number `M` with `M φ² ε⁴ = 4`. Along `lateStages`, an ultrafilter that refines the
limit `φ → 0`, then `ε → 0`, the limit is `(s - t)² / 2`. A `Stage` fixes `ε` and `M`, hence the
triangle. Read by `Rank.MatrixLayout`, `Rank.Existence` and `Spreading.Triangle`.
-/

open Tensor Filter Topology Finset Discrete TopologicalSpace NumberField

noncomputable section

namespace Gaussian

variable {d d' : ℝ} {a b p : Plane}

variable (d a) in
/-- The segment from `a` to `(1 - d) • a`, the share `d` of the way to the origin. For `d ≤ 0` it
is the point `a`. -/
def edge : NonemptyCompacts Plane :=
  .map (fun r : unitInterval => (1 - max d 0 * r) • a) (by fun_prop) ⊤

/-- The points of the edge are the `(1 - r) • a` for the shares `r` with `0 ≤ r ≤ max d 0`. -/
theorem mem_edge : p ∈ edge d a ↔ ∃ r ∈ Set.Icc 0 (max d 0), (1 - r) • a = p := by
  have scaled : Set.Icc 0 (max d 0) = (max d 0 * ·) '' Set.Icc 0 1 := by
    simp [Set.image_mul_left_Icc]
  simp [scaled, edge, ← SetLike.mem_coe]

/-- For `d ≥ 0` an edge is the segment from `a` to `(1 - d) a`. -/
theorem coe_edge (hd : 0 ≤ d) : ↑(edge d a) = segment ℝ a ((1 - d) • a) := by
  have path (r : ℝ) : (1 - d * r) • a = a + r • ((1 - d) • a - a) := by module
  simp [edge, hd, path, segment_eq_image', Set.ext_iff]

@[simp] theorem start_mem_edge : a ∈ edge d a := ⟨0, by simp⟩

@[simp] theorem edge_zero : edge 0 a = {a} := SetLike.ext (by simp [mem_edge, eq_comm])

@[fun_prop] theorem continuous_edge : Continuous fun x : ℝ × Plane => edge x.1 x.2 :=
  continuous_const.nonemptyCompacts_map' (by fun_prop)

@[gcongr] theorem edge_mono (le : d ≤ d') : edge d a ≤ edge d' a := fun _ mem =>
  have ⟨r, _, eq⟩ := mem_edge.1 mem
  mem_edge.2 ⟨r, by grind, eq⟩

/-- Let `θ, θ' ≥ 0` have the sum one. Each point of the edge from `a` with the share `θ d + θ' d'`
is `θ q + θ' q'` for points `q`, `q'` of the edges with the shares `d`, `d'`. -/
theorem exists_smul_add_smul_eq {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (hp : p ∈ edge (θ * d + θ' * d') a) :
    ∃ q ∈ edge d a, ∃ q' ∈ edge d' a, θ • q + θ' • q' = p := by
  -- Take the same share `r` of all three edges.
  obtain ⟨r, -, rfl⟩ : p ∈ edge (θ * max d 0 + θ' * max d' 0) a :=
    edge_mono (by grw [← le_max_left, ← le_max_left]) hp
  refine ⟨_, ⟨r, trivial, rfl⟩, _, ⟨r, trivial, rfl⟩, ?_⟩
  simp (disch := positivity) only [max_eq_left]
  linear_combination (norm := module) add_eq • a

end Gaussian

namespace Tensor.GeodesicFunctional

open Gaussian Functional

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous] {s t : ℝ} {a b : Plane}

/-- **Adding a point.** If `S` contains `a` and `b`, adding a point `c` raises the rate by at most
the Gromov product of `a` and `b` at `c`, half the detour from `a` to `b` through `c`. -/
theorem ghzRateOn_insert_le {S} (ha : a ∈ S) (hb : b ∈ S) (c : Plane) :
    F.ghzRateOn (insert c S) ≤ F.ghzRateOn S + F.gromovProduct c a b := by
  -- Glue the triangle `c, a, b` to `S` along its side `a, b`.
  have glued : F.ghzRateOn (insert c S) + F.ghzRateOn {a, b} ≤
      F.ghzRateOn S + F.ghzRateOn {c, a, b} := by
    grw [F.ghzRateOn_mono (T := S ⊔ {c, a, b}), F.ghzRateOn_submodular] <;>
      simp +contextual [IsConcreteLE.le_iff, ha, hb]
  rw [gromovProduct]
  linarith [F.two_mul_ghzRateOn_triangle_le c a b, F.ghzRateOn_pair a b, F.dist_comm b c]

/-- **Two edges.** The edges from `a` to `a' = (1 - s) a` and from `b` to `b' = (1 - t) b` span a
quadrilateral, the triangle `0 a b` with the corner at `0` cut off. Its rate is half its perimeter:
half the perimeter `‖b - a‖ + (a | b)` of the triangle less `(a' | b')`, with Gromov products at
`0`. -/
theorem ghzRateOn_edge_sup_edge (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge t b ⊔ edge s a) =
      F.dist a b + F.gromovProduct 0 a b - F.gromovProduct 0 ((1 - s) • a) ((1 - t) • b) := by
  have length {s : ℝ} (hs : s ∈ Set.Icc 0 1) (a) :
      F.norm (a - (1 - s) • a) + F.norm ((1 - s) • a) = F.norm a := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
    simp [sub_smul, sub_mul, map_smul_eq_mul, abs_of_nonneg hs.1]
  set Q := edge t b ⊔ edge s a
  set a' := (1 - s) • a
  set b' := (1 - t) • b
  have sides : ↑Q = segment ℝ b b' ∪ segment ℝ a a' := by simp [Q, a', b', coe_edge, hs.1, ht.1]
  -- Add `a'` and `b'` to the side `a, b` to get the quadrilateral.
  have upper := calc F.ghzRateOn Q
    _ ≤ F.ghzRateOn {b', a', a, b} :=
        F.ghzRateOn_le_of_subset_convexHull (by simp [sides, segment_subset_convexHull])
    _ ≤ F.ghzRateOn {a', a, b} + F.gromovProduct b' a' b := by
        apply F.ghzRateOn_insert_le <;> simp
    _ ≤ F.dist a b + F.gromovProduct a' a b + _ := by
        grw [F.ghzRateOn_insert_le, F.ghzRateOn_pair] <;> simp
  -- Add `0` and `a + b` to the quadrilateral to get the parallelogram with the sides `a` and `b`.
  have lower := calc F.norm a + F.norm b
    _ = F.ghzRateOn ({0, a} + {0, b}) := by
        simp [F.ghzRateOn_add, F.ghzRateOn_pair, F.dist_eq_norm_sub]
    _ ≤ F.ghzRateOn (insert (a + b) (insert 0 Q)) := F.ghzRateOn_mono <| by
        rintro _ ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩ <;> simp [Q]
    _ ≤ F.ghzRateOn (insert 0 Q) + F.gromovProduct (a + b) a b := by
        apply F.ghzRateOn_insert_le <;> simp [Q]
    _ ≤ F.ghzRateOn Q + F.gromovProduct 0 a' b' + _ := by
        grw [F.ghzRateOn_insert_le] <;> simp [← SetLike.mem_coe, sides, right_mem_segment]
  -- Both bounds are half the perimeter; the diagonal from `a'` to `b` cancels.
  simp [gromovProduct, F.dist_eq_norm_sub] at upper lower ⊢
  linarith [length hs a, length ht b, map_sub_rev F.norm a' b']

/-- The rate of two edges that cover the same share `s` of the way to `0` is affine in `s`. -/
theorem ghzRateOn_edge_sup_edge_self (hs : s ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge s b ⊔ edge s a) = F.dist a b + s * F.gromovProduct 0 a b := by
  -- The Gromov product is homogeneous.
  simp only [F.ghzRateOn_edge_sup_edge hs hs, gromovProduct, F.dist_eq_norm_sub, sub_zero,
    ← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
  ring

end Tensor.GeodesicFunctional

/-! ### Stages -/

namespace Gaussian

open Real GeodesicFunctional

/-- The parameters of one finite approximation `stageSize` to the matrix rank of `Rank.Existence`.
The tensor of a matrix has its legs on two edges, which run towards `0` from `rowStart` and from
`Stage.columnStart`. A point of the edge from `o` is named by a real *level* `t`: it lies at the
share `ε + ε² t` of the way to `0`. The unit `ε²` makes every fixed level fit on the edge as `ε → 0`
(`eventually_mem_Ioo`).
```
   o              (1 - ε) o          (1 - 2 ε) o
   •━━━━━━━━━━━━━━━━━━┿━━━━━━━━━━━━━━━━━━•  ·  ·  ·  ·  ·  0
   level -1 / ε    level 0           level 1 / ε
```
The tensor has a random part, set up in `Rank.MatrixLayout`; this file only carries `sites` along. A
*site* (`Site`) is a coordinate of the sample space with values (symbols) in a finite set, a
*pattern* is a choice of a symbol at each site of `sites`, and `M = count` independent patterns are
drawn. Example: one site with `q` symbols, known on the edge of the rows up to the level `s` and on
that of the columns up to `t`. Each of the `M` symbols gives a unit tensor of `q` terms on
`edgesUntil s t`. If `V` is the rate of this set, the product has the size `q ^ (M V)`. -/
structure Stage where
  /-- A finite set of coordinates of the sample space. -/
  sites : Finset Site
  /-- Each edge covers the share `2 ε` of the way from its start to `0`, and one unit of the level
  covers the share `ε ^ 2`. -/
  ε : ℝ
  /-- The number `M` of independent patterns (choices of a symbol at each of the sites). -/
  count : ℕ

/-- The width `φ` of the thin triangle in which a stage draws a matrix (`Stage.columnStart`). Its
sides are longer than their heights by terms of order `φ²`, and each of the `M` patterns gains such
a term; so `φ` has the order `1 / √M`. The exact value solves `M φ² ε⁴ = 4`, which makes the net
rate tend to `(s - t)² / 2` for two levels `s` and `t` (`tendsto_netRate`). -/
abbrev width (ε : ℝ) (M : ℕ) : ℝ := 2 / ε ^ 2 / √M

/-- The vertex `B` at which the edge of the rows starts, the same at all stages. -/
def rowStart : Plane := (0, 2⁻¹)

namespace Stage

variable (S : Stage)

/-- The vertex `A = -(φ, 1 / 2)` at which the edge of the columns starts. As the width `φ` tends to
zero, the triangle `0 A B` flattens to a segment of length one with the midpoint `0`.
```
      B      the rows: from B down to (1 - 2 ε) B
     /|
    / 0
   / /
   A         the columns: from A up to (1 - 2 ε) A
``` -/
def columnStart : Plane := -(width S.ε S.count, 2⁻¹)

/-- The full edge of the stage from `o`: the segment from `o` to `(1 - 2 ε) • o`, only a short part
of the side `o 0` of the triangle. For the two starts `o` these are the edge of the rows and the
edge of the columns. -/
abbrev fullEdge : Plane → NonemptyCompacts Plane := edge (2 * S.ε)

/-- The union of the full edges of the rows and of the columns. -/
abbrev fullEdges : NonemptyCompacts Plane := S.fullEdge rowStart ⊔ S.fullEdge S.columnStart

/-- The part of the edge from `o` up to the level `t`, which lies at `(1 - ε - ε ^ 2 t) • o`. The
middle of the edge is the level zero, and higher levels are further from the start. -/
abbrev edgeUntil (t : ℝ) : Plane → NonemptyCompacts Plane := edge (S.ε + S.ε ^ 2 * t)

/-- The edge of the rows up to the level `s` and that of the columns up to the level `t`. -/
abbrev edgesUntil (s t : ℝ) : NonemptyCompacts Plane :=
  S.edgeUntil s rowStart ⊔ S.edgeUntil t S.columnStart

end Stage

/-- The filter of `∀ᶠ a in l, ∀ᶠ b in m` is proper if `l` and `m` are, so an ultrafilter refines it
(`lateStages`). -/
instance {α β} {l : Filter α} {m : Filter β} [l.NeBot] [m.NeBot] : (l.curry m).NeBot :=
  ⟨by simp [← empty_mem_iff_bot, mem_curry_iff]⟩

/-- An ultrafilter on the stages, chosen once, that refines an iterated limit: first the number `M`
tends to infinity, then `ε` tends to zero, and last the set of sites exhausts all sites. "At late
stages" means eventually along it. The rank of `Rank.Existence` is a limit along it. -/
abbrev lateStages : Filter Stage :=
  (Ultrafilter.of ((atTop.curry ((𝓝[>] 0).curry atTop)).map ↿Stage.mk)).toFilter

/-- A property holds at late stages if, for large sets of sites and then small `ε`, it holds for all
large `M`. -/
theorem eventually_lateStages {P : Stage → Prop}
    (h : ∀ᶠ I in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ M in atTop, P ⟨I, ε, M⟩) : ∀ᶠ S in lateStages, P S :=
  Ultrafilter.of_le _ (eventually_map.2 h)

/-- At late stages the sets of sites exhaust all sites. -/
theorem tendsto_sites : Tendsto Stage.sites lateStages atTop :=
  fun _ large => eventually_lateStages (by simpa only [eventually_const] using! large)

/-- At late stages `ε` tends to zero from above. -/
theorem tendsto_ε : Tendsto Stage.ε lateStages (𝓝[>] 0) :=
  fun _ small => eventually_lateStages (by simpa only [eventually_const] using! small)

/-- An iterated limit, first in the number `M` and then in `ε`, is a limit at late stages. -/
theorem tendsto_lateStages {X : Type} [TopologicalSpace X] {f : Stage → X} {g : ℝ → X}
    (inner : ∀ I, ∀ᶠ ε in 𝓝[>] 0, Tendsto (f ⟨I, ε, ·⟩) atTop (𝓝 (g ε)))
    (outer : ContinuousAt g 0) : Tendsto f lateStages (𝓝 (g 0)) :=
  tendsto_nhds.2 fun _ hU mem => eventually_lateStages <| .of_forall fun I => by
    filter_upwards [inner I, outer.continuousWithinAt (hU.mem_nhds mem)]
      with ε inner mem using inner (hU.mem_nhds mem)

/-- For small `ε` the level `t` lies inside the edge, and the edge ends before `0`. -/
theorem eventually_mem_Ioo (t : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ε + ε ^ 2 * t ∈ Set.Ioo 0 (2 * ε) ∧ 2 * ε < 1 := by
  have small (s : ℝ) : ∀ᶠ ε in 𝓝[>] 0, s * ε < 1 :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  filter_upwards [self_mem_nhdsWithin, small t, small (-t), small 2]
    with ε (pos : 0 < ε) late early short using ⟨⟨by nlinarith, by nlinarith⟩, short⟩

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))

/-- The net rate `M (V(s, t) - (V(s, s) + V(t, t)) / 2)`, where `M = S.count` and `V(s, t)` is the
rate `ghzRateOn` of `S.edgesUntil s t`, the two edges up to the levels `s` and `t`. In the example
of `Stage` the size is `q ^ (M V(s, t))`. `Rank.MatrixLayout` divides each row and column by the
square root of the size that it has against itself, here `q ^ (M V(s, s))` and `q ^ (M V(t, t))`
(`logWeight`). What remains is `q` to the net rate, which vanishes for `s = t`. -/
def Stage.netRate (S : Stage) (s t : ℝ) : ℝ :=
  let V (s t) := F.ghzRateOn (S.edgesUntil s t)
  S.count * (V s t - (V s s + V t t) / 2)

/-- For fixed `ε` the triangle gets thin as `M` grows. -/
theorem tendsto_width (ε : ℝ) : Tendsto (width ε) atTop (𝓝 0) :=
  (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _

/-- At late stages the edges of the rows and of the columns converge, in the Hausdorff metric, to
the points `B` and `-B`. -/
theorem tendsto_fullEdges :
    Tendsto (fun S => (S.fullEdge rowStart, S.fullEdge S.columnStart)) lateStages
      (𝓝 ({rowStart}, {-rowStart})) := by
  -- The pair of edges is `f ε φ` at the width `φ` of the stage. First `φ → 0`, then `ε → 0`.
  let f (ε φ : ℝ) := (edge (2 * ε) rowStart, edge (2 * ε) (-(φ, 2⁻¹)))
  have thin (ε) : Tendsto (fun M => f ε (width ε M)) atTop (𝓝 (f ε 0)) :=
    (Continuous.tendsto (by fun_prop) 0).comp (tendsto_width ε)
  have late : Tendsto (fun S => f S.ε (width S.ε S.count)) lateStages (𝓝 (f 0 0)) :=
    tendsto_lateStages (g := (f · 0)) (fun _ => .of_forall thin) (by fun_prop)
  rwa [show f 0 0 = ({rowStart}, {-rowStart}) by simp [f, rowStart]] at late

variable [F.IsCurved]

/-- **Thin triangles.** Take the multiples `s A` and `t B` of the nearly opposite starts
`A = -(φ, 1 / 2)` and `B = (0, 1 / 2)`, where `φ = width ε M`; here `s` and `t` are the scale
factors `r`, `r'` of the head, not levels. For fixed `ε`, `M` times their Gromov product at `0`
converges to `4 s t / (s + t) / ε⁴`. -/
theorem tendsto_mul_gromovProduct (ε : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun M : ℕ => M * F.gromovProduct 0 (s • -(width ε M, 2⁻¹)) (t • rowStart))
      atTop (𝓝 (4 * s * t / (s + t) / ε ^ 4)) := by
  -- Magnify a vector of width `s φ` and height `h` by `√M`, to the fixed width `x`. Then it is
  -- longer than its height `h √M` by about `x ^ 2 / (h √M)`.
  let x := s * (2 / ε ^ 2)
  have excess {h} (hh : 0 < h) : Tendsto (fun M : ℕ => M * (F.norm (s * width ε M, h) - h))
      atTop (𝓝 (x ^ 2 / h)) := by
    have tall : Tendsto (fun M : ℕ => √M * h) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hh
    refine (((IsCurved.tendsto_mul_norm_sub (F := F) x).comp tall).div_const h).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M pos
    have magnified : F.norm (x, √M * h) = √M * F.norm (s * width ε M, h) := by
      rw [show x = √M * (s * width ε M) by simp [x, field]]
      simpa [abs_of_nonneg] using map_smul_eq_mul F.norm √M (s * width ε M, h)
    calc √M * h * (F.norm (x, √M * h) - √M * h) / h
      _ = √M * √M * (F.norm (s * width ε M, h) - h) := by rw [magnified]; field
      _ = _ := by rw [mul_self_sqrt M.cast_nonneg]
  -- The slanted sides have the heights `s / 2` and `(t + s) / 2`, and the third side is vertical.
  have sides (φ) : F.gromovProduct 0 (s • -(φ, 2⁻¹)) (t • (0, 2⁻¹)) =
      (F.norm (s * φ, s / 2) + t / 2 - F.norm (s * φ, (t + s) / 2)) / 2 := by
    simp [Functional.gromovProduct, F.dist_eq_norm_sub, abs_of_pos ht, div_eq_mul_inv _ (2 : ℝ),
      add_mul, -Prod.neg_mk]
  convert ((excess (half_pos hs)).sub (excess (half_pos (add_pos ht hs)))).div_const 2 using 2
  · rw [rowStart, sides]
    ring
  · field

/-- **The Gaussian term.** For two levels `s` and `t` the net rate
`M (V(s, t) - (V(s, s) + V(t, t)) / 2)` (`Stage.netRate`) tends to `(s - t)² / 2` at late stages
(`lateStages`). This is why the matrix `(1)`, with both labels in one frame and without shifts, has
a rank of the form `exp (σ² / 2)`, which is `E exp X` for a centred Gaussian `X` of variance `σ²`
(`hasArrayRank_frame`). -/
theorem tendsto_netRate [F.IsHomogeneous] (s t : ℝ) :
    Tendsto (·.netRate F s t) lateStages (𝓝 ((s - t) ^ 2 / 2)) := by
  -- The level `t` lies at `tip ε t = 1 - ε - ε² t` times the start.
  -- For fixed `ε` the limit is `g ε`.
  let tip (ε t : ℝ) := 1 - (ε + ε ^ 2 * t)
  let g (ε) := (s - t) ^ 2 / (tip ε t + tip ε s)
  suffices inner : ∀ I, ∀ᶠ ε in 𝓝[>] 0,
      Tendsto (fun M => Stage.netRate F ⟨I, ε, M⟩ s t) atTop (𝓝 (g ε)) by
    rw [show (s - t) ^ 2 / 2 = g 0 by norm_num [g, tip]]
    exact tendsto_lateStages inner (by fun_prop (disch := simp [tip]))
  intro I
  filter_upwards [eventually_mem_Ioo s, eventually_mem_Ioo t] with ε row column
  let x := tip ε s
  let y := tip ε t
  have ⟨hε, hx, hy⟩ : 0 < ε ∧ 0 < x ∧ 0 < y := by grind
  -- The Gromov product of two tips, times `M`, converges.
  let corner (x y : ℝ) (M : ℕ) := M * F.gromovProduct 0 (x • -(width ε M, 2⁻¹)) (y • rowStart)
  let limit (x y : ℝ) := 4 * x * y / (x + y) / ε ^ 4
  have converges {x y} (hx : 0 < x) (hy : 0 < y) : Tendsto (corner x y) atTop (𝓝 (limit x y)) :=
    tendsto_mul_gromovProduct F ε hx hy
  -- Each of the three rates is that of the triangle less a Gromov product. The triangle cancels.
  have rate (M) :
      Stage.netRate F ⟨I, ε, M⟩ s t = (corner x x M + corner y y M) / 2 - corner y x M := by
    simp (disch := grind) only [Stage.netRate, F.ghzRateOn_edge_sup_edge, Stage.columnStart]
    ring
  -- In the same combination of the limits only the square remains.
  have square : g ε = (limit x x + limit y y) / 2 - limit y x :=
    calc (s - t) ^ 2 / (y + x) = (y - x) ^ 2 / (y + x) / ε ^ 4 := by
          rw [show y - x = ε ^ 2 * (s - t) by ring]
          field
      _ = _ := by
          simp only [limit, add_comm y x]
          field
  simpa only [rate, square] using
    (((converges hx hx).add (converges hy hy)).div_const 2).sub (converges hy hx)

end Gaussian

end
end

/- Original module Lib.CommAlg.Localization.UnitIn -/
@[expose] public section

/-!
# Units of a subring of a field

This file lets one say that an element of a field `F` is a unit of a subring `A` without passing to
the subtype `A`. This is convenient when the local rings of many points are subrings of one function
field. The predicate `IsUnitIn A x` says that `x ≠ 0` and that both `x` and `x⁻¹` lie in `A`.

For elements of `A` it agrees with Mathlib's `IsUnit` (`isUnitIn_iff_isUnit`). It is closed under
products, quotients and powers, and a unit has valuation one for every valuation ring that contains
`A` (`IsUnitIn.valuation_eq_one`). It is used for local rings in `Lib.Valuation.LocalAt` and
`Lib.Scheme.LocalRing`, and for the charts of models of curves in `Lib.StableReduction`. An abstract
ring is compared with its image in the field by `RingHom.equivOfRangeEq`.
-/

/-- An injective ring homomorphism is an isomorphism onto its image `A`. -/
noncomputable def RingHom.equivOfRangeEq {R K S : Type*} [Semiring R] [Semiring K] [SetLike S K]
    [SubsemiringClass S K] (f : R →+* K) (hf : Function.Injective f) {A : S}
    (range_eq : Set.range f = A) : R ≃+* A :=
  .ofBijective (f.codRestrict A fun a ↦ range_eq.le ⟨a, rfl⟩)
    ⟨fun _ _ eq ↦ hf congr($(eq).1), fun a ↦ (range_eq.ge a.2).imp fun _ ↦ Subtype.ext⟩

/-- The element `x` of a field is a unit of the subring `A`: it is nonzero, and it lies in `A`
together with its inverse. For the local ring of a point, `x` has neither a zero nor a pole
there. -/
def IsUnitIn {F S : Type*} [Field F] [SetLike S F] (A : S) (x : F) : Prop :=
  x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A

namespace IsUnitIn

variable {F S : Type*} [Field F] [SetLike S F] {A : S} {x y : F}

theorem ne_zero (hx : IsUnitIn A x) : x ≠ 0 := hx.1

theorem mem (hx : IsUnitIn A x) : x ∈ A := hx.2.1

theorem inv_mem (hx : IsUnitIn A x) : x⁻¹ ∈ A := hx.2.2

/-- A unit of `A` is a unit of every larger subring. -/
theorem mono {S' : Type*} [SetLike S' F] {B : S'} (hx : IsUnitIn A x) (hAB : (A : Set F) ⊆ B) :
    IsUnitIn B x :=
  ⟨hx.ne_zero, hAB hx.mem, hAB hx.inv_mem⟩

theorem inv (hx : IsUnitIn A x) : IsUnitIn A x⁻¹ :=
  ⟨inv_ne_zero hx.ne_zero, hx.inv_mem, by simpa using hx.mem⟩

/-- Differing by a unit is symmetric. -/
theorem div_symm (hxy : IsUnitIn A (x / y)) : IsUnitIn A (y / x) := inv_div x y ▸ hxy.inv

variable [SubmonoidClass S F]

@[simp] theorem one : IsUnitIn A (1 : F) := ⟨one_ne_zero, one_mem A, by simp⟩

theorem mul (hx : IsUnitIn A x) (hy : IsUnitIn A y) : IsUnitIn A (x * y) :=
  ⟨mul_ne_zero hx.ne_zero hy.ne_zero, mul_mem hx.mem hy.mem,
    mul_inv x y ▸ mul_mem hx.inv_mem hy.inv_mem⟩

theorem div (hx : IsUnitIn A x) (hy : IsUnitIn A y) : IsUnitIn A (x / y) :=
  div_eq_mul_inv x y ▸ hx.mul hy.inv

/-- Differing by a unit is transitive. -/
theorem div_trans {z : F} (hxy : IsUnitIn A (x / y)) (hyz : IsUnitIn A (y / z)) :
    IsUnitIn A (x / z) :=
  div_mul_div_cancel₀ (div_ne_zero_iff.1 hxy.ne_zero).2 ▸ hxy.mul hyz

theorem pow (hx : IsUnitIn A x) (n : ℕ) : IsUnitIn A (x ^ n) :=
  ⟨pow_ne_zero n hx.ne_zero, pow_mem hx.mem n, inv_pow x n ▸ pow_mem hx.inv_mem n⟩

theorem zpow (hx : IsUnitIn A x) (n : ℤ) : IsUnitIn A (x ^ n) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hx.pow n
  · simpa using (hx.pow n).inv

/-- A unit of `A` can be cancelled from a product that lies in `A`. -/
theorem mem_of_mul_mem (hx : IsUnitIn A x) (hxy : x * y ∈ A) : y ∈ A := by
  simpa [hx.ne_zero] using mul_mem hx.inv_mem hxy

end IsUnitIn

variable {F S : Type*} [Field F] [SetLike S F] [SubmonoidClass S F] {A : S} {a : A}

/-- For an element of `A`, being a unit of `A` as an element of the field is the same as being a
unit of the monoid `A`. -/
theorem isUnitIn_iff_isUnit : IsUnitIn A (a : F) ↔ IsUnit a := by
  simp [IsUnitIn, Submonoid.isUnit_iff_and]

theorem IsUnit.isUnitIn (ha : IsUnit a) : IsUnitIn A (a : F) := isUnitIn_iff_isUnit.2 ha

/-- A product of two elements of `A` is a unit if and only if both factors are. -/
theorem IsUnitIn.mul_iff {x y : F} (hx : x ∈ A) (hy : y ∈ A) :
    IsUnitIn A (x * y) ↔ IsUnitIn A x ∧ IsUnitIn A y := by
  simpa only [← isUnitIn_iff_isUnit] using! IsUnit.mul_iff (x := (⟨x, hx⟩ : A)) (y := ⟨y, hy⟩)

/-- The units of a valuation ring are its elements of valuation one. -/
theorem ValuationSubring.valuation_eq_one_iff_isUnitIn (U : ValuationSubring F) {x : F} :
    U.valuation x = 1 ↔ IsUnitIn U x :=
  ⟨fun one ↦ ((U.valuation_eq_one_iff ⟨x, U.mem_of_valuation_le_one x one.le⟩).2 one).isUnitIn,
    fun unit ↦ (U.valuation_eq_one_iff ⟨x, unit.mem⟩).1 (isUnitIn_iff_isUnit.1 unit)⟩

omit [SubmonoidClass S F] in
/-- A unit of `A` has valuation one for every valuation ring that contains `A`. -/
theorem IsUnitIn.valuation_eq_one {x : F} (hx : IsUnitIn A x) {U : ValuationSubring F}
    (hU : (A : Set F) ⊆ U) : U.valuation x = 1 :=
  U.valuation_eq_one_iff_isUnitIn.2 (hx.mono hU)

end

/- Original module Definitions.Variety.GeneralType -/
@[expose] public section

/-!
# Pluricanonical forms and general type

General type is a birational notion, so it is defined here for a function field `K / k`, without
choosing a model. If `K` has transcendence degree `n`, a rational `m`-canonical form is an element
of `(⋀ⁿ Ω[K⁄k])^⊗m`. On a smooth projective model `X` in characteristic zero, the forms that are
regular at every prime divisor on every model are the sections of `m K_X`. The variety is of general
type if for some `m` the ratios of these sections have transcendence degree `n`, that is, if its
Kodaira dimension equals its dimension. The notions are meant for characteristic zero.

Reference: Iitaka, Algebraic Geometry, 1982, ch. 10; Zariski, Samuel, Commutative Algebra II,
VI §14.
-/

/-- `O` is a valuation ring over `k`: it contains the image of the ring of constants `k`. -/
abbrev ValuationSubring.IsOver {K : Type*} [Field K] (O : ValuationSubring K) (k : Type*)
    [CommSemiring k] [Algebra k K] : Prop :=
  ∀ a : k, algebraMap k K a ∈ O

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n m : ℕ}

variable (k) in
/-- `O` is a divisorial valuation ring of `K / k`: a place of a curve `K / F`, for some field `F`
between `k` and `K`. For `K` finitely generated these are the prime divisors of `K / k`, the local
rings of the prime divisors on the normal models of `K`; they contain `k` and are discrete. An
algebraic extension has none. If `K` is not finitely generated, `O` need not be discrete. -/
structure IsDivisorial (O : ValuationSubring K) : Prop where
  /-- The valuation is not trivial. -/
  ne_top : O ≠ ⊤
  /-- The ring contains a field `F` over which `K` has transcendence degree at most one. -/
  exists_curve : ∃ F : IntermediateField k K, O.IsOver F ∧ Algebra.trdeg F K ≤ 1

variable (k) in
/-- The differential form `dz₁ ∧ ⋯ ∧ dzₙ` of `K` over `k`. It has top degree if `n` is the
transcendence degree. In characteristic zero it is zero if and only if the `zᵢ` are algebraically
dependent. -/
noncomputable def topWedge (z : Fin n → K) : ⋀[K]^n Ω[K⁄k] :=
  exteriorPower.ιMulti K n fun i ↦ KaehlerDifferential.D k K (z i)

variable (k) in
/-- The `n`-form `ω` is regular on `R`, meant to be a subring of `K` such as a local ring of a
smooth model: it is a finite sum of forms `a df₁ ∧ ⋯ ∧ dfₙ` with `a` and the `fᵢ` in `R`. For tensor
powers of forms see `IsRegularOn`. -/
def RegularOn (R : Set K) (ω : ⋀[K]^n Ω[K⁄k]) : Prop :=
  ∃ (t : ℕ) (a : Fin t → K) (f : Fin t → Fin n → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • topWedge k (f j)

variable (k K n m) in
/-- The `m`-th tensor power of the `n`-forms of `K` over `k`. If `n` is the transcendence degree,
these are the rational `m`-canonical forms, a line over `K` in characteristic zero. -/
abbrev PluriForm : Type _ := TensorPower K m (⋀[K]^n Ω[K⁄k])

/-- The form `ω` is regular on `S`, meant to be a divisorial valuation ring: it is a finite sum of
terms `c · η₁ ⊗ ⋯ ⊗ ηₘ`, where `c ∈ S` and each `ηₑ` is the wedge of the differentials of `n`
elements of `S`. At a prime divisor in characteristic zero this says that `ω` has no pole. -/
def IsRegularOn (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e ↦ topWedge k (z a e) : PluriForm k K n m)

variable (k K) in
/-- `K` is the function field of a variety **of general type** over `k`: it is finitely generated,
and there are a transcendence basis `z₁, …, zₙ` and a nonzero `m`-canonical form `ω` such that
`ω, z₁ ω, …, zₙ ω` are regular at every prime divisor. So the `m`-canonical map of a smooth
projective model is generically finite onto its image. A curve is of general type if and only if
its genus is at least two, and a finite extension of `k`, a point, is of general type. The value
`m = 0` occurs only for a point, since a function without poles is constant. The field `k` need
not be algebraically closed in `K`. -/
def IsGeneralType : Prop :=
  Algebra.EssFiniteType k K ∧ ∃ (n m : ℕ) (z : Fin n → K) (ω : PluriForm k K n m),
    IsTranscendenceBasis k z ∧ ω ≠ 0 ∧ ∀ O : ValuationSubring K, IsDivisorial k O →
      IsRegularOn O ω ∧ ∀ i, IsRegularOn O (z i • ω)

/-- Regularity of a pluricanonical form, read on its coefficient. When `D` are the derivations
`∂/∂zᵢ` for a transcendence basis `z` (the users require `Dᵢ zⱼ = δᵢⱼ`; for other `D` the
definition still makes sense but means something else), the form `g (dz₁ ∧ ⋯ ∧ dzₙ)^m` is regular
at each discrete valuation ring `O` over `k`: it equals `a (du₁ ∧ ⋯ ∧ duₙ)^m` with `a` and the `uⱼ`
in `O`. For `K` finitely generated of characteristic zero this is the same as `IsRegularOn` at
every prime divisor, since every such ring has a centre on a smooth projective model. -/
def IsRegularCoefficient (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → O.IsOver k →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j ↦ D i (u j)).det ^ m

end FunctionField

end

/- Original module Lib.Valuation.Polynomial.Basic -/
@[expose] public section

/-!
# Bounds for the roots and values of a polynomial at a valuation

This file bounds the roots and the values of a polynomial by its coefficients, for a valuation `v`
on a commutative ring `A`. Valuations are multiplicative, like a non-archimedean absolute value, and
"at most" refers to `v`.

If the coefficients of a polynomial are at most `M`, so is the product of a root with the leading
coefficient (`Valuation.map_leadingCoeff_mul_root_le`), because the leading term is minus the sum
of the other terms. A polynomial in several variables of total degree at most `d` with such
coefficients is at most `M * γ ^ d` at points whose coordinates are at most `γ`, for `γ ≥ 1`
(`Valuation.map_aeval_le_mul_pow`). The last section gives forms of the fact that a valuation ring
is integrally closed (`ValuationSubring.map_mem_of_isIntegral`). The file is used throughout the
theory of valuations, starting with `Lib.Valuation.Basic` and `Lib.Valuation.IntegralClosure.Basic`.
-/

open Polynomial

namespace Valuation

variable {R A Γ σ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)

/-! ### The coefficients bound the roots -/

/-- If all coefficients of a polynomial have valuation at most `M`, then so has the product of any
root with the leading coefficient. -/
theorem map_leadingCoeff_mul_root_le [Semiring R] {φ : R →+* A} {p : R[X]} {x : A} {M : Γ}
    (bound : ∀ i, v (φ (p.coeff i)) ≤ M) (root : p.eval₂ φ x = 0) :
    v (φ p.leadingCoeff) * v x ≤ M := by
  obtain le | lt := le_or_gt (v x) 1
  · exact mul_le_of_le_of_le_one (bound _) le
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at root
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans lt) p.natDegree)
  calc v (φ p.leadingCoeff) * v x * v x ^ p.natDegree
      = v (∑ i ∈ Finset.range p.natDegree, φ (p.coeff i) * x ^ (i + 1)) := by
        simp [pow_succ, ← mul_assoc, ← Finset.sum_mul, root, mul_right_comm _ (v x)]
    _ ≤ M * v x ^ p.natDegree := v.map_sum_le fun i hi ↦ by
        rw [map_mul, map_pow]
        exact mul_le_mul' (bound i) (pow_le_pow_right₀ lt.le (Finset.mem_range.1 hi))

/-! ### The coefficients bound the values -/

/-- If `p` has degree at most `n` and its coefficients have valuation at most one, then
`v (p y) ≤ max 1 (v y) ^ n`: the pole of `p y` has at most `n` times the order of that of `y`. -/
theorem map_eval_le_pow {p : A[X]} {n : ℕ} (hp : ∀ j, v (p.coeff j) ≤ 1)
    (degree_le : p.natDegree ≤ n)
    (y : A) : v (p.eval y) ≤ max 1 (v y) ^ n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le degree_le)]
  refine v.map_sum_le fun j hj ↦ ?_
  grw [map_mul, map_pow, hp, one_mul, le_max_right 1 (v y)]
  exact pow_le_pow_right₀ (le_max_left ..) (Finset.mem_range_succ_iff.1 hj)

variable [CommRing R] [Algebra R A]

/-- Let `γ ≥ 1`. A polynomial of total degree at most `d` whose coefficients have valuation at most
`M` has valuation at most `M * γ ^ d` at every point whose coordinates have valuation at most
`γ`. -/
theorem map_aeval_le_mul_pow {P : MvPolynomial σ R} {M γ : Γ} {d : ℕ} {x : σ → A}
    (bound : ∀ ν, v (algebraMap R A (P.coeff ν)) ≤ M) (one_le : 1 ≤ γ) (hx : ∀ i, v (x i) ≤ γ)
    (degree_le : P.totalDegree ≤ d) : v (MvPolynomial.aeval x P) ≤ M * γ ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_le fun ν hν ↦ ?_
  simp only [map_mul, map_prod, map_pow]
  grw [bound, hx, Finset.prod_pow_eq_pow_sum, ← degree_le, ← MvPolynomial.le_totalDegree hν]
  exacts [le_rfl, fun _ _ ↦ zero_le]

/-- A polynomial whose coefficients are at most `M` is at most `M` at every point whose coordinates
are at most one. -/
theorem map_aeval_le {P : MvPolynomial σ R} {M : Γ}
    (bound : ∀ d, v (algebraMap R A (P.coeff d)) ≤ M) {x : σ → A} (hx : ∀ i, v (x i) ≤ 1) :
    v (MvPolynomial.aeval x P) ≤ M := by
  simpa using v.map_aeval_le_mul_pow bound le_rfl hx le_rfl

end Valuation

namespace ValuationSubring

/-! ### A valuation ring is integrally closed -/

variable {K : Type*} [Field K]

/-- A valuation ring contains the roots of the polynomials with coefficients in it whose leading
coefficient is a unit. -/
theorem mem_of_root_of_valuation_leadingCoeff_eq_one {R : Type*} [Semiring R]
    (E : ValuationSubring K) {φ : R →+* K}
    {p : R[X]} (hcoeff : ∀ i, φ (p.coeff i) ∈ E) (hlead : E.valuation (φ p.leadingCoeff) = 1)
    {x : K} (hx : p.eval₂ φ x = 0) : x ∈ E := by
  simp only [← E.valuation_le_one_iff] at hcoeff ⊢
  simpa [hlead] using E.valuation.map_leadingCoeff_mul_root_le hcoeff hx

/-- The elements of a field that are integral over a valuation ring are its members. -/
theorem isIntegral_iff_mem {O : ValuationSubring K} {x : K} : IsIntegral O x ↔ x ∈ O := by
  simp [IsIntegrallyClosed.isIntegral_iff]

/-- If a homomorphism on an `R`-algebra maps the image of `R` into a valuation ring, it maps every
element integral over `R` into that ring. -/
theorem map_mem_of_isIntegral {R A L : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Field L] (O : ValuationSubring L) (f : A →+* L)
    (mem : ∀ r, f (algebraMap R A r) ∈ O) {x : A} (hx : IsIntegral R x) : f x ∈ O :=
  let φ : R →+* O := (f.comp (algebraMap R A)).codRestrict O mem
  isIntegral_iff_mem.1 (hx.map_of_comp_eq φ f rfl)

/-- A valuation ring contains the elements integral over its restriction to a subfield. -/
theorem mem_of_isIntegral_comap {F : Type*} [Field F] [Algebra F K] {O : ValuationSubring K} {x : K}
    (hx : IsIntegral (O.comap (algebraMap F K)) x) : x ∈ O :=
  O.map_mem_of_isIntegral (.id K) (fun c : O.comap (algebraMap F K) ↦ c.2) hx

end ValuationSubring

end

/- Original module Lib.Valuation.Basic -/
@[expose] public section

/-!
# Function fields through their valuation rings

This file sets up the language in which birational geometry is done inside a field `K`, without
schemes; `K` is usually a finitely generated extension of a field `k` of constants. A point of a
model of `K` is described by a valuation ring `O` *over* `k`, one that contains the constants
(`ValuationSubring.IsOver`), and a prime divisor by a *divisorial* valuation ring: one other than
`K` that contains a field `F` between `k` and `K` over which `K` has transcendence degree at most
one (`FunctionField.IsDivisorial`).

An affine model is a subalgebra of `K`, such as a standard chart of a projective variety (`chart`);
its local ring at the centre of `O` is `localAt`. Top differential forms are described by their
coefficients (`jacobian`, `logJacobian`) against a family of derivations, such as the partial
derivatives for given coordinates (`partials`). The files on valuations, curves and elimination use
these definitions.
-/

/-! ### Valuation rings over a base -/

namespace ValuationSubring

variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K] {O : ValuationSubring K}

theorem isOver_top : (⊤ : ValuationSubring K).IsOver k := fun _ => mem_top _

theorem IsOver.of_subalgebra_subset {A : Subalgebra k K} (hA : (A : Set K) ⊆ O) : O.IsOver k :=
  fun a => hA (A.algebraMap_mem a)

/-- A valuation ring over `k` as a subalgebra. -/
def IsOver.toSubalgebra (hO : O.IsOver k) : Subalgebra k K := { O with algebraMap_mem' := hO }

/-- The pull-back of `O` along an embedding over `k` contains `k` if and only if `O` does. -/
theorem isOver_comap_iff {F : Type*} [Field F] [Algebra k F] (j : F →ₐ[k] K) :
    (O.comap j.toRingHom).IsOver k ↔ O.IsOver k := by
  simp [IsOver]

/-- A valuation ring over a `k₀`-algebra `k` is a valuation ring over `k₀`. -/
theorem IsOver.of_tower (hO : O.IsOver k) (k₀ : Type*) [CommSemiring k₀] [Algebra k₀ k]
    [Algebra k₀ K] [IsScalarTower k₀ k K] : O.IsOver k₀ := fun a =>
  IsScalarTower.algebraMap_apply k₀ k K a ▸ hO _

/-- A valuation ring over `R` contains the elements that are integral over `R`. -/
theorem IsOver.mem_of_isIntegral {R : Type*} [CommRing R] [Algebra R K] (hO : O.IsOver R) {x : K}
    (hx : IsIntegral R x) : x ∈ O :=
  O.map_mem_of_isIntegral (.id K) hO hx

/-- A valuation ring over `k₀` is a valuation ring over each `k₀`-algebra `k` that is integral over
`k₀`. -/
theorem IsOver.of_isIntegral {k₀ : Type*} [CommRing k₀] [Algebra k₀ K] (hO : O.IsOver k₀)
    (k : Type*) [CommRing k] [Algebra k₀ k] [Algebra k K] [IsScalarTower k₀ k K]
    [Algebra.IsIntegral k₀ k] : O.IsOver k :=
  fun c ↦ hO.mem_of_isIntegral (Algebra.IsIntegral.isIntegral c).algebraMap

/-- A valuation ring over `k` restricts to a valuation ring over `k` of each intermediate field. -/
theorem IsOver.comap (hO : O.IsOver k) (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] : (O.comap (algebraMap F K)).IsOver k :=
  (isOver_comap_iff (IsScalarTower.toAlgHom k F K)).2 hO

/-- A valuation ring is over `k` if its restriction to an intermediate field is. -/
theorem IsOver.of_comap {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    (hO : (O.comap (algebraMap F K)).IsOver k) : O.IsOver k :=
  (isOver_comap_iff (IsScalarTower.toAlgHom k F K)).1 hO

theorem IsOver.valuation_le_one (hO : O.IsOver k) (c : k) : O.valuation (algebraMap k K c) ≤ 1 :=
  O.valuation_le_one ⟨_, hO c⟩

/-- At a valuation ring over a field `k`, the nonzero constants have value one. -/
theorem IsOver.valuation_algebraMap {k : Type*} [Field k] [Algebra k K] (hO : O.IsOver k) {c : k}
    (hc : c ≠ 0) : O.valuation (algebraMap k K c) = 1 :=
  (O.valuation_eq_one_iff _).1 (hc.isUnit.map ((algebraMap k K).codRestrict O hO))

/-- A valuation ring that contains a valuation ring over `k` of a subfield is itself over `k`. -/
theorem IsOver.trans {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    {V : ValuationSubring F} (hV : V.IsOver k) (hO : O.IsOver V) : O.IsOver k :=
  .of_comap (F := F) fun a ↦ hO ⟨_, hV a⟩

/-- An element whose value is at most that of a member of `O` is a member of `O`. -/
theorem mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) (mem : b ∈ O) : a ∈ O :=
  O.mem_of_valuation_le_one a (le.trans (O.valuation_le_one ⟨b, mem⟩))

theorem div_mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ le zero_le

end ValuationSubring

namespace FunctionField

open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Divisorial valuation rings and Jacobians -/

/-- A divisorial valuation ring of `K / k` contains `k`. -/
theorem IsDivisorial.isOver {O : ValuationSubring K} (hO : IsDivisorial k O) : O.IsOver k :=
  have ⟨_, constants, _⟩ := hO.exists_curve
  constants.of_tower k

open Classical in
/-- The partial derivative `∂/∂zᵢ` for coordinates `z` on an `R`-algebra, such as a separating
transcendence basis of a field or étale coordinates on a smooth algebra: the derivation that takes
the value `1` on `z i` and vanishes on the other coordinates. These fields are the basis of the
derivations dual to the `dzᵢ`. The value is arbitrary if there is no such derivation, and one of
them if there are several. -/
noncomputable def partials (R : Type*) {A σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (z : σ → A) (i : σ) : Derivation R A A :=
  Classical.epsilon fun δ ↦ ∀ j, δ (z j) = if i = j then 1 else 0

/-- The Jacobian determinant `det (D_j u_i)`, of the matrix `Derivation.jacobian`: the coefficient
of `du₁ ∧ ⋯ ∧ duₙ` against the top form dual to `D`. For polynomials and `D = pderiv` it is the
usual Jacobian. -/
noncomputable def jacobian {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {σ : Type*}
    [Fintype σ] [DecidableEq σ] (D : σ → Derivation R A A) (u : σ → A) : A :=
  (Derivation.jacobian D u).det

theorem jacobian_fin_two {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Fin 2 → Derivation R A A) (u : Fin 2 → A) :
    jacobian D u = D 0 (u 0) * D 1 (u 1) - D 1 (u 0) * D 0 (u 1) :=
  Matrix.det_fin_two _

/-- A homomorphism that carries the derivations `D` to the derivations `E` preserves Jacobians. -/
theorem jacobian_hom_comp {R S A B F σ : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] [FunLike F A B] [RingHomClass F A B] [Fintype σ] [DecidableEq σ]
    {φ : F} {D : σ → Derivation R A A} {E : σ → Derivation S B B}
    (map : ∀ i a, E i (φ a) = φ (D i a)) (u : σ → A) : jacobian E (φ ∘ u) = φ (jacobian D u) :=
  (congrArg _ (Matrix.ext fun i j ↦ map j (u i))).trans ((φ : A →+* B).map_det _).symm

section Dual

variable {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ] [DecidableEq σ]
  {D : σ → Derivation R A A} {u : σ → A} (dual : ∀ i j, D i (u j) = if i = j then 1 else 0)
include dual

/-- The Jacobian of a family for derivations that are dual to it is `1`. -/
theorem jacobian_eq_one : jacobian D u = 1 :=
  (congrArg _ (Matrix.ext (by simp [dual, Matrix.one_apply, eq_comm]))).trans Matrix.det_one

/-- If the derivations are dual to `u`, replacing `u i` by `f` gives the Jacobian `D i f`. -/
theorem jacobian_update (i : σ) (f : A) : jacobian D (Function.update u i f) = D i f := by
  have rows : Derivation.jacobian D (Function.update u i f) = .updateRow 1 i (D · f) := by
    ext l j
    by_cases hl : l = i <;> simp [hl, dual, Matrix.one_apply, eq_comm]
  rw [jacobian, rows, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
  rfl

end Dual

/-- The logarithmic Jacobian `det (D_j u_i / u_i)`: the coefficient of `dlog u₁ ∧ ⋯ ∧ dlog uₙ`
against the top form dual to the derivations `D`. It is zero if some `u i` is zero. -/
noncomputable def logJacobian {σ : Type*} [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K)
    (u : σ → K) : K :=
  (Matrix.of fun i j => D j (u i) / u i).det

theorem logJacobian_eq_jacobian_div_prod {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : σ → Derivation k K K) (u : σ → K) : logJacobian D u = jacobian D u / ∏ i, u i := by
  simpa [logJacobian, jacobian, div_eq_inv_mul] using
    Matrix.det_mul_column (fun i => (u i)⁻¹) (Derivation.jacobian D u)

/-! ### Local rings and projective models -/

/-- The localisation of a subalgebra `A ⊆ O` at the centre of the valuation ring `O` (the prime of
elements of `A` in the maximal ideal of `O`), as a subalgebra of `K`: the fractions of elements of
`A` whose denominator is a unit of `O`. It is the `Subalgebra.saturation` of `A` by these units. The
definition does not ask that `A ⊆ O`. -/
noncomputable def localAt {R : Type*} [CommRing R] [Algebra R K] (A : Subalgebra R K)
    (O : ValuationSubring K) : Subalgebra R K :=
  (A.saturation (A.toSubmonoid ⊓ MonoidHom.mker O.valuation) inf_le_left).copy
    {x | ∃ s ∈ A, O.valuation s = 1 ∧ s * x ∈ A}
    (Set.ext (by simp [Subalgebra.mem_saturation_iff, and_assoc]))

/-- The coordinate ring `k[x / x_b]` of the standard affine open set `x_b ≠ 0` of the projective
variety with homogeneous coordinates `x`. If `x b = 0`, it is the image of `k`. -/
def chart (k : Type*) [CommRing k] [Algebra k K] {ι : Type*} (x : ι → K) (b : ι) :
    Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => x i / x b)

/-! ### Domination -/

/-- The valuation ring `O` dominates the subalgebra `R`: `R` is a local subring of `O` whose maximal
ideal lies in that of `O`. -/
structure Dominates {k : Type*} [CommRing k] [Algebra k K] (O : ValuationSubring K)
    (R : Subalgebra k K) : Prop where
  /-- `O` contains `R`. -/
  subset : (R : Set K) ⊆ O
  /-- An element of `R` that is a unit of `O` is a unit of `R`. -/
  inv_mem : ∀ a ∈ R, O.valuation a = 1 → a⁻¹ ∈ R

end FunctionField

end

/- Original module Lib.Valuation.IntegralClosure.Basic -/
@[expose] public section

/-!
# Valuation rings and the integral closure

This file compares the integral closure of a ring `A` in a field `L` with the valuation rings `O` of
`L` that contain the image of `A`.

The integral closure is the intersection of these rings
(`isIntegral_iff_forall_mem_valuationSubring`), so integrality can be tested at valuation rings.
For a set `s ⊆ L`, the integral closure of `A[s]` (`integralOver A s`) is the least algebra that
contains `s` and is integrally closed in `L`, and it lies in the same valuation rings over `A` as
`s`. This underlies the extension and conjugacy theorems for valuation rings
(`Lib.Valuation.Extension`, `Lib.Valuation.Place`) and the theorems of Kronecker and Prüfer
(`Lib.Valuation.Gauss.Norm`).

Reference: Bourbaki, Commutative Algebra, 1972, VI §1.3.
-/

variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] {x : L}

/-- **The valuative criterion of integrality.** The integral closure of `A` in a field is the
intersection of the valuation rings that contain the image of `A`. -/
theorem isIntegral_iff_forall_mem_valuationSubring :
    IsIntegral A x ↔ ∀ V : ValuationSubring L, V.IsOver A → x ∈ V := by
  refine ⟨fun hx V hV ↦ hV.mem_of_isIntegral hx, fun hx ↦ ?_⟩
  by_contra not_integral
  obtain ⟨V, le_V, notMem_V⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure A L).toSubring) not_integral
  exact notMem_V (hx V fun a ↦ le_V ((integralClosure A L).algebraMap_mem a))

/-- An element is integral over `A[s]` if and only if it lies in every valuation ring that contains
`s` and the image of `A`. -/
theorem isIntegral_adjoin_iff_forall_valuationSubring {s : Set L} :
    IsIntegral (Algebra.adjoin A s) x ↔
      ∀ V : ValuationSubring L, V.IsOver A → s ⊆ V → x ∈ V := by
  rw [isIntegral_iff_forall_mem_valuationSubring]
  refine forall_congr' fun V => ⟨fun h const sub => h fun b => ?_, fun h mem => h ?_ ?_⟩
  · exact Algebra.adjoin_le (S := const.toSubalgebra) sub b.2
  · exact fun r => mem (algebraMap A _ r)
  · exact fun b hb => mem ⟨b, Algebra.subset_adjoin hb⟩

section

variable {B : Type*} [CommRing B] [Algebra A B] {s : Set B}

variable (A s) in
/-- The elements of `B` that are integral over `A[s]`, as an `A`-algebra: the ring of the
normalisation in `B` of the affine scheme with the coordinates `s`. -/
def integralOver : Subalgebra A B :=
  (integralClosure (Algebra.adjoin A s) B).restrictScalars A

instance : IsIntegrallyClosedIn (integralOver A s) B :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure (Algebra.adjoin A s) B) B)

theorem subset_integralOver : s ⊆ integralOver A s := fun _ ha ↦
  isIntegral_algebraMap (R := Algebra.adjoin A s) (x := ⟨_, Algebra.subset_adjoin ha⟩)

/-- The algebra `integralOver A s` is integrally closed in `B`. -/
theorem mem_integralOver_of_isIntegral {b : B} (hb : IsIntegral (integralOver A s) b) :
    b ∈ integralOver A s := by
  obtain ⟨c, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hb
  exact c.2

end

variable {s : Set L}

/-- A valuation ring over `A` that contains `s` contains the elements that are integral over
`A[s]`. -/
theorem ValuationSubring.integralOver_subset (V : ValuationSubring L) (hV : V.IsOver A)
    (h : s ⊆ V) : (integralOver A s : Set L) ⊆ V :=
  fun _ ha ↦ isIntegral_adjoin_iff_forall_valuationSubring.1 ha V hV h

/-- An element that is integral over `A[s]` is integral over every subring that contains `s` and
the image of `A`. -/
theorem isIntegral_of_mem_integralOver {σ : Type*} [SetLike σ L] [SubringClass σ L] {E : σ}
    (constants : ∀ a, algebraMap A L a ∈ E) (h : s ⊆ E) (hx : x ∈ integralOver A s) :
    IsIntegral E x :=
  isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦
    V.integralOver_subset (fun a ↦ hV ⟨_, constants a⟩) (fun c hc ↦ hV ⟨c, h hc⟩) hx

/-- An algebra that contains `s` and is integrally closed in `L` contains the elements that are
integral over `A[s]`. -/
theorem integralOver_le {B : Subalgebra A L} [IsIntegrallyClosedIn B L] (h : s ⊆ B) :
    integralOver A s ≤ B := fun _ hx ↦
  Subring.isIntegrallyClosedIn_iff.1 ‹_› (isIntegral_of_mem_integralOver B.algebraMap_mem h hx)

open Polynomial in
/-- The algebra `K[b]` generated by one element over a field is a principal ideal ring, being a
quotient of `K[X]`. If `B` is a domain, `K[b]` is thus a Bézout domain. -/
instance {K B : Type*} [Field K] [CommRing B] [Algebra K B] {b : B} :
    IsPrincipalIdealRing (Algebra.adjoin K {b}) :=
  Algebra.adjoin_singleton_eq_range_aeval K b ▸
    .of_surjective _ (aeval (R := K) b).rangeRestrict_surjective

end

/- Original module Lib.CommAlg.SubringNhds -/
@[expose] public section

/-!
# Properties of a subring that depend on finitely many elements

This file provides a filter for descent arguments in which a statement about a subring `R` of a
field `K` involves only finitely many of its elements. The *Zariski neighbourhoods* of `R`
(`Subring.zariskiNhds R`) are generated by the sets of subrings that contain a given element of `R`;
on valuation rings this is the topology of the Zariski–Riemann space.

A property holds eventually along this filter if it holds for all subrings that contain some finite
subset of `R`, and only then (`exists_finset_of_eventually_zariskiNhds`). So finitely many such
properties can be combined by the rules for filters. The basic example is that an element of `R[s]`
lies in `R'[s]` for all `R'` near `R` (`eventually_mem_adjoin`). The filter is used to spread out
from a valuation ring to an affine chart in `Lib.StableReduction`, and to define the neighbourhoods
of a place in `Lib.GeometricField.PlaceSum`.
-/

namespace Subring

variable {K : Type*} [Field K] {R : Subring K}

/-- The filter of neighbourhoods of `R` in the Zariski topology on the subrings of `K`. It is
generated by the conditions `a ∈ R'` for `a ∈ R`, so a property holds eventually if it holds for all
subrings `R'` that contain a suitable finite subset of `R`. -/
def zariskiNhds (R : Subring K) : Filter (Subring K) := ⨅ a ∈ R, .principal {R' | a ∈ R'}

/-- An element of `R` lies in all subrings near `R`. -/
theorem eventually_mem {a : K} (ha : a ∈ R) : ∀ᶠ R' in R.zariskiNhds, a ∈ R' :=
  Filter.mem_iInf_of_mem a (Filter.mem_iInf_of_mem ha (Filter.mem_principal_self _))

/-- A property of the subrings near `R` holds for `R`. -/
theorem of_eventually_zariskiNhds {P : Subring K → Prop} (hP : ∀ᶠ R' in R.zariskiNhds, P R') :
    P R :=
  hP.filter_mono (le_iInf₂ fun _ ha ↦ Filter.le_principal_iff.2 ha : pure R ≤ R.zariskiNhds)

/-- A property of the subrings near `R` holds for all subrings that contain a suitable finite subset
of `R`. -/
theorem exists_finset_of_eventually_zariskiNhds {P : Subring K → Prop}
    (hP : ∀ᶠ R' in R.zariskiNhds, P R') :
    ∃ s : Finset K, ↑s ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑s ⊆ (R' : Set K) → P R' := by
  obtain ⟨s, finite, subset, force⟩ := Filter.mem_biInf_principal.1 hP
  lift s to Finset K using finite
  exact ⟨s, subset, fun R' hR' ↦ force (Set.mem_iInter₂.2 hR')⟩

/-- An element of the algebra `R[s]` generated by `s` over `R` lies in `R'[s]` for all subrings `R'`
near `R`, since it involves only finitely many coefficients. -/
theorem eventually_mem_adjoin {L : Type*} [CommRing L] [Algebra K L] {s : Set L} {y : L}
    (hy : y ∈ Algebra.adjoin R s) :
    ∀ᶠ R' : Subring K in R.zariskiNhds, y ∈ Algebra.adjoin R' s := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact .of_forall fun _ ↦ Algebra.subset_adjoin hy
  | algebraMap a => exact (eventually_mem a.2).mono fun R' ha ↦ algebraMap_mem _ (⟨a, ha⟩ : R')
  | add _ _ _ _ hx hy => exact (hx.and hy).mono fun _ h ↦ add_mem h.1 h.2
  | mul _ _ _ _ hx hy => exact (hx.and hy).mono fun _ h ↦ mul_mem h.1 h.2

end Subring

end

/- Original module Lib.Valuation.ZariskiRiemann.Compact -/
@[expose] public section

/-!
# Compactness of the space of valuation rings

This file proves that the Zariski–Riemann space, the set of all valuation rings `O` of a field `K`,
is compact in the patch (or constructible) topology. This is the topology in which the conditions
`a ∈ O` and `a ∉ O` are open for each `a ∈ K`. The space is compact because an ultrafilter of
valuation rings converges to the ring of the elements that lie in almost all of them.

The usual consequence is that, if each valuation ring in a closed set contains one of the finite
sets `A i`, then finitely many `A i` suffice
(`ValuationSubring.exists_finite_subcover_of_forall_subset`). It turns statements about one
valuation ring at a time into uniform ones, for example in
`Lib.Valuation.ZariskiRiemann.UniformBounds` and `Lib.GeometricField.PlaceSum`.

Reference: Zariski 1944; Zariski, Samuel, Commutative Algebra II, 1960; for ultrafilter limits and
the constructible topology, Finocchiaro, Fontana, Loper, Trans. AMS 2013.
-/

open Filter Topology

namespace ValuationSubring

variable {K ι : Type*} [Field K] {O : ValuationSubring K}

/-- For `b ≠ 0`, the absolute value of `a` at `O` is at most that of `b` if and only if
`a / b ∈ O`. -/
theorem valuation_le_iff_div_mem (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hb)]

/-- For `y` in a valuation ring, one of `y` and `1 + y` is a unit. -/
theorem exists_valuation_add_eq_one {y : K} (hy : y ∈ O) :
    ∃ u, (u = y ∨ u = 1 + y) ∧ O.valuation u = 1 := by
  obtain lt | eq := ((O.valuation_le_one_iff y).2 hy).lt_or_eq
  · exact ⟨_, .inr rfl, O.valuation.map_one_add_of_lt lt⟩
  · exact ⟨_, .inl rfl, eq⟩

/-! ### Open conditions -/

open Classical in
/-- The patch (or constructible) topology on the valuation rings of `K`: a ring is its indicator
function, a point of the product space `{0, 1} ^ K`. It is finer than the Zariski topology. -/
noncomputable instance : TopologicalSpace (ValuationSubring K) :=
  .induced (fun O a ↦ decide (a ∈ O)) inferInstance

/-- Valuation rings converge to `O` if and only if, for each `a`, they eventually agree with `O` on
whether they contain `a`. -/
theorem le_nhds_iff {l : Filter (ValuationSubring K)} :
    l ≤ 𝓝 O ↔ ∀ a, ∀ᶠ O' in l, a ∈ O' ↔ a ∈ O := by
  simp [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]

/-- Whether a valuation ring contains a given element is locally constant. -/
theorem eventually_mem_iff (O : ValuationSubring K) (a : K) : ∀ᶠ O' in 𝓝 O, a ∈ O' ↔ a ∈ O :=
  le_nhds_iff.1 le_rfl a

/-- An element of a valuation ring lies in all nearby valuation rings. -/
theorem eventually_mem {a : K} (ha : a ∈ O) : ∀ᶠ O' in 𝓝 O, a ∈ O' :=
  (O.eventually_mem_iff a).mono fun _ agree ↦ agree.2 ha

/-- The valuation rings that contain all members of a family form a closed set. An example is the
set of the valuation rings over a ring of constants (`IsOver`). -/
theorem isClosed_setOf_forall_mem (x : ι → K) :
    IsClosed {O : ValuationSubring K | ∀ i, x i ∈ O} := by
  refine isClosed_iff_frequently.2 fun O near i ↦ ?_
  obtain ⟨O', mem, agree⟩ := (near.and_eventually (O.eventually_mem_iff (x i))).exists
  exact agree.1 (mem i)

/-! ### Compactness -/

/-- The space of valuation rings of a field is compact in the patch topology. -/
instance : CompactSpace (ValuationSubring K) := by
  -- An ultrafilter converges to the ring of the elements that lie in almost all of its rings.
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ ↦ ?_⟩
  let limit : ValuationSubring K :=
    { carrier := {a | ∀ᶠ O : ValuationSubring K in U, a ∈ O}
      zero_mem' := .of_forall fun O ↦ O.zero_mem
      one_mem' := .of_forall fun O ↦ O.one_mem
      add_mem' ha hb := (ha.and hb).mono fun O h ↦ O.add_mem _ _ h.1 h.2
      mul_mem' ha hb := (ha.and hb).mono fun O h ↦ O.mul_mem _ _ h.1 h.2
      neg_mem' ha := ha.mono fun O ↦ O.neg_mem _
      mem_or_inv_mem' a := Ultrafilter.eventually_or.1 (.of_forall fun O ↦ O.mem_or_inv_mem a) }
  refine ⟨limit, Set.mem_univ _, le_nhds_iff.2 fun a ↦ ?_⟩
  by_cases mem : a ∈ limit
  · exact Eventually.mono mem fun _ h ↦ iff_of_true h mem
  · exact (Ultrafilter.eventually_not.2 mem).mono fun _ h ↦ iff_of_false h mem

/-- If each valuation ring in a closed set `C` contains one of the finite sets `A i`, then there is
a finite set of indices such that each valuation ring in `C` contains `A i` for one of them. -/
theorem exists_finite_subcover_of_forall_subset {C : Set (ValuationSubring K)} (closed : IsClosed C)
    {A : ι → Set K} (finite : ∀ i, (A i).Finite) (h : ∀ O ∈ C, ∃ i, A i ⊆ O) :
    ∃ s : Finset ι, ∀ O ∈ C, ∃ i ∈ s, A i ⊆ O := by
  have isOpen (i) : IsOpen {O : ValuationSubring K | A i ⊆ O} :=
    isOpen_iff_mem_nhds.2 fun _ subset ↦ (finite i).eventually_all.2 fun _ mem ↦
      eventually_mem (subset mem)
  obtain ⟨s, cover⟩ :=
    closed.isCompact.elim_finite_subcover _ isOpen fun O hO ↦ by simpa using h O hO
  exact ⟨s, fun O hO ↦ by simpa using cover hO⟩

/-- **Spreading out.** Let `R` be a subring of a subfield of `K`, and let a property hold in a
neighbourhood of every valuation ring over `R`. Then it holds at every valuation ring over `R'`, for
all subrings `R'` that contain a suitable finite subset of `R`. -/
theorem eventually_zariskiNhds_forall {F : Type*} [Field F] [Algebra F K] {R : Subring F}
    {p : ValuationSubring K → Prop}
    (h : ∀ O : ValuationSubring K, O.IsOver R → ∀ᶠ O' in 𝓝 O, p O') :
    ∀ᶠ R' : Subring F in R.zariskiNhds, ∀ O : ValuationSubring K, O.IsOver R' → p O := by
  -- The valuation rings over the finite subsets of `R` form a directed family of closed sets.
  let V (s : Finset R) := {O : ValuationSubring K | ∀ a : s, algebraMap F K a ∈ O}
  have antitone : Antitone V := fun s t le O hO a ↦ hO ⟨a, le a.2⟩
  have near : {O | p O} ∈ 𝓝ˢ (⋂ s, V s) :=
    mem_nhdsSet_iff_forall.2 fun O hO ↦ h O fun a ↦ Set.mem_iInter.1 hO {a} ⟨a, by simp⟩
  obtain ⟨s, subset : V s ⊆ {O | p O}⟩ := exists_subset_nhds_of_compactSpace antitone.directed_ge
    (fun s ↦ isClosed_setOf_forall_mem _) near
  filter_upwards [s.eventually_all.2 fun a _ ↦ Subring.eventually_mem a.2] with R' mem O hO
  exact subset fun a ↦ hO ⟨a, mem a a.2⟩

end ValuationSubring

end

/- Original module Lib.Valuation.Extension.Basic -/
@[expose] public section

/-!
# Extension and restriction of valuation rings

This file collects the basic facts on a valuation ring `O` of a field `K` under a change of the
field. Values are written multiplicatively, so the maximal ideal consists of the elements of value
less than one. The ring is called proper, or non-trivial, if `O ≠ K`. Its value group embeds in the
target of every equivalent valuation (`Valuation.IsEquiv.valueGroupHom`).

Every prime ideal of a subring of `K` is the *centre* of a valuation ring, that is, the preimage of
its maximal ideal (`Ideal.exists_valuationSubring_lt_one_iff`). So `O` extends to every larger field
(`ValuationSubring.exists_liesOver`): some valuation ring of that field dominates `O`, and `O` is
maximal for domination. A proper valuation ring between a Dedekind domain and its fraction field is
the localisation at a nonzero prime (`ValuationSubring.exists_eq_valuationSubring_adic`). If `K` is
algebraically closed, so is the residue field of `O` (`ValuationSubring.isAlgClosed_residueField`).
These facts are used for the places of number fields, for Gauss valuations and for the reduction of
curves.

Reference: Bourbaki, Commutative Algebra, 1972, VI §1.3; Gabber, Ramero, Almost Ring Theory, 2003,
Example 6.1.4(i); Kuhlmann, Elimination of ramification I, 2010, Lemma 2.1.
-/

open IsLocalRing Polynomial

/-- A prime ideal `p` of `A` that contains the kernel of `j : A → K` is the centre of a valuation
ring `O` of `K`: every `j a` lies in `O`, and it has value less than one if and only if `a ∈ p`. -/
theorem Ideal.exists_valuationSubring_lt_one_iff {A K : Type*} [CommRing A] [Field K]
    (p : Ideal A) [p.IsPrime] (j : A →+* K) (hp : RingHom.ker j ≤ p) :
    ∃ O : ValuationSubring K, ∀ a, j a ∈ O ∧ (O.valuation (j a) < 1 ↔ a ∈ p) := by
  -- The map extends to the local ring at `p`, and some valuation ring dominates the image.
  have units (s : p.primeCompl) : IsUnit (j s) := Ne.isUnit fun zero ↦ s.2 (hp zero)
  let f : Localization.AtPrime p →+* K := IsLocalization.lift units
  obtain ⟨O, mem, _⟩ := exists_factor_valuationRing f
  refine ⟨O, fun a ↦ ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime p) units,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p]
  exact ⟨mem _,
    (O.valuation_lt_one_iff _).symm.trans (map_mem_nonunits_iff (f.codRestrict _ mem) _)⟩

/-- An element of the valuation ring of `v` has residue zero if and only if its value is less than
one. -/
theorem Valuation.residue_eq_zero_iff_lt_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (x : v.valuationSubring) :
    residue v.valuationSubring x = 0 ↔ v x < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal_iff]

namespace Valuation.IsEquiv

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {O : ValuationSubring K}
  {v : Valuation K Γ} (equiv : O.valuation.IsEquiv v)

/-- A valuation `v` that is equivalent to the valuation of `O` factors through the value group of
`O`: this is the embedding of the value group in the target of `v`. -/
def valueGroupHom : O.ValueGroup →*₀ Γ where
  toFun := Quotient.lift v fun _ _ eq ↦ equiv.eq_iff.1 (Quotient.sound eq)
  map_zero' := v.map_zero
  map_one' := v.map_one
  map_mul' := Quotient.ind₂ v.map_mul

theorem valueGroupHom_strictMono : StrictMono equiv.valueGroupHom :=
  Quotient.ind₂ fun a b ↦ (lt_iff_lt_of_le_iff_le (equiv b a)).1

@[simp]
theorem valueGroupHom_valuation (a : K) : equiv.valueGroupHom (O.valuation a) = v a := rfl

end Valuation.IsEquiv

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] (O : ValuationSubring K)

/-- An element of a valuation ring has residue zero if and only if its valuation is less than
one. -/
theorem residue_eq_zero_iff_valuation_lt_one (a : O) : residue O a = 0 ↔ O.valuation a < 1 :=
  (residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

/-- The valuation of the restriction of `O` is equivalent to the restriction of its valuation. -/
theorem isEquiv_valuation_comap (f : L →+* K) :
    (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.mpr (by simp [valuation_le_one_iff])

/-- An element of a subfield lies in the maximal ideal of the restriction of `O` if and only if it
lies in the maximal ideal of `O`. -/
theorem valuation_comap_lt_one_iff (f : L →+* K) {z : L} :
    (O.comap f).valuation z < 1 ↔ O.valuation (f z) < 1 :=
  (O.isEquiv_valuation_comap f).lt_one_iff_lt_one

/-- An element of a subfield is a unit of the restriction of `O` if and only if it is a unit of
`O`. -/
theorem valuation_comap_eq_one_iff (f : L →+* K) {z : L} :
    (O.comap f).valuation z = 1 ↔ O.valuation (f z) = 1 :=
  (O.isEquiv_valuation_comap f).eq_one_iff_eq_one

/-! ### Extensions -/

/-- The valuation ring `U` of `L` lies over the valuation ring `O` of a subfield `K`: it meets `K`
in `O`. One also says that `U` is an extension of `O`. -/
abbrev LiesOver [Algebra K L] (U : ValuationSubring L) (O : ValuationSubring K) : Prop :=
  U.comap (algebraMap K L) = O

variable {O} in
/-- A valuation ring of `L` that contains `O`, and whose maximal ideal contains that of `O`, is an
extension of `O`. -/
theorem liesOver_of_valuation_lt_one [Algebra K L] {U : ValuationSubring L} (subset : U.IsOver O)
    (lt_one : ∀ a ∈ maximalIdeal O, U.valuation (algebraMap O L a) < 1) : U.LiesOver O := by
  -- The ring with the larger maximal ideal is the smaller one.
  refine le_antisymm (nonunits_le_nonunits.1 fun a ha ↦ ?_) fun a ha ↦ subset ⟨a, ha⟩
  obtain ⟨mem, small⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.1 ha
  exact (U.valuation_comap_lt_one_iff _).2 (lt_one ⟨a, mem⟩ small)

/-- **Chevalley's extension theorem.** A valuation ring extends to any extension field. -/
theorem exists_liesOver [Algebra K L] : ∃ O' : ValuationSubring L, O'.LiesOver O := by
  -- Take a valuation ring of `L` whose centre is the maximal ideal of `O`.
  obtain ⟨O', centre⟩ := (maximalIdeal O).exists_valuationSubring_lt_one_iff (algebraMap O L)
    (le_maximalIdeal (RingHom.ker_ne_top _))
  exact ⟨O', liesOver_of_valuation_lt_one (fun a ↦ (centre a).1) fun a ↦ (centre a).2.mpr⟩

/-! ### Proper valuation rings -/

/-- A proper valuation subring of the fraction field of a Dedekind domain `A` that contains `A` is
the ring of an adic valuation. -/
theorem exists_eq_valuationSubring_adic {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] (V : ValuationSubring K) (hV : V ≠ ⊤) (hA : V.IsOver A) :
    ∃ p : IsDedekindDomain.HeightOneSpectrum A, V = (p.valuation K).valuationSubring := by
  -- `V` contains the localisation of `A` at the centre `p` of `V`. As `V ≠ K` the centre is
  -- nonzero, so this localisation is a discrete valuation ring, a maximal proper subring of `K`.
  let p := (maximalIdeal V).comap ((algebraMap A K).codRestrict V hA)
  have div_mem (a : A) {s : A} (hs : s ∉ p) : algebraMap A K a / algebraMap A K s ∈ V := by
    have unit : V.valuation (algebraMap A K s) = 1 := (V.valuation_eq_one_iff _).1 (not_not.1 hs)
    exact V.div_mem_of_valuation_le ((hA.valuation_le_one a).trans unit.ge)
  have p_ne_bot : p ≠ ⊥ := by
    refine fun hp ↦ hV (top_unique fun x _ ↦ ?_)
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
    exact div_mem a (by simpa [hp] using nonZeroDivisors.ne_zero hs)
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨p, inferInstance, p_ne_bot⟩
  have localisation_le : v.valuationSubringAtPrime K ≤ V := by
    rintro _ ⟨a, s, hs, rfl⟩
    simpa only [div_eq_mul_inv] using div_mem a hs
  refine ⟨v, ?_⟩
  rw [← v.valuationSubringAtPrime_eq_valuationSubring]
  exact (eq_of_le_of_ne_top _ localisation_le hV).symm

/-- For the trivial valuation ring `K`, an element has value one if and only if it is nonzero. -/
theorem valuation_top_eq_one_iff {x : K} : (⊤ : ValuationSubring K).valuation x = 1 ↔ x ≠ 0 := by
  simp [valuation_eq_one_iff_isUnitIn, IsUnitIn]

/-! ### Restriction to a subfield -/

variable {O} in
/-- The restriction of `O` to a subfield is trivial if and only if `O` contains the subfield. -/
theorem comap_eq_top_iff {j : L →+* K} : O.comap j = ⊤ ↔ ∀ a, j a ∈ O :=
  ⟨fun eq a ↦ eq.ge (mem_top a), fun mem ↦ top_unique fun a _ ↦ mem a⟩

/-- A non-trivial valuation ring of an algebraic extension is non-trivial on the base field. -/
theorem comap_ne_top_of_isAlgebraic {F : Type*} [Field F] [Algebra F K] [Algebra.IsAlgebraic F K]
    {O : ValuationSubring K} (hO : O ≠ ⊤) : O.comap (algebraMap F K) ≠ ⊤ :=
  fun top ↦ hO <| top_unique fun a _ ↦
    IsOver.mem_of_isIntegral (comap_eq_top_iff.1 top) (Algebra.IsIntegral.isIntegral a)

/-! ### Residue characteristic zero -/

/-- A valuation ring that contains `ℚ` has residue characteristic zero. -/
theorem charZero_residueField_of_ratCast_mem [CharZero K] (hO : O.IsOver ℚ) :
    CharZero (ResidueField O) :=
  let φ := (residue O).comp ((algebraMap ℚ K).codRestrict O hO)
  (RingHom.charZero_iff φ.injective).1 inferInstance

/-- In residue characteristic zero the nonzero natural numbers are units. -/
theorem valuation_natCast_eq_one [CharZero (ResidueField O)] {n : ℕ} (hn : n ≠ 0) :
    O.valuation (n : K) = 1 := by
  simpa using (O.valuation_eq_one_iff (n : O)).1 ((residue_ne_zero_iff_isUnit _).1 (by simpa))

/-- A valuation ring of residue characteristic zero contains the rational numbers. -/
theorem ratCast_mem [CharZero (ResidueField O)] (q : ℚ) : (q : K) ∈ O := by
  rw [Rat.cast_def]
  exact O.div_mem_of_valuation_le
    ((O.valuation_le_one ⟨_, intCast_mem O _⟩).trans (O.valuation_natCast_eq_one q.den_nz).ge)

/-! ### Valuation rings of algebraically closed fields -/

variable [IsAlgClosed K] (W : ValuationSubring K)

/-- A monic polynomial over a valuation ring `W` of an algebraically closed field splits over
`W`. -/
theorem splits_of_monic {f : W[X]} (monic : f.Monic) : f.Splits :=
  .of_splits_map_of_injective (IsFractionRing.injective W K) (IsAlgClosed.splits _) fun _ root ↦
    IsIntegrallyClosed.isIntegral_iff.1 ⟨f, monic, (mem_aroots.1 root).2⟩

/-- Let `f` be a monic polynomial over `W` and `φ` a homomorphism from `W` to a domain, such as the
residue map. Every root of the image of `f` is the image of a root of `f`. -/
theorem exists_isRoot_map_eq {S : Type*} [CommRing S] [IsDomain S] {f : W[X]} (monic : f.Monic)
    (φ : W →+* S) {s : S} (root : f.eval₂ φ s = 0) : ∃ w, f.IsRoot w ∧ φ w = s := by
  have ne : f.map φ ≠ 0 := (monic.map φ).ne_zero
  simpa [(W.splits_of_monic monic).roots_map_of_ne_zero ne, monic.ne_zero] using
    (mem_roots ne).2 ((eval_map ..).trans root)

/-- A valuation ring of an algebraically closed field has an algebraically closed residue field. -/
instance isAlgClosed_residueField : IsAlgClosed (ResidueField W) := by
  -- A monic polynomial over the residue field lifts to a monic polynomial over `W`, which splits.
  refine IsAlgClosed.of_exists_root _ fun p monic irreducible ↦ ?_
  obtain ⟨q, rfl, -, q_monic⟩ :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective residue_surjective p) monic
  exact ((W.splits_of_monic q_monic).map _).exists_eval_eq_zero
    (degree_pos_of_irreducible irreducible).ne'

end ValuationSubring

end

/- Original module Lib.Valuation.Gauss.Norm -/
@[expose] public section

/-!
# Gauss norms

This file extends a valuation `u` of a commutative ring `R` to a monoid algebra over `R`, such as a
ring of polynomials. Values are written multiplicatively. Given a character `χ` on the exponents,
the value of a term is that of its coefficient times `χ` of its exponent. The Gauss valuation
(`monoidGauss`) is the largest value of a term. The trivial character gives the Gauss norm.

The main result is Gauss's lemma: if the monoid has unique sums, the largest value of a term is
multiplicative (`supTerms_mul`), because some term of the product of the leading parts is a product
of two terms. Over a field, every polynomial is a constant times a primitive one
(`ValuationSubring.exists_mvPolynomial_eq_C_mul_residue_ne_zero`), and so attains its Gauss norm at
the integral points that reduce to points off a hypersurface (`ValuationSubring.maximum_principle`).
Tested at all valuation rings, Gauss's lemma gives Kronecker's theorem on the coefficients of
factors (`AddMonoidAlgebra.isIntegral_coeff_mul_coeff`), and from it Prüfer's theorem on integral
closures of Bézout domains (`IsAlgebraic.mem_localAt_integralClosure`). These results are used for
Gauss families, the reduction of curves and the `p`-adic Schwarz lemma.

Reference: Gabber, Ramero, Almost Ring Theory, 2003, Example 6.1.4(iii), (iv) and Lemma 6.1.8;
Coquand, Persson, Valuations and Dedekind's Prague theorem, 2001; Bourbaki, Commutative Algebra,
1972, VI §8.6; Kaplansky, Commutative Rings, 1974, Theorem 101.
-/

namespace Valuation

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]

/-- A valuation with trivial support extends to the fraction field. -/
theorem exists_comap_eq_of_isFractionRing [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (u : Valuation R Γ) (hu : u.supp = ⊥) :
    ∃ w : Valuation K Γ, w.comap (algebraMap R K) = u := by
  have le : nonZeroDivisors R ≤ u.supp.primeCompl := fun a ha ↦ by
    simpa [Ideal.primeCompl, hu] using nonZeroDivisors.ne_zero ha
  exact ⟨u.extendToLocalization le K, Valuation.ext (u.extendToLocalization_apply_map_apply le K)⟩

/-! ### Monoid algebras -/

section MonoidAlgebra

open AddMonoidAlgebra Finset

variable {M : Type*} [AddCommMonoid M] (u : Valuation R Γ) (χ : AddChar M Γ)

/-- The largest of the values `u (P.coeff d) * χ d` of the terms of `P`, where `u` gives the values
of the coefficients and the character `χ` those of the monomials. It is the function underlying the
Gauss valuation `monoidGauss`. -/
noncomputable def supTerms (P : R[M]) : Γ := P.coeff.support.sup fun d ↦ u (P.coeff d) * χ d

theorem supTerms_le_iff {P : R[M]} {γ : Γ} :
    u.supTerms χ P ≤ γ ↔ ∀ d, u (P.coeff d) * χ d ≤ γ :=
  Finset.sup_le_iff.trans <| forall_congr' fun d ↦ by by_cases P.coeff d = 0 <;> simp [*]

theorem le_supTerms (P : R[M]) (d : M) : u (P.coeff d) * χ d ≤ u.supTerms χ P :=
  (u.supTerms_le_iff χ).1 le_rfl d

theorem supTerms_single (d : M) (a : R) : u.supTerms χ (single d a) = u a * χ d := by
  obtain rfl | ne := eq_or_ne a 0 <;> simp [supTerms, bot_eq_zero, *]

theorem supTerms_add_le (P Q : R[M]) :
    u.supTerms χ (P + Q) ≤ max (u.supTerms χ P) (u.supTerms χ Q) :=
  Finset.sup_le fun d _ ↦ by
    grw [coeff_add, Finsupp.add_apply, u.map_add, ← max_mul_mul_right, le_supTerms, le_supTerms]

theorem supTerms_mul_le (P Q : R[M]) : u.supTerms χ (P * Q) ≤ u.supTerms χ P * u.supTerms χ Q := by
  -- The product is a sum of products of terms.
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum, ← sum_product']
  refine sum_induction _ (u.supTerms χ · ≤ _)
    (fun F G hF hG ↦ (u.supTerms_add_le χ F G).trans (max_le hF hG)) bot_le fun (a, b) _ ↦ ?_
  grw [supTerms_single, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, le_supTerms, le_supTerms]

/-- **The leading part.** If some term of `P` has a nonzero value, then adding a smaller element
`P'` leaves only terms of the largest value, and at least one. -/
theorem exists_supTerms_lt_and_forall_eq {P : R[M]} (ne : u.supTerms χ P ≠ 0) :
    ∃ P', u.supTerms χ P' < u.supTerms χ P ∧ (P + P').coeff.support.Nonempty ∧
      ∀ d ∈ (P + P').coeff.support, u ((P + P').coeff d) * χ d = u.supTerms χ P := by
  -- Let `P'` be minus the sum of the smaller terms. A largest term, at `d`, stays.
  classical
  have pos : ⊥ < u.supTerms χ P := bot_eq_zero.trans_lt (zero_lt_iff.2 ne)
  obtain ⟨d, mem, largest⟩ := (Finset.le_sup_iff pos).1 le_rfl
  let P' : R[M] := .ofCoeff (-P.coeff.filter fun d ↦ u (P.coeff d) * χ d < u.supTerms χ P)
  refine ⟨P', (Finset.sup_lt_iff pos).2 (by simp +contextual [P']),
    ⟨d, by simpa [P', largest.not_gt] using mem⟩, fun e ↦ ?_⟩
  obtain large | small := (u.le_supTerms χ P e).eq_or_lt
  · simp [P', large]
  · simp [P', small]

variable [UniqueSums M]

/-- **Gauss's lemma.** The largest value of a term is multiplicative. The monoid of exponents has
unique sums, as `ℕ ^ n` and `ℤ ^ n` do. -/
theorem supTerms_mul (P Q : R[M]) : u.supTerms χ (P * Q) = u.supTerms χ P * u.supTerms χ Q := by
  -- Otherwise the product of the leading parts `P + P'` and `Q + Q'` is smaller than `N P * N Q`.
  set N := u.supTerms χ
  refine (u.supTerms_mul_le χ P Q).eq_of_not_lt fun lt : N (P * Q) < N P * N Q ↦ ?_
  obtain ⟨P', P_lt : N P' < N P, P_ne, P_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (left_ne_zero_of_mul lt.ne_zero)
  obtain ⟨Q', Q_lt : N Q' < N Q, Q_ne, Q_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (right_ne_zero_of_mul lt.ne_zero)
  have small := calc N ((P + P') * (Q + Q'))
    _ ≤ max (max (N (P * Q)) (N P * N Q')) (max (N P' * N Q) (N P' * N Q')) := by
      grw [add_mul, mul_add, mul_add, ← supTerms_mul_le, ← supTerms_mul_le, ← supTerms_mul_le,
        ← supTerms_add_le, ← supTerms_add_le, ← supTerms_add_le]
    _ < N P * N Q := by simp [lt, P_lt, Q_lt, P_lt.pos, Q_lt.pos, mul_lt_mul'']
  -- But at a sum `a + b` of exponents that occurs only once, its term is a product of two terms.
  obtain ⟨a, ha, b, hb, unique⟩ := UniqueSums.uniqueAdd_of_nonempty P_ne Q_ne
  refine small.not_ge (le_of_eq_of_le ?_ (u.le_supTerms χ _ (a + b)))
  rw [coeff_mul_add_of_uniqueAdd unique, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, P_eq a ha,
    Q_eq b hb]

/-- The Gauss valuation of the monoid algebra `R[M]`: the largest value `u (P.coeff d) * χ d` of a
term (`supTerms`). The monoid `M` has unique sums. -/
noncomputable def monoidGauss : Valuation R[M] Γ where
  toFun := u.supTerms χ
  map_zero' := bot_eq_zero
  map_one' := by simp [one_def, supTerms_single]
  map_mul' := u.supTerms_mul χ
  map_add_le_max' := u.supTerms_add_le χ

end MonoidAlgebra

end Valuation

/-! ### Primitive polynomials -/

open MvPolynomial in
/-- A polynomial in several variables is a constant times a polynomial over the valuation ring `O`
with nonzero reduction. -/
theorem ValuationSubring.exists_mvPolynomial_eq_C_mul_residue_ne_zero {K : Type*} [Field K]
    (O : ValuationSubring K) {τ : Type*} (P : MvPolynomial τ K) :
    ∃ (c : K) (Q : MvPolynomial τ O), Q.map (IsLocalRing.residue O) ≠ 0 ∧
      P = .C c * Q.map (algebraMap O K) := by
  -- Divide by a largest coefficient.
  obtain rfl | hP := eq_or_ne P 0
  · exact ⟨0, 1, by simp⟩
  obtain ⟨m, hm, largest⟩ :=
    P.support.exists_max_image (O.valuation <| P.coeff ·) (support_nonempty.2 hP)
  have ne : P.coeff m ≠ 0 := mem_support_iff.1 hm
  obtain ⟨Q, hQ⟩ : (P.coeff m)⁻¹ • P ∈ Set.range (MvPolynomial.map (algebraMap O K)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun c hc ↦ ?_
    obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, O.div_mem_of_valuation_le (largest d (support_smul hd))⟩, div_eq_inv_mul ..⟩
  have one : Q.coeff m = 1 := Subtype.ext (by simpa [coeff_map, ne] using congr(($hQ).coeff m))
  exact ⟨P.coeff m, Q, fun zero ↦ by simpa [coeff_map, one] using congr(($zero).coeff m),
    by rw [hQ, ← smul_eq_C_mul, smul_inv_smul₀ ne]⟩

open MvPolynomial IsLocalRing in
/-- An equation over the field `K` can be scaled to one over the valuation ring `O` that has the
same monomials and a nonzero reduction. -/
theorem ValuationSubring.exists_map_residue_ne_zero_and_aeval_eq_zero {K A τ : Type*} [Field K]
    (O : ValuationSubring K) [CommRing A] [Algebra K A] [Algebra O A] [IsScalarTower O K A]
    {P : MvPolynomial τ K} (ne : P ≠ 0) {y : τ → A} (root : aeval y P = 0) :
    ∃ Q : MvPolynomial τ O, Q.map (residue O) ≠ 0 ∧ Q.support = P.support ∧ aeval y Q = 0 := by
  obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  have c_ne : c ≠ 0 := by simpa using left_ne_zero_of_mul ne
  exact ⟨Q, primitive, Finset.ext (by simp [coeff_map, c_ne]),
    by simpa [c_ne, aeval_map_algebraMap, ← Algebra.smul_def] using root⟩

open MvPolynomial IsLocalRing in
/-- **The maximum principle on the unit polydisc.** For every polynomial `P` over a valued field
there is a nonzero polynomial `R` over the residue field, of no larger degree, such that `P` is at
least as large as each of its coefficients at every integral point whose residue is not a zero of
`R`. So at these points `P` attains its Gauss norm. If there is such a point, as for an infinite
residue field, the Gauss norm is the maximum of `P` on the polydisc. -/
theorem ValuationSubring.maximum_principle {K τ : Type*} [Field K] (O : ValuationSubring K)
    (P : MvPolynomial τ K) :
    ∃ R : MvPolynomial τ (ResidueField O), R ≠ 0 ∧ R.totalDegree ≤ P.totalDegree ∧
      ∀ h : τ → O, eval (residue O ∘ h) R ≠ 0 →
        ∀ m, O.valuation (P.coeff m) ≤ O.valuation (eval (Subtype.val ∘ h) P) := by
  -- Write `P = c Q` with `Q` primitive, and let `R` be the reduction of `Q`.
  obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  obtain rfl | c_ne := eq_or_ne c 0
  · exact ⟨1, by simp⟩
  refine ⟨Q.map (residue O), primitive, Finset.sup_mono ?support, fun h off m ↦ ?large⟩
  case support => exact (support_map_subset _ Q).trans fun m ↦ by simp [coeff_map, c_ne]
  have unit : O.valuation (eval h Q).1 = 1 := by
    rwa [← O.valuation_eq_one_iff, ← residue_ne_zero_iff_isUnit, map_eval]
  have value : eval (Subtype.val ∘ h) (Q.map (algebraMap O K)) = eval h Q :=
    (map_eval (algebraMap O K) ..).symm
  calc _ = O.valuation c * O.valuation (Q.coeff m).1 := by simp [coeff_map]
    _ ≤ O.valuation c * O.valuation (eval h Q).1 := by grw [unit, O.valuation_le_one (Q.coeff m)]
    _ = _ := by rw [map_mul, eval_C, value, map_mul]

/-! ### The theorems of Kronecker and Prüfer -/

section Integral

open Polynomial

variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] {O : ValuationSubring L} {x : L}

/-- **Kronecker's theorem.** If the coefficients of `P * Q` are integral, so is the product of a
coefficient of `P` and a coefficient of `Q`. It is stated for the algebra over a field of a monoid
with unique sums, such as the polynomials in one or several variables. -/
theorem AddMonoidAlgebra.isIntegral_coeff_mul_coeff {M : Type*} [AddCommMonoid M] [UniqueSums M]
    {P Q : AddMonoidAlgebra L M} (integral : ∀ d, IsIntegral A ((P * Q).coeff d)) (a b : M) :
    IsIntegral A (P.coeff a * Q.coeff b) := by
  -- By Gauss's lemma the largest value of a coefficient is multiplicative, for every valuation.
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦ V.mem_of_valuation_le_one _ ?_
  let norm := V.valuation.monoidGauss (1 : AddChar M _)
  have coeff_le (F d) : V.valuation (F.coeff d) ≤ norm F := by
    simpa using! V.valuation.le_supTerms 1 F d
  calc V.valuation (P.coeff a * Q.coeff b) ≤ norm P * norm Q := by grw [map_mul, coeff_le, coeff_le]
    _ = norm (P * Q) := (map_mul ..).symm
    _ ≤ 1 := Finset.sup_le fun d _ ↦ by simpa using hV.mem_of_isIntegral (integral d)

/-- **Prüfer's theorem.** Let `O` contain the Bézout domain `A` and an element `x` that is algebraic
over `A`. Then `x` lies in the local ring of the integral closure of `A` at the centre of `O`: for
some unit `b` of `O` both `b` and `b x` are integral over `A`. Thus, in an algebraic extension,
these local rings are valuation rings. -/
theorem IsAlgebraic.mem_localAt_integralClosure [IsDomain A] [IsBezout A] [FaithfulSMul A L]
    (algebraic : IsAlgebraic A x) (hA : O.IsOver A) (hx : x ∈ O) :
    x ∈ FunctionField.localAt (integralClosure A L) O := by
  -- Factor a primitive equation over `O` as `P = (X - x) Q`.
  obtain ⟨P₀, ne, root⟩ := algebraic
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid A) := inferInstance
  set P := P₀.primPart
  lift x to O using hx
  algebraize [(algebraMap A L).codRestrict O hA]
  have : IsScalarTower A O L := .of_algebraMap_eq' rfl
  replace root : aeval x P = 0 :=
    (aeval_algebraMap_eq_zero_iff ..).1 (aeval_primPart_eq_zero ne root)
  obtain ⟨Q, eq⟩ : X - C x ∣ P.map (algebraMap A O) :=
    dvd_iff_isRoot.2 ((eval_map_algebraMap ..).trans root)
  -- The coefficients of `P` generate the unit ideal, so those of `Q` do, and one of them is a unit.
  have top : Q.contentIdeal = ⊤ := contentIdeal_eq_top_of_contentIdeal_mul_eq_top <| by
    rw [mul_comm, ← eq, contentIdeal_map_eq_map_contentIdeal,
      (isPrimitive_iff_contentIdeal_eq_top _).1 P₀.isPrimitive_primPart, Ideal.map_top]
  obtain ⟨_, mem, unit⟩ : ∃ a ∈ Q.coeffs, O.valuation a = 1 :=
    O.valuation.exists_eq_one_of_mem_span O.valuation_le_one (top.ge (x := 1) trivial) (by simp)
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 mem
  -- Its products with the coefficients `1` and `-x` of `X - x` are integral, by Kronecker's
  -- theorem.
  let j := O.subtype
  have product (d) : IsIntegral A (((X - C x).map j * Q.map j).coeff d) := by
    rw [← Polynomial.map_mul, ← eq]
    simpa using! isIntegral_algebraMap
  have kronecker (i) : IsIntegral A (((X - C x).map j).coeff i * (Q.map j).coeff n) :=
    AddMonoidAlgebra.isIntegral_coeff_mul_coeff product i n
  exact ⟨Q.coeff n, by simpa [coeff_C] using! kronecker 1, unit,
    by simpa [mul_comm] using! (kronecker 0).neg⟩

end Integral

end

/- Original module Lib.AsymptoticSpectrum.Tensor.RealPowers -/
@[expose] public section

/-!
# Valued points and their rings of real powers

A *valued point* of a ring `O` (`ValuedPoint`) is a real valuation that is at most one: a point of
the Berkovich spectrum of `O` for the trivial norm. It stands for a finite place, but it is not
normalised, may be trivial, and may vanish on a prime ideal.

Each valued point `v` has a valued ring `v.Ω`, of the finite sums `∑ a_w Y ^ w` with `a_w ∈ O` and
real `w`, with the Gauss norm `max |a_w| exp w`. So every positive real number is the absolute value
of a unit, the *real power* `Y ^ w`. Step 2 (Geodesic functional) extends tensors of algebraic
integers to this ring, and step 3 (Gaussian model) uses the real powers to rescale the rows and
columns of a matrix by arbitrary real weights. The file is read by
`New.Model.Geodesic.ValuedPoints.BaseChange`.

Reference: Bourbaki, Commutative Algebra, 1972, VI §10; Berkovich, Spectral Theory and Analytic
Geometry over Non-Archimedean Fields, 1990.
-/

open Real AddMonoidAlgebra
open scoped NNReal

noncomputable section

namespace Tensor

variable {R O : Type} [CommRing R] [CommRing O] [Algebra R O]

variable (O) in
/-- A valued point of the ring `O`: a non-archimedean absolute value that is at most one and may
vanish on a prime ideal. For a ring of integers it may be, for example, a power of a `p`-adic
absolute value or the trivial one. -/
structure ValuedPoint where
  /-- The absolute value. -/
  val : Valuation O ℝ≥0
  le_one (a) : val a ≤ 1

namespace ValuedPoint

/-- The ring of a valued point of `O`: the group algebra of `ℝ`, whose elements are the finite sums
`∑ a_w Y ^ w` with `a_w ∈ O` and real exponents `w`. -/
def Ω (_ : ValuedPoint O) : Type := O[ℝ]
deriving CommRing

variable (v : ValuedPoint O)

/-- The absolute value of `∑ a_w Y ^ w` is the Gauss norm `max |a_w| exp w`. The seminorm is zero,
so that in a comparison of tensors over this ring all linear forms are treated alike. -/
instance : ValuedSeminormedRing v.Ω :=
  { (inferInstance : CommRing v.Ω), (0 : AddGroupSeminorm v.Ω).toSeminormedAddCommGroup with
    norm_mul_le _ _ := (mul_zero 0).ge
    abv := v.val.monoidGauss
      ⟨fun w => ⟨exp w, exp_nonneg w⟩, NNReal.eq exp_zero, fun _ _ => NNReal.eq (exp_add ..)⟩
    norm_one_le := zero_le_one }

instance : Algebra R v.Ω := inferInstanceAs (Algebra R O[ℝ])

instance : IsScalarTower R O v.Ω := inferInstanceAs (IsScalarTower R O O[ℝ])

theorem norm_eq_zero (a : v.Ω) : ‖a‖ = 0 := rfl

/-- The real powers `w ↦ Y ^ w`, a homomorphism from `(ℝ, +)` to the units of `v.Ω`. -/
def realPower : AddChar ℝ v.Ω := AddChar.toMonoidHomEquiv.symm (of O ℝ)

@[simp] theorem abv_realPower (w) : abv v.Ω (v.realPower w) = exp w :=
  (congrArg NNReal.toReal (v.val.supTerms_single _ w 1)).trans <| by
    rw [map_one, one_mul]
    rfl

/-- The Gauss norm extends the absolute value. -/
@[simp] theorem abv_algebraMap (a : R) : abv v.Ω (algebraMap R v.Ω a) = v.val (algebraMap R O a) :=
  (v.val.supTerms_single _ 0 _).trans (by simp)

end ValuedPoint

end Tensor

end
end

/- Original module New.Model.Geodesic.ValuedPoints.BaseChange -/
@[expose] public section

/-!
# Extension of scalars to a valued point

The folder `ValuedPoints` is the arithmetic half of step 2. Liouville's argument shows that an
algebraic integer vanishes if it is small at several places and has bounded conjugates. For tensors
over a ring of integers `O`, bounds for a functional `F` imply bounds at each of finitely many
places (this file), which the product formula combines into global numbers (`AdelicLogBounds`). Let
the distances of `F` come from a norm on the plane. For
`n` segments, some functional that obeys these gives a total length of at least that for `F` minus
a constant times `n` (`Segments`), and then one has exactly the distances of `F`
(`IsLong.exists_dist_eq` in `ExactMetric`). Read this file, `AdelicLogBounds`, `ExactMetric` (which
says what is asked of segments, `IsLong`, and why), `Weave` (a count on words) and `Segments`.

A valued point `v` (`ValuedPoint`; not a position of a leg) stands for a finite place: an absolute
value `≤ 1` on an `O`-algebra `O'`, which on `O` may be `exp (-t ord_𝔭)` or trivial. It has a valued
ring `v.Ω ⊇ O'` on which all positive reals are values; step 3 uses this to give rows and columns
real weights. Tensors extend to `v.Ω` (`TensorClass.map`). The main definition is
`ValuedPoint.localLogBounds`: a set `B` of pairs `(b, y)`, read as `b / exp y`, *implies the bound*
`u` for `a` at `v` if `(a, u) ≼ B` holds over `v.Ω`. For `O = ℤ` and the `ℓ`-adic absolute value,
the pair `(b, y)` implies the bound `y - k log ℓ` for the tensor `ℓ ^ k b`. Main result
(`exists_images_val_le`): such a comparison involves only extensions of arrays over `O`. So it
bounds the values in `O` of linear forms at `v`, to which `AdelicLogBounds` applies the product
formula.
-/

open Finset Filter Real

namespace Tensor

open TensorClass

variable {O O' V W A : Type} [CommRing O] [CommRing O'] [Algebra O O'] {v : ValuedPoint O'}
  [Fintype A] {g : V → W} {τ : Partitions W A}

namespace ValuedPoint

/-! ### Implied bounds at a valued point

A pair `(a, x)` of a tensor class and a real number, its log bound, stands for the proposed bound
`log (F a) ≤ x`. An *image* of `a` is the array obtained by applying a 0-1 matrix to each leg, such
as `L M R` for a matrix `M` and 0-1 matrices `L`, `R` (`TensorClass.images`). -/

variable (v) in
/-- Extension of scalars to the ring of the valued point, on pairs of a tensor class and a log
bound, which is unchanged. -/
noncomputable abbrev boundBaseChange : TensorClass O V × ℝ →+ TensorClass v.Ω V × ℝ :=
  (TensorClass.map (algebraMap O v.Ω)).prodMap (.id ℝ)

variable {p : TensorClass O V × ℝ} {B : Set (TensorClass O V × ℝ)}

variable (v B) in
/-- The pairs `p = (a, x)` such that the given bounds `B` *imply the bound* `x` for `a` at the
valued point: after extension of scalars, `p ≼ B` holds over its ring (the relation
`IsAsympRestriction` for one pair). Roughly, each image `S` of `a ^ k` has
`|φ S| exp (-k x) ≤ exp o(k) * max |φ R| exp (-y)` for all linear forms `φ`, over few images `R` of
products of `k` members of `B` with total log bounds `y`. The scalar `1` with the bound `0` implies
the bound `log |z|_v` for a scalar `z` with `|z|_v ≠ 0`. The laws of `≼` (products, moving legs,
finiteness) apply to it. This is the local condition in `WeightedValuedPoints.adelicLogBounds`. -/
def localLogBounds : Set (TensorClass O V × ℝ) := {p | v.boundBaseChange p ≼ v.boundBaseChange '' B}

/-- Each given bound is implied at the valued point. -/
theorem subset_localLogBounds : B ⊆ v.localLogBounds B :=
  fun _ h => isAsympRestriction_of_mem ⟨_, h, rfl⟩

/-- An implied bound persists for smaller classes, as the order of classes persists after extension
of scalars. -/
theorem mem_localLogBounds_of_le {a b x} (hb : (b, x) ∈ v.localLogBounds B) (le : a ≤ b) :
    (a, x) ∈ v.localLogBounds B :=
  isAsympRestriction_mono hb (map_mono le) le_rfl

open scoped Pointwise in
/-- Implied bounds add up under the Kronecker product, as extension of scalars is multiplicative. -/
theorem add_mem_localLogBounds {q B' C} (hp : p ∈ v.localLogBounds B) (hq : q ∈ v.localLogBounds B')
    (subset : B + B' ⊆ C) : p + q ∈ v.localLogBounds C := by
  have product := IsAsympRestriction.add hp hq
  rw [← map_add, ← Set.image_add] at product
  exact product.mono (Set.image_mono subset)

/-- **Descent to `O`.** Let `p = (a, x)` lie in the hull of `B` after extension of scalars
(`ImagesInHull`). Merge the legs along `g`, and let `S` be the array over `O` that some 0-1 matrices
with rows indexed by `τ` make from `a` (an image). Then there are pairs `q j = (b j, y j)` and
arrays `R j` over `O`, indexed by a finite type `J`, with the four properties of `ImagesInHull`:
* there are at most `exp e` of them;
* each `q j` is a member of `B`;
* each `R j` is an image of `b j`, for the same `g` and `τ`;
* they bound the values of linear forms `φ`, here at the valued point: if `φ (R j) = 0` whenever
  `y j ≤ t`, then `|φ S|_v ≤ exp (x + e - t)`. The exponent `δ` plays no role, since the seminorm
  of `v.Ω` is zero. -/
theorem exists_images_val_le {δ e : ℝ} {S : A → O}
    (hull : ImagesInHull δ e (v.boundBaseChange p) (v.boundBaseChange '' B))
    (hS : S ∈ (push g p.1).images τ) :
    ∃ (J : Type) (_ : Fintype J) (q : J → TensorClass O V × ℝ) (R : J → A → O),
      Fintype.card J ≤ exp e ∧
      (∀ j, q j ∈ B) ∧
      (∀ j, R j ∈ (push g (q j).1).images τ) ∧
      ∀ (φ : A → O) (t : ℝ), (∀ j, (q j).2 ≤ t → φ ⬝ᵥ R j = 0) →
        v.val (algebraMap O O' (φ ⬝ᵥ S)) ≤ exp (p.2 + e - t) := by
  -- The terms `D j` at the valued point are extensions of images `R j` of members `q j` of `B`.
  let f := algebraMap O v.Ω
  obtain ⟨J, _, _, D, few, mem, image, bound⟩ :=
    hull g τ (f ∘ S) ((images_push_map g).ge ⟨S, hS, rfl⟩)
  choose q mem extension using mem
  obtain rfl := funext extension
  choose R image D_eq using fun j => (images_push_map g).le (image j)
  refine ⟨J, _, q, R, few, mem, image, fun φ t vanishes => ?_⟩
  -- The extension of the form has the mass zero. On a term it vanishes or is at most one.
  have form : mass (f ∘ φ) ≤ exp (0 : NNReal) := by simp [mass, v.norm_eq_zero]
  have term (j) : abv v.Ω (f ∘ φ ⬝ᵥ D j) < exp ((q j).2 - t) := by
    rw [← D_eq, ← RingHom.map_dotProduct, abv_algebraMap]
    obtain le | lt := le_or_gt (q j).2 t
    · simp [vanishes j le, exp_pos]
    · grw [v.le_one]
      simpa
  simpa [← RingHom.map_dotProduct, f] using! (bound _ 0 form (-t) term).le

end ValuedPoint

end Tensor

end

/- Original module New.Model.Gaussian.Rank.MatrixLayout -/
@[expose] public section

/-!
# The size of a labelled matrix drawn in the plane

This file defines the finite approximations, the stage sizes (`stageSize`), whose limit is the
Gaussian rank of step 3 (`Rank.Existence`). A matrix `m` over `O`, with a label (profile, real
shift) on each row and column (an *array* in Lean names), becomes a layout (`Layout`): a partition
of samples at each point of the plane, which says what the point knows. A `Stage` gives two short
edges that run from `B` and `A` towards `0`, finitely many sites and a number `M`. A sample
`(k, i, w)` is a row, a column and a list `w` of `M` patterns (a symbol at each site). In the
picture the triangle `0 A B` of `Rank.Edge` is drawn flat.

```
   B •━━━━━━┿━━━━━━•  ·  ·  ·  0  ·  ·  ·  •━━━━━━┿━━━━━━• A
         level t                               level t
   edge of the rows                        edge of the columns
   knows k, and what the profile           knows i, and what the profile
   of row k knows of w at level t          of column i knows of w at level t
```

The coefficient of the sample is `m k i`, scaled by the weights of row and column (`arrayCoeff`).
Real weights need room: `σ` is a *valued point* (`ValuedPoint`), a non-archimedean absolute value
`≤ 1` on `O`, such as `exp (-t ord_𝔭)` or the trivial one, and not a point of the plane.
Its ring `σ.Ω` (not a sample set) has an element `σ.realPower w` of absolute value `exp w` for each
real `w`. Then `stageSize` is the size for a functional `G` over `σ.Ω`. Without sites and shifts the
`n × n` identity is the unit tensor on the two edges, of size `n ^ V`; the edges shrink to two
points at distance one, so `V → 1` and the size tends to the rank. The weights (`logWeight`) come
from one functional `F` over `𝓞 K`, of which `G` is a local functional (`LocalFunctional`), so that
sizes for different `σ` can be compared. Here `𝓞 K` is the ring of integers of a number field,
trivially valued, and `O` is an `𝓞 K`-algebra, in use `K` or the ring of all algebraic integers.

Why patterns act as random weights: take the matrix `(1)` and one site with `q` symbols, with the
coefficient `s` for the row and `t` for the column. Each of the `M` symbols is known on the two
edges up to the levels `s` and `t`, so the size is `q ^ (M V(s, t))` for the rate `V(s, t)` of that
set. The weights divide by the square roots of the cases `s, s` and `t, t`. What remains tends to
`q ^ ((s - t)² / 2)` (`tendsto_netRate`), which is `E exp (X - Y)` for `X = t Z`, `Y = s Z` and a
centred Gaussian `Z` of variance `log q`. The limits in these comments are for `F` homogeneous and
curved (`IsHomogeneous`, `IsCurved`).

Invariance under local permutations, which true Gaussian variables lack (`GaussianModel`), is free
here: the layout sees only partitions, and a permutation renames the patterns (`stageSize_smul`).
The work lies in the other laws: `eventually_entrySize_eq` serves the value on one entry,
`stageSize_mul_mul_le` operations, and `eventually_mean_le` with the blocks of the last section
convexity. `ProductFormula.Rank` and `Spreading.Triangle` also use the blocks.
-/

open Filter Finset Tensor Matrix Real Discrete Discrete.PartitionProfile MulAction NumberField
open Fintype (card)
open scoped Classical NNReal

noncomputable section

namespace Gaussian

open Layout

variable {K O κ κ' ι ι' : Type} (S : Stage) (o : Plane)

/-! ### One edge -/

/-- The lists of `S.count` patterns on the sites `S.sites`. Such a list is the random part of a
sample, common to row and column. A pattern `w` is read as the point `ω[w]` of `SampleSpace` that is
zero at all other sites (`ofPattern`). -/
abbrev Patterns : Type := Fin S.count → Pattern S.sites

local notation "ω[" w "]" => ofPattern _ w

/-- The partitions for the rows, or the columns, of a matrix, at the points `p` of the edge
`S.fullEdge o`. The index `i` has a profile `(a i).1`, a family of partitions of `SampleSpace`
indexed by the real level `t`. The point `p` stands for the least `t` with `p ∈ S.edgeUntil t o`
(the start `o` lies in all of these and stands for all `t`).
It separates pairs (index, list of patterns) with different indices, and for the index `i` it
applies the partition `(a i).1 t` to each pattern of the list (`refineFibers`). Example: for the
profile `ofCoeffs ξ` the symbols at a site `n` of the stage are known from the start up to the level
`ξ n` and forgotten after it. For partitions `≤` means finer: `⨅` is the common refinement, `⊥` is
discrete, and `Y ≤ .ker c` says that `Y` knows the function `c`. -/
@[simps! support] def fullEdgeLayout (a : ι → Label) : Layout (ι × Patterns S) :=
  .on (S.fullEdge o) fun p => .refineFibers Prod.fst fun i =>
    ⨅ (t) (_ : p ∈ S.edgeUntil t o) (l), ((a i).1 t).comap (ω[·.2 l])

section FullEdge

variable {S o} {a : ι → Label} {g : ι → LocalPerm} {p : Plane} {v w : ι × Patterns S}

/-- The partition at `p`, written out. -/
theorem partitionAt_fullEdgeLayout :
    (fullEdgeLayout S o a).partitionAt p v w ↔ (p ∈ S.fullEdge o → v.1 = w.1 ∧
      ∀ t, p ∈ S.edgeUntil t o → ∀ l, (a v.1).1 t ω[v.2 l] ω[w.2 l]) :=
  imp_congr_right fun _ => and_congr_right' (by simp only [Setoid.iInf_iff, Setoid.comap_rel])

/-- The start of the edge knows the index and the whole list of patterns. -/
theorem fullEdgeLayout_start : (fullEdgeLayout S o a).partitionAt o ≤ ⊥ := fun _ _ same =>
  have ⟨index, letter⟩ := partitionAt_fullEdgeLayout.1 same start_mem_edge
  Prod.ext index <| funext fun l => Function.LeftInverse.injective (pattern_updateFinset 0)
    (eq_of_forall _ (letter · start_mem_edge l))

/-- What a point of the edge knows, in coordinates. Let the index `i` have the label
`frame (g i) (a i)`, with the coefficients `ξ = (a i).1`. The point knows the index and, after the
local permutation `(g i)⁻¹`, the symbols at each site `n` such that the level `ξ n` lies at the
point or beyond. -/
theorem partitionAt_fullEdgeLayout_frames {a} :
    (fullEdgeLayout S o (frames g a)).partitionAt p v w ↔ (p ∈ S.fullEdge o → v.1 = w.1 ∧ ∀ l n,
      p ∈ S.edgeUntil ((a v.1).1 n) o → (g v.1).1.symm ω[v.2 l] n = (g v.1).1.symm ω[w.2 l] n) := by
  rw [partitionAt_fullEdgeLayout]
  refine imp_congr_right fun _ => and_congr_right' ⟨fun h l n mem => ?_, fun h t mem l => ?_⟩
  · exact ofCoeffs_iff.1 (h _ mem l) n le_rfl
  · exact ofCoeffs_iff.2 fun n later => h l n (edge_mono (by gcongr) mem)

/-- At late stages all coefficients `ξ n`, read as levels, lie between the start and the end of the
edge. -/
theorem eventually_edgeUntil_le (ξ : Site →₀ ℝ) : ∀ᶠ S in lateStages, ∀ n,
    S.ε + S.ε ^ 2 * ξ n ∈ Set.Icc 0 1 ∧ ∀ o, S.edgeUntil (ξ n) o ≤ S.fullEdge o := by
  filter_upwards [ξ.finite_range.eventually_all.2 fun t _ =>
    tendsto_ε.eventually (eventually_mem_Ioo t)] with S fits n
  have ⟨⟨_, early⟩, _⟩ := fits _ ⟨n, rfl⟩
  exact ⟨by grind, fun o => edge_mono early.le⟩

variable (g) in
/-- **The mean of two layouts refines the layout of the mean labels.** Fix a local permutation
`g i` for each index `i`, so that pairs `a i` of coefficients and a shift give labels
`frame (g i) (a i)` and a layout `L a` on the edge from `o`. Let `θ, θ' ≥ 0` have sum one.
Eventually along `lateStages`, for all `o`, the mean of `L a` and `L a'` (`Layout.mean`) refines
`L (θ a + θ' a')`: what the latter knows at `p` is determined by functions that both `L a` knows
at `q` and `L a'` at `q'`, for `p = θ q + θ' q'`. This serves convexity (`HasArrayRank.convex`). -/
theorem eventually_mean_le [Finite ι] {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (add_eq : θ + θ' = 1) (a a') : ∀ᶠ S in lateStages, ∀ o,
      let L (a) := fullEdgeLayout S o (frames g a)
      (L a).mean (L a') θ θ' ≤ (L (θ • a + θ' • a')).partitionAt := by
  -- Levels are laid along the edge by an affine map, so means of levels go to means of points.
  filter_upwards [eventually_all.2 fun i => eventually_edgeUntil_le (a i).1,
    eventually_all.2 fun i => eventually_edgeUntil_le (a' i).1]
    with S fits fits' o L p (i, x) (j, w) known
  -- The samples `(i, x)` and `(j, w)` agree in each function `c` that the first layout knows at `q`
  -- and the second at `q'`, if `p` is the mean of these points.
  have agree {Y : Type} (c : ι × Patterns S → Y) {q q'} (centre : θ • q + θ' • q' = p)
      (left : (L a).partitionAt q ≤ .ker c) (right : (L a').partitionAt q' ≤ .ker c) :
      c (i, x) = c (j, w) := mean_le centre left right known
  refine partitionAt_fullEdgeLayout_frames.2 fun hp : p ∈ S.fullEdge o => ?_
  -- The point `p` is a mean of `p` and `p`, where both layouts know the index.
  have index (a) : (L a).partitionAt p ≤ .ker Prod.fst := fun _ _ same => (same hp).1
  obtain rfl : i = j := agree Prod.fst (Convex.combo_self add_eq p) (index a) (index a')
  refine ⟨rfl, fun l n (mem : p ∈ S.edgeUntil (θ * (a i).1 n + θ' * (a' i).1 n) o) => ?_⟩
  show (g i).1.symm ω[x l] n = (g i).1.symm ω[w l] n
  -- The point `p` comes before the mean of the two levels of `n`. As levels are laid out by an
  -- affine map, it is a mean of points `q`, `q'` that come before these levels.
  have affine (t t') : S.ε + S.ε ^ 2 * (θ * t + θ' * t') =
      θ * (S.ε + S.ε ^ 2 * t) + θ' * (S.ε + S.ε ^ 2 * t') := by linear_combination -S.ε * add_eq
  obtain ⟨q, hq, q', hq', centre⟩ : ∃ q ∈ S.edgeUntil ((a i).1 n) o,
      ∃ q' ∈ S.edgeUntil ((a' i).1 n) o, θ • q + θ' • q' = p :=
    exists_smul_add_smul_eq hθ hθ' add_eq (edge_mono (affine ..).le mem)
  -- Both know the function that is the symbol at `n` if the index is `i`, and zero otherwise.
  let symbol (v : ι × Patterns S) := if v.1 = i then (g i).1.symm ω[v.2 l] n else 0
  have knows {a q} (hq : q ∈ S.edgeUntil ((a i).1 n) o) (inside : q ∈ S.fullEdge o) :
      (L a).partitionAt q ≤ .ker symbol := by
    rintro ⟨k, y⟩ ⟨k', z⟩ same
    obtain ⟨rfl : k = k', symbols⟩ := partitionAt_fullEdgeLayout_frames.1 same inside
    show symbol (k, y) = symbol (k, z)
    obtain rfl | other := eq_or_ne k i
    · simpa [symbol] using symbols l n hq
    · simp [symbol, other]
  simpa [symbol] using
    agree symbol centre (knows hq ((fits i n).2 o hq)) (knows hq' ((fits' i n).2 o hq'))

end FullEdge

/-! ### Rows and columns together -/

/-- The pair (row index, patterns) of a sample (row index, column index, patterns). -/
abbrev row {A : Type} (s : κ × ι × A) : κ × A := (s.1, s.2.2)

/-- The layout of a matrix with row labels `b` and column labels `a`, from which `stageSize` is
taken. At each point of the plane it partitions the samples (row index, column index, patterns) by
the common refinement of two partitions (`fullEdgeLayout`): that for the rows, on the edge that
starts at the point `B`, and that for the columns, on the edge that starts at `A`. The default
points are those drawn in the head of this file; the transpose exchanges them. -/
abbrev arrayLayout (b : κ → Label) (a : ι → Label) (B := rowStart) (A := S.columnStart) :
    Layout (κ × ι × Patterns S) :=
  ((fullEdgeLayout S B b).comap row).commonRefinement ((fullEdgeLayout S A a).comap Prod.snd)

section Bare

variable [ValuedSeminormedRing K] (F : GeodesicFunctional K) {S} [Fintype κ] [Fintype ι]
  {b : κ → Label} {a : ι → Label} {g : LocalPerm}

/-- **Invariance under local permutations.** Let the permutation `g` of `SampleSpace` involve only
the coordinates in the finite set `S.sites`. Give the triple (row `k`, column `i`, patterns) the
coefficient `μ k i`. Moving the profiles (the families of partitions in the labels) of all rows and
columns by `g` does not change the size. -/
theorem size_arrayLayout_smul (hg : g.1 ∈ localPermsOn S.sites) (μ : κ → ι → K) :
    ((arrayLayout S (g • b) (g • a)).size F fun (k, i, _) => μ k i) =
      (arrayLayout S b a).size F fun (k, i, _) => μ k i := by
  -- The inverse of `g` permutes the patterns by some `e`. Apply it to all patterns of the list.
  obtain ⟨e, eq⟩ := inv_mem hg
  have he (w) : g.1⁻¹ ω[w] = ω[e w] := by
    simp [← eq, ofPattern, extendPerm_apply, pattern_updateFinset,
      Function.updateFinset_updateFinset_of_subset]
  let back : Equiv.Perm (κ × ι × Patterns S) :=
    .prodCongr (.refl κ) (.prodCongr (.refl ι) (.piCongrRight fun _ => e))
  -- A moved profile relates two patterns as the old profile relates their images under `e`.
  have moved (y : Label) (t v w) : (g • y).1 t ω[v] ω[w] ↔ y.1 t ω[e v] ω[e w] :=
    calc _ ↔ y.1 t (g.1⁻¹ ω[v]) (g.1⁻¹ ω[w]) := .rfl
      _ ↔ _ := by rw [he, he]
  -- So `back` matches the partitions of the two layouts, on the rows and on the columns.
  have known (p s s') : (arrayLayout S b a).partitionAt p (back s) (back s') ↔
      (arrayLayout S (g • b) (g • a)).partitionAt p s s' :=
    and_congr (by simp [partitionAt_fullEdgeLayout, back, ← moved])
      (by simp [partitionAt_fullEdgeLayout, back, ← moved])
  exact .symm (size_eq_of_injective _ back.injective (by simp) (fun _ => rfl)
    fun p s s' _ _ => known p s s')

variable (S) in
/-- The size for `F` of the layout of one row with the profile `y` and one column with the profile
`x`, with the scalar one on all samples. The case `y = x` fixes the scaling of rows and columns. -/
abbrev entrySize (y x : PartitionProfile) : ℝ :=
  (arrayLayout S (fun _ : Unit => (y, 0)) fun _ : Unit => (x, 0)).size F 1

variable (K g) in
/-- **The size of one entry.** Let the profiles of the row and of the column have the real
coefficients `η` and `ξ` after one local permutation `g`. Then the partitions separate the values of
the coordinate `n` exactly at the points of `S.edgesUntil (η n) (ξ n)`, initial parts of the two
edges; let `V n` be the GHZ rate (`ghzRateOn`) of this set. Eventually along `lateStages` the size
is `∏ n ∈ S.sites, q n ^ (M V n)`, where the coordinate `n` has `q n` values and `M = S.count`
independent points are drawn: the tensor is a product of unit tensors `∑ eᵢ ⊗ ⋯ ⊗ eᵢ` of `q n`
terms. -/
theorem eventually_entrySize_eq (η ξ : Site →₀ ℝ) : ∀ᶠ S in lateStages, ∀ F : GeodesicFunctional K,
    entrySize S F (g • ofCoeffs η) (g • ofCoeffs ξ) =
      exp (S.count * ∑ n ∈ S.sites, F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1) := by
  filter_upwards [tendsto_sites.eventually g.eventually_mem_localPermsOn,
    eventually_edgeUntil_le η, eventually_edgeUntil_le ξ] with S hg rows columns F
  -- Outside the sites of the stage the point of a pattern is zero.
  have agree (v w : Pattern S.sites) (n) :
      ω[v] n = ω[w] n ↔ ∀ site : n ∈ S.sites, v ⟨n, site⟩ = w ⟨n, site⟩ := by
    simp +contextual [ofPattern, Function.updateFinset, dite_eq_iff']
  -- Undo `g`. A point of an edge knows the symbols at `n` if it comes before the level of `n`.
  have sees {ζ o q v w} (inside : ∀ n o, S.edgeUntil (ζ n) o ≤ S.fullEdge o) :
      (fullEdgeLayout S o fun _ => (ofCoeffs ζ, 0)).partitionAt q ((), v) ((), w) ↔
        ∀ l (n : S.sites), q ∈ S.edgeUntil (ζ n) o → v l n = w l n := by
    calc _ ↔ (q ∈ S.fullEdge o → () = () ∧
            ∀ l n, q ∈ S.edgeUntil (ζ n) o → ω[v l] n = ω[w l] n) :=
          partitionAt_fullEdgeLayout_frames (g := 1) (a := fun _ => (ζ, 0))
      _ ↔ ∀ l n, q ∈ S.edgeUntil (ζ n) o → ω[v l] n = ω[w l] n :=
          ⟨fun h l n hq => (h (inside n o hq)).2 l n hq, fun h _ => ⟨rfl, h⟩⟩
      _ ↔ _ := by simp only [agree, Subtype.forall, forall_comm (α := q ∈ _)]
  -- A point knows a symbol if it does so on one of the two edges. So the layout is a product of
  -- unit tensors `L i`, one for each pattern and site.
  let L (i : Fin S.count × S.sites) :=
    discreteOn (S.edgesUntil (η i.2) (ξ i.2)) (Discrete.Symbol i.2)
  let symbols : Unit × Unit × Patterns S ≃ ∀ i : Fin S.count × S.sites, Discrete.Symbol i.2 :=
    { toFun s i := s.2.2 i.1 i.2
      invFun v := ((), (), fun l n => v (l, n)) }
  have known (q s t) :
      (arrayLayout S (fun _ => (ofCoeffs η, 0)) fun _ => (ofCoeffs ξ, 0)).partitionAt q s t ↔
        ∀ i, (L i).partitionAt q (symbols s i) (symbols t i) := by
    obtain ⟨⟨_, _, v⟩, _, _, w⟩ := s, t
    calc _ ↔ _ := and_congr (sees fun n => (rows n).2) (sees fun n => (columns n).2)
      _ ↔ ∀ l (n : S.sites), q ∈ S.edgesUntil (η n) (ξ n) → v l n = w l n := by
          simp [or_imp, forall_and]
      _ ↔ _ := by simp [L, symbols]
  calc _ = entrySize S F (ofCoeffs η) (ofCoeffs ξ) := size_arrayLayout_smul F hg 1
    _ = ∏ i, (L i).size F 1 := by simpa using! size_eq_prod F L 1 symbols known
    _ = (∏ n : S.sites, exp (F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1.1)) ^ S.count := by
        -- The size of the unit tensor `L (l, n)` does not depend on `l`.
        simp [L, size_discreteOn, Fintype.prod_prod_type]
    _ = _ := by rw [← sum_coe_sort S.sites, exp_nat_mul, exp_sum]

end Bare

variable [Field K] [NumberField K] [CommRing O] [Algebra (𝓞 K) O] (F : GeodesicFunctional (𝓞 K))

/-- The log of the absolute value of the scalar by which a row or column with the label `x` is
multiplied. It is the shift `x.2` less half the log size of the entry whose row and column both have
the profile `x.1`. So the matrix `(1)` with the labels `(y, β)`, `(x, α)` gets
`exp (α + β) E(y, x) / √(E(y, y) E(x, x))`, for `E = entrySize` (in a frame and at late stages `E`
depends on the rates alone). In a frame this tends to the expectation of `exp (β - Y) exp (α + X)`,
which is `exp (α + β)` if `y = x` (`hasArrayRank_frame`). -/
def logWeight (x : Label) : ℝ := x.2 - log (entrySize S F x.1 x.1) / 2

/-- Each row or column of a matrix carries a label, a family of partitions with a real shift, and is
scaled by a factor with the logarithm `logWeight`. The labels `frame g a`, for fixed `g`, are
parametrised by vectors `a` (`Profile.Frame`). Let `F` be homogeneous: dilating the plane by `t`
raises values to the power `t`. Then this logarithm is affine in `a`: it respects a given affine
combination `θ a + θ' a'` eventually in the parameter `S` of the finite approximation
(`lateStages`). This is used for convexity in the labels (`HasArrayRank.convex`). -/
theorem eventually_logWeight_smul_add_smul [F.IsHomogeneous] {θ θ' : ℝ} (add_eq : θ + θ' = 1)
    (g a a') : ∀ᶠ S in lateStages, logWeight S F (frame g (θ • a + θ' • a')) =
      logWeight S F (frame g a) * θ + logWeight S F (frame g a') * θ' := by
  -- The site `n` adds the rate of the two edges up to the level `a.1 n`, which is affine in it.
  let V (S : Stage) (t) := F.dist S.columnStart rowStart +
    (S.ε + S.ε ^ 2 * t) * F.gromovProduct 0 S.columnStart rowStart
  have formula (a) : ∀ᶠ S in lateStages, logWeight S F (frame g a) =
      a.2 - S.count * (∑ n ∈ S.sites, V S (a.1 n) * log n.1) / 2 := by
    filter_upwards [eventually_entrySize_eq (𝓞 K) g a.1 a.1, eventually_edgeUntil_le a.1]
      with S entry fits
    -- The log size of the entry is a sum of rates (`entry`), and each rate is `V S (a.1 n)`.
    simp only [logWeight, frame, entry F, log_exp, F.ghzRateOn_edge_sup_edge_self (fits _).1, V]
  filter_upwards [formula a, formula a', formula (θ • a + θ' • a')] with S left right mean
  -- Put `θ = 1 - θ'`. The formula is a constant plus a linear form in `a`; expand the sums.
  obtain rfl := eq_sub_of_add_eq add_eq
  rw [left, right, mean]
  simp [V, add_mul, mul_add, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

variable (σ : ValuedPoint O) (b : κ → Label) (a : ι → Label) (m : Matrix κ ι O)

/-- A local functional of `F`: a functional `G` over the valued ring of `σ` that agrees with `F` on
unit tensors and is at most `F` on tensors over `𝓞 K`. Example: for `a ≠ 0` in `𝓞 K`, `a` times the
`m × m` identity matrix with legs at `p` and `q` has the value `m ^ dist p q` under `F`, as `𝓞 K`
has the trivial absolute value, and `|a|_σ m ^ dist p q` under `G`. -/
structure _root_.Tensor.GeodesicFunctional.LocalFunctional extends Functional σ.Ω Plane where
  /-- The values on unit tensors `e₀ ⊗ ⋯ ⊗ e₀ + e₁ ⊗ ⋯ ⊗ e₁` are those of `F`. -/
  comap_ghz {n} (y : Fin (n + 1) → Plane) : toFunctional.comap y (.ghz Bool) = F.comap y (.ghz Bool)
  /-- The value of the extension of a tensor over `𝓞 K` is at most its value under `F`. -/
  le (T : TensorClass (𝓞 K) Plane) : toFunctional (T.map (algebraMap (𝓞 K) σ.Ω)) ≤ F T

variable {F σ} in
/-- A local functional has the distances of `F`, so it is geodesic. -/
def _root_.Tensor.GeodesicFunctional.LocalFunctional.functional (G : F.LocalFunctional σ) :
    GeodesicFunctional σ.Ω :=
  { G, F with dist_eq_norm_sub p q := (congrArg _ (G.comap_ghz _)).trans (F.dist_eq_norm_sub p q) }

variable {F σ} in
/-- A local functional has the rates of `F`. So the weights `logWeight S F` serve all of them. -/
theorem _root_.Tensor.GeodesicFunctional.LocalFunctional.ghzRateOn_eq (G : F.LocalFunctional σ) :
    G.functional.ghzRateOn = F.ghzRateOn :=
  funext fun _ => iSup_congr fun _ => congrArg _ (G.comap_ghz _)

variable {σ} in
/-- A real power is a unit of absolute value `exp w`, so it multiplies sizes exactly by `exp w`. -/
theorem size_realPower_smul {Θ : Type} [Fintype Θ] (L : Layout Θ) (G w) (μ : Θ → σ.Ω) :
    L.size G (σ.realPower w • μ) = exp w * L.size G μ := by
  have le (w μ) : L.size G (σ.realPower w • μ) ≤ exp w * L.size G μ := by
    grw [size_smul_le, σ.abv_realPower]
  refine (le w μ).antisymm ?_
  simpa [smul_smul, ← AddChar.map_add_eq_mul, exp_neg, le_inv_mul_iff₀ (exp_pos w)] using
    le (-w) (σ.realPower w • μ)

/-- The entries of `m` in the valued ring of `σ`, scaled by the weights of their row and column;
`σ.realPower w` is an element of absolute value `exp w`. -/
def arrayCoeff (s : κ × ι × Patterns S) : σ.Ω :=
  σ.realPower (logWeight S F (b s.1) + logWeight S F (a s.2.1)) * algebraMap O _ (m s.1 s.2.1)

/-- The condition on a column operation `v ↦ v * m`. The labels `b` of the rows of `m` are those of
the old columns, and `a` those of the new ones. If `m k i ≠ 0`, the labels `a i` and `b k` have one
profile and their shifts satisfy `log |m k i| + (a i).2 ≤ (b k).2`, for the absolute value of `σ`.
So an entry of absolute value `exp (-1)` may raise a shift by one, and an entry `1` not at all. -/
def _root_.Matrix.RespectsLabelsAt (a : ι → Label) (b : κ → Label) : Prop :=
  ∀ k i, m k i ≠ 0 → (a i).1 = (b k).1 ∧ σ.val (m k i) * exp (a i).2 ≤ exp (b k).2

variable {F σ} [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι'] (G : F.LocalFunctional σ)

/-- The *stage size* of the matrix `m` with row labels `b` and column labels `a` at the stage `S`:
the size for `G` of the layout `arrayLayout` with the scaled entries `arrayCoeff`. It obeys the
rules of a rank up to factors and exponents that tend to one.

Example: `m = (1)`, shifts zero, one site with two symbols, the coefficient `0` for the row and `1`
for the column. A sample is a list of `M` bits. Each bit is known on the edge of the rows up to the
level `0` and on that of the columns up to the level `1`, so it gives a unit tensor of two terms on
this set, and the layout has the size `2 ^ (M V(0, 1))`. With the weights the stage size is
`2 ^ (M (V(0, 1) - (V(0, 0) + V(1, 1)) / 2))`, which tends to `√2 = E exp X` for a centred Gaussian
`X` of variance `log 2`. -/
def stageSize : ℝ := (arrayLayout S b a).size G.functional (arrayCoeff S F σ b a m)

variable {S b a}

@[bound] theorem stageSize_nonneg : 0 ≤ stageSize S b a m G := size_nonneg ..

/-- A local permutation of the sites of the stage keeps the weights, hence the size. -/
theorem stageSize_smul {g : LocalPerm} (hg : g.1 ∈ localPermsOn S.sites) :
    stageSize S (g • b) (g • a) m G = stageSize S b a m G := by
  have weight (x) : logWeight S F (g • x) = logWeight S F x :=
    congrArg (_ - log · / 2) (size_arrayLayout_smul F hg 1)
  have same : arrayCoeff S F σ (g • b) (g • a) m = arrayCoeff S F σ b a m := by
    simp [funext_iff, arrayCoeff, weight]
  rw [stageSize, same]
  exact size_arrayLayout_smul _ hg (arrayCoeff S F σ b a m ⟨·, ·, 0⟩)

/-- **Row operations.** The size of a matrix `m` is the value of `G` on a tensor whose factors sit
on two segments of the plane, from `B` for the rows and from `A` for the columns (`arrayLayout`).
Multiply `m` on the left by a matrix `p` with `N = #κ * #κ'` entries that is compatible with the
labels `b` and `b'` of the old and new rows (`RespectsLabelsAt`). Then the size grows at most by the
factor `N ^ V`, where `V` is the rate (`ghzRateOn`) of the segment of the rows, which is its length.
-/
theorem size_arrayLayout_mul_le {B A b'} {p : Matrix κ' κ O} (hp : pᵀ.RespectsLabelsAt σ b' b) :
    (arrayLayout S b' a B A).size G.functional (arrayCoeff S F σ b' a (p * m)) ≤
      (arrayLayout S b a B A).size G.functional (arrayCoeff S F σ b a m) *
        exp (F.ghzRateOn (S.fullEdge B) * log (card (κ × κ'))) := by
  -- Draw `p` on the edge: all its points know the old row `j` and the new row `j'` of an entry. The
  -- weights of the rows scale the entries to integral `p' (j, j')`, and `p * m` is a contraction.
  set old := arrayLayout S b a B A
  set new := arrayLayout S b' a B A
  set μ := arrayCoeff S F σ b a m
  set μ' := arrayCoeff S F σ b' a (p * m)
  let X := discreteOn (S.fullEdge B) (κ × κ')
  let p' : κ × κ' → σ.Ω := fun (j, j') =>
    σ.realPower (logWeight S F (b' j') - logWeight S F (b j)) * algebraMap O _ (p j' j)
  have respects {j j'} (ne : p' (j, j') ≠ 0) := hp j j' (ne_zero_of_map (right_ne_zero_of_mul ne))
  have integral : ∀ e, abv σ.Ω (p' e) ≤ 1 := fun (j, j') => by
    by_cases zero : p' (j, j') = 0
    · simp [zero]
    -- The two rows have one profile, so their weights differ by the shifts only.
    obtain ⟨profile, shift⟩ := respects zero
    exact_mod_cast calc (abv σ.Ω (p' (j, j')) : ℝ)
      _ = σ.val (p j' j) * exp (b' j').2 / exp (b j).2 := by
          simp [p', logWeight, profile, exp_sub, field]
      _ ≤ 1 := (div_le_one (exp_pos _)).2 shift
  have contracted (j' s) : μ' (j', s) = ∑ j, μ (j, s) * p' (j, j') := by
    -- Expand `p * m`. In each term the weight of the old row `j` cancels.
    let w := logWeight S F
    calc _ = ∑ j, σ.realPower (w (b' j') + w (a s.1)) * algebraMap O _ (p j' j * m j s.1) := by
          simp [μ', arrayCoeff, Matrix.mul_apply, mul_sum, w]
      _ = ∑ j, σ.realPower ((w (b j) + w (a s.1)) + (w (b' j') - w (b j))) *
            algebraMap O _ (m j s.1 * p j' j) := by grind
      _ = _ := by
          simp only [μ, p', w, arrayCoeff, AddChar.map_add_eq_mul, map_mul, mul_mul_mul_comm]
  -- So in the product keep the pairs of a sample `s` and an entry `e` with the same old row, and
  -- sum over this row.
  let ν : _ × κ × κ' → σ.Ω := fun (s, e) => if s.1 = e.1 then μ s * p' e else 0
  let forget : (κ × _) × κ × κ' → κ' × ι × Patterns S := fun (s, e) => (e.2, s.2)
  have sum : ∀ s, μ' s = ∑ x with forget x = s, ν x := fun (j', s) =>
    calc μ' (j', s) = ∑ j, ν ((j, s), (j, j')) := by simp [ν, contracted]
      -- Over `(j', s)` lie the pairs of `(j, s)` and `(i, j')`, and `ν` vanishes unless `i = j`.
      _ = ∑ j, ∑ i, ν ((j, s), (i, j')) := by simp [ν]
      _ = _ := by
          simp [forget, sum_filter, Fintype.sum_prod_type (α₁ := κ),
            Fintype.sum_prod_type (α₂ := κ × κ'), ite_and]
  -- The product is finer than the new layout. The columns are as before, `e` names the new row, and
  -- this row has the profile of the old one if `p' e ≠ 0`.
  have finer (z) : ∀ x ∈ ν.support, ∀ y ∈ ν.support, (old.prod X).partitionAt z x y →
      new.partitionAt z (forget x) (forget y) := by
    rintro ⟨s, e⟩ ne ⟨s', e'⟩ - ⟨⟨rows, columns⟩, entry : z ∈ S.fullEdge B → e = e'⟩
    obtain ⟨same : s.1 = e.1, ne : μ s * p' e ≠ 0⟩ := ite_ne_right_iff.1 ne
    have profile : (b' e.2).1 = (b s.1).1 := same ▸ (respects (right_ne_zero_of_mul ne)).1
    refine ⟨partitionAt_fullEdgeLayout.2 fun hz => ⟨?index, ?patterns⟩, columns⟩
    case index => exact congrArg Prod.snd (entry hz)
    case patterns =>
      rw [profile]
      exact (partitionAt_fullEdgeLayout.1 rows hz).2
  -- The start knows the row of `s` and the entry `e`, so it can compare them.
  have compare : (old.prod X).partitionAt B ≤ .ker fun (s, e) => s.1 = e.1 := by
    rintro ⟨s, e⟩ ⟨s', e'⟩ ⟨⟨rows, -⟩, entry⟩
    obtain ⟨same, rfl⟩ : s.1 = s'.1 ∧ e = e' := ⟨(rows start_mem_edge).1, entry start_mem_edge⟩
    exact congr($same = e.1)
  have small : X.size G.functional p' ≤ exp (F.ghzRateOn (S.fullEdge B) * log (card (κ × κ'))) :=
    G.ghzRateOn_eq ▸ size_le_exp _ X integral
  calc new.size G.functional μ'
    _ ≤ (old.prod X).size G.functional ν :=
        size_le_of_isSimulatedBy _ (.of_sum_fiber forget sum finer)
    _ ≤ (old.prod X).size G.functional (μ ⊠ p') := size_ite_le_of_le_ker _ compare
    _ = old.size G.functional μ * X.size G.functional p' := size_prod ..
    _ ≤ _ := mul_le_mul_of_nonneg_left small (size_nonneg ..)

/-- **Operations.** Let `p` respect the row labels `b`, `b'`, and `q` the column labels `a`, `a'`
(`RespectsLabelsAt`). Then `p * m * q` has at most the size of `m` times two factors: the number of
entries of `q`, raised to the GHZ rate of the edge of the columns, and the same for `p` and the
rows. -/
theorem stageSize_mul_mul_le {b' a'} {p : Matrix κ' κ O} {q : Matrix ι ι' O}
    (hp : pᵀ.RespectsLabelsAt σ b' b) (hq : q.RespectsLabelsAt σ a' a) :
    stageSize S b' a' (p * m * q) G ≤ stageSize S b a m G *
      exp (F.ghzRateOn (S.fullEdge S.columnStart) * log (card (ι × ι'))) *
      exp (F.ghzRateOn (S.fullEdge rowStart) * log (card (κ × κ'))) := by
  -- Column operations are row operations on the transpose.
  have transpose {ι : Type} [Fintype ι] (a : ι → Label) (m) : stageSize S b a m G =
      (arrayLayout S a b S.columnStart rowStart).size G.functional (arrayCoeff S F σ a b mᵀ) :=
    size_eq_of_injective _ (f := fun (i, k, x) => (k, i, x)) (fun _ => by grind)
      (fun (k, i, x) _ => ⟨(i, k, x), rfl⟩) (by simp [arrayCoeff, add_comm])
      fun _ _ _ _ _ => and_comm
  have columns : stageSize S b a' (m * q) G ≤
      stageSize S b a m G * exp (F.ghzRateOn (S.fullEdge S.columnStart) * log (card (ι × ι'))) := by
    rw [transpose, transpose, transpose_mul]
    exact size_arrayLayout_mul_le _ G (p := qᵀ) hq
  grw [Matrix.mul_assoc, ← columns]
  exact size_arrayLayout_mul_le _ G hp

/-! ### Blocks of the powers

Log-convexity of sizes compares layouts with the same coefficients, but the weights in `arrayCoeff`
change with the labels. The method of types separates the two. Cut the `n`-th Kronecker power into
type classes, here called blocks (neither triangular blocks nor the profiles `block`). On a block
the product of the weights has one value, and its absolute value comes out as the real factor
`blockWeight`. There are polynomially many blocks, so the size is the growth rate of the largest
(`blockSize_le_pow`, `stageSize_le_of_blockSize_le`). In this section `x` is a sequence of `n`
samples. -/

section Blocks

omit [Fintype κ] [Fintype ι]
variable {A : Type} {n : ℕ} (x : Fin n → κ × ι × A)

/-- The two types of a sequence of samples (row, column, patterns): the rearrangements of its
pairs (row, patterns), and those of its pairs (column, patterns). -/
abbrev blockType : Set (Fin n → κ × A) × Set (Fin n → ι × A) :=
  (rearrangements (row ∘ x), rearrangements (Prod.snd ∘ x))

theorem blockType_smul (τ : Equiv.Perm (Fin n)) (x : Fin n → κ × ι × A) :
    blockType (τ • x) = blockType x :=
  Prod.ext (orbit_smul τ (row ∘ x)) (orbit_smul τ (Prod.snd ∘ x))

/-- A block of the `n`-th Kronecker power, a type class in the sense of the method of types: the
sequences of `n` samples whose pairs (row, patterns), and whose pairs (column, patterns), are
rearrangements of those of the sequence `x`. The positions in the sequences can be permuted. -/
def Block : SubMulAction (Equiv.Perm (Fin n)) (Fin n → κ × ι × A) where
  carrier := {y | blockType y = blockType x}
  smul_mem' _ _ same := (blockType_smul ..).trans same

instance [Fintype A] : Fintype (Block x) := Subtype.fintype _

/-- The entries of the `n`-th Kronecker power of `m` on a block, without the weights. -/
def blockCoeff (m : Matrix κ ι O) (y : Block x) : O := ∏ l, m (y.1 l).1 (y.1 l).2.1

variable {x}

/-- The row of a member of the block: its sequence of pairs (row, patterns). -/
def Block.row : Block x →[Equiv.Perm (Fin n)] rearrangements (row ∘ x) :=
  ⟨fun y => ⟨_, orbit_eq_iff.1 (congrArg Prod.fst y.2)⟩, fun _ _ => rfl⟩

/-- The column of a member of the block: its sequence of pairs (column, patterns). -/
def Block.column : Block x →[Equiv.Perm (Fin n)] rearrangements (Prod.snd ∘ x) :=
  ⟨fun y => ⟨_, orbit_eq_iff.1 (congrArg Prod.snd y.2)⟩, fun _ _ => rfl⟩

variable (b a) (x : Fin n → κ × ι × Patterns S)

/-- The partitions of the `n`-th power of `arrayLayout`, restricted to a block. -/
abbrev blockLayout : Layout (Block x) := ((arrayLayout S b a).pow n).comap (·.1)

variable (F) in
/-- The absolute value of the product of the weights along a sequence. It is the same for all
members of a block. -/
abbrev blockWeight : ℝ := exp (∑ l, (logWeight S F (b (x l).1) + logWeight S F (a (x l).2.1)))

/-- The size of a block of the `n`-th Kronecker power of `m` for the functional `G`, times the
common absolute value of the row and column weights on it (`blockSize_eq`). -/
abbrev blockSize : ℝ :=
  blockWeight F b a x * (blockLayout b a x).size G.functional (algebraMap O σ.Ω ∘ blockCoeff x m)

variable {b a x}

/-- In a block the start of the rows knows the row. -/
theorem blockLayout_row : (blockLayout b a x).partitionAt rowStart ≤ .ker Block.row :=
  fun _ _ same => Subtype.ext (funext fun l => fullEdgeLayout_start (same l).1)

/-- In a block the start of the columns knows the column. -/
theorem blockLayout_column :
    (blockLayout b a x).partitionAt S.columnStart ≤ .ker Block.column :=
  fun _ _ same => Subtype.ext (funext fun l => fullEdgeLayout_start (same l).2)

end Blocks

variable {n : ℕ} (x : Fin n → κ × ι × Patterns S)

/-- The size of a block is that of the `n`-th power of the layout, with the scaled entries outside
the block replaced by zero. -/
theorem blockSize_eq : blockSize b a m G x = ((arrayLayout S b a).pow n).size G.functional fun y =>
    if blockType y = blockType x then ∏ l, arrayCoeff S F σ b a m (y l) else 0 := by
  -- A member `y` of the block has the rows and the columns of `x` in another order, so the same
  -- weights.
  let w := logWeight S F
  have rows (y : Block x) : ∑ l, w (b (y.1 l).1) = ∑ l, w (b (x l).1) :=
    rearrangements.sum_comp (Block.row y) (w <| b ·.1)
  have columns (y : Block x) : ∑ l, w (a (y.1 l).2.1) = ∑ l, w (a (x l).2.1) :=
    rearrangements.sum_comp (Block.column y) (w <| a ·.1)
  have power (f : Fin n → ℝ) : ∏ l, σ.realPower (f l) = σ.realPower (∑ l, f l) :=
    (map_prod σ.realPower.toMonoidHom ..).symm
  rw [blockSize, ← size_realPower_smul]
  refine .symm (size_eq_of_injective _ Subtype.val_injective ?support ?coeff (by simp))
  case support => exact fun y ne => ⟨⟨y, (ite_ne_right_iff.1 ne).1⟩, rfl⟩
  case coeff =>
    intro y
    simp [show blockType y.1 = blockType x from y.2, arrayCoeff, blockCoeff, prod_mul_distrib,
      power, sum_add_distrib, w, rows y, columns y]

/-- A block of the `n`-th power has at most the size of the power, since the two starts know the
two types. -/
theorem blockSize_le_pow : blockSize b a m G x ≤ stageSize S b a m G ^ n := by
  -- Cut by the type of the rows, then by that of the columns. Sequences that a start does not tell
  -- apart have the same rows (columns), so the same type.
  simp only [blockSize_eq, Prod.ext_iff, ite_and]
  grw [size_ite_le_of_le_ker _ ?rows, size_ite_le_of_le_ker _ ?columns, size_pow, stageSize]
  case rows =>
    exact fun _ _ same => congr(rearrangements (fun l => $(fullEdgeLayout_start (same l).1)) = _)
  case columns =>
    exact fun _ _ same => congr(rearrangements (fun l => $(fullEdgeLayout_start (same l).2)) = _)

/-- **Method of types.** If every block of every `n`-th power has size at most `z ^ n`, the matrix
has size at most `z`. -/
theorem stageSize_le_of_blockSize_le {z : ℝ} (hz : 0 ≤ z)
    (le : ∀ n (x : Fin n → κ × ι × Patterns S), blockSize b a m G x ≤ z ^ n) :
    stageSize S b a m G ≤ z :=
  size_le_of_types _ blockType blockType_smul hz (by simpa only [blockSize_eq] using le)

attribute [irreducible] stageSize

end Gaussian

end
end

/- Original module New.Model.Gaussian.Rank.Existence -/
@[expose] public section

/-!
# Existence of Gaussian ranks

The picture, drawn in the head of `Rank.MatrixLayout`, which should be read first: the rows of a
matrix are spread along one short edge in the plane and the columns along another at distance about
one, and the functional gives this tensor a size. This file lets the edges shrink and so constructs
Gaussian ranks (`GaussianRank`), the link in step 3 (Gaussian model) between the geodesic functional
`F` of step 2 and the log volumes. Here `F` is homogeneous (`IsHomogeneous`: dilating the plane by
`c` raises values to the power `c`) and curved (`IsCurved`: its norm has
`‖(t, 1)‖ = 1 + t² + o(t²)`). The ring `O` of entries has a non-archimedean absolute value `σ ≤ 1`
(`ValuedPoint`). At a stage `S` (`Stage`) a labelled matrix (an array) is drawn on two short edges,
and `stageSize` is its size for a local functional `G S` of `F` at `σ` (`LocalFunctional`). It may
vary with `S`, because `ProductFormula.Rank`, which uses this file, chooses the functionals at
primes stage by stage.

Main result (`profileRank`): the limit `N` of the sizes along the ultrafilter
`lateStages`, where the edges shrink to two points at distance one, is a Gaussian rank. The laws:
* `N(p m q) ≤ N(m)` if `p`, `q` keep profiles and raise no shift (`HasArrayRank.mul_mul`);
* `N(∑ mⱼ) ≤ ∑ N(mⱼ)` (`HasArrayRank.sum`), and the reverse for the diagonal blocks of a triangular
  matrix (in `profileRank`);
* convexity in the coefficients and shifts of labels in fixed frames (`HasArrayRank.convex`);
* invariance under local permutations (in `profileRank`, by `stageSize_smul` of `MatrixLayout`);
* `N(1) = exp (α + β + siteVariance (ξ - η) / 2)` in a frame (`hasArrayRank_frame`).

They also show that the limit exists (`tendsto_stageSize`). The last section
(`hasOrderGE_profileRank`) shows that `N` sees the absolute value of `σ`.
-/

open Filter Finset Tensor Real Matrix Topology Discrete Discrete.PartitionProfile NumberField
open Fintype (card)
open scoped NNReal

noncomputable section

namespace Gaussian

open Layout

variable {K O κ κ' ι ι' J : Type} [Field K] [NumberField K] [CommRing O] [Algebra (𝓞 K) O]
  [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι'] [Fintype J] {F : GeodesicFunctional (𝓞 K)}
  {σ : ValuedPoint O} (G : Stage → F.LocalFunctional σ) (b : κ → Label) (a : ι → Label)
  (m : Matrix κ ι O)

/-- The sizes of the labelled matrix `m` converge to `y` at late stages. -/
abbrev HasArrayRank (y : ℝ) : Prop := Tendsto (fun S => stageSize S b a m (G S)) lateStages (𝓝 y)

variable {G b a m} {y y' : ℝ}

/-! ### Upper bounds

Convergence is proved only later, from these bounds. So they have the form
`∃ z ≤ y, HasArrayRank … z`: the sizes converge, with a limit at most `y`. -/

/-- Sizes that lie below a convergent family are bounded, so they converge along the ultrafilter. -/
theorem exists_hasArrayRank_of_le {f} (hf : Tendsto f lateStages (𝓝 y))
    (le : ∀ᶠ S in lateStages, stageSize S b a m (G S) ≤ f S) : ∃ z ≤ y, HasArrayRank G b a m z :=
  have bounded : ∀ᶠ S in lateStages, ‖stageSize S b a m (G S)‖ ≤ y + 1 := by
    filter_upwards [le, hf.eventually_le_const (lt_add_one y)] with S le near
    grw [norm_of_nonneg (stageSize_nonneg ..), le, near]
  have limit := Ultrafilter.tendsto_limUnder_of_norm_le _ bounded
  ⟨_, le_of_tendsto_of_tendsto limit hf le, limit⟩

/-- If the values at late stages converge to a number at most `y`, their limit is at most `y`. -/
theorem limUnder_le {f} : (∃ z ≤ y, Tendsto f lateStages (𝓝 z)) → limUnder lateStages f ≤ y
  | ⟨_, le, limit⟩ => limit.limUnder_eq.trans_le le

/-- **Convexity.** Fix local permutations `g` for the rows and `g'` for the columns (`frames`). Let
`m` have the rank `y` (`HasArrayRank`) for the coefficients and shifts `b` of the rows and `a` of
the columns, and `y'` for `b'`, `a'`. For a convex combination of the two families the rank exists
and is at most the combination of `y` and `y'`. -/
theorem HasArrayRank.convex [F.IsHomogeneous] {θ θ' : ℝ} {g g' b b' a a'}
    (h : HasArrayRank G (frames g b) (frames g' a) m y)
    (h' : HasArrayRank G (frames g b') (frames g' a') m y') (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (add_eq : θ + θ' = 1) : ∃ z ≤ θ * y + θ' * y',
      HasArrayRank G (frames g (θ • b + θ' • b')) (frames g' (θ • a + θ' • a')) m z := by
  -- Block by block, the size is at most the weighted geometric mean of the two others, because the
  -- log weights and the layouts are affine in the labels.
  have weight := eventually_logWeight_smul_add_smul F add_eq
  refine exists_hasArrayRank_of_le ((h.const_mul θ).add (h'.const_mul θ')) ?_
  filter_upwards [eventually_mean_le g hθ hθ' add_eq b b',
    eventually_mean_le g' hθ hθ' add_eq a a',
    eventually_all.2 fun k => weight (g k) (b k) (b' k),
    eventually_all.2 fun i => weight (g' i) (a i) (a' i)] with S rows columns hb ha
  set b'' := θ • b + θ' • b'
  set a'' := θ • a + θ' • a'
  let Z (b a) := stageSize S (frames g b) (frames g' a) m (G S)
  suffices geometric : Z b'' a'' ≤ Z b a ^ θ * Z b' a' ^ θ' from
    geometric.trans (geom_mean_le_arith_mean2_weighted hθ hθ' (by bound) (by bound) add_eq)
  refine stageSize_le_of_blockSize_le m _ (by bound) fun n x => ?_
  -- The size of the block of `x` is its weight `w` times the size `z` of its unscaled entries.
  let w (b a) := blockWeight F (frames g b) (frames g' a) x
  let z (b a) := (blockLayout (frames g b) (frames g' a) x).size (G S).functional
      (algebraMap O σ.Ω ∘ blockCoeff x m)
  have affine : w b'' a'' = w b a ^ θ * w b' a' ^ θ' := by
    -- Compare the exponents, position by position.
    simp only [w, blockWeight, ← exp_mul, ← exp_add, sum_mul, ← sum_add_distrib]
    congr! 2 with l
    simp only [frames, b'', a'', Pi.add_apply, Pi.smul_apply, hb, ha]
    ring
  have logConvex : z b'' a'' ≤ z b a ^ θ * z b' a' ^ θ' := by
    let L (b a) := arrayLayout S (frames g b) (frames g' a)
    have refines : (L b a).mean (L b' a') θ θ' ≤ (L b'' a'').partitionAt :=
      le_inf (mean_le_comap (rows _) _ inf_le_left inf_le_left)
        (mean_le_comap (columns _) _ inf_le_right inf_le_right)
    -- The layout of the block is the common refinement of the pullbacks of `L` to the positions.
    have position (b a l) : (blockLayout (frames g b) (frames g' a) x).partitionAt ≤
        ((L b a).comap fun y => y.1 l).partitionAt := fun _ _ _ known => known l
    exact size_le_rpow_mul_rpow _ hθ hθ' add_eq fun p _ _ known l =>
      mean_le_comap refines _ (position b a l) (position b' a' l) p known
  have block (b a) : w b a * z b a ≤ Z b a ^ n := blockSize_le_pow ..
  calc w b'' a'' * z b'' a'' ≤ w b a ^ θ * w b' a' ^ θ' * (z b a ^ θ * z b' a' ^ θ') := by
        grw [affine, logConvex]
    _ = (w b a * z b a) ^ θ * (w b' a' * z b' a') ^ θ' := by
        rw [mul_mul_mul_comm, ← mul_rpow, ← mul_rpow] <;> bound
    _ ≤ (Z b a ^ n) ^ θ * (Z b' a' ^ n) ^ θ' := by grw [block, block] <;> bound
    _ = (Z b a ^ θ * Z b' a' ^ θ') ^ n := by rw [mul_pow, rpow_pow_comm, rpow_pow_comm] <;> bound

omit [Fintype κ] [Fintype ι] in
/-- A matrix that raises no shift (`RespectsLabels`) meets the weaker condition `RespectsLabelsAt`,
in which small entries may raise shifts, as all entries have absolute value at most one. -/
theorem _root_.Matrix.RespectsLabels.respectsLabelsAt (h : m.RespectsLabels a b) :
    m.RespectsLabelsAt σ a b := fun k i ne => (h k i ne).imp_right fun lower => by
  grw [σ.le_one, NNReal.coe_one, one_mul, lower]

/-- **Operations** on rows and columns that respect the labels do not raise the rank. -/
theorem HasArrayRank.mul_mul (h : HasArrayRank G b a m y) {b' a'} {p : Matrix κ' κ O}
    {q : Matrix ι ι' O} (hp : pᵀ.RespectsLabelsAt σ b' b) (hq : q.RespectsLabelsAt σ a' a) :
    ∃ z ≤ y, HasArrayRank G b' a' (p * m * q) z := by
  -- The edges shrink to points, so sharing an index along them is free in the limit.
  have free {E o} (short : Tendsto E lateStages (𝓝 {o})) (d) :
      Tendsto (fun S => exp (F.ghzRateOn (E S) * d)) lateStages (𝓝 1) := by
    simpa using (((F.continuous_ghzRateOn.tendsto _).comp short).mul_const d).rexp
  refine exists_hasArrayRank_of_le ?_ (.of_forall fun _ => stageSize_mul_mul_le _ _ hp hq)
  simpa using (h.mul (free tendsto_fullEdges.snd_nhds _)).mul (free tendsto_fullEdges.fst_nhds _)

/-- If `f j` tends to `y j` at late stages and `V` to one, then `(∑ j, f j ^ (1 / V)) ^ V` tends to
`∑ j, y j`. At a stage the rules for sums and triangular blocks hold for `size ^ (1 / V)`, where `V`
is the rate of the two edges (`size_sum_le`, `rpow_sum_le_size_of_triangular`). -/
theorem tendsto_rpow_sum {f : J → Stage → ℝ} {y : J → ℝ} {V : Stage → ℝ}
    (h : ∀ j, Tendsto (f j) lateStages (𝓝 (y j))) (hV : Tendsto V lateStages (𝓝 1)) :
    Tendsto (fun S => (∑ j, f j S ^ (V S)⁻¹) ^ V S) lateStages (𝓝 (∑ j, y j)) := by
  simpa using (tendsto_finsetSum _ fun j _ => (h j).rpow (hV.inv₀ one_ne_zero) (by simp)).rpow hV
    (.inr one_pos)

variable [F.IsCurved]

variable (G) in
/-- The rate of the two edges tends to one, the distance of their limits; the local functionals have
the rates of `F`. -/
theorem tendsto_rate_fullEdges :
    Tendsto (fun S => (G S).functional.ghzRateOn S.fullEdges) lateStages (𝓝 1) := by
  have ends : F.ghzRateOn {rowStart, -rowStart} = 1 := by
    norm_num [F.ghzRateOn_pair, F.dist_eq_norm_sub, rowStart]
  simp only [GeodesicFunctional.LocalFunctional.ghzRateOn_eq]
  exact (F.continuous_ghzRateOn.tendsto' _ _ ends).comp
    (tendsto_fullEdges.fst_nhds.sup_nhds tendsto_fullEdges.snd_nhds)

/-- **Sums.** The rank is subadditive. -/
theorem HasArrayRank.sum {m : J → Matrix κ ι O} {y : J → ℝ}
    (h : ∀ j, HasArrayRank G b a (m j) (y j)) :
    ∃ z ≤ ∑ j, y j, HasArrayRank G b a (∑ j, m j) z := by
  refine exists_hasArrayRank_of_le (tendsto_rpow_sum h (tendsto_rate_fullEdges G))
    (((tendsto_rate_fullEdges G).eventually_const_lt one_pos).mono fun S pos => ?_)
  -- The scaled entries of the sum are the sums of the scaled entries.
  have coeff : arrayCoeff S F σ b a (∑ j, m j) = ∑ j, arrayCoeff S F σ b a (m j) := by
    simp [funext_iff, arrayCoeff, Matrix.sum_apply, mul_sum]
  simpa [stageSize, coeff] using size_sum_le (G S).functional (L := arrayLayout S b a) pos _

/-! ### The rank -/

variable [F.IsHomogeneous]

/-- **Gaussian limit.** Label the row of the matrix `(1)` by `frame g (η, β)` and its column by
`frame g (ξ, α)`: after one local permutation `g` the two profiles give the site `n` the real
coefficients `η n` and `ξ n`, and the shifts (log weights) are `β` and `α`. The rank is
`laplace (ξ - η, α + β) = E exp (X + α + β)` for a centred Gaussian `X` of variance
`siteVariance (ξ - η) = ∑ n, (ξ n - η n)² log (q n)`, where the site `n` has `q n` symbols. -/
theorem hasArrayRank_frame (g η ξ β α) : HasArrayRank G (fun _ : Unit => frame g (η, β))
    (fun _ : Unit => frame g (ξ, α)) 1 (laplace (ξ - η, α + β)) := by
  -- The log size of the entry is `E η ξ`, and the weights take off `(E η η + E ξ ξ) / 2`. So each
  -- site `n` adds its net rate (`Stage.netRate`), which tends to half a square.
  have squares : siteVariance (ξ - η) / 2 = ∑ n ∈ (ξ - η).support, (η n - ξ n) ^ 2 / 2 * log n.1 :=
    (sum_div ..).trans (sum_congr rfl fun _ _ => by simp; ring)
  rw [laplace, squares]
  refine .congr' ?_
    ((tendsto_finsetSum _ fun _ _ => (tendsto_netRate F ..).mul_const _).const_add _).rexp
  filter_upwards [tendsto_sites.eventually_ge_atTop (ξ - η).support,
    eventually_entrySize_eq σ.Ω g η ξ, eventually_entrySize_eq (𝓞 K) g η η,
    eventually_entrySize_eq (𝓞 K) g ξ ξ] with S inside entry row column
  let E (η ξ : Site →₀ ℝ) :=
    S.count * ∑ n ∈ S.sites, F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1
  calc _ = exp (α + β + ∑ n ∈ S.sites, S.netRate F (η n) (ξ n) * log n.1) := by
        -- The other sites have the net rate zero.
        rw [sum_subset inside (by simp +contextual [Stage.netRate, sub_eq_zero])]
    _ = exp (β - E η η / 2 + (α - E ξ ξ / 2) + E η ξ) := by
        simp only [E, Stage.netRate, mul_assoc, sub_mul, div_mul_eq_mul_div, add_mul, ← mul_sum,
          sum_sub_distrib, ← sum_div, sum_add_distrib]
        ring_nf
    _ = exp (logWeight S F (frame g (η, β)) + logWeight S F (frame g (ξ, α))) *
          entrySize S (G S).functional (g • ofCoeffs η) (g • ofCoeffs ξ) := by
        simp only [E, logWeight, frame, entry, row, column, (G S).ghzRateOn_eq, log_exp, exp_add]
    _ = _ := by
        rw [← size_realPower_smul, stageSize]
        exact congrArg _ (by simp [funext_iff, arrayCoeff])

/-- **The sizes of every labelled matrix converge.** Along an ultrafilter it is enough to bound
them. A matrix is a sum of single entries, each obtained from the matrix `(1)` by operations. The
row and the column of `(1)` may lie in different frames, with the coefficients `η` and `ξ`. But the
zero profile lies in every frame, so the pairs `(2 η; 0)` and `(0; 2 ξ)` have the Gaussian value
(`hasArrayRank_frame`), and convexity bounds their mean `(η; ξ)`. -/
theorem tendsto_stageSize :
    HasArrayRank G b a m (limUnder lateStages fun S => stageSize S b a m (G S)) := by
  -- First the matrix `(1)` with any row label `x` and column label `y`.
  classical
  let one : Matrix Unit Unit O := 1
  have pair (x y) : ∃ z, HasArrayRank G (fun _ => x) (fun _ => y) one z := by
    obtain ⟨g, ⟨η, β⟩, rfl⟩ := exists_frame x
    obtain ⟨g', ⟨ξ, α⟩, rfl⟩ := exists_frame y
    have left := hasArrayRank_frame (G := G) g ((2 : ℝ) • η) 0 β α
    have right := hasArrayRank_frame (G := G) g' 0 ((2 : ℝ) • ξ) β α
    -- The zero profile lies in all frames.
    rw [frame_zero, ← frame_zero g'] at left
    rw [frame_zero, ← frame_zero g] at right
    obtain ⟨z, -, limit⟩ := left.convex (g := fun _ => g) (g' := fun _ => g') right
      one_half_pos.le one_half_pos.le (add_halves 1)
    exact ⟨z, by simpa [frames.eq_unfold, ← two_mul] using limit⟩
  -- A matrix is the sum of its entries, and each is a column times `1` times a row.
  have entry (k i) :
      ∃ z, HasArrayRank G b a (single k () (1 : O) * one * single () i (m k i)) z := by
    obtain ⟨_, limit⟩ := pair (b k) (a i)
    refine (limit.mul_mul ?_ ?_).imp fun _ => And.right <;>
      exact RespectsLabels.respectsLabelsAt (by simp +contextual [RespectsLabels, single_apply])
  choose y entry using entry
  obtain ⟨z, -, limit⟩ := HasArrayRank.sum fun x : κ × ι => entry x.1 x.2
  exact tendsto_nhds_limUnder
    ⟨z, by simpa [one, Fintype.sum_prod_type, ← matrix_eq_sum_single] using limit⟩

variable (G)

/-- **The rank of matrices labelled by profiles** (`PartitionProfile`, the stand-ins for Gaussian
variables). Here `F` is a homogeneous, curved geodesic functional, `σ` a valued point of the ring
`O` of entries, and `G S` a local functional of `F` at `σ` for each stage `S`. The rank of `m` with
row labels `b` and column labels `a` is the limit of the sizes `stageSize` for `G S` along the
ultrafilter `lateStages`. It has the laws of a `GaussianRank`: the three inequalities of
`SylvesterRank` (operations, sums, triangular blocks), convexity in the labels, the Gaussian value
on one entry, and invariance under permutations of the patterns on finitely many sites
(`LocalPerm`). -/
def profileRank : GaussianRank O where
  rank b a m := limUnder lateStages fun S => stageSize S b a m (G S)
  rank_mul_mul_le _ _ _ hp hq :=
    limUnder_le (tendsto_stageSize.mul_mul hp.respectsLabelsAt hq.respectsLabelsAt)
  rank_sum_le _ _ _ := limUnder_le (HasArrayRank.sum fun _ => tendsto_stageSize)
  sum_le_rank b a m d d' triangular := by
    -- The maps `d`, `d'` sort the rows and the columns into numbered blocks. At a stage the law
    -- holds for `size ^ (1 / V)`, and the rate `V` of the two edges tends to one.
    refine le_of_tendsto_of_tendsto
      (tendsto_rpow_sum (fun _ => tendsto_stageSize) (tendsto_rate_fullEdges G)) tendsto_stageSize
      (((tendsto_rate_fullEdges G).eventually_const_lt one_pos).mono fun S rate_pos => ?_)
    -- Each point of the two edges knows the block of the row or that of the column of a sample.
    let L := arrayLayout S b a
    have rows (p) (hp : p ∈ S.fullEdge _) : L.partitionAt p ≤ .ker fun (k, _, _) => d k :=
      fun _ _ same => congrArg d (same.1 hp).1
    have columns (p) (hp : p ∈ S.fullEdge _) : L.partitionAt p ≤ .ker fun (_, i, _) => d' i :=
      fun _ _ same => congrArg d' (same.2 hp).1
    have scaled (s) (ne : arrayCoeff S F σ b a m s ≠ 0) : d' s.2.1 ≤ d s.1 :=
      triangular _ _ (ne_zero_of_map (right_ne_zero_of_mul ne))
    have stage := rpow_sum_le_size_of_triangular (G S).functional (rows _ start_mem_edge)
      (columns _ start_mem_edge) (fun p => .imp (rows p) (columns p)) scaled rate_pos
    unfold stageSize arrayCoeff at *
    simpa [apply_ite (algebraMap O σ.Ω), L, Stage.fullEdges] using stage
  convexOn_prod _ _ _ := ⟨convex_univ, fun _ _ _ _ _ _ hθ hθ' add_eq =>
    limUnder_le (tendsto_stageSize.convex tendsto_stageSize hθ hθ' add_eq)⟩
  rank_frame_one _ _ _ := (hasArrayRank_frame ..).limUnder_eq
  rank_localPerm_smul g _ _ _ := by
    refine (tendsto_stageSize.congr' ?_).limUnder_eq
    filter_upwards [tendsto_sites.eventually g.eventually_mem_localPermsOn] with _ hg
    exact (stageSize_smul _ _ hg).symm

/-! ### The order of a scalar -/

/-- **The rank sees the absolute value.** Let `t ≥ 0` be a scale, and let `a ∈ O` have
`|a| ≤ exp (-t e)` at `σ` (nothing is asked of `a = 0`). Give all rows and columns the profile zero
and the row the shift `0`. Let `N` be the rank of the row `(a 1)` with the column shifts `0`,
`-t e`, and `N'` that of `(1)` with the column shift `-t e`. Then `(N - 1) / t = (N' - 1) / t`, so
`N = N'` if `t > 0`. These quotients are values of the log volume `dilationSlope t`, with `1` the
number of rows, and their equality is `HasOrderGE a e`. The case `|a| = exp (-t ord_𝔭 a)`,
`a ∈ 𝔭 ^ e` fills the field `RankFamily.hasOrderGE`. -/
theorem hasOrderGE_profileRank (t : ℝ≥0) {a : O} {e : ℝ}
    (size : a ≠ 0 → σ.val a ≤ exp (-(t * e))) :
    ((profileRank G).dilationSlope t).HasOrderGE a e := by
  -- Both slopes are `(rank - 1) / t`, so compare the ranks. The matrix `v = (a 1)` has the
  -- submatrix `1`, and it is itself the column operation that makes it from this last column.
  let N := profileRank G
  let one : Matrix Unit Unit O := 1
  let v := (a • one).bordered
  let p : Unit → Label := fun _ => (0, -e)
  let p' : Unit ⊕ Unit → Label := Sum.elim 0 p
  suffices ranks : N.rank 0 (t • p') v = N.rank 0 (t • p) one from
    congrArg (fun r : ℝ => (r - Fintype.card Unit) / t) ranks
  have lower : N.rank 0 (t • p) one ≤ N.rank 0 (t • p') v :=
    N.rank_submatrix_le 0 (t • p') v id .inr (columns := by simp [p'])
  refine le_antisymm ?_ lower
  have rows : oneᵀ.RespectsLabelsAt σ 0 0 := RespectsLabels.respectsLabelsAt .const
  -- For the entry `a` the condition on the labels is `|a| exp 0 ≤ exp (-t e)`.
  have columns : v.RespectsLabelsAt σ (t • p') (t • p) := by
    simpa [v, one, p, p', RespectsLabelsAt] using! size
  have limit : HasArrayRank G 0 (t • p) one (N.rank 0 (t • p) one) := tendsto_stageSize
  calc N.rank 0 (t • p') v = N.rank 0 (t • p') (one * one * v) := by simp [one]
    _ ≤ N.rank 0 (t • p) one := limUnder_le (limit.mul_mul rows columns)

end Gaussian

end
end

/- Original module New.Model.Gaussian.Rank.DilationSlope -/
@[expose] public section

/-!
# Dilation slopes of Gaussian ranks

Step 3 (Gaussian model) gets its log volumes, log determinants of matrices with labelled columns, as
first derivatives of Gaussian ranks (`GaussianRank`); this file studies the difference quotients.
Let `v` be a matrix with `ρ` rows over a commutative ring `O`, each column labelled by a profile and
a real shift. Let `N(t)` be its rank with row labels `0` and column labels multiplied by `t`. The
slope `(N(t) - ρ) / t` (`dilationSlope`, defined with the laws in `Rank.Defs`) imitates
`(∑ σᵢ ^ t - ρ) / t`, which tends to `∑ log σᵢ`. The function `N(t)` is convex, also through
`t = 0`, where it is `ρ` for surjective `v`. So the slopes converge and have bounds valid for all
ranks.

Main results: convexity and invariance of each slope, the bounds `dilationSlope_mem_Icc`, and
homogeneity in the labels in the limit `t → 0⁺`
(`tendsto_dilationSlope_smul_sub`). `ProductFormula.MeanSlope` shows that rotation invariant means
of the slopes over families of ranks are convex log volumes.
-/

open Matrix Filter Topology Discrete PartitionProfile ValuedModule
open scoped NNReal

noncomputable section

namespace Gaussian

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]

namespace GaussianRank

/-! ### The slopes of one rank

Column labels are `p`, or `frames g a` in coordinates: the column `i` has its own local permutation
`g i`, and the coefficients `(a i).1` and the shift `(a i).2` in the frame of `g i`. For the shift
`β` and the variance `Q`, `laplace (a i) = exp (β + Q / 2)`. In `N.rank 0 p v` all rows have the
label `0`; this is the first `zero` in the names `rank_zero_one` (identity matrix), `rank_zero_le`
and `rank_zero_zero` (column labels `0` too). -/

section Rate

variable (N : GaussianRank O) (t : ℝ≥0) (v : Matrix ρ κ O) (p : κ → Label)
  (g : κ → LocalPerm) (a : κ → (Site →₀ ℝ) × ℝ)

/-- Against trivial rows the identity matrix has the rank `∑ exp (β + Q / 2)`, summed over the
columns of shift `β` and variance `Q`: each term is the Laplace transform of a Gaussian. -/
theorem rank_zero_one [DecidableEq κ] :
    N.rank 0 (frames g a) (1 : Matrix κ κ O) = ∑ i, laplace (a i) := by
  simpa using N.rank_one g 0 a

/-- Against trivial rows no matrix has a larger rank than the identity. -/
theorem rank_zero_le : N.rank 0 (frames g a) v ≤ ∑ i, laplace (a i) := by
  classical
  simpa [← N.rank_zero_one g] using!
    N.rank_mul_mul_le (b := 0) 1 (p := v) .const (.one (a := frames g a))

/-- Rotations commute with dilations, so the slope of the rotated rank is the slope for the rotated
columns. In this lemma `a` is the pair `(a₀, a₁)` of a rotation. -/
theorem dilationSlope_rotate (a) :
    (N.rotate a).dilationSlope t v p = N.dilationSlope t v (Symmetry.rotation a • p) := by
  simp [dilationSlope, rotate, Pi.smul_def, Pi.zero_def, Prod.zero_eq_mk, smul_comm _ t]

/-- Moving all profiles by one local permutation of the sample space, in this lemma `g`, does not
change the slope. -/
theorem dilationSlope_localPerm_smul (g : LocalPerm) :
    N.dilationSlope t v (g • p) = N.dilationSlope t v p := by
  -- As a symmetry `φ`, the permutation `g` fixes the zero labels and commutes with dilations.
  let φ := Symmetry.ofLocalPerm g
  have moved : N.rank (φ • 0) (φ • t • p) v = N.rank 0 (t • p) v := N.rank_localPerm_smul ..
  simpa [Pi.smul_def, Pi.zero_def, Prod.zero_eq_mk, smul_comm φ] using!
    congr(($moved - Fintype.card ρ) / t)

/-- The dilation slope is convex in the coefficients and shifts of the columns, for a fixed frame in
each column. -/
theorem convexOn_dilationSlope :
    ConvexOn ℝ .univ (N.dilationSlope t v <| frames g ·) := by
  have rank : ConvexOn ℝ .univ fun a => N.rank 0 (t • frames g a) v := by
    simpa [← frames_smul] using!
      (N.convexOn 0 g v).comp_linearMap ((t : ℝ) • .id)
  simpa [dilationSlope, div_eq_inv_mul] using!
    (rank.add_const (-Fintype.card ρ : ℝ)).smul (inv_nonneg.2 t.2)

/-- **The rank is convex in the scale**, if the coefficients and shifts of the columns are
multiplied by any real `s`. -/
theorem convexOn_rank_smul : ConvexOn ℝ .univ fun s : ℝ => N.rank 0 (frames g (s • a)) v :=
  (N.convexOn 0 g v).comp_linearMap (.toSpanSingleton ℝ _ a)

/-- The rank is continuous at zero in the scale `t` of the column labels, for any row labels and
also if fixed numbers `e i` are added to the shifts of the columns. -/
theorem tendsto_rank_smul_add (b) (e : κ → ℝ) :
    Tendsto (fun t : ℝ≥0 => N.rank b (e +ᵥ t • p) v) (𝓝 0)
      (𝓝 (N.rank b (0, e ·) v)) := by
  -- In coordinates it is a convex function `f` of a real `t`, so continuous.
  obtain ⟨g, a, rfl⟩ := exists_frames p
  let f (t : ℝ) := N.rank b (frames g (t • a + (0, e ·))) v
  have convex : ConvexOn ℝ .univ f :=
    ((N.convexOn b g v).translate_left _).comp_linearMap (.toSpanSingleton ℝ _ a)
  have scaled (t : ℝ≥0) : N.rank b (e +ᵥ t • frames g a) v = f t := by
    rw [← frames_smul]
    simp [f, Pi.vadd_def', Label.vadd_def, frames.eq_unfold, frame, NNReal.smul_def]
  have origin : N.rank b (0, e ·) v = f 0 := by simp [f, frames.eq_unfold]
  simp only [scaled, origin]
  exact (convex.locallyLipschitz.continuous.comp NNReal.continuous_coe).tendsto 0

variable {t v}

/-- With trivial labels a surjective matrix has as its rank the number of rows. -/
theorem rank_zero_zero (hv : v.mulVec.Surjective) : N.rank 0 0 v = Fintype.card ρ := by
  classical
  obtain ⟨w, hw⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  -- Each of `v = 1 * v` and `1 = v * w` comes from the other by column operations.
  have identity : N.rank 0 0 (1 : Matrix ρ ρ O) = Fintype.card ρ := by
    simpa using N.rank_one (ι := ρ) 1 0 0
  rw [← identity]
  apply le_antisymm
  · exact v.one_mul ▸ N.rank_mul_right_le 0 0 0 1 v .const
  · exact hw ▸ N.rank_mul_right_le 0 0 0 v w .const

/-- The dilation slope of a surjective matrix is the slope from `0` to `t` of the convex function of
`convexOn_rank_smul`. -/
theorem dilationSlope_eq_slope (hv : v.mulVec.Surjective) : N.dilationSlope t v (frames g a) =
    slope (fun s : ℝ => N.rank 0 (frames g (s • a)) v) 0 t := by
  simp [dilationSlope, slope_def_field, ← frames_smul, NNReal.smul_def, N.rank_zero_zero hv]

/-- Let `v` be a surjective matrix with `r` rows, and let its column `i` have the label with local
permutation `g i` and coordinates `a i = (ξᵢ, βᵢ)`, coefficients and shift (`frames`). Let `Qᵢ` be
the variance of the Gaussian variable that `ξᵢ` names, so `laplace (± a i) = exp (± βᵢ + Qᵢ / 2)`.
For `0 < t ≤ 1` the dilation slope lies between `r - ∑ exp (-βᵢ + Qᵢ / 2)` and
`∑ exp (βᵢ + Qᵢ / 2) - r`. The bounds do not depend on the Gaussian rank `N`. -/
theorem dilationSlope_mem_Icc (hv : v.mulVec.Surjective) (ht : t ∈ Set.Ioc 0 1) :
    N.dilationSlope t v (frames g a) ∈
      Set.Icc (Fintype.card ρ - ∑ i, laplace (-a i)) (∑ i, laplace (a i) - Fintype.card ρ) := by
  -- By convexity the slope from `0` to `t` lies between those from `0` to `-1` and to `1`.
  obtain ⟨pos, le_one⟩ := ht
  let f (s : ℝ) := N.rank 0 (frames g (s • a)) v
  have zero := N.rank_zero_zero hv
  have mono := (N.convexOn_rank_smul v g a).slope_mono (Set.mem_univ 0)
  rw [N.dilationSlope_eq_slope g a hv]
  constructor
  · calc _ ≤ Fintype.card ρ - f (-1) := by
          gcongr
          simpa [f] using N.rank_zero_le v g (-a)
      _ = slope f 0 (-1) := by simp [slope_def_field, f, zero, div_neg]
      _ ≤ slope f 0 t := mono (by simp) (by simpa using pos.ne') (by linarith [t.coe_nonneg])
  · calc slope f 0 t ≤ slope f 0 1 := mono (by simpa using pos.ne') (by simp) le_one
      _ ≤ _ := by simpa [slope_def_field, f, zero] using N.rank_zero_le v g a

/-- For a surjective matrix the dilation slopes are homogeneous in the labels, in the limit
`t → 0⁺`. -/
theorem tendsto_dilationSlope_smul_sub (hv : v.mulVec.Surjective) {c : ℝ≥0} (pos : 0 < c) :
    Tendsto (fun t => N.dilationSlope t v (c • p) - c * N.dilationSlope t v p) (𝓝[>] 0) (𝓝 0) := by
  -- The slopes tend to the right derivative of a convex function, and the first term is `c` times
  -- the slope at the scale `t c`.
  obtain ⟨y, limit⟩ : ∃ y, Tendsto (N.dilationSlope · v p) (𝓝[>] 0) (𝓝 y) := by
    obtain ⟨g, a, rfl⟩ := exists_frames p
    have deriv := (N.convexOn_rank_smul v g a).hasDerivWithinAt_rightDeriv_of_mem_interior
      (x := 0) (by simp)
    exact ⟨_, by simpa only [N.dilationSlope_eq_slope g a hv] using!
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 deriv).comp (NNReal.map_coe_nhdsGT 0).le⟩
  have small : Tendsto (· * c) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using TendstoNhdsWithinIoi.mul_const (c := 0) pos tendsto_id
  have scaled (t) : N.dilationSlope t v (c • p) = c * N.dilationSlope (t * c) v p := by
    simp only [dilationSlope, mul_smul, NNReal.coe_mul]
    field
  simpa [scaled, mul_sub] using ((limit.comp small).sub limit).const_mul (c : ℝ)

end Rate

end GaussianRank

end Gaussian

end
end

/- Original module New.Model.Gaussian.ProductFormula.Defs -/
@[expose] public section

/-!
# Ranks and log volumes at the primes: definitions

The folder `ProductFormula` is the arithmetic part of step 3 of the overview (Gaussian model). It
proves a matrix analogue of `∑ w_𝔭 ord_𝔭 a ≤ log (house a)`, the inequality that the product formula
gives for a nonzero integer `a` of a number field `K`, where `w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]`. Read
`Defs` (the structures `RankFamily` and `LocalLogVolumeFamily`), `MeanSlope` (means of slopes of
ranks are log volumes), `LocalFunctional` (Liouville's inequality of step 2, split over the primes),
`Rank` (the inequality for ranks, with a fixed error: `RankFamily.frequently_weightedLoss_le`, the
main theorem of the folder) and `InvariantMean` (a mean that removes the error).

Columns of matrices carry labels `(x, β)`, which name `X + β` for the centred Gaussian variable `X`
of the profile `x` and a real shift `β`. `LocalLogVolumeFamily` is the conclusion of the main
theorem of step 3 (`LocalLogVolumeFamily.nonempty`, in `Gaussian.Main`): some function `J` with the
rules of a log volume has local terms `Δ_𝔭` such that, on matrices `v` that are surjective over
`𝓞 K`, `Δ_𝔭 ≤ J` and Hadamard's bound `∑ w_𝔭 (J - Δ_𝔭)(v) ≤ ∑ j, log ∑ i, house (v j i)` holds for
all finite sets of primes. `J` and `Δ_𝔭` are means of slopes at `t = 0` of real-valued ranks
(`GaussianRank`). The rank `N(t)`, with row labels zero and column labels multiplied by `t`,
imitates the sum of the `t`-th powers of the singular values. A `RankFamily`, a device of the proof,
is one scale `t`, one rank `N` and ranks `N_𝔭 ≤ N` for the absolute values `exp (-t ord_𝔭)`. The
mean runs over all such families.
-/

open Real Topology NumberField IsDedekindDomain Discrete ValuedModule Tensor
open scoped House

noncomputable section

namespace Gaussian

variable {K : Type} [Field K]

variable (K) in
/-- A family of ranks: a scale `t ≥ 0`, a Gaussian rank `N` (`GaussianRank`) over `K`, and for each
prime `𝔭` a Gaussian rank `N_𝔭` over the ring of all algebraic integers. On matrices over `𝓞 K` it
lies below `N`, and at the scale `t` it sees the order at `𝔭`. The second condition is stated for
the slope `(N_𝔭(t) - #rows) / t` (`dilationSlope`), so it concerns `N_𝔭(t)` if `t > 0`. Example: for
`a ≠ 0` in `𝓞 K` and `t > 0` the `1 × 1` matrix `(a)` with labels zero has `N = 1` and
`N_𝔭 ≤ exp (-t ord_𝔭 a)`. Hadamard's bound is no field, as it holds for one matrix at a time: for a
given matrix `ProductFormula.Rank` produces a family that nearly obeys it, and
`ProductFormula.InvariantMean` averages over all families. -/
@[ext] structure RankFamily : Type 1 where
  /-- The scale `t`, at which a uniformiser counts as `exp (-t)`. -/
  scale : NNReal
  /-- The rank over `K`. -/
  rank : GaussianRank K
  /-- The rank at a prime. It is defined over all algebraic integers, as the local log volumes
  are. -/
  rankAt (𝔭 : HeightOneSpectrum (𝓞 K)) : GaussianRank (𝓞 (AlgebraicClosure K))
  /-- Members of `𝔭 ^ e` have order at least `e` (`HasOrderGE`): at the scale `t` the row `(a 1)`
  with the labels `(0, 0)`, `(0, -e)` has the same slope as its second column alone, so the column
  `a` adds nothing. For `t > 0` both have the rank `exp (-t e)`, and this bounds the rank of
  `(a)`. -/
  hasOrderGE (𝔭) (e : ℕ) : ∀ a ∈ 𝔭.asIdeal ^ e,
    ((rankAt 𝔭).dilationSlope scale).HasOrderGE (algebraMap _ _ a) e
  /-- `N_𝔭 ≤ N` on integral matrices. On the left `mapAlgebraMap` maps the entries to the ring of
  all algebraic integers. -/
  rank_le {ρ κ : Type} [Fintype ρ] [Fintype κ] (𝔭 b a) (v : Matrix ρ κ (𝓞 K)) :
    (rankAt 𝔭).rank b a (v.mapAlgebraMap _) ≤ rank.rank b a (v.mapAlgebraMap K)

open GaussianRank in
/-- The family in which all ranks first rotate the profiles, by `x ↦ a₀ x ⊕ a₁ x` with `a₀, a₁ ≥ 0`
and `a₀² + a₁² = 1`; the scale is kept. A mean over families that is invariant under these maps
gives log volumes that are invariant under rotations, as `ConvexLogVolume` demands. -/
def RankFamily.rotate (a : UnitPair) (i : RankFamily K) : RankFamily K where
  scale := i.scale
  rank := i.rank.rotate a
  rankAt 𝔭 := (i.rankAt 𝔭).rotate a
  hasOrderGE 𝔭 e x mem := by
    have order := i.hasOrderGE 𝔭 e x mem
    simp only [LogVolume.HasOrderGE, dilationSlope_rotate] at order ⊢
    convert order <;> simp [funext_iff, Prod.zero_eq_mk]
  rank_le 𝔭 _ _ := i.rank_le 𝔭 _ _

/-- Rotations of families commute. So one mean is invariant under all of them, by the fixed point
theorem of Markov and Kakutani (`ProductFormula.InvariantMean`). -/
theorem RankFamily.rotate_comm (a b) : (rotate (K := K) a).Commute (rotate b) := fun i =>
  RankFamily.ext rfl (i.rank.rotate_comm b a) (funext (i.rankAt · |>.rotate_comm b a))

namespace RankFamily

variable (K) in
/-- The filter on families of ranks (`RankFamily`) along which the scale tends to `0` from above,
not uniformly in the rank. A property holds eventually if for each rank `N` over `K` there is an
`ε > 0` such that it holds for all families with the rank `N` and a scale `0 < t < ε`. So it holds
frequently if, for some `N`, it holds for families with the rank `N` and arbitrarily small scales.
The bound may depend on `N` because the slope of each rank is homogeneous only in the limit `t → 0`
(`gaussianMeanSlope`). The log volumes are generalised limits along this filter. -/
def smallScaleFilter : Filter (RankFamily K) :=
  (Filter.curry ⊤ (𝓝[>] 0)).comap fun i => (i.rank, i.scale)

variable [NumberField K] {ρ κ : Type} [Fintype ρ] [Fintype κ] (𝔭 : HeightOneSpectrum (𝓞 K))
  (P : Finset (HeightOneSpectrum (𝓞 K))) (v : Matrix ρ κ (𝓞 K)) (p : κ → Label)

omit [NumberField K] in
/-- The local slope of an integral matrix is at most its slope over `K`. -/
theorem dilationSlope_le (i : RankFamily K) :
    (i.rankAt 𝔭).dilationSlope i.scale (v.mapAlgebraMap _) p ≤
      i.rank.dilationSlope i.scale (v.mapAlgebraMap K) p :=
  div_le_div_of_nonneg_right (sub_le_sub_right (i.rank_le ..) _) i.scale.2

/-- The weighted loss of slope at the primes of `P`, as a function of the family of ranks. The
columns of the integral matrix `v` carry labels `p` (a profile and a real shift each). A family
consists of a number `t ≥ 0`, a rank `N` over `K` and ranks `N_𝔭` at the primes; `N(t)` is the rank
of `v` after multiplying the labels by `t`. The number is `∑ 𝔭 ∈ P, w_𝔭 (N(t) - N_𝔭(t)) / t ≥ 0`,
written with differences of two quotients `dilationSlope`. Its generalised limit for `t → 0` is the
sum `∑ w_𝔭 (J - Δ 𝔭)` of the differences of the global and local log volumes
(`LocalLogVolumeFamily`). Example: for `v = (a)`, `a ≠ 0`, with the label zero and a family with
`N_𝔭 = exp (-t ord_𝔭 a)` it is `∑ w_𝔭 (1 - exp (-t ord_𝔭 a)) / t`, which is at most `log (house a)`
by the product formula. -/
def weightedLoss : RankFamily K → ℝ := ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm •
  ((fun i => i.rank.dilationSlope i.scale (v.mapAlgebraMap K) p) - fun i =>
    (i.rankAt 𝔭).dilationSlope i.scale (v.mapAlgebraMap _) p)

end RankFamily

variable (K) in
/-- **Local log volumes.** A Gaussian log volume `J = vol` (`GaussianLogVolume`) with a convex log
volume (`ConvexLogVolume`) `Δ 𝔭` over all algebraic integers for each prime, such that, on matrices
`v` that are surjective over `𝓞 K`, `Δ 𝔭 ≤ J` and `∑ w_𝔭 (J - Δ 𝔭) ≤ ∑ j, log ∑ i, house (v j i)`
for all finite sets of primes. It imitates the decomposition of a height into local heights;
`J - Δ 𝔭` is the *loss* at `𝔭`. For profiles zero the picture is
`Δ 𝔭 = max (∑ i ∈ I, βᵢ - ord_𝔭 (det v_I))` over the nonzero maximal minors `v_I`, and `J` is the
same without `ord_𝔭`.

Example: take `a ≠ 0`, a finite set `P` of primes, `R ≥ ord_𝔭 a` for `𝔭 ∈ P`, and the row `(a 1)`
with the labels `(0, 0)`, `(0, -R)`, `R ≥ 0`. Then `J = max (0, -R) = 0`, and `Δ 𝔭 ≤ -ord_𝔭 a` by
`hasOrderGE`. So the bound gives `∑ w_𝔭 ord_𝔭 a ≤ log (house a + 1)`, and powers of `a` remove the
`1`. Lattices realise `Δ 𝔭` (`ConvexLogVolume.placeModule`), with a base lattice `o` and a
uniformiser `π`. All algebraic integers act, so that `o / π o` becomes a module over the algebraic
closure of `𝔽_p` (`AdelicModel.fibre`); the construction chooses extensions of `ord_𝔭` to them
(`exists_valuedPoint_val_eq_exp_ord`). -/
structure LocalLogVolumeFamily [NumberField K] extends GaussianLogVolume K where
  /-- The convex log volume at a prime. -/
  Δ (𝔭 : HeightOneSpectrum (𝓞 K)) : ConvexLogVolume (𝓞 (AlgebraicClosure K))
  /-- For `a ∈ 𝔭 ^ e` the row `(a 1)` with the labels `(0, 0)`, `(0, -e)` has the same log volume as
  its second column alone, namely `-e`. In terms of lattices, `a o + π ^ e o` has the log volume of
  `π ^ e o`, so `a o ≤ π ^ e o`. It is not claimed that `a o = π ^ (ord_𝔭 a) o`. An `a` prime to `𝔭`
  still acts invertibly on `o / π ^ n o`, which `𝔭 ^ n` kills, and Hadamard's bound limits how much
  smaller `a o` can be, summed over the primes. -/
  hasOrderGE : ∀ 𝔭 (e : ℕ), ∀ a ∈ 𝔭.asIdeal ^ e, (Δ 𝔭).HasOrderGE (algebraMap _ _ a) e
  /-- For matrices that are surjective over `𝓞 K` and finite sets of primes, the weighted sum of the
  losses lies between zero and Hadamard's bound `∑ j, log ∑ i, house (v j i)`; the inner sum is the
  mass of the row `j`, as the house is the norm. For one prime the lower bound says `Δ 𝔭 ≤ J`. In
  `Δ 𝔭` the map `mapAlgebraMap` sends the entries to the ring of all algebraic integers. -/
  sum_loss_mem_Icc : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
    v.mulVec.Surjective → ∀ p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) ∈
      Set.Icc 0 (∑ j, log (mass (v j)))

end Gaussian


end
end

/- Original module Lib.CommAlg.IntegralExtension.Conjugate -/
@[expose] public section

/-!
# Homomorphisms that agree on invariants are conjugate

This file proves the general fact behind the conjugacy of primes in Galois extensions. Let a compact
group `G` act on a commutative ring `B` with open stabilisers. If two homomorphisms `f` and `f'`
from `B` to a domain agree on the invariants, then `f' = f ∘ g` for some `g ∈ G`
(`RingHom.exists_eq_comp_smul_of_eqOn_invariants`). Indeed the polynomial whose roots are an orbit
has invariant coefficients, so `f` and `f'` take the same values on the orbit; this gives `g` on
each finite set, and compactness gives one `g` for all of `B`. The main case is the Galois group of
an algebraic extension of fields (`AlgEquiv.isLocallyConstant_smul`). The results are used to
conjugate points and primes, and to construct inertia and Frobenius elements.

Reference: Stacks Project, tag 0BRI (Lemma 15.110.8), for finite groups and primes; Bourbaki,
Commutative Algebra, 1972, ch. V §2, for homomorphisms.
-/

open Polynomial

/-! ### Group actions -/

section

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] {x : X} {y : Y}

/-- If the stabiliser of a point is open then its orbit map is locally constant, as it factors
through the discrete space of cosets. -/
theorem MulAction.isLocallyConstant_smul [TopologicalSpace G] [ContinuousMul G]
    (isOpen : IsOpen (stabilizer G x : Set G)) : IsLocallyConstant fun g : G ↦ g • x :=
  have := QuotientGroup.discreteTopology isOpen
  (IsLocallyConstant.of_discrete (ofQuotientStabilizer G x)).comp_continuous
    QuotientGroup.continuous_mk

/-- A point has a finite orbit if and only if its stabiliser has finite index. -/
theorem MulAction.finite_orbit_iff : (orbit G x).Finite ↔ (stabilizer G x).FiniteIndex :=
  (orbitEquivQuotientStabilizer G x).finite_iff.trans Subgroup.finiteIndex_iff_finite_quotient.symm

/-- If what fixes `x` fixes `y`, and the orbit of `x` is finite, then so is the orbit of `y`. -/
theorem MulAction.finite_orbit_of_stabilizer_le (le : stabilizer G x ≤ stabilizer G y)
    (finite : (orbit G x).Finite) : (orbit G y).Finite :=
  have := finite_orbit_iff.1 finite
  finite_orbit_iff.2 (Subgroup.finiteIndex_of_le le)

/-- A finite family whose members have finite orbits has a finite orbit. -/
theorem MulAction.finite_orbit_pi {ι : Type*} [Finite ι] {x : ι → X}
    (finite : ∀ i, (orbit G (x i)).Finite) : (orbit G x).Finite :=
  (Set.Finite.pi' finite).subset (Set.range_subset_iff.2 fun g i ↦ mem_orbit (x i) g)

/-- The group permutes the conjugates of a point fixed by `H` as it permutes the cosets of `H`. -/
theorem MulAction.smul_out_smul {H : Subgroup G} (fixed : ∀ h : H, h • x = x) (g : G) (q : G ⧸ H) :
    g • q.out • x = (g • q).out • x := by
  -- The chosen representative of the coset `g • q` is `g * q.out * h` with `h ∈ H`.
  obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul H (g • q.out)
  rw [← Quotient.mk_smul_out, eq, mul_smul, show h.1 • x = x from fixed h, smul_assoc]

end

/-- The polynomial whose roots are the members of a finite orbit is invariant. -/
theorem MulAction.smul_prod_X_sub_C_orbit {G B : Type*} [Group G] [CommRing B]
    [MulSemiringAction G B] {b : B} [Fintype (orbit G b)] (g : G) :
    g • ∏ c : orbit G b, (X - C c.1) = ∏ c : orbit G b, (X - C c.1) := by
  rw [Finset.smul_prod']
  exact Fintype.prod_equiv (toPerm g) _ _ fun c ↦ by simp [smul_sub]

/-- The coefficients of the polynomial whose roots are the members of a finite orbit are invariants
of each subring that contains the orbit. -/
theorem MulAction.coeff_prod_X_sub_C_orbit_mem {G B : Type*} [Group G] [CommRing B]
    [MulSemiringAction G B] {b : B} [Fintype (orbit G b)] {S : Subring B} (subset : orbit G b ⊆ S)
    (n : ℕ) : (∏ c : orbit G b, (X - C c.1)).coeff n ∈ S ⊓ FixedPoints.subring B G := by
  have generated : ∏ c : orbit G b, (X - C c.1) ∈ lifts S.subtype :=
    prod_mem fun c _ ↦ ⟨X - C ⟨c, subset c.2⟩, by simp⟩
  exact ⟨by simpa using (lifts_iff_coeff_lifts _).1 generated n,
    fun g ↦ congr($(smul_prod_X_sub_C_orbit g).coeff n)⟩

/-- Let `b` have a finite orbit, which lies in a subring `S`. If every invariant of `S` comes from
`A`, then `b` is integral over `A`. -/
theorem MulAction.isIntegral_of_finite_orbit {G A B : Type*} [Group G] [CommRing A] [CommRing B]
    [Algebra A B] [MulSemiringAction G B] {b : B} (finite : (orbit G b).Finite) {S : Subring B}
    (subset : orbit G b ⊆ S) (invariants : S ⊓ FixedPoints.subring B G ≤ (algebraMap A B).range) :
    IsIntegral A b := by
  have := finite.fintype
  let q : B[X] := ∏ c : orbit G b, (X - C c.1)
  have lifts : q ∈ lifts (algebraMap A B) :=
    (lifts_iff_coeff_lifts _).2 fun n ↦ invariants (coeff_prod_X_sub_C_orbit_mem subset n)
  obtain ⟨p, map_eq, -, monic⟩ := lifts_and_natDegree_eq_and_monic lifts (monic_prod_X_sub_C _ _)
  refine ⟨p, monic, ?_⟩
  rw [← eval_map, map_eq, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨b, mem_orbit_self b⟩) (by simp)

/-- If all orbits are finite, then `B` is integral over its invariants `A`. -/
theorem Algebra.IsInvariant.isIntegral_of_finite_orbit {A B : Type*} (G : Type*) [Group G]
    [CommRing A] [CommRing B] [Algebra A B] [MulSemiringAction G B] [IsInvariant A B G]
    (finite : ∀ b : B, (MulAction.orbit G b).Finite) : Algebra.IsIntegral A B :=
  ⟨fun b ↦ MulAction.isIntegral_of_finite_orbit (finite b) (S := ⊤) le_top
    fun a fixed ↦ isInvariant a fixed.2⟩

/-- An element of a domain `B` that is algebraic over a subring `A` has a finite orbit under every
group that acts by `A`-automorphisms, because the group permutes the roots of its equation. -/
theorem IsAlgebraic.finite_orbit {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.IsTorsionFree A B] (G : Type*) [Group G] [MulSemiringAction G B]
    [SMulCommClass G A B] {y : B} (hy : IsAlgebraic A y) : (MulAction.orbit G y).Finite :=
  have ⟨p, root⟩ := hy
  (p.rootSet_finite B).subset <| Set.range_subset_iff.2 fun g ↦
    smul_mem_rootSet g (mem_rootSet.2 root)

/-- An algebraic extension is algebraic over the invariants of a group of automorphisms. -/
instance {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (G : Subgroup Gal(L/K)) : Algebra.IsIntegral (FixedPoints.subfield G L) L :=
  inferInstanceAs (Algebra.IsIntegral (IntermediateField.fixedField G) L)

/-- Let `A` be integrally closed in a field `K`, and let a group act on an extension `L` of `K` with
the invariants `K`. Then the invariants in the integral closure of `A` are the members of `A`. -/
theorem Algebra.IsInvariant.integralClosure {G A L : Type*} (K : Type*) [CommRing A] [Field K]
    [Field L] [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsIntegrallyClosedIn A K] [Group G] [MulSemiringAction G L] [SMulCommClass G A L]
    [IsInvariant K L G] : IsInvariant A (integralClosure A L) G where
  isInvariant := fun ⟨c, integral⟩ fixed ↦ by
    obtain ⟨t, rfl⟩ := isInvariant (A := K) c (congr($(fixed ·).1))
    obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 integral)
    exact ⟨a, Subtype.ext (IsScalarTower.algebraMap_apply A K L a)⟩

/-- If the orbit maps on `L` are locally constant, so are those on the integral closure of `A`. -/
theorem integralClosure.isLocallyConstant_smul {G A L : Type*} [CommRing A] [CommRing L]
    [Algebra A L] [Group G] [MulSemiringAction G L] [SMulCommClass G A L] [TopologicalSpace G]
    (locallyConstant : ∀ b : L, IsLocallyConstant fun g : G ↦ g • b) (c : integralClosure A L) :
    IsLocallyConstant fun g : G ↦ g • c :=
  .desc _ Subtype.val (locallyConstant c) Subtype.val_injective

namespace RingHom

variable {G B L : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [CommRing L] [IsDomain L]
  {f f' : B →+* L}

omit [IsDomain L] in
/-- Homomorphisms that agree on the invariants agree on the invariant polynomials. -/
theorem map_eq_of_forall_smul_eq (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) {q : B[X]}
    (fixed : ∀ g : G, g • q = q) : q.map f' = q.map f := by
  ext n
  simpa using agree (q.coeff n) fun g ↦ congr(($(fixed g)).coeff n)

/-- If two homomorphisms `f` and `f'` to a domain agree on the invariants, and `b` has a finite
orbit, then `f' b = f (g • b)` for some `g`. -/
theorem exists_apply_eq_apply_smul (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) {b : B}
    (finite : (MulAction.orbit G b).Finite) : ∃ g : G, f' b = f (g • b) := by
  -- The polynomial whose roots are the conjugates of `b` has invariant coefficients.
  have := finite.fintype
  let q : B[X] := ∏ c : MulAction.orbit G b, (X - C c.1)
  have isRoot_iff (χ : B →+* L) (x : L) : (q.map χ).IsRoot x ↔ ∃ g : G, x = χ (g • b) := by
    simp [q, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero,
      MulAction.mem_orbit_iff]
  rw [← isRoot_iff, ← map_eq_of_forall_smul_eq agree MulAction.smul_prod_X_sub_C_orbit, isRoot_iff]
  exact ⟨1, by rw [one_smul]⟩

/-- Let a compact group act on `B` with locally constant orbit maps. If two homomorphisms `f` and
`f'` from `B` to a domain agree on the invariants, then `f' = f ∘ g` for some `g` in the group. -/
theorem exists_eq_comp_smul_of_eqOn_invariants [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b)
    (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) : ∃ g : G, ∀ b, f' b = f (g • b) := by
  -- The condition for each `b` is closed, so by compactness finite sets `s` of elements suffice.
  classical
  have closed (b : B) : IsClosed {g : G | f' b = f (g • b)} := ⟨locallyConstant b {c | f' b = f c}ᶜ⟩
  suffices ∀ s : Finset B, ∃ g : G, ∀ b ∈ s, f' b = f (g • b) by
    simpa using CompactSpace.iInter_nonempty closed (by simpa)
  -- The members of `s` are the coefficients of one element `q` of `B[X]`, whose orbit is finite
  -- too.
  have constant (q : B[X]) : IsLocallyConstant fun g : G ↦ g • q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simpa only [smul_add] using! hp.add hq
    | monomial n b => simpa only [smul_monomial] using! (locallyConstant b).comp (monomial n)
  intro s
  let q : B[X] := ofFn s.card (s.equivFin.symm ·)
  obtain ⟨g, same : q.map f' = (g • q).map f⟩ :=
    exists_apply_eq_apply_smul (f := mapRingHom f) (f' := mapRingHom f')
      (fun _ ↦ map_eq_of_forall_smul_eq agree) (constant q).range_finite
  refine ⟨g, fun b hb ↦ ?_⟩
  simpa [q] using congr(($same).coeff (s.equivFin ⟨b, hb⟩))

/-- The same for a finite group: if `f` and `f'` agree on the invariants, then `f' = f ∘ g` for some
`g`. -/
theorem exists_eq_comp_smul_of_finite [_root_.Finite G]
    (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) :
    ∃ g : G, ∀ b, f' b = f (g • b) :=
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exists_eq_comp_smul_of_eqOn_invariants (fun _ ↦ .of_discrete _) agree

/-- The same for a compact subgroup `H`: if `f` and `f'` agree on the invariants of `H`, then
`f' = f ∘ g` for some `g ∈ H`. -/
theorem exists_mem_eq_comp_smul [TopologicalSpace G] {H : Subgroup G}
    (compact : IsCompact (H : Set G))
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b)
    (agree : ∀ a, (∀ g ∈ H, g • a = a) → f' a = f a) : ∃ g ∈ H, ∀ b, f' b = f (g • b) := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 compact
  obtain ⟨g, eq⟩ : ∃ g : H, ∀ b, f' b = f (g • b) := exists_eq_comp_smul_of_eqOn_invariants
    (fun b ↦ (locallyConstant b).comp_continuous continuous_subtype_val)
    fun a fixed ↦ agree a (Subtype.forall.1 fixed)
  exact ⟨g, g.2, eq⟩

end RingHom

/-- Let a compact group act on `B` with locally constant orbit maps, and let `N` be a closed
subgroup that contains the inertia group of the prime `𝔮`. If `g` fixes the invariants of `N`
modulo `𝔮`, then `g ∈ N`. -/
theorem Ideal.mem_of_inertia_le {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
    [TopologicalSpace G] [CompactSpace G] (𝔮 : Ideal B) [𝔮.IsPrime]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b) {N : Subgroup G}
    (closed : IsClosed (N : Set G)) (le : 𝔮.inertia G ≤ N) {g : G}
    (close : ∀ c, (∀ h : N, h • c = c) → g • c - c ∈ 𝔮) : g ∈ N := by
  -- The reduction `f` modulo `𝔮` and `f ∘ g` differ by some `h` in the compact group `N`, so `g h`
  -- lies in the inertia group.
  let f := Quotient.mk 𝔮
  obtain ⟨h, mem, same⟩ : ∃ h ∈ N, ∀ b, f b = f (g • h • b) :=
    (f.comp (MulSemiringAction.toRingHom G B g)).exists_mem_eq_comp_smul closed.isCompact
      locallyConstant fun c fixed ↦ (Quotient.eq.2 (close c (Subtype.forall.2 fixed))).symm
  exact (mul_mem_cancel_right mem).1 (le fun b ↦ Quotient.eq.1 (by rw [mul_smul, ← same]))

/-! ### Galois extensions -/

/-- The orbit maps of the Galois group of an algebraic extension are locally constant. -/
theorem AlgEquiv.isLocallyConstant_smul (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsIntegral K Ω] (b : Ω) : IsLocallyConstant fun σ : Gal(Ω/K) ↦ σ • b :=
  MulAction.isLocallyConstant_smul (stabilizer_isOpen_of_isIntegral b)

end

/- Original module Definitions.NumberField.CMNumbers -/
@[expose] public section

/-!
# CM numbers

This file defines the field `ℚ^cm ⊆ ℂ` of CM numbers (`Complex.cmNumbers`). It contains all
roots of unity and the images of all totally real fields and CM fields
(`Theorems.mem_cmNumbers_of_isOfFinOrder`,
`Theorems.mem_cmNumbers_of_isTotallyReal_or_isCMField`). It is used to state the bound for
torsion points over `K ℚ^cm` (`Theorems.torsion_conjecture_cm`).
-/

/-- The field `ℚ^cm` of CM numbers: the complex numbers `a` with `σ (conj a) = conj (σ a)` for every
field automorphism `σ` of `ℂ`, continuous or not. It is the compositum of all CM fields, that is
`ℚ^tr(i)` with `ℚ^tr` the field of totally real algebraic numbers; it is not the field of singular
moduli. That it is no larger than the compositum is not proved here, and a bound for points over
`K ℚ^cm` does not need it. -/
def Complex.cmNumbers : IntermediateField ℚ ℂ where
  carrier := {a | ∀ σ : ℂ ≃+* ℂ, σ (star a) = star (σ a)}
  mul_mem' := by simp +contextual
  add_mem' := by simp +contextual
  inv_mem' := by simp +contextual
  algebraMap_mem' := by simp

end

/- Original module Definitions.Shimura.LieLattice -/
@[expose] public section

/-!
# Lie algebras with an integral basis

A *Lie lattice* is a Lie algebra structure on `ℤⁿ`, given by its structure constants; `𝔤_R = Rⁿ` is
its extension to a ring `R`. This file has its adjoint representation, Killing form, automorphisms
and rational subalgebras, and its *period points*, whose connected components are hermitian
symmetric domains. Shimura varieties are built on it in `Definitions.Shimura.Pure` and
`Definitions.Shimura.Mixed`; the matrix form gives their data a size.

Reference: Milne, Introduction to Shimura varieties, 2017, Thm 1.21.
-/

open Matrix

/-- Invertible integer matrices act on vectors over a field: cast the entries, and multiply. -/
instance Matrix.intAction {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] :
    DistribMulAction (GL ι ℤ) (ι → K) :=
  .compHom _ (GeneralLinearGroup.map (Int.castRingHom K))

/-- The union of the translates `γ W` of a set `W` of vectors by the elements of a group `Γ` of
integer matrices. -/
def Subgroup.translates {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (Γ : Subgroup (GL ι ℤ))
    (W : Set (ι → K)) : Set (ι → K) :=
  {y | ∃ γ ∈ Γ, ∃ x ∈ W, y = γ • x}

namespace Submodule

variable {K ι : Type*} [Field K]

/-- The base change of a subspace `V` of `K ^ ι` to a `K`-algebra `L`: the `L`-span of `V` in
`L ^ ι`. This is `L ⊗[K] V` written in coordinates. -/
def piBaseChange (L : Type*) [CommRing L] [Algebra K L] (V : Submodule K (ι → K)) :
    Submodule L (ι → L) :=
  span L ((algebraMap K L ∘ ·) '' V)

/-- The real span of a rational subspace. -/
noncomputable abbrev realSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℝ (ι → ℝ) :=
  U.piBaseChange ℝ

/-- The complex span of a rational subspace. -/
noncomputable abbrev complexSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℂ (ι → ℂ) :=
  U.piBaseChange ℂ

end Submodule

noncomputable section

/-- A Lie algebra structure on `ℤⁿ`, given by its structure constants in the standard basis `eᵢ`. It
makes `Rⁿ` a Lie algebra `𝔤_R` for every commutative ring `R`. -/
structure LieLattice (n : ℕ) where
  /-- The matrix of `ad eᵢ`: the entry `c i k j` is the coefficient of `e_k` in `⁅eᵢ, eⱼ⁆`. -/
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  /-- The bracket is antisymmetric; over `ℤ` this gives `⁅eᵢ, eᵢ⁆ = 0`. -/
  alt : ∀ i j k, c i k j = - c j k i
  /-- The Jacobi identity `[ad eᵢ, ad eⱼ] = ad [eᵢ, eⱼ]`. -/
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

namespace LieLattice

variable {n : ℕ} (L : LieLattice n)

/-- The adjoint representation of `𝔤_R`, for any commutative ring `R`: the linear map that sends
`x = ∑ xᵢ eᵢ` to the matrix `∑ xᵢ ad eᵢ` of `ad x`. So `L.ad R x *ᵥ y` is the bracket `⁅x, y⁆`. -/
def ad (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R :=
  Fintype.linearCombination R fun i ↦ (L.c i).map (↑)

/-- The Gram matrix of the Killing form `B(x, x') = tr (ad x ad x')`, with entries in `R`. -/
def killing (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

/-- The matrix `θ_y = 1 + 2 (ad y)²`. For a period point `y` it is the Cartan involution of `𝔤_ℝ` at
`y`, namely `exp (π ad y)`: it is `1` on `𝔨_y = ker (ad y)` and `-1` on `𝔭_y = [y, 𝔤_ℝ]`. For other
`y` it need not be an involution. -/
def cartanInvolution (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (2 : ℝ) • L.ad ℝ y ^ 2

/-- The Gram matrix of the Hodge form `-B(x, θ_y x')` at `y`, where `B` is the Killing form. At a
period point it is positive definite and defines the Hodge norm on `𝔤_ℝ`. -/
def hodgeForm (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(L.killing ℝ * L.cartanInvolution y)

/-- The period points: the `y ∈ 𝔤_ℝ` such that `(ad y)³ = - ad y` (that is, `ad y` is
diagonalisable over `ℂ` with eigenvalues among `0, ± i`) and the Hodge form of `y` is positive
definite. The eigenspaces form a Hodge structure of weight zero on `𝔤_ℚ`, of type
`(-1, 1), (0, 0), (1, -1)`, polarised by `-B`. If there is a period point, `𝔤_ℚ` is semisimple.
Compact factors of `𝔤_ℝ` are allowed, and `y` is zero in them; if `𝔤_ℝ` is compact semisimple or
zero, the only period point is `0`. -/
def periodPoints : Set (Fin n → ℝ) :=
  {y | L.ad ℝ y ^ 3 = - L.ad ℝ y ∧ (L.hodgeForm y).PosDef}

/-- The matrix `α` is a homomorphism of Lie algebras from `L` to `L'`, both extended to the ring
`R`. -/
def IsHom {n n' : ℕ} (L : LieLattice n) (L' : LieLattice n') {R : Type} [CommRing R]
    (α : Matrix (Fin n') (Fin n) R) : Prop :=
  ∀ x, α * L.ad R x = L'.ad R (α *ᵥ x) * α

/-- The matrix `g` is an endomorphism of the Lie algebra `𝔤_R`. -/
abbrev IsEndomorphism {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := L.IsHom L g

/-- A composite of homomorphisms of Lie algebras is a homomorphism. -/
theorem IsHom.mul {L : LieLattice n} {m k : ℕ} {L' : LieLattice m} {L'' : LieLattice k}
    {R : Type} [CommRing R] {ρ : Matrix (Fin k) (Fin m) R} {φ : Matrix (Fin m) (Fin n) R}
    (hρ : L'.IsHom L'' ρ) (hφ : L.IsHom L' φ) : L.IsHom L'' (ρ * φ) := fun x => by
  rw [Matrix.mul_assoc, hφ, ← Matrix.mul_assoc, hρ, Matrix.mul_assoc, mulVec_mulVec]

/-- The inverse of an invertible homomorphism of Lie algebras is a homomorphism. -/
theorem IsHom.of_mul_eq_one {L : LieLattice n} {R : Type} [CommRing R] {L' : LieLattice n}
    {g g' : Matrix (Fin n) (Fin n) R} (hg : L.IsHom L' g) (inv : g * g' = 1) : L'.IsHom L g' :=
  fun x => by
    -- Multiply the equation for `g' x` by `g'` on both sides.
    simpa [inv, mul_assoc, ← mul_assoc g' g, mul_eq_one_comm.1 inv] using
      congr(g' * $(hg (g' *ᵥ x)) * g').symm

/-- The group of automorphisms of the Lie algebra `𝔤_R`, as a subgroup of `GL n R`. -/
def autGroup (R : Type) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {g | L.IsEndomorphism g.1}
  mul_mem' hg hh := IsHom.mul hg hh
  one_mem' x := by simp
  inv_mem' {g} hg := IsHom.of_mul_eq_one hg g.mul_inv

/-- The rational subspace `U` is a Lie subalgebra of `𝔤_ℚ`: it is closed under the bracket. -/
def IsRationalSubalgebra (U : Submodule ℚ (Fin n → ℚ)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, L.ad ℚ x *ᵥ y ∈ U

/-- The Lie lattice has size at most `g`: its rank and the absolute values of its structure
constants are at most `g`. -/
structure SizeLE (g : ℕ) : Prop where
  /-- The rank is at most `g`. -/
  dim_le : n ≤ g
  /-- The structure constants are at most `g` in absolute value. -/
  natAbs_le : ∀ i j k, (L.c i j k).natAbs ≤ g

end LieLattice

end
end

/- Original module Lib.LinearAlgebra.Subspace.EchelonBasis -/
@[expose] public section

/-!
# Reduced echelon bases

This file constructs bases with small entries for a subspace `V` of `L ^ ι`, where `L` is a field
and `ι` is finite. A basis `e` of `V` is a reduced echelon basis with pivot columns `π` if its
entries in these columns form the identity matrix (`Submodule.EchelonBasis`); the pivots need not
be ordered. Given an absolute value or valuation `v` on `L` and nonzero numbers `x i`, there is
such a basis with `v (e s i) ≤ v (x i) / v (x (π s))`
(`Submodule.exists_echelonBasis_entry_le_weight_div`). The pivots are the columns of a largest
maximal minor in the coordinates `y i / x i`, and Cramer's rule gives the bound. So the entries
can be taken in any given valuation ring of `L`. For each point, the columns of some such basis are
equations of `V` that measure its distance from `V` (`Submodule.exists_add_eq_equation`).

The file also shows that on a finite-dimensional space a family of linear forms without common
nonzero zero includes the coordinates of a basis (`Module.Basis.exists_range_coord_subset`). Echelon
bases are used throughout the library, for example in `Lib.NumberField.Adelic.Volume`.
-/

open Module Set Submodule

/-! ### Coordinates among given functionals -/

/-- If linear forms `ℓ i` on a finite-dimensional space have no common zero but `0`, then any
independent set `s` of them can be completed among the `ℓ i` to the coordinate functions of a basis,
indexed like a given basis. -/
theorem Module.Basis.exists_range_coord_subset {K V ι κ : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] (e : Basis ι K V) {ℓ : κ → Dual K V}
    (separates : ∀ x, (∀ i, ℓ i x = 0) → x = 0) {s} (hs : LinearIndepOn K id s)
    (subset : s ⊆ range ℓ) : ∃ b : Basis ι K V, s ⊆ range b.coord ∧ range b.coord ⊆ range ℓ := by
  -- The forms span the dual space. Extend `s` to a basis `f` of it, and take the dual basis `b`.
  classical
  have := e.finiteDimensional_of_finite
  have spans : span K (range ℓ) = ⊤ :=
    span_eq_top_of_ne_zero fun x ne ↦ by simpa using mt (separates x) ne
  obtain ⟨f, hf⟩ := e.dualBasis.exists_subset_range_subset hs subset spans.ge
  let b := f.dualBasis.map (evalEquiv K V).symm
  have coord : b.coord = f := by ext; simp [b]
  exact ⟨b, by rwa [coord]⟩

/-! ### Reduced echelon bases -/

section Echelon

variable {L ι M : Type*} [Field L] [AddCommGroup M] [Module L M] (V : Submodule L (ι → L))

theorem Submodule.finrank_le_card [Fintype ι] : finrank L V ≤ Fintype.card ι := by
  simpa using V.finrank_le

/-- A reduced echelon basis of `V`: a basis whose matrix is the identity in a choice of `dim V`
pivot columns, in any order. The pivots name an affine chart of the Grassmannian that contains `V`,
and the entries are the coordinates of `V` in it. There is none if `V` has infinite dimension. -/
@[ext] structure Submodule.EchelonBasis where
  /-- The basis vectors. -/
  row : Fin (finrank L V) → ι → L
  /-- The column in which the row `s` is one and the other rows are zero. -/
  pivot : Fin (finrank L V) → ι
  /-- The rows span `V`. -/
  span_eq : span L (range row) = V
  /-- The pivot columns form the identity matrix. -/
  row_pivot : ∀ s s', row s (pivot s') = if s = s' then 1 else 0

namespace Submodule.EchelonBasis

variable {V} (E : V.EchelonBasis)

/-- A subspace contains `V` if and only if it contains the rows. -/
theorem le_iff {W : Submodule L (ι → L)} : V ≤ W ↔ ∀ s, E.row s ∈ W := by
  simpa only [E.span_eq, range_subset_iff] using! span_le (s := range E.row) (p := W)

theorem mem (s) : E.row s ∈ V := E.le_iff.1 le_rfl s

theorem sum_smul_mem (c : _ → L) : ∑ s, c s • E.row s ∈ V := V.sum_smul_mem _ fun s _ ↦ E.mem s

/-- The coordinates of a vector of `V` in the basis are its entries in the pivot columns. -/
theorem eq_sum (v) (hv : v ∈ V) : v = ∑ s, v (E.pivot s) • E.row s := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun L).1 (E.span_eq.ge hv)
  simp [E.row_pivot]

/-- A vector of `V` that vanishes in the pivot columns is zero. -/
theorem eq_zero_of_pivot {v : ι → L} (hv : v ∈ V) (zero : ∀ s, v (E.pivot s) = 0) : v = 0 :=
  (E.eq_sum v hv).trans (by simp [zero])

theorem linearIndependent : LinearIndependent L E.row :=
  Fintype.linearIndependent_iff.2 fun c hc s ↦ by simpa [E.row_pivot] using congrFun hc (E.pivot s)

/-- Let `f i` be vectors such that the vector `φ (f i)` lies in `V` for every linear form `φ`. Then
`f` has the expansion of the vectors of `V` in an echelon basis. -/
theorem eq_sum_smul {f : ι → M} (mem : ∀ φ : Dual L M, φ ∘ f ∈ V) (i : ι) :
    f i = ∑ s, E.row s i • f (E.pivot s) :=
  eval_apply_injective L <| LinearMap.ext fun φ ↦ by
    simpa [mul_comm] using congrFun (E.eq_sum _ (mem φ)) i

end Submodule.EchelonBasis

/-- Every subspace of finite dimension of `L ^ ι` has a reduced echelon basis. -/
theorem Submodule.nonempty_echelonBasis [FiniteDimensional L V] : Nonempty V.EchelonBasis := by
  -- The pivots are the columns of a nonzero maximal minor of any basis.
  let b := finBasis L V
  obtain ⟨π, ne : (Matrix.of (b · : _ → ι → L)).maximalMinor π ≠ 0⟩ :=
    linearIndependent_iff_exists_det_ne_zero.1 (b.linearIndependent.map' _ V.ker_subtype)
  obtain ⟨e, pivot, -⟩ := b.exists_echelon_of_maximalMinor_ne_zero V.subtype ne fun _ ↦ rfl
  exact ⟨(e ·), π, (span_range_subtype_eq_top_iff V fun s ↦ (e s).2).1 e.span_eq, pivot⟩

section Small

variable [Finite ι] {F Γ : Type*} [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ]
  [ZeroLEOneClass Γ] [FunLike F L Γ] [MonoidWithZeroHomClass F L Γ] (v : F)

/-- **Small echelon bases.** Let `v` be an absolute value or a valuation on `L`, and weigh the
coordinates by the sizes of nonzero numbers `x i`. Every subspace of `L ^ ι` has a reduced echelon
basis with rows `e s` and pivot columns `π s` such that `v (e s i) ≤ v (x i) / v (x (π s))`. -/
theorem Submodule.exists_echelonBasis_entry_le_weight_div {x : ι → L} (pos : ∀ i, 0 < v (x i)) :
    ∃ E : V.EchelonBasis, ∀ s i, v (E.row s i) ≤ v (x i) / v (x (E.pivot s)) := by
  -- Take a small echelon basis `b` in the coordinates `y i / x i`, and divide `b s` by `x (π s)`.
  have ne (i) : x i ≠ 0 := (map_ne_zero v).1 (pos i).ne'
  let φ : V →ₗ[L] ι → L := .mulLeft L x⁻¹ ∘ₗ V.subtype
  have injective : Function.Injective φ := fun _ _ eq ↦ by
    ext i
    simpa [φ, ne] using congrFun eq i
  obtain ⟨b, π, small : ∀ s i, v ((x i)⁻¹ * (b s).1 i) ≤ 1,
      pivot : ∀ s t, (x (π t))⁻¹ * (b s).1 (π t) = _⟩ :=
    (finBasis L V).exists_echelon_le_one v injective
  let e := b.isUnitSMul fun s ↦ (ne (π s)).isUnit.inv
  have entry (s i) : (e s).1 i = (x (π s))⁻¹ * (b s).1 i := by simp [e, b.isUnitSMul_apply]
  have span_eq := (span_range_subtype_eq_top_iff V fun s ↦ (e s).2).1 e.span_eq
  refine ⟨⟨(e ·), π, span_eq, fun s t ↦ ?_⟩, fun s i ↦ ?_⟩
  · by_cases same : s = t <;> simpa [entry, ne, same] using pivot s t
  · simpa [entry, div_eq_inv_mul, inv_mul_le_one₀, pos] using small s i

/-- **Auerbach's lemma for a family of vectors.** Let `v` be an absolute value or a valuation on
`L`. A finite family `a` has an independent subfamily `a (p j)` of which each `a i` is a combination
with coefficients `c j i` of size `v (c j i) ≤ 1`. -/
theorem Module.exists_linearIndependent_coeff_le_one (a : ι → M) :
    ∃ (m : ℕ) (c : Fin m → ι → L) (p : Fin m → ι),
      LinearIndependent L (a ∘ p) ∧ ∀ i, (∀ j, v (c j i) ≤ 1) ∧ a i = ∑ j, c j i • a (p j) := by
  -- View the `a i` as the columns of a matrix. Its row space consists of the vectors `φ (a i)`, for
  -- linear forms `φ`. In echelon form the pivot columns are a basis and the entries are
  -- coordinates.
  let row : Dual L M →ₗ[L] ι → L := .pi fun i ↦ Dual.eval L M (a i)
  obtain ⟨E, small⟩ :=
    row.range.exists_echelonBasis_entry_le_weight_div v (x := 1) (by simp)
  choose φ row_eq using E.mem
  have dual (j l) : φ j (a (E.pivot l)) = if j = l then 1 else 0 :=
    (congrFun (row_eq j) _).trans (E.row_pivot j l)
  have independent : LinearIndependent L (a ∘ E.pivot) :=
    .of_pairwise_dual_eq_zero_one _ φ (fun _ _ ne ↦ by simp [dual, ne]) (by simp [dual])
  exact ⟨_, E.row, E.pivot, independent,
    fun i ↦ ⟨by simpa using (small · i), E.eq_sum_smul (fun φ ↦ ⟨φ, rfl⟩) i⟩⟩

end Small

/-- Every subspace of `L ^ ι` has a reduced echelon basis with entries in a given valuation ring
`O`. -/
theorem ValuationSubring.exists_echelonBasis_integral (O : ValuationSubring L) [Finite ι] :
    ∃ E : V.EchelonBasis, ∀ s i, E.row s i ∈ O := by
  simpa [O.valuation_le_one_iff] using
    V.exists_echelonBasis_entry_le_weight_div O.valuation (x := 1) (by simp)

open Matrix in
/-- For every subspace `V` of `L ^ ι`, some projection `Q` along `V` has its entries in a given
valuation ring `O`. It is Gaussian elimination by an integral echelon basis of `V`. -/
theorem ValuationSubring.exists_integral_projection_along (O : ValuationSubring L) [Fintype ι] :
    ∃ Q : Matrix ι ι L, (∀ i j, Q i j ∈ O) ∧ (∀ x, x - Q *ᵥ x ∈ V) ∧ ∀ x ∈ V, Q *ᵥ x = 0 := by
  classical
  obtain ⟨E, integral⟩ := O.exists_echelonBasis_integral V
  let Q := 1 - ∑ s, vecMulVec (E.row s) (Pi.single (E.pivot s) 1)
  have value (x) : Q *ᵥ x = x - ∑ s, x (E.pivot s) • E.row s := by
    simp [Q, sub_mulVec, sum_mulVec, vecMulVec_mulVec]
  have entries : Q ∈ O.toSubring.matrix := sub_mem (Subring.one_mem _) <| sum_mem fun s _ i j ↦
    O.mul_mem _ _ (integral s i) (by simp [Pi.single_apply, ite_mem])
  refine ⟨Q, entries, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [value, sub_sub_cancel]
    exact E.sum_smul_mem _
  · rw [value, ← E.eq_sum x hx, sub_self]

/-! ### All echelon bases of a subspace -/

namespace Submodule

variable {V}

/-- Two echelon bases of `V` with the same pivot columns are equal. -/
theorem EchelonBasis.pivot_injective : Function.Injective (pivot (V := V)) := by
  intro E E' same
  -- Expand the rows of `E'` in the basis `E`.
  exact EchelonBasis.ext
    (funext fun a ↦ by simpa [same, E'.row_pivot] using (E.eq_sum _ (E'.mem a)).symm) same

noncomputable instance [Fintype ι] : Fintype (EchelonBasis V) :=
  .ofInjective _ EchelonBasis.pivot_injective

/-- The column `l` of an echelon basis gives the equation `x l - ∑ b, row b l * x (pivot b) = 0` of
`V`. These are its coefficients, for the coordinate `l` (at `none`) and the pivots. -/
def EchelonBasis.equation (E : EchelonBasis V) (l : ι) : Option (Fin (finrank L V)) → L :=
  (·.elim 1 (-E.row · l))

theorem EchelonBasis.equation_dotProduct (E : EchelonBasis V) (l : ι) {x : ι → L} (hx : x ∈ V) :
    E.equation l ⬝ᵥ x ∘ (·.elim l E.pivot) = 0 := by
  simpa [equation, dotProduct, add_neg_eq_zero, mul_comm] using
    congrFun (E.eq_sum x hx) l

variable (V)

/-- **Integral equations measure the distance from a subspace.** For an absolute value `v` and a
point `ξ`, some echelon basis of `V` has equations with coefficients of size at most `1` whose
values at `ξ` are the entries of a translate of `ξ` by `V`. -/
theorem exists_add_eq_equation [Finite ι] (v : AbsoluteValue L ℝ) (ξ : ι → L) :
    ∃ E : EchelonBasis V, (∀ l o, v (E.equation l o) ≤ 1) ∧
      ∃ ζ ∈ V, ∀ l, (ξ + ζ) l = E.equation l ⬝ᵥ ξ ∘ (·.elim l E.pivot) := by
  -- Clear the entries of `ξ` at the pivots of a basis with entries of size at most `1`.
  obtain ⟨E, small⟩ : ∃ E : EchelonBasis V, ∀ b l, v (E.row b l) ≤ 1 := by
    simpa using V.exists_echelonBasis_entry_le_weight_div v (x := 1) (by simp)
  let η := ∑ b, ξ (E.pivot b) • E.row b
  refine ⟨E, fun l ↦ ?_, -η, neg_mem (E.sum_smul_mem _), fun l ↦ ?_⟩
  · -- The coefficients are `1` and the `-E.row b l`.
    rintro (_ | b) <;> simp [EchelonBasis.equation, small]
  · -- Both sides are `ξ l - ∑ b, E.row b l * ξ (E.pivot b)`.
    simp [η, EchelonBasis.equation, dotProduct, mul_comm]

/-- The point of affine space that lists the entries of all echelon bases of `V`: the entry `i` of
the row `a` of the basis `b`. It gives `V` in all charts of the Grassmannian at once, for use
where each absolute value needs its own small basis. For the line through `(p, q, r)` in `L³`, with
`p q r ≠ 0`, the bases are `(1, q / p, r / p)`, `(p / q, 1, r / q)` and `(p / r, q / r, 1)`. -/
def echelonPoint : EchelonBasis V × Fin (finrank L V) × ι → L := fun (b, a, i) ↦ b.row a i

end Submodule

end Echelon

end

/- Original module Lib.LinearAlgebra.BaseChange.Basic -/
@[expose] public section

/-!
# Extension of scalars for subspaces of `K ^ ι`

This file treats extension of scalars in coordinates, without tensor products. For a commutative
algebra `L` over a field `K` and a subspace `V` of `K ^ ι`, the base change `V.piBaseChange L` is
the `L`-span of `V` in `L ^ ι`. The *components* of a vector `w ∈ L ^ ι` are the vectors
`φ ∘ w ∈ K ^ ι` for the `K`-linear forms `φ` on `L`; for `ℂ` over `ℝ`, the real and imaginary parts
are examples.

For finite `ι`, a vector lies in the base change of `V` if and only if all its components lie in `V`
(`mem_piBaseChange_iff_forall_comp_mem`), as one sees in a reduced echelon basis. Hence base change
commutes with intersections, preimages and kernels. Conversely, a subspace over a field `L` is
spanned by its points over `K` if it is stable under a family of automorphisms with fixed field `K`,
or of derivations with field of constants `K` (`le_of_stable_of_forall_algebraMap_comp_mem`). The
real and complex spans of rational subspaces (`realSpan`, `complexSpan`) are used throughout the Lie
theory.
-/

open Matrix Module

variable {K L ι κ : Type*} [Field K]

/-! ### Components -/

section Components

variable [CommRing L] [Algebra K L] [Fintype ι]

/-- For a matrix `A` over `K` and a `K`-linear form `φ` on `L`, the component `φ ∘ (A w)` is
`A (φ ∘ w)`. -/
theorem Matrix.comp_map_mulVec (A : Matrix κ ι K) (φ : L →ₗ[K] K) (w : ι → L) :
    φ ∘ (A.map (algebraMap K L) *ᵥ w) = A *ᵥ φ ∘ w := by
  simp [funext_iff, mulVec, dotProduct, ← Algebra.smul_def]

/-- Let `f : R → S` be a ring homomorphism. A matrix over `S` that takes vectors with entries in the
image of `f` to such vectors has its entries there: its columns are the images of the unit
vectors. -/
theorem Matrix.exists_map_eq_of_mulVec_comp {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {A : Matrix κ ι S} (maps : ∀ a, ∃ c, f ∘ c = A *ᵥ f ∘ a) :
    ∃ B : Matrix κ ι R, B.map f = A := by
  classical
  choose column eq using fun j ↦ maps (Pi.single j 1)
  exact ⟨(of column)ᵀ, ext fun i j ↦ by
    simpa [mulVec, dotProduct, Pi.single_apply, apply_ite f] using congrFun (eq j) i⟩

end Components

/-- A ring homomorphism `f`, applied to the coordinates of vectors, as a semilinear map. -/
def RingHom.compLeftₛₗ {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (κ : Type*) :
    (κ → R) →ₛₗ[f] κ → S :=
  { f.toAddMonoidHom.compLeft κ with map_smul' c x := funext fun i ↦ map_mul f c (x i) }

namespace Submodule

/-- If `x` lies in the span of `s`, then its image under a ring homomorphism, applied to the
coordinates, lies in the span of the image of `s`. -/
theorem comp_mem_span_image {R S κ : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {s : Set (κ → R)} {x : κ → R} (hx : x ∈ span R s) : f ∘ x ∈ span S ((f ∘ ·) '' s) :=
  image_span_subset_span (f.compLeftₛₗ κ) s ⟨x, hx, rfl⟩

/-! ### The span over a commutative algebra -/

section CommRing

variable [CommRing L] [Algebra K L] {V W : Submodule K (ι → K)} {w : ι → L} {A B : Matrix κ ι K}

/-- A submodule over `L` contains the base change of `V` if and only if it contains the image of
`V`. -/
theorem piBaseChange_le {W : Submodule L (ι → L)} :
    V.piBaseChange L ≤ W ↔ ∀ v ∈ V, algebraMap K L ∘ v ∈ W :=
  span_le.trans Set.image_subset_iff

/-- Base change is left adjoint to taking the points over `K`. So it is monotone and commutes with
sums. -/
theorem gc_piBaseChange : GaloisConnection (piBaseChange L : Submodule K (ι → K) → _)
    fun W ↦ (W.restrictScalars K).comap ((Algebra.linearMap K L).compLeft ι) :=
  fun _ _ ↦ piBaseChange_le

theorem piBaseChange_mono (le : V ≤ W) : V.piBaseChange L ≤ W.piBaseChange L :=
  gc_piBaseChange.monotone_l le

@[simp] theorem piBaseChange_bot : (⊥ : Submodule K (ι → K)).piBaseChange L = ⊥ :=
  gc_piBaseChange.l_bot

theorem piBaseChange_sup : (V ⊔ W).piBaseChange L = V.piBaseChange L ⊔ W.piBaseChange L :=
  gc_piBaseChange.l_sup

/-- Base change commutes with spans. -/
theorem piBaseChange_span (S : Set (ι → K)) :
    (span K S).piBaseChange L = span L ((algebraMap K L ∘ ·) '' S) :=
  le_antisymm (piBaseChange_le.2 fun _ ↦ comp_mem_span_image _)
    (span_mono (Set.image_mono subset_span))

/-- Base change is transitive. -/
theorem piBaseChange_piBaseChange {F : Type*} [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] (V : Submodule K (ι → K)) :
    (V.piBaseChange F).piBaseChange L = V.piBaseChange L := by
  rw [piBaseChange.eq_1 F, piBaseChange_span, Set.image_image]
  simp [piBaseChange, Function.comp_def, ← IsScalarTower.algebraMap_apply]

variable (L V A) in
/-- Base change commutes with taking the image under a matrix over `K`. -/
theorem piBaseChange_map [Fintype ι] :
    (V.map A.mulVecLin).piBaseChange L =
      (V.piBaseChange L).map (A.map (algebraMap K L)).mulVecLin := by
  simp only [piBaseChange, map_span, map_coe, Set.image_image, mulVecLin_apply]
  congr 2 with v i
  exact (algebraMap K L).map_mulVec A v i

/-- A matrix that maps `V` into `W` still does so after base change. -/
theorem map_mulVec_mem_piBaseChange [Fintype ι] {W : Submodule K (κ → K)}
    (mapsTo : ∀ v ∈ V, A *ᵥ v ∈ W) (hw : w ∈ V.piBaseChange L) :
    A.map (algebraMap K L) *ᵥ w ∈ W.piBaseChange L :=
  piBaseChange_mono (map_le_iff_le_comap.2 mapsTo)
    ((V.piBaseChange_map L A).ge (mem_map_of_mem hw))

/-- Matrices that agree on a subspace agree on its base change. -/
theorem map_mulVec_eq_of_mem_piBaseChange [Fintype ι] (eq : ∀ v ∈ V, A *ᵥ v = B *ᵥ v)
    (hw : w ∈ V.piBaseChange L) : A.map (algebraMap K L) *ᵥ w = B.map (algebraMap K L) *ᵥ w := by
  simpa [Matrix.map_sub, sub_mulVec, sub_eq_zero] using
    map_mulVec_mem_piBaseChange (A := A - B) (W := ⊥) (by simpa [sub_mulVec, sub_eq_zero]) hw

/-- The components of a vector in the base change of `V` lie in `V`. -/
theorem comp_mem_of_mem_piBaseChange (hw : w ∈ V.piBaseChange L) (φ : L →ₗ[K] K) : φ ∘ w ∈ V := by
  obtain ⟨s, hs, c, rfl⟩ := (mem_span_image_iff_exists_fun L).1 hw
  convert V.sum_mem (t := .univ) fun (v : s) _ ↦ V.smul_mem (φ (c v)) (hs v.2)
  ext i
  simp [mul_comm (c _), mul_comm (φ _), ← Algebra.smul_def]

/-- A vector over `K` lies in the base change of `V` to a nonzero algebra if and only if it lies in
`V`. -/
theorem algebraMap_comp_mem_piBaseChange_iff [Nontrivial L] {v : ι → K} :
    algebraMap K L ∘ v ∈ V.piBaseChange L ↔ v ∈ V := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ subset_span ⟨v, hv, rfl⟩⟩
  obtain ⟨φ, one⟩ := Projective.exists_dual_eq_one K (one_ne_zero' L)
  simpa [Function.comp_def, Algebra.algebraMap_eq_smul_one, one] using
    comp_mem_of_mem_piBaseChange hv φ

/-- An inclusion of subspaces holds if and only if it holds after base change to a nonzero
algebra. -/
theorem piBaseChange_le_piBaseChange_iff [Nontrivial L] :
    V.piBaseChange L ≤ W.piBaseChange L ↔ V ≤ W := by
  simp only [piBaseChange_le, algebraMap_comp_mem_piBaseChange_iff]
  rfl

section Finite

variable [Finite ι]

/-- A vector lies in the base change of `V` if and only if all its components lie in `V`. -/
theorem mem_piBaseChange_iff_forall_comp_mem :
    w ∈ V.piBaseChange L ↔ ∀ φ : L →ₗ[K] K, φ ∘ w ∈ V := by
  refine ⟨comp_mem_of_mem_piBaseChange, fun components ↦ ?_⟩
  -- Expand the components in a reduced echelon basis. The coefficients are their pivot entries.
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  have expansion : w = ∑ s, w (E.pivot s) • algebraMap K L ∘ E.row s :=
    funext fun i ↦ by simpa [Algebra.smul_def, mul_comm] using E.eq_sum_smul components i
  rw [expansion]
  exact sum_smul_mem _ _ fun s _ ↦ subset_span ⟨_, E.mem s, rfl⟩

@[simp] theorem piBaseChange_top : (⊤ : Submodule K (ι → K)).piBaseChange L = ⊤ := by
  ext w
  simp [mem_piBaseChange_iff_forall_comp_mem]

/-- Base change commutes with the intersection of two subspaces. -/
theorem piBaseChange_inf :
    (V ⊓ W).piBaseChange L = V.piBaseChange L ⊓ W.piBaseChange L := by
  ext w
  simp only [mem_inf, mem_piBaseChange_iff_forall_comp_mem, forall_and]

/-- If `V` and `W` meet in zero and `w` lies in the base change of `V + W`, then the coset of the
base change of `V` through `w` meets the base change of `W` in exactly one point. -/
theorem existsUnique_sub_mem_piBaseChange (disjoint : Disjoint V W)
    (hw : w ∈ (V ⊔ W).piBaseChange L) : ∃! z, z - w ∈ V.piBaseChange L ∧ z ∈ W.piBaseChange L := by
  obtain ⟨v, hv, z, hz, rfl⟩ := mem_sup.1 (piBaseChange_sup.le hw)
  refine ⟨z, ⟨by simpa using hv, hz⟩, fun z' ⟨in_V, in_W⟩ ↦ ?_⟩
  have mem : z' - z ∈ (V ⊓ W).piBaseChange L := piBaseChange_inf.ge
    ⟨by simpa [sub_add_eq_sub_sub_swap] using add_mem in_V hv, sub_mem in_W hz⟩
  simpa [disjoint.eq_bot, sub_eq_zero] using mem

/-- Base change commutes with arbitrary intersections. -/
theorem piBaseChange_iInf {α : Sort*} (V : α → Submodule K (ι → K)) :
    (⨅ a, V a).piBaseChange L = ⨅ a, (V a).piBaseChange L := by
  ext w
  simp only [mem_iInf, mem_piBaseChange_iff_forall_comp_mem]
  exact forall_comm

/-- Membership in the base change of an intersection of subspaces. -/
theorem mem_piBaseChange_sInf {S : Set (Submodule K (ι → K))} :
    w ∈ (sInf S).piBaseChange L ↔ ∀ V ∈ S, w ∈ V.piBaseChange L := by
  simp only [sInf_eq_iInf, piBaseChange_iInf, mem_iInf]

end Finite

variable [Fintype ι]

/-- Preimages commute with base change. -/
theorem mem_piBaseChange_comap_iff [Finite κ] {W : Submodule K (κ → K)} :
    w ∈ (W.comap A.mulVecLin).piBaseChange L ↔ A.map (algebraMap K L) *ᵥ w ∈ W.piBaseChange L := by
  simp [mem_piBaseChange_iff_forall_comp_mem, A.comp_map_mulVec]

variable (L A) in
/-- The base change of the kernel of a matrix over `K` is its kernel over `L`. -/
theorem piBaseChange_ker :
    A.mulVecLin.ker.piBaseChange L = (A.map (algebraMap K L)).mulVecLin.ker := by
  ext w
  simp only [mem_piBaseChange_iff_forall_comp_mem, LinearMap.mem_ker, mulVecLin_apply,
    ← comp_map_mulVec, funext_iff]
  exact forall_comm.trans (forall_congr' fun _ ↦ forall_dual_apply_eq_zero_iff K _)

variable (L A) in
/-- The base change of the image of a matrix over `K` is its image over `L`. -/
theorem piBaseChange_range :
    A.mulVecLin.range.piBaseChange L = (A.map (algebraMap K L)).mulVecLin.range := by
  rw [← map_top, piBaseChange_map, piBaseChange_top, map_top]

/-- Orthogonal complements commute with base change. -/
theorem _root_.Matrix.perp_piBaseChange [DecidableEq ι] (G : Matrix ι ι K) :
    (G.map (algebraMap K L)).perp (V.piBaseChange L) = (G.perp V).piBaseChange L := by
  -- Let the columns of `B` span `V`. The complement is the kernel of `Bᵀ G`, over `K` and over `L`.
  obtain ⟨B, rfl⟩ := exists_range_mulVecLin_eq V
  have kernel : G.perp B.mulVecLin.range = (Bᵀ * G).mulVecLin.ker := ext fun _ ↦ mem_perp_range
  ext a
  rw [kernel, piBaseChange_ker, piBaseChange_range, mem_perp_range, Matrix.map_mul]
  rfl

/-- A vector over `L` lies in the base change of `V` if and only if it satisfies every linear
equation over `K` that holds on `V`. -/
theorem mem_piBaseChange_iff_forall_sum_smul_eq_zero : w ∈ V.piBaseChange L ↔
    ∀ lam : ι → K, (∀ v ∈ V, ∑ i, lam i * v i = 0) → ∑ i, lam i • w i = 0 := by
  -- `V` is the orthogonal complement of its orthogonal complement.
  classical
  conv_lhs => rw [← perp_perp isUnit_one isSymm_one V, ← perp_piBaseChange, piBaseChange]
  simp [mem_perp_span, mem_perp (U := V), dotProduct, Algebra.smul_def, mul_comm]

end CommRing

/-! ### The span over a field -/

section Field

variable [Field L] [Algebra K L]

/-- Base change to an extension field preserves the dimension. -/
theorem finrank_piBaseChange [Finite ι] (V : Submodule K (ι → K)) :
    finrank L (V.piBaseChange L) = finrank K V := by
  -- A basis of `V` stays linearly independent over `L`.
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  conv_lhs => rw [← E.span_eq, piBaseChange_span, ← Set.range_comp', finrank_span_eq_card
    (linearIndependent_algebraMap_comp_iff.2 E.linearIndependent), Fintype.card_fin]

/-- **Descent.** Let `D a` be additive operators on `L` such that only elements `c` of `K` satisfy
`D a c = D a 1 * c` for all `a`; for automorphisms this equation says that `c` is fixed, and for
derivations that `c` is constant. A subspace `V` stable under all `D a` is spanned by its points
over `K`: it lies in every subspace `W` that contains those points. -/
theorem le_of_stable_of_forall_algebraMap_comp_mem {α : Type*} [Finite ι] (D : α → L →+ L)
    (constants : ∀ c, (∀ a, D a c = D a 1 * c) → c ∈ Set.range (algebraMap K L))
    {V W : Submodule L (ι → L)} (stable : ∀ a, ∀ v ∈ V, D a ∘ v ∈ V)
    (rational : ∀ c, algebraMap K L ∘ c ∈ V → algebraMap K L ∘ c ∈ W) : V ≤ W := by
  -- For a row `e` of a reduced echelon basis, `D ∘ e` and `D 1 • e` agree at the pivots.
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  choose c hc using fun s i ↦ constants (E.row s i) fun a ↦ by
    have eigen : D a ∘ E.row s = D a 1 • E.row s := by
      simpa [E.row_pivot, apply_ite (D a)] using E.eq_sum _ (stable a _ (E.mem s))
    exact congrFun eigen i
  exact E.le_iff.2 fun s ↦ by simpa [Function.comp_def, hc, E.mem] using rational (c s)

end Field

/-! ### Rational subspaces -/

variable {U : Submodule ℚ (ι → ℚ)}

/-- For a homomorphism `φ : K → E` of fields of characteristic zero, `φ ∘ x` lies in the `E`-span of
a rational subspace if and only if `x` lies in its `K`-span. -/
theorem ringHom_comp_mem_piBaseChange_iff [CharZero K] {E : Type*} [Field E] [CharZero E]
    (φ : K →+* E) {x : ι → K} : φ ∘ x ∈ U.piBaseChange E ↔ x ∈ U.piBaseChange K := by
  let := φ.toAlgebra
  rw [← piBaseChange_piBaseChange (F := K)]
  exact algebraMap_comp_mem_piBaseChange_iff

/-- The complex span of a rational subspace is stable under `Aut ℂ`. -/
theorem ringEquiv_comp_mem_complexSpan {a : ι → ℂ} (ha : a ∈ U.complexSpan) (φ : ℂ ≃+* ℂ) :
    φ ∘ a ∈ U.complexSpan :=
  (ringHom_comp_mem_piBaseChange_iff φ.toRingHom).2 ha

end Submodule

end

/- Original module Lib.Field.Automorphism.Galois -/
@[expose] public section

/-!
# Galois theory of a group of automorphisms

This file extends the basic theorems of Galois theory to extensions that need not be algebraic. A
group `G`, finite or infinite, acts on a field `F` with fixed field `k`.

The degree over `k` of an intermediate field is the index of the subgroup that fixes it pointwise
(Artin's theorem, `IntermediateField.finrank_eq_index_fixingSubgroup`): the index counts the
embeddings of the field that come from `G`, and Artin's lemma on linear independence bounds the
degree by their number. The lemma is a case of descent for linear independence
(`LinearIndependent.of_forall_relation_stable`). In characteristic zero an open subgroup of
`Gal(F/k)` in the Krull topology consists of all automorphisms that fix its fixed field
(`IntermediateField.fixingSubgroup_fixedField_of_isOpen`). This is used for the automorphisms of `ℂ`
(`Lib.Field.Automorphism.Complex`) and for Galois groups of number fields.

Reference: Artin, *Galois Theory*, 1942, Theorems 14 and 16 (for finite groups); Lang, *Algebra*,
3rd ed., ch. VI.
-/

open IntermediateField Module MulAction Polynomial

/-! ### Normal extensions -/

/-- Two embeddings of a normal extension `E / k` in a field that agree on `k` differ by an
automorphism of `E` over `k`. -/
theorem Normal.exists_algEquiv_comp_eq (k : Type*) {E L : Type*} [Field k] [Field E] [Field L]
    [Algebra k E] [Normal k E] (ι ι' : E →+* L)
    (agree : ι'.comp (algebraMap k E) = ι.comp (algebraMap k E)) :
    ∃ τ : E ≃ₐ[k] E, ∀ x, ι (τ x) = ι' x := by
  algebraize [ι, ι.comp (algebraMap k E)]
  let φ : E →ₐ[k] L := ⟨ι', RingHom.congr_fun agree⟩
  exact ⟨φ.restrictNormal' E, φ.restrictNormal_commutes E⟩

/-! ### Descent of linear independence -/

/-- Let `D a` be additive operators on `L` such that only elements `c` of `K` satisfy
`D a c = D a 1 * c` for all `a`, for instance automorphisms with fixed field `K` or derivations with
field of constants `K`. If the `D a` take linear relations over `L` among the vectors `u i` to
relations, and `u` is linearly independent over `K`, then it is linearly independent over `L`. -/
theorem LinearIndependent.of_forall_relation_stable {K L M α ι : Type*} [Field K] [Field L]
    [Algebra K L] [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M] (D : α → L →+ L)
    (constants : ∀ c, (∀ a, D a c = D a 1 * c) → c ∈ Set.range (algebraMap K L)) {u : ι → M}
    (stable : ∀ a (s : Finset ι) (v : s → L), ∑ i, v i • u i = 0 → ∑ i, D a (v i) • u i = 0)
    (hu : LinearIndependent K u) : LinearIndependent L u := by
  -- The space of relations among the `u i`, `i ∈ s`, is spanned by relations over `K`, which are
  -- zero.
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ ?_
  have le_bot : (Fintype.linearCombination L fun i : s ↦ u i).ker ≤ ⊥ :=
    Submodule.le_of_stable_of_forall_algebraMap_comp_mem D constants (stable · s) fun v hv ↦ by
      have relation : ∑ i, v i • u i = 0 := by simpa [Fintype.linearCombination_apply] using hv
      simp [funext_iff, Fintype.linearIndependent_iff.1
        (hu.comp _ Subtype.val_injective) v relation]
  exact Fintype.linearIndependent_iff.2 fun v hv ↦ congrFun (le_bot hv)

/-! ### Artin's theorem -/

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

section Artin

variable {G ι : Type*} [Group G] [MulSemiringAction G F]

instance : Algebra.IsInvariant (FixedPoints.subfield G F) F G :=
  ⟨fun x fixed ↦ ⟨⟨x, fixed⟩, rfl⟩⟩

variable [Algebra.IsInvariant k F G]

/-- **Artin's lemma** for vectors: if a family `a` of vectors over `F` is linearly independent over
the fixed field `k`, then the functions `g ↦ g • a i` on `G` are linearly independent over `F`. -/
theorem FixedPoints.linearIndependent_smul_pi {μ : Type*} {a : ι → μ → F}
    (independent : LinearIndependent k a) :
    LinearIndependent F fun i (p : G × μ) ↦ p.1 • a i p.2 := by
  -- They are independent over `k`, by their values at `1`.
  have over_k : LinearIndependent k fun i (p : G × μ) ↦ p.1 • a i p.2 :=
    .of_comp (LinearMap.funLeft k F (Prod.mk 1)) (by simpa [Function.comp_def, LinearMap.funLeft])
  refine over_k.of_forall_relation_stable (DistribSMul.toAddMonoidHom F : G → F →+ F)
    (fun c fixed ↦ Algebra.IsInvariant.isInvariant c (by simpa using fixed))
    fun h s v relation ↦ funext fun p ↦ ?_
  -- Apply `h` to the value of a relation at `h⁻¹ g`.
  simpa [Finset.smul_sum, smul_smul] using congr(h • $relation (h⁻¹ * p.1, p.2))

/-- **Artin's lemma**: if a family `a` in `F` is linearly independent over the fixed field `k`, then
the functions `g ↦ g • a i` on `G` are linearly independent over `F`. -/
theorem FixedPoints.linearIndependent_smul {a : ι → F} (independent : LinearIndependent k a) :
    LinearIndependent F fun i (g : G) ↦ g • a i :=
  .of_comp (.funLeft F F Prod.fst)
    (linearIndependent_smul_pi (a := fun i (_ : Unit) ↦ a i) (.of_comp (.proj ()) independent))

namespace IntermediateField

variable [SMulCommClass G k F]

variable (G) in
/-- **Artin's theorem**: the degree of an intermediate field over the fixed field `k` of `G` is the
index of the subgroup of `G` that fixes it pointwise. If one is infinite, so is the other, and both
sides are then `0`. -/
theorem finrank_eq_index_fixingSubgroup (E : IntermediateField k F) :
    finrank k E = (_root_.fixingSubgroup G (E : Set F)).index := by
  -- The index is the size of the orbit `O` of the inclusion, which consists of embeddings of `E`.
  -- There are at most `[E : k]` of them, and by Artin's lemma there are at least as many.
  let O := orbit G ((↑) : E → F)
  have stabilizer_eq : _root_.fixingSubgroup G (E : Set F) = stabilizer G ((↑) : E → F) :=
    Subgroup.ext fun _ ↦ funext_iff.symm
  have embeddings : O ⊆ Set.range ((↑) : (E →ₐ[k] F) → _) :=
    Set.range_subset_iff.2 fun g ↦ ⟨(MulSemiringAction.toAlgHom k F g).comp E.val, rfl⟩
  rw [stabilizer_eq, index_stabilizer]
  obtain finite | infinite := O.finite_or_infinite
  · have := finite.fintype
    -- Independent elements of `E` give independent functions on `O`.
    have artin : Module.rank k E ≤ O.ncard := rank_le fun s independent ↦ by
      have functions : LinearIndependent F fun (a : s) (φ : O) ↦ φ.1 a :=
        .of_comp (LinearMap.funLeft F F (Set.rangeFactorization _))
          (FixedPoints.linearIndependent_smul (LinearIndependent.algebraMap_comp_iff.2 independent))
      simpa using functions.fintype_card_le_finrank
    have : Module.Finite k E := rank_lt_aleph0_iff.1 (artin.trans_lt Cardinal.natCast_lt_aleph0)
    refine (finrank_le_of_rank_le artin).antisymm ?_
    grw [Set.ncard_le_ncard embeddings, Set.ncard_range_of_injective DFunLike.coe_injective,
      card_algHom_le_finrank]
  · rw [infinite.ncard]
    exact finrank_of_not_finite fun _ ↦ infinite ((Set.finite_range _).subset embeddings)

/-- The degree over the fixed field `k` of `G` of the fixed field of a subgroup divides its
index. -/
theorem finrank_fixedPoints_dvd_index (H : Subgroup G) :
    finrank k (FixedPoints.intermediateField H : IntermediateField k F) ∣ H.index := by
  rw [finrank_eq_index_fixingSubgroup G]
  exact Subgroup.index_dvd_of_le fun h mem x ↦ x.2 ⟨h, mem⟩

/-- The degree over the fixed field `k` of `G` of the fixed field of a subgroup of finite index is
at most the index. -/
theorem finrank_fixedPoints_le_index (H : Subgroup G) [H.FiniteIndex] :
    finrank k (FixedPoints.intermediateField H : IntermediateField k F) ≤ H.index :=
  Nat.le_of_dvd H.index_ne_zero_of_finite.bot_lt (finrank_fixedPoints_dvd_index H)

/-- The fixed field of a subgroup of finite index in `G` is a finite extension of `k`, the fixed
field of `G`. -/
instance finiteDimensional_fixedPoints (H : Subgroup G) [H.FiniteIndex] :
    FiniteDimensional k (FixedPoints.intermediateField H : IntermediateField k F) :=
  .of_finrank_pos <|
    Nat.pos_of_dvd_of_pos (finrank_fixedPoints_dvd_index H) H.index_ne_zero_of_finite.bot_lt

variable (k G) in
/-- The degree over the fixed field `k` of `G` of the field generated by a family `x` is the size of
the `G`-orbit of `x`. Both sides are `0` when they are infinite. -/
theorem finrank_adjoin_eq_ncard_orbit (x : ι → F) :
    finrank k (adjoin k (Set.range x)) = (orbit G x).ncard := by
  rw [finrank_eq_index_fixingSubgroup G, ← index_stabilizer]
  congr 1
  ext g
  simp [_root_.mem_fixingSubgroup_iff, forall_mem_adjoin_smul_eq_self_iff, funext_iff]

variable (k) in
/-- Let `k` be the fixed field of `G`. If all `G`-conjugates of a family `x` lie in a finite set
`S`, then `k(x)` is a finite extension of `k` of degree at most `#S`. -/
theorem finrank_adjoin_le_card_of_forall_smul_mem {x : ι → F} {S : Finset (ι → F)}
    (mem : ∀ g : G, g • x ∈ S) :
    FiniteDimensional k (adjoin k (Set.range x)) ∧ finrank k (adjoin k (Set.range x)) ≤ S.card := by
  have subset : orbit G x ⊆ S := Set.range_subset_iff.2 mem
  refine ⟨.of_finrank_pos ?_, ?_⟩ <;> rw [finrank_adjoin_eq_ncard_orbit k G]
  · exact (Set.ncard_pos (S.finite_toSet.subset subset)).2 (nonempty_orbit x)
  · simpa using Set.ncard_le_ncard subset

end IntermediateField

end Artin

/-! ### The Galois correspondence -/

/-- If `k` is the fixed field of `Gal(F/k)`, open subgroups have finite index, as they contain the
group that fixes some finite extension. -/
theorem AlgEquiv.finiteIndex_of_isOpen [Algebra.IsInvariant k F Gal(F/k)] {H : Subgroup Gal(F/k)}
    (isOpen : IsOpen (H : Set Gal(F/k))) : H.FiniteIndex := by
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff k F _).1 (isOpen.mem_nhds H.one_mem)
  have : E.fixingSubgroup.FiniteIndex :=
    ⟨(finrank_pos.trans_eq (E.finrank_eq_index_fixingSubgroup Gal(F/k))).ne'⟩
  exact Subgroup.finiteIndex_of_le le

/-- **Galois correspondence**, the half for open subgroups: in any field extension `F / k` of
characteristic zero, a subgroup `H` of `Gal(F/k)` that is open in the Krull topology is the group
of all automorphisms that fix the fixed field of `H` pointwise. -/
theorem IntermediateField.fixingSubgroup_fixedField_of_isOpen [CharZero k] {H : Subgroup Gal(F/k)}
    (isOpen : IsOpen (H : Set Gal(F/k))) : (fixedField H).fixingSubgroup = H := by
  -- `H` contains the group that fixes a finite extension `k(a)`.
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff k F _).1 (isOpen.mem_nhds H.one_mem)
  obtain ⟨a, generates : k⟮a⟯ = ⊤⟩ := Field.exists_primitive_element k E
  have integral : IsIntegral k a.1 := isIntegral_iff.1 (.of_finite k a)
  rw [← lift_top k E, ← generates, lift_adjoin_simple] at le
  -- If `σ` fixes the invariants of `H`, it agrees at `a` with some `h ∈ H`. So `h⁻¹ σ ∈ H`.
  refine ((le_fixedField_iff_le_fixingSubgroup _ _).1 le_rfl).antisymm' fun σ hσ ↦ ?_
  obtain ⟨h, eq : σ a = h.1 a⟩ := RingHom.exists_apply_eq_apply_smul (f := .id F) (f' := σ)
    (fun c fixed ↦ hσ ⟨c, fixed⟩) (integral.isAlgebraic.finite_orbit H)
  have fixes : ∀ x ∈ k⟮a.1⟯, (h.1⁻¹ * σ) • x = x :=
    (forall_mem_adjoin_smul_eq_self_iff k _).2 (by simpa using h.1.symm_apply_eq.2 eq)
  have quotient_mem : h.1⁻¹ * σ ∈ H := le fun x ↦ fixes x x.2
  simpa using H.mul_mem h.2 quotient_mem

end

/- Original module Lib.Field.Adjoin -/
@[expose] public section

/-!
# Generators of a field extension

This file draws the consequences of knowing a set of generators of a field extension. Throughout,
`K / k` is a field extension and `S` a subset of `K`; that `K = k(S)` is written `adjoin k S = ⊤`.

If `K = k(S)`, then `K` is the field of fractions of every subalgebra that contains `S`
(`Subalgebra.isFractionRing_of_adjoin_eq_top`), and `K` is algebraic over a subalgebra as soon as
the elements of `S` are (`Subalgebra.isAlgebraic_of_adjoin_eq_top`). If `k[S]` is integrally
closed, it contains the elements of `k(S)` that are integral over it
(`IsIntegrallyClosed.mem_adjoin_of_isIntegral`). For an embedding `j` of `K`
in a field that contains `F`, the compositum `F(j K)` is generated over `F` by `j S`
(`IntermediateField.adjoin_range_comp_of_adjoin_eq_top`). A compositum of `m` fields of degree at
most `n` has degree at most `n ^ m` (`IntermediateField.finrank_iSup_le_pow`), and in characteristic
zero a finite extension has a primitive element that is a linear form in given generators
(`IntermediateField.exists_primitive_element_coeff_le_finrank`). These lemmas are used for
transcendence bases (`Lib.Field.Transcendence.Basis`), function fields (`Lib.Curve.FunctionField`)
and the degrees of splitting fields.
-/

open IntermediateField Set

/-! ### Generators and towers -/

/-- In a tower of fields `L / E / k`, an intermediate field `C` of `L / E` gives a tower
`L / C / k`: the map `k → L` is the composite of `k → C` and the inclusion of `C`. -/
instance IntermediateField.isScalarTower_of_isScalarTower {k E L : Type*} [Field k] [Field E]
    [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    (C : IntermediateField E L) : IsScalarTower k C L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- A homomorphism of algebras with values in the image of an injective one factors through it. -/
theorem AlgHom.exists_comp_eq_of_forall_mem_range {R A B C : Type*} [CommRing R] [Ring A] [Ring B]
    [Ring C] [Algebra R A] [Algebra R B] [Algebra R C] {j : B →ₐ[R] C}
    (injective : Function.Injective j) (f : A →ₐ[R] C) (mem : ∀ a, f a ∈ j.range) :
    ∃ g : A →ₐ[R] B, ∀ a, j (g a) = f a :=
  let e := AlgEquiv.ofInjective j injective
  ⟨e.symm.toAlgHom.comp (f.codRestrict j.range mem),
    fun _ ↦ congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- A homomorphism with values in the image of an injective homomorphism factors through it. -/
theorem RingHom.exists_comp_eq_of_forall_mem_range {A B C : Type*} [Ring A] [Ring B] [Ring C]
    {j : B →+* C} (injective : Function.Injective j) (f : A →+* C) (mem : ∀ a, ∃ b, j b = f a) :
    ∃ g : A →+* B, ∀ a, j (g a) = f a :=
  have ⟨g, hg⟩ := j.toIntAlgHom.exists_comp_eq_of_forall_mem_range injective f.toIntAlgHom mem
  ⟨g, hg⟩

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A subset generates an intermediate field `E`, regarded as a field in its own right, if and only
if it generates `E` inside `K`. -/
theorem IntermediateField.adjoin_eq_top_iff_image_val {E : IntermediateField k K} {S : Set E} :
    adjoin k S = ⊤ ↔ adjoin k (Subtype.val '' S) = E := by
  rw [← lift_inj, lift_adjoin, lift_top]

variable (k) in
/-- The field `k(S)`, regarded as a field in its own right, is generated over `k` by the elements of
`S`. -/
theorem IntermediateField.adjoin_preimage_val_eq_top (S : Set K) :
    adjoin k (Subtype.val ⁻¹' S : Set (adjoin k S)) = ⊤ := by
  rw [adjoin_eq_top_iff_image_val, image_preimage_eq_of_subset (by simp)]

/-- A field with finitely many generators is a finitely generated extension. -/
theorem Algebra.EssFiniteType.of_adjoin_eq_top {S : Set K} (finite : S.Finite)
    (top : IntermediateField.adjoin k S = ⊤) : EssFiniteType k K :=
  fg_top_iff.1 (top ▸ fg_adjoin_of_finite finite)

variable (k) in
/-- The coordinates of `x`, as elements of `k(x)`, generate it. -/
theorem IntermediateField.adjoin_range_coord_eq_top {τ : Type*} (x : τ → K) :
    adjoin k (range fun i ↦
      (⟨x i, subset_adjoin k _ (mem_range_self i)⟩ : adjoin k (range x))) = ⊤ := by
  rw [adjoin_eq_top_iff_image_val, ← range_comp]
  rfl

variable (k) in
/-- The field `k(s)` is generated over `k` by `s`, regarded as an element of `k(s)`. -/
theorem IntermediateField.adjoin_gen_eq_top (s : K) : k⟮AdjoinSimple.gen k s⟯ = ⊤ := by
  simp [adjoin_eq_top_iff_image_val]

/-- A basis of a field extension generates it. -/
theorem Module.Basis.adjoin_range_eq_top {ι : Type*} (b : Basis ι k K) : adjoin k (range b) = ⊤ :=
  top_unique fun a _ ↦ algebra_adjoin_le_adjoin k _ (Algebra.span_le_adjoin k _ (b.mem_span a))

/-- Let `K = k(s)`. A ring homomorphism on `K` that maps `k` and `s` into a subfield maps all of `K`
into that subfield. -/
theorem IntermediateField.map_mem_of_adjoin_eq_top {L : Type*} [Field L] {s : Set K}
    (top : adjoin k s = ⊤) (f : K →+* L) {S : Subfield L}
    (constants : ∀ c, f (algebraMap k K c) ∈ S) (generators : ∀ a ∈ s, f a ∈ S) (a : K) : f a ∈ S :=
  adjoin_le_subfield k s (K := S.comap f) (range_subset_iff.mpr constants) generators
    (top.ge mem_top)

/-- Two homomorphisms of fields over `k` that agree on generators of `K = k(s)` are equal. -/
theorem IntermediateField.algHom_ext_of_adjoin_eq_top {L : Type*} [Field L] [Algebra k L]
    {s : Set K} (top : adjoin k s = ⊤) {f g : K →ₐ[k] L} (agree : ∀ a ∈ s, f a = g a) : f = g :=
  AlgHom.ext <| map_mem_of_adjoin_eq_top top (.id K) (S := f.toRingHom.eqLocusField g) (by simp)
    agree

/-- An element and its inverse generate the same field. -/
theorem IntermediateField.adjoin_simple_inv (f : K) : k⟮f⁻¹⟯ = k⟮f⟯ :=
  eq_of_forall_ge_iff fun F ↦ by simp only [adjoin_simple_le_iff, inv_mem_iff]

/-- Subtracting a constant does not change the field that an element generates. -/
theorem IntermediateField.adjoin_simple_sub_algebraMap (f : K) (a : k) :
    k⟮f - algebraMap k K a⟯ = k⟮f⟯ := by
  rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]

/-- If `K` is algebraic over an intermediate field `E`, it is algebraic over every intermediate
field that contains `E`. -/
theorem IntermediateField.isAlgebraic_of_le {E F : IntermediateField k K} (le : E ≤ F)
    [Algebra.IsAlgebraic E K] : Algebra.IsAlgebraic F K :=
  ⟨fun a ↦ IsAlgebraic.tower_top_of_subalgebra_le (A := E.toSubalgebra) (B := F.toSubalgebra) le
    (Algebra.IsAlgebraic.isAlgebraic (R := E) a)⟩

/-! ### Degrees -/

section Degree

open Module

/-- The degree over `k` of an element of a finite subextension `E` is at most `[E : k]`. -/
theorem IntermediateField.natDegree_minpoly_le_finrank {E : IntermediateField k K}
    [FiniteDimensional k E] {a : K} (ha : a ∈ E) : (minpoly k a).natDegree ≤ finrank k E := by
  simpa only [minpoly_eq] using minpoly.natDegree_le (A := k) (⟨a, ha⟩ : E)

variable (k) in
/-- Finitely many algebraic numbers lie in a number field that contains a given one. -/
theorem NumberField.exists_intermediateField_subset [NumberField k] [Algebra.IsAlgebraic k K]
    {B : Set K} (finite : B.Finite) : ∃ E : IntermediateField k K, NumberField E ∧ B ⊆ E := by
  have := finite.to_subtype
  exact ⟨adjoin k B, .of_module_finite k _, subset_adjoin k B⟩

/-- The elements of an intermediate field of finite degree over `k` are algebraic over `k`. -/
theorem IntermediateField.isAlgebraic_of_finiteDimensional (E : IntermediateField k K)
    [FiniteDimensional k E] {a : K} (ha : a ∈ E) : IsAlgebraic k a :=
  (isAlgebraic_iff (x := ⟨a, ha⟩)).1 (.of_finite ..)

/-- A compositum of `m` fields of degree at most `n` has degree at most `n ^ m`. An infinite degree
counts as `0`, and then the bound is empty. -/
theorem IntermediateField.finrank_iSup_le_pow {ι : Type*} [Fintype ι]
    {F : ι → IntermediateField k K} {n : ℕ} (degree : ∀ i, finrank k (F i) ≤ n) :
    finrank k ↥(⨆ i, F i) ≤ n ^ Fintype.card ι := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact IntermediateField.finrank_bot.le
  | cons i s hi ih => grw [Finset.sup_cons, Finset.card_cons, pow_succ', finrank_sup_le, ih, degree]

/-- The normal closure of an extension of degree `d` has degree at most `d ^ d`. -/
theorem IntermediateField.finrank_normalClosure_le (L : Type*) [Field L] [Algebra k L]
    [FiniteDimensional k K] : finrank k (normalClosure k K L) ≤ finrank k K ^ finrank k K := by
  -- It is the compositum of at most `d` conjugate fields.
  have conjugate (f : K →ₐ[k] L) : finrank k f.fieldRange ≤ finrank k K :=
    f.toLinearMap.finrank_range_le
  grw [normalClosure_def, finrank_iSup_le_pow conjugate, Fintype.card_eq_nat_card,
    card_algHom_le_finrank]
  exact finrank_pos

variable (k) in
/-- Let `K / F` be Galois and `F / k` finite. A family of `n` elements whose range is stable under
`Gal(K/F)` generates over `k` an extension of degree at most `[F : k] n ^ n`. -/
theorem IntermediateField.finrank_adjoin_range_le_mul_pow_self {F ι : Type*} [Field F] [Algebra F K]
    [IsGalois F K] [Algebra k F] [IsScalarTower k F K] [FiniteDimensional k F] [Fintype ι]
    {b : ι → K} (stable : ∀ (γ : Gal(K/F)) i, γ (b i) ∈ range b) :
    finrank k (adjoin k (range b)) ≤ finrank k F * Fintype.card ι ^ Fintype.card ι := by
  -- The family has at most `n ^ n` conjugates over `F`, and `k(b)` lies in `E = F(b)`.
  classical
  have mem (γ : Gal(K/F)) : γ • b ∈ Fintype.piFinset fun _ ↦ Finset.univ.image b := by
    simpa using stable γ
  obtain ⟨finite, relative_le⟩ := finrank_adjoin_le_card_of_forall_smul_mem F mem
  set E := adjoin F (range b)
  have : FiniteDimensional k (E.restrictScalars k) := .trans k F E
  calc finrank k (adjoin k (range b)) ≤ finrank k (E.restrictScalars k) :=
        finrank_le_of_le_right (adjoin_le_iff.2 (subset_adjoin F _))
    _ = finrank k F * finrank F E := (finrank_mul_finrank k F E).symm
    _ ≤ _ := by
        grw [relative_le, Fintype.card_piFinset, Finset.prod_const, Finset.card_image_le,
          Finset.card_univ]

/-- **Primitive element theorem**, with a bound. If the `x i` generate a finite extension `L / k` in
characteristic zero, then so does some `∑ c i * x i` with natural numbers `c i ≤ [L : k]`. -/
theorem IntermediateField.exists_primitive_element_coeff_le_finrank {ι : Type*} [CharZero k]
    [Fintype ι] {x : ι → K} {L : IntermediateField k K} [FiniteDimensional k L]
    (generates : adjoin k (range x) = L) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ finrank k L) ∧ k⟮∑ i, c i * x i⟯ = L := by
  -- Fix an embedding `φ` of `L`. For each other embedding `ψ`, the form
  -- `c ↦ (φ - ψ) (∑ c i * x i)` is nonzero. Avoid the zeros of these forms.
  classical
  subst generates
  set L := adjoin k (range x)
  let y (i) : L := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  let Ω := AlgebraicClosure k
  let φ : L →ₐ[k] Ω := IsAlgClosed.lift
  have few : (Finset.univ.erase φ).card ≤ finrank k L := by
    grw [Finset.card_erase_le, Finset.card_univ, AlgHom.card]
  have differ (ψ) (hψ : ψ ∈ Finset.univ.erase φ) : ∃ i, φ (y i) - ψ (y i) ≠ 0 := by
    by_contra! agree
    exact Finset.ne_of_mem_erase hψ <| adjoin_algHom_ext k fun _ ⟨i, eq⟩ ↦
      eq ▸ (sub_eq_zero.1 (agree i)).symm
  obtain ⟨c, le, avoids⟩ := Finset.exists_nat_sum_mul_ne_zero _ _ differ
  have separates (ψ : L →ₐ[k] Ω) (agree : φ (∑ i, c i * y i) = ψ (∑ i, c i * y i)) : φ = ψ := by
    by_contra ne
    exact avoids ψ (by simpa using Ne.symm ne) (by simpa [mul_sub, sub_eq_zero] using agree)
  have primitive : k⟮∑ i, c i * y i⟯ = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval k Ω
    (fun _ ↦ IsAlgClosed.splits _) _ φ).2 separates
  exact ⟨c, fun i ↦ (le i).trans few,
    by simpa [y] using adjoin_eq_top_iff_image_val.1 primitive⟩

end Degree

/-! ### Fields of fractions -/

section FractionRing

variable {O : Type*} [CommRing O] [Algebra O k] [IsFractionRing O k] [Algebra O K]
  [IsScalarTower O k K] {S : Set K}

variable (O) in
/-- Let `K = k(S)`, and let `O` be a ring with field of fractions `k` (for instance `k` itself).
Then `K` is the field of fractions of every `O`-algebra `A` embedded in `K` whose image contains
`S`. -/
theorem IsFractionRing.of_adjoin_eq_top {A : Type*} [CommRing A] [Algebra O A] [Algebra A K]
    [IsScalarTower O A K] [FaithfulSMul A K] (top : adjoin k S = ⊤)
    (subset : S ⊆ range (algebraMap A K)) : IsFractionRing A K := by
  -- The subfield `E` generated by `A` contains `O`, hence `k`, hence all of `K`.
  let E := Subfield.closure ((algebraMap A K).range : Set K)
  have base (a : O) : algebraMap O K a ∈ E :=
    Subfield.subset_closure ⟨_, (IsScalarTower.algebraMap_apply ..).symm⟩
  have constants (c : k) : algebraMap k K c ∈ E := by
    obtain ⟨a, b, -, rfl⟩ := div_surjective (A := O) c
    simpa [← IsScalarTower.algebraMap_apply] using div_mem (base a) (base b)
  have mem (z) : z ∈ E :=
    map_mem_of_adjoin_eq_top top (.id K) constants (subset.trans Subfield.subset_closure) z
  -- The elements of `E` are the quotients of elements of `A`.
  exact .of_field A K
    (by simpa [E, Subfield.mem_closure_iff, -RingHom.coe_range, eq_comm] using mem)

/-- Let `O` be a ring with field of fractions `k` (for instance `k` itself). The field `K = k(S)` is
the field of fractions of every `O`-subalgebra that contains `S`. -/
theorem Subalgebra.isFractionRing_of_adjoin_eq_top {R : Subalgebra O K} (top : adjoin k S = ⊤)
    (subset : S ⊆ R) : IsFractionRing R K :=
  .of_adjoin_eq_top O top fun a ha ↦ ⟨⟨a, subset ha⟩, rfl⟩

/-- The inclusion of `O[S]` in `k(S)`. -/
local instance : Algebra (Algebra.adjoin O S) (adjoin k S) :=
  (Subalgebra.inclusion (T := (adjoin k S).toSubalgebra.restrictScalars O)
    (Algebra.adjoin_le (subset_adjoin k S))).toAlgebra

local instance : IsScalarTower (Algebra.adjoin O S) (adjoin k S) K := .of_algebraMap_eq' rfl

/-- The field `k(S)` is a field of fractions of `O[S]`. -/
local instance : IsFractionRing (Algebra.adjoin O S) (adjoin k S) :=
  have : IsScalarTower O (Algebra.adjoin O S) (adjoin k S) := .of_algebraMap_eq' rfl
  have := FaithfulSMul.tower_bot (Algebra.adjoin O S) (adjoin k S) K
  .of_adjoin_eq_top O (adjoin_preimage_val_eq_top k S)
    fun a ha ↦ ⟨⟨a, Algebra.subset_adjoin ha⟩, rfl⟩

/-- Let `O` be a ring with field of fractions `k` (for instance `k` itself). If `O[S]` is integrally
closed, it contains the elements of `k(S)` that are integral over it. -/
theorem IsIntegrallyClosed.mem_adjoin_of_isIntegral
    (normal : IsIntegrallyClosed (Algebra.adjoin O S)) {y : K} (mem : y ∈ adjoin k S)
    (integral : IsIntegral (Algebra.adjoin O S) y) : y ∈ Algebra.adjoin O S := by
  lift y to adjoin k S using mem
  obtain ⟨a, rfl⟩ := algebraMap_eq_of_integral ((isIntegral_algebraMap_iff (x := y)).1 integral)
  exact a.2

/-- Let `O` be a ring with field of fractions `k`, and let `x` be algebraically independent over
`k`. If the polynomial ring over `O` is integrally closed, then an element of `k(x)` that is
integral over `O[x]` is a polynomial in `x` over `O`. -/
theorem AlgebraicIndependent.exists_aeval_eq_of_isIntegral {ι : Type*} {x : ι → K} {a : K}
    [IsIntegrallyClosed (MvPolynomial ι O)] (independent : AlgebraicIndependent k x)
    (integral : IsIntegral (Algebra.adjoin O (range x)) a) (mem : a ∈ adjoin k (range x)) :
    ∃ P : MvPolynomial ι O, MvPolynomial.aeval x P = a := by
  -- The ring `O[x]` is a polynomial ring, so integrally closed.
  have normal : IsIntegrallyClosed (Algebra.adjoin O (range x)) := .of_equiv
    (independent.restrictScalars (IsFractionRing.injective O k)).aevalEquiv.toRingEquiv
  exact (Algebra.adjoin_range_eq_range_aeval O x).le (normal.mem_adjoin_of_isIntegral mem integral)

variable (k) in
/-- **Finiteness of the normalisation.** Let `O` be a noetherian ring with field of fractions `k`,
and let `S` be finite. If `O[S]` is integrally closed, then its integral closure in a finite
separable extension `K` of `k(S)` is of finite type over `O`. -/
theorem Algebra.finiteType_integralClosure_adjoin [IsNoetherianRing O] [Finite S]
    [IsIntegrallyClosed (adjoin O S)] [FiniteDimensional (IntermediateField.adjoin k S) K]
    [Algebra.IsSeparable (IntermediateField.adjoin k S) K] :
    FiniteType O (integralClosure (adjoin O S) K) := by
  -- The noetherian ring `A = O[S]` has the field of fractions `k(S)`, so the closure is finite over
  -- `A`.
  let A := adjoin O S
  have := FiniteType.isNoetherianRing O A
  have := IsScalarTower.subalgebra' A K K (integralClosure A K)
  have finite : Module.Finite A (integralClosure A K) :=
    IsIntegralClosure.finite A (IntermediateField.adjoin k S) K _
  exact .trans (S := A) inferInstance finite.finiteType

open MvPolynomial in
/-- An element of `k(x)` is a quotient of polynomials in `x`, with a nonzero denominator. -/
theorem IntermediateField.exists_aeval_ne_zero_eq_div {ι : Type*} {x : ι → K} {a : K}
    (ha : a ∈ adjoin k (range x)) :
    ∃ p q : MvPolynomial ι k, aeval x q ≠ 0 ∧ a = aeval x p / aeval x q := by
  obtain ⟨p, q, eq⟩ := (mem_adjoin_range_iff k x a).1 ha
  by_cases zero : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [eq, zero]⟩
  · exact ⟨p, q, zero, eq⟩

open scoped algebraAdjoinAdjoin in
/-- Finitely many members of `k(S)` have a common denominator in `k[S]`. -/
theorem IntermediateField.exists_mul_mem_algebraAdjoin {T : Set (adjoin k S)} (finite : T.Finite) :
    ∃ θ ∈ Algebra.adjoin k S, θ ≠ 0 ∧ ∀ s ∈ T, θ * s ∈ Algebra.adjoin k S := by
  obtain ⟨⟨θ, ne⟩, cleared⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (Algebra.adjoin k S)) finite.toFinset
  refine ⟨θ, θ.2, by simpa using ne, fun s hs ↦ ?_⟩
  obtain ⟨b, eq⟩ := cleared s (finite.mem_toFinset.2 hs)
  exact mem_of_eq_of_mem congr(($eq.symm : K)) b.2

end FractionRing

/-! ### The compositum with a copy of a field -/

section Compositum

variable {F L : Type*} [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
  [IsScalarTower k F L] {j : K →ₐ[k] L}

/-- The compositum of `F` and the image of `k(S)` is generated over `F` by `j S`. -/
theorem IntermediateField.adjoin_image_adjoin (j : K →ₐ[k] L) (S : Set K) :
    adjoin F (j '' adjoin k S) = adjoin F (j '' S) := by
  rw [← coe_map, adjoin_map, adjoin_adjoin_right]

/-- The images of `S` and of its span over `k` have the same span over `F`. -/
theorem Submodule.span_image_span (j : K →ₐ[k] L) (S : Set K) :
    span F (j '' span k S) = span F (j '' S) := by
  rw [← j.coe_toLinearMap, ← map_coe, map_span, span_span_of_tower]

/-- If `S` generates `K` over `k`, then `j S` generates the compositum `F(j K)` over `F`. -/
theorem IntermediateField.adjoin_image_of_adjoin_eq_top (j : K →ₐ[k] L) {S : Set K}
    (top : adjoin k S = ⊤) : adjoin F (j '' S) = adjoin F (range j) := by
  rw [← adjoin_image_adjoin, top, coe_top, image_univ]

/-- If a family `x` generates `K` over `k`, then `j ∘ x` generates the compositum `F(j K)` over
`F`. -/
theorem IntermediateField.adjoin_range_comp_of_adjoin_eq_top {ι : Type*} (j : K →ₐ[k] L) {x : ι → K}
    (hx : adjoin k (range x) = ⊤) : adjoin F (range (j ∘ x)) = adjoin F (range j) := by
  rw [range_comp, adjoin_image_of_adjoin_eq_top j hx]

/-- The compositum of `F` and a finitely generated field is finitely generated over `F`. -/
theorem Algebra.EssFiniteType.of_adjoin_range_eq_top (fg : EssFiniteType k K)
    (top : IntermediateField.adjoin F (range j) = ⊤) : EssFiniteType F L :=
  have ⟨T, hT⟩ := fg_top k K
  .of_adjoin_eq_top (T.finite_toSet.image j) ((adjoin_image_of_adjoin_eq_top j hT).trans top)

/-- An embedding `j` of `K` restricts to an embedding `j'` into the compositum `E = F(j K)`, and the
image of `j'` generates `E` over `F`. -/
theorem IntermediateField.exists_algHom_of_adjoin_range_eq {E : IntermediateField F L}
    (hE : adjoin F (range j) = E) :
    ∃ j' : K →ₐ[k] E, adjoin F (range j') = ⊤ ∧ ∀ a, (j' a : L) = j a := by
  refine ⟨j.codRestrict (E.toSubalgebra.restrictScalars k) fun a ↦
    hE.le (subset_adjoin F _ ⟨a, rfl⟩), ?_, fun _ ↦ rfl⟩
  rw [adjoin_eq_top_iff_image_val, ← range_comp]
  exact hE

end Compositum

/-- If `K = k(S)` and `L = K(T)`, then `L = k(S ∪ T)`. -/
theorem IntermediateField.adjoin_image_union_eq_top {L : Type*} [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] {S : Set K} {T : Set L} (hS : adjoin k S = ⊤)
    (hT : adjoin K T = ⊤) : adjoin k (algebraMap K L '' S ∪ T) = ⊤ := by
  -- We have `k(S ∪ T) = k(K ∪ T)`, and already `K ∪ T` generates the field `L`.
  have base : adjoin k (algebraMap K L '' S) = adjoin k (range (algebraMap K L)) :=
    adjoin_image_of_adjoin_eq_top (IsScalarTower.toAlgHom k K L) hS
  rw [adjoin_union, base, ← adjoin_union]
  exact top_unique fun _ _ ↦ Subfield.closure_mono subset_union_right (hT.ge mem_top)

/-- If `K` generates `L` over `F`, then `F` generates `L` over `K`. -/
theorem IntermediateField.adjoin_range_algebraMap_comm {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Algebra K L] (gen : adjoin F (range (algebraMap K L)) = ⊤) :
    adjoin K (range (algebraMap F L)) = ⊤ :=
  toSubfield_injective <| by simpa [adjoin_toSubfield, union_comm] using congr($(gen).toSubfield)

/-! ### Algebraic elements -/

/-- The elements of a subring, subalgebra or subfield are algebraic over it. -/
theorem IsAlgebraic.of_mem {A σ : Type*} [CommRing A] [Nontrivial A] [SetLike σ A]
    [SubringClass σ A] {S : σ} {a : A} (ha : a ∈ S) : IsAlgebraic S a :=
  isAlgebraic_algebraMap (⟨a, ha⟩ : S)

/-- Transitivity of algebraicity: an element of a domain that is algebraic over `R[Y]` is algebraic
over a domain `F` if all elements of `R` and of `Y` are. -/
theorem IsAlgebraic.of_isAlgebraic_adjoin {R F A : Type*} [CommRing R] [CommRing F] [IsDomain F]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra F A] {a : A} {Y : Set A}
    (ha : IsAlgebraic (Algebra.adjoin R Y) a) (hR : ∀ r : R, IsAlgebraic F (algebraMap R A r))
    (hY : ∀ y ∈ Y, IsAlgebraic F y) : IsAlgebraic F a := by
  -- The elements that are algebraic over `F` form a ring `E`, which contains `R[Y]`.
  let E := Subalgebra.algebraicClosure F A
  let E' : Subalgebra R A := { E with algebraMap_mem' := hR }
  have over_E : IsAlgebraic E a := ha.tower_top_of_subalgebra_le (B := E') (Algebra.adjoin_le hY)
  exact over_E.restrictScalars F

section Field

variable {s : Set K} {a : K}

variable (k) in
/-- The generators of a field are algebraic over it. -/
theorem IntermediateField.isAlgebraic_adjoin_of_mem (ha : a ∈ s) : IsAlgebraic (adjoin k s) a :=
  .of_mem (subset_adjoin k s ha)

/-- An element that is algebraic over `k(s)` is algebraic over a domain `E` between `k` and `K` if
all elements of `s` are. -/
theorem IsAlgebraic.of_intermediateField_adjoin {E : Type*} [CommRing E] [IsDomain E] [Algebra k E]
    [Algebra E K] [IsScalarTower k E K] (ha : IsAlgebraic (adjoin k s) a)
    (hs : ∀ b ∈ s, IsAlgebraic E b) : IsAlgebraic E a :=
  (isAlgebraic_adjoin_iff.1 ha).of_isAlgebraic_adjoin
    (fun c ↦ (isAlgebraic_algebraMap c).extendScalars (algebraMap k E).injective) hs

/-- The field `K = k(s)` is algebraic over the ring `k[s]`. -/
theorem Algebra.isAlgebraic_adjoin_of_adjoin_eq_top (top : IntermediateField.adjoin k s = ⊤) :
    Algebra.IsAlgebraic (adjoin k s) K :=
  isAlgebraic_adjoin_iff_top.1 ⟨fun _ ↦ .of_mem (top.ge mem_top)⟩

/-- The field `K = k(s)` is algebraic over a subalgebra `B` if all elements of `s` are. -/
theorem Subalgebra.isAlgebraic_of_adjoin_eq_top (B : Subalgebra k K)
    (gen : IntermediateField.adjoin k s = ⊤) (alg : ∀ a ∈ s, _root_.IsAlgebraic B a) :
    Algebra.IsAlgebraic B K :=
  ⟨fun _ ↦ (IsAlgebraic.of_mem (gen.ge mem_top)).of_intermediateField_adjoin alg⟩

end Field

/-- Let `a` in a field `F` be algebraic over `L[s]`, let `B` be a nonzero algebra over an
`L`-algebra `K`, and let `χ : F → B` be a homomorphism over `L`. Then `χ a` is algebraic over every
`K`-subalgebra of `B` that contains the image of `s`. -/
theorem IsAlgebraic.algHom_of_forall_mem {L F K B : Type*} [Field L] [Field F] [Algebra L F]
    [CommRing K] [CommRing B] [Nontrivial B] [Algebra L K] [Algebra L B] [Algebra K B]
    [IsScalarTower L K B] {s : Set F} {a : F} (ha : IsAlgebraic (Algebra.adjoin L s) a)
    (χ : F →ₐ[L] B) (S : Subalgebra K B) (mem : ∀ b ∈ s, χ b ∈ S) : IsAlgebraic S (χ a) :=
  -- The map `χ` embeds `L[s]` in `S`.
  have le : Algebra.adjoin L s ≤ (S.restrictScalars L).comap χ := Algebra.adjoin_le mem
  ha.ringHom_of_comp_eq (χ.toRingHom.restrict _ S le) χ.toRingHom
    (fun _ _ eq ↦ Subtype.ext (χ.injective congr($eq))) rfl

/-- Let `S` be a domain over `K` in which `R` embeds. If `K` is algebraic over `R`, an element of
`S` that is algebraic over `K[s]` is algebraic over `R[s]`. -/
theorem IsAlgebraic.adjoin_restrictScalars (R : Type*) {K S : Type*} [CommRing R] [CommRing K]
    [CommRing S] [IsDomain S] [Algebra R K] [Algebra K S] [Algebra R S] [IsScalarTower R K S]
    [FaithfulSMul R S] [Algebra.IsAlgebraic R K] {s : Set S} {x : S}
    (hx : IsAlgebraic (Algebra.adjoin K s) x) : IsAlgebraic (Algebra.adjoin R s) x := by
  -- By transitivity it is enough that the members of `s` and of `K` are algebraic over `R[s]`.
  refine hx.of_isAlgebraic_adjoin (fun a ↦ ?_) fun _ hy ↦ .of_mem (Algebra.subset_adjoin hy)
  have over_R : IsAlgebraic R (algebraMap K S a) := (Algebra.IsAlgebraic.isAlgebraic a).algebraMap
  have := FaithfulSMul.tower_bot R (Algebra.adjoin R s) S
  exact over_R.extendScalars (FaithfulSMul.algebraMap_injective R _)

end

/- Original module Lib.Field.Transcendence.AlgebraicIndependent -/
@[expose] public section

/-!
# The exchange law for algebraically independent families

This file states the exchange law, in the form that compares sizes, and the choice of transcendence
bases for indexed families in a domain `A` over a ring `R`, where Mathlib's matroid of algebraic
independence speaks of subsets.

If `R → A` is injective, every family is algebraic over an algebraically independent subfamily
(`exists_algebraicIndependent_restrict`). If an independent family is algebraic over `R[w]`, then
`w` has an independent subfamily with the same index set (Steinitz exchange,
`AlgebraicIndependent.exists_comp_of_isAlgebraic`). Both follow from the properties of bases in that
matroid. So a generic point of affine space, scaled by an indeterminate, is generic in the cone
(`AlgebraicIndependent.X_mul_C`). Further, the transcendence degree of an uncountable algebraically
closed field over a countable subring is its cardinality, and generators of a domain over a subring
contain a transcendence basis. These facts are used for the dimension of a point, for generic points
and for automorphisms of `ℂ`.

Reference: Steinitz, Algebraische Theorie der Körper, 1910.
-/

open Cardinal Set

variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- An extension of fields is injective. The general search for this instance is slow on subfields
and on residue fields. -/
instance {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance

/-! ### Bases of a family and the exchange law -/

variable (R) in
/-- Every family in a domain that contains `R` has an algebraically independent subfamily over which
it is algebraic. -/
theorem exists_algebraicIndependent_restrict [IsDomain A] [FaithfulSMul R A] (x : ι → A) :
    ∃ T : Set ι, AlgebraicIndependent R (fun i : T ↦ x i) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin R (range fun i : T ↦ x i)) (x i) := by
  obtain ⟨t, basis⟩ := (AlgebraicIndependent.matroid R A).exists_isBasis (range x) (subset_univ _)
  obtain ⟨independent, subset, algebraic⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 basis
  obtain ⟨T, rfl, injOn⟩ := exists_image_eq_injOn_of_subset_range subset
  rw [forall_mem_range, image_eq_range] at algebraic
  exact ⟨T, (algebraicIndependent_image injOn).2 independent, algebraic⟩

namespace AlgebraicIndependent

variable [IsDomain A] {x : ι → A}

/-- **Steinitz exchange**, in the form that compares sizes. If every member of an algebraically
independent family `x` is algebraic over `R[w]`, then `w` has an algebraically independent subfamily
with the same index set as `x`. -/
theorem exists_comp_of_isAlgebraic (hx : AlgebraicIndependent R x) {w : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range w)) (x i)) :
    ∃ f : ι → κ, AlgebraicIndependent R (w ∘ f) := by
  -- A maximal independent subset `t` of `w` is a basis of the algebraic closure of `R[w]`.
  have := (faithfulSMul_iff_algebraMap_injective R A).2 hx.algebraMap_injective
  have := (algebraMap R A).domain_nontrivial
  let M := matroid R A
  obtain ⟨t, ht⟩ := M.exists_isBasis (range w) (subset_univ _)
  have indep : M.Indep (range x) := hx.to_subtype_range
  have spanned : range x ⊆ M.closure (range w) :=
    (range_subset_iff.2 alg).trans matroid_closure_eq.ge
  obtain ⟨e⟩ : Nonempty (range x ↪ t) :=
    indep.cardinalMk_le_isBasis ht.isBasis_closure_right spanned
  let g : ι ↪ t := (Equiv.ofInjective x hx.injective).toEmbedding.trans e
  choose f hf using fun i ↦ ht.subset (g i).2
  exact ⟨f, by simpa [Function.comp_def, hf] using AlgebraicIndependent.comp ht.indep g g.injective⟩

/-- If `n` algebraically independent elements are algebraic over `R[y]` for a family `y` of at most
`n` elements, then `y` is algebraically independent. -/
theorem of_isAlgebraic_of_card_le [Finite κ] (hx : AlgebraicIndependent R x) {y : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range y)) (x i)) (card : Nat.card κ ≤ Nat.card ι) :
    AlgebraicIndependent R y := by
  have := (algebraMap R A).domain_nontrivial
  obtain ⟨f, hf⟩ := hx.exists_comp_of_isAlgebraic alg
  have bijective : f.Bijective := hf.injective.of_comp.bijective_of_nat_card_le card
  exact (algebraicIndependent_equiv (.ofBijective f bijective)).1 hf

open Polynomial in
/-- If `x₁, …, xₙ` are algebraically independent, so are `X, X x₁, …, X xₙ` for an indeterminate
`X`: a generic point of affine space, scaled by `X`, is generic in the cone over that space. -/
theorem X_mul_C {n : ℕ} {x : Fin (n + 1) → A} (independent : AlgebraicIndependent R (Fin.tail x))
    (one : x 0 = 1) : AlgebraicIndependent R fun i ↦ X * C (x i) := by
  -- The indeterminate and the `x i` are independent, and they are fractions of the `X * x i`.
  let B := Algebra.adjoin R (range fun i ↦ X * C (x i))
  have mem (i) : IsAlgebraic B (X * C (x i)) := .of_mem (Algebra.subset_adjoin ⟨i, rfl⟩)
  have first : IsAlgebraic B (X : A[X]) := by simpa [one] using mem 0
  have indeterminate : AlgebraicIndependent A fun _ : Unit ↦ (X : A[X]) := by
    simpa using transcendental_X A
  exact (independent.sumElim_comp indeterminate).of_isAlgebraic_of_card_le
    (Sum.rec (fun _ ↦ first) fun i ↦ .of_mul (by simp) first (mem i.succ)) (by simp [add_comm])

end AlgebraicIndependent

/-! ### Independent families of a given length -/

/-- For every natural number `n` that is at most the transcendence degree, there are `n`
algebraically independent elements. -/
theorem Algebra.exists_algebraicIndependent_of_le_trdeg [IsDomain A] [FaithfulSMul R A] {n : ℕ}
    (le : n ≤ Algebra.trdeg R A) : ∃ x : Fin n → A, AlgebraicIndependent R x := by
  have := (algebraMap R A).domain_nontrivial
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R A
  obtain ⟨f⟩ : Nonempty (Fin n ↪ s) := by
    simpa [← Cardinal.lift_mk_le', hs.cardinalMk_eq_trdeg] using le
  exact ⟨_, hs.1.comp f f.injective⟩

/-- If any `n + 1` elements of a field `k` are algebraically dependent, then `k` has a transcendence
degree at most `n`. -/
theorem IntermediateField.trdeg_le_of_forall_not_algebraicIndependent {F K : Type*} [Field F]
    [Field K] [Algebra F K] {k : IntermediateField F K} {n : ℕ}
    (dependent : ∀ f : Fin (n + 1) → K, (∀ i, f i ∈ k) → ¬AlgebraicIndependent F f) :
    Algebra.trdeg F k ≤ n := by
  by_contra! lt
  obtain ⟨f, free⟩ := Algebra.exists_algebraicIndependent_of_le_trdeg (n := n + 1)
    (by simpa using Cardinal.add_one_le_of_lt lt)
  exact dependent _ (fun i ↦ (f i).2) (free.map' (f := k.val) Subtype.val_injective)

/-! ### Extensions of countable rings -/

variable (R A) in
/-- A domain that is algebraic over a countable one is countable. -/
theorem Algebra.IsAlgebraic.countable [IsDomain R] [IsDomain A] [Module.IsTorsionFree R A]
    [Countable R] [Algebra.IsAlgebraic R A] : Countable A :=
  countable_univ_iff.1 <| (Algebraic.countable R A).mono fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a

section AlgebraicClosure

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

instance [Countable F] : Countable (algebraicClosure F E) := Algebra.IsAlgebraic.countable F _

instance [IsAlgClosed E] : IsAlgClosed (algebraicClosure F E) := IsAlgClosure.isAlgClosed F

end AlgebraicClosure

/-- Over a countable subring, the transcendence degree of an uncountable algebraically closed field
is its cardinality. -/
theorem Algebra.trdeg_eq_cardinalMk_of_uncountable (R L : Type*) [CommRing R] [Countable R]
    [Field L] [IsAlgClosed L] [Uncountable L] [Algebra R L] [FaithfulSMul R L] :
    trdeg R L = #L := by
  have := (algebraMap R L).domain_nontrivial
  obtain ⟨s, basis⟩ := exists_isTranscendenceBasis R L
  simpa [basis.cardinalMk_eq_trdeg, eq_comm] using
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ basis mk_le_aleph0
      aleph0_lt_mk

/-- An uncountable algebraically closed field has infinite transcendence degree over a countable
subfield. -/
theorem Algebra.aleph0_le_trdeg_of_uncountable (k L : Type*) [Field k] [Countable k] [Field L]
    [IsAlgClosed L] [Algebra k L] [Uncountable L] : ℵ₀ ≤ trdeg k L :=
  aleph0_lt_mk.le.trans_eq (trdeg_eq_cardinalMk_of_uncountable k L).symm

/-! ### Transcendence bases within a family -/

section Selection

variable {k : Type*} [Field k] [IsDomain A] [Algebra k A] {x : ι → A}

variable (R x) in
/-- If a domain that contains `R` is algebraic over `R[x]`, then a subfamily of `x` is a
transcendence basis. -/
theorem exists_isTranscendenceBasis_restrict [FaithfulSMul R A]
    [Algebra.IsAlgebraic (Algebra.adjoin R (range x)) A] :
    ∃ T : Set ι, IsTranscendenceBasis R fun i : T ↦ x i := by
  obtain ⟨t, subset, basis⟩ := exists_isTranscendenceBasis_subset (R := R) (range x)
  obtain ⟨T, rfl, injOn⟩ := exists_image_eq_injOn_of_subset_range subset
  exact ⟨T, (isTranscendenceBasis_image injOn).2 basis⟩

/-- If a domain is algebraic over `k[x]`, then a subfamily of `x` with the same index set as a given
transcendence basis `z` is a transcendence basis. -/
theorem IsTranscendenceBasis.exists_comp_of_isAlgebraic {z : κ → A} (hz : IsTranscendenceBasis k z)
    (algebraic : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) A) :
    ∃ T : κ → ι, IsTranscendenceBasis k (x ∘ T) := by
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k x
  obtain ⟨e⟩ : Nonempty (κ ≃ T) := lift_mk_eq'.1 (hz.lift_cardinalMk_eq basis)
  exact ⟨fun i ↦ e i, basis.comp_equiv e⟩

/-- The transcendence degree of the ring generated by a family `x` in a domain that contains `R` is
the size of an algebraically independent subfamily. -/
theorem exists_algebraicIndependent_mk_eq_trdeg (R) {A ι : Type} [CommRing R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] (x : ι → A) :
    ∃ T : Set ι, AlgebraicIndependent R (fun i : T ↦ x i) ∧
      #T = Algebra.trdeg R (Algebra.adjoin R (range x)) := by
  -- The family `r` of the `x i` in the ring `S` generates it, so it contains a transcendence basis.
  let S := Algebra.adjoin R (range x)
  let r (i) : S := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have generate : ⊤ ≤ Algebra.adjoin R (range r) := Algebra.adjoin_adjoin_coe_preimage.ge.trans
    (Algebra.adjoin_mono fun _ ⟨a, eq⟩ ↦ ⟨a, Subtype.ext eq⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin R (range r)) S := ⟨fun _ ↦ .of_mem (generate trivial)⟩
  have := (algebraMap R A).domain_nontrivial
  have : FaithfulSMul R S := .tower_bot R S A
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict R r
  exact ⟨T, basis.1.map' (f := S.val) Subtype.val_injective, basis.cardinalMk_eq_trdeg⟩

end Selection

/-! ### Change of the field of constants -/

/-- The tower law for a ring `A` over `k` that embeds by `f` in `L`, where `k ⊆ W ⊆ L` are fields:
the transcendence degree of `A` is at most that of its image over `W` plus that of `W`. -/
theorem AlgHom.trdeg_le_trdeg_adjoin_add {k A L : Type} (W : Type) [Field k] [Field W] [Field L]
    [CommRing A] [Algebra k A] [Algebra k W] [Algebra W L] [Algebra k L] [IsScalarTower k W L]
    {f : A →ₐ[k] L} (injective : Function.Injective f) :
    Algebra.trdeg k A ≤ Algebra.trdeg W (Algebra.adjoin W (range f)) + Algebra.trdeg k W := by
  let T := (Algebra.adjoin W (range f)).restrictScalars k
  rw [add_comm, trdeg_add_eq]
  exact trdeg_le_of_injective (f.codRestrict T fun a ↦ Algebra.subset_adjoin ⟨a, rfl⟩)
    (.of_comp (f := Subtype.val) injective)

variable {k W L : Type*} [Field k] [Field W] [Field L] [Algebra k W] [Algebra k L] [Algebra W L]
  [IsScalarTower k W L]

/-- Let `k ⊆ W ⊆ L` be fields and `z` a pair of elements of `L`. Suppose that a polynomial over `k`
takes at `z` a value in `W` that is transcendental over `k`, and that one coordinate of `z` is
transcendental over `W`. Then the two coordinates are algebraically independent over `k`. -/
theorem Transcendental.algebraicIndependent_of_aeval_eq {r : W} (hr : Transcendental k r)
    {f : MvPolynomial (Fin 2) k} {z : Fin 2 → L} (eq : f.aeval z = algebraMap W L r) {l : Fin 2}
    (hz : Transcendental W (z l)) : AlgebraicIndependent k z := by
  -- The coordinate and the value are independent, and both lie in `k[z]`.
  have independent : AlgebraicIndependent k (Sum.elim ![z l] (algebraMap W L ∘ ![r])) :=
    .sumElim_comp (by simpa) (by simpa)
  have mem : ∀ i, Sum.elim ![z l] (algebraMap W L ∘ ![r]) i ∈ Algebra.adjoin k (range z) := by
    simpa [← eq, Algebra.adjoin_range_eq_range_aeval] using ⟨.X l, by simp⟩
  exact independent.of_isAlgebraic_of_card_le (fun i ↦ .of_mem (mem i)) (by simp)

/-- Let `k ⊆ W ⊆ L` be fields and `u` a family in `L` that is algebraically independent over `W`. An
element of `W` that is algebraic over `k[u]` is algebraic over `k`. -/
theorem AlgebraicIndependent.isAlgebraic_of_isAlgebraic_adjoin_range {u : ι → L}
    (hu : AlgebraicIndependent W u) {a : W}
    (algebraic : IsAlgebraic (Algebra.adjoin k (range u)) (algebraMap W L a)) :
    IsAlgebraic k a := by
  -- Otherwise `u` and `a` together are algebraically independent over `k`.
  by_contra transcendental
  have larger : AlgebraicIndependent k (Sum.elim u fun _ : Unit ↦ algebraMap W L a) :=
    .sumElim_comp (algebraicIndependent_unique_type_iff.2 transcendental) hu
  refine larger.transcendental_adjoin (s := range .inl) (i := .inr ()) (by simp) ?_
  rwa [← range_comp]

open MvPolynomial in
/-- Let `k ⊆ W ⊆ L` be fields and `u` a family in `L` that is algebraically independent over `W`.
Then `W ∩ k(u) = k`. -/
theorem AlgebraicIndependent.mem_range_of_mem_adjoin_range {u : ι → L}
    (hu : AlgebraicIndependent W u) {a : W}
    (mem : algebraMap W L a ∈ IntermediateField.adjoin k (range u)) :
    a ∈ range (algebraMap k W) := by
  -- If `a = P(u) / Q(u)`, then `P = a Q` over `W`, so `a` is a quotient of two coefficients.
  obtain ⟨P, Q, ne, eq⟩ := IntermediateField.exists_aeval_ne_zero_eq_div mem
  have same : P.map (algebraMap k W) = C a * Q.map (algebraMap k W) :=
    hu (by simp [aeval_map_algebraMap, eq, ne])
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero (ne_zero_of_map ne)
  use P.coeff d / Q.coeff d
  simpa [coeff_map, div_eq_iff, hd] using congr(($same).coeff d)

end

/- Original module Lib.Field.Automorphism.Steinitz -/
@[expose] public section

/-!
# Automorphisms of algebraically closed fields

This file constructs automorphisms of an algebraically closed field `L`.

Two homomorphisms from one ring to `L` with the same kernel differ by an automorphism of `L` if `L`
has the same transcendence degree over their images (Steinitz's theorem,
`IsAlgClosed.exists_algEquiv_apply_eq_of_trdeg_eq`). The degrees agree if the homomorphisms fix a
field over which the ring has finite transcendence degree. It follows that two elements with the
same minimal polynomial, algebraic or not, are conjugate, and that in characteristic zero an element
of `L` fixed by all automorphisms over a subfield lies in that subfield
(`IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv`). The case `L = ℂ` is taken up in
`Lib.Field.Automorphism.Complex`.

Reference: Steinitz, *Algebraische Theorie der Körper*, 1910; Lang, *Algebra*, 3rd ed., ch. VIII.
-/

open Cardinal Set
open Polynomial (aeval)

variable {L : Type*} [Field L] [IsAlgClosed L]

/-! ### Steinitz's theorem -/

variable {R : Type*} [CommRing R]

/-- Two homomorphisms with the same kernel have isomorphic images. -/
theorem AlgHom.exists_algEquiv_range_of_ker_eq {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k R] [Algebra k A] [Algebra k B] {ι : R →ₐ[k] A} {ι' : R →ₐ[k] B}
    (ker_eq : RingHom.ker ι = RingHom.ker ι') :
    ∃ e : ι.range ≃ₐ[k] ι'.range, ∀ x, e (ι.rangeRestrict x) = ι'.rangeRestrict x :=
  -- Both images are isomorphic to `R / ker ι`.
  let e := Ideal.quotientKerEquivRange ι
  let e' := (Ideal.quotientEquivAlgOfEq k ker_eq).trans (Ideal.quotientKerEquivRange ι')
  ⟨e.symm.trans e', fun x ↦ congrArg e' (e.symm_apply_apply x)⟩

namespace IsAlgClosed

/-- **Steinitz's theorem**: two homomorphisms from `R` to an algebraically closed field with the
same kernel differ by an automorphism of the field, if it has the same transcendence degree over the
two images of `R`. -/
theorem exists_algEquiv_apply_eq_of_trdeg_eq {k : Type*} [CommRing k] [Algebra k R] [Algebra k L]
    {ι ι' : R →ₐ[k] L} (ker_eq : RingHom.ker ι = RingHom.ker ι')
    (trdeg_eq : Algebra.trdeg ι.range L = Algebra.trdeg ι'.range L) :
    ∃ σ : L ≃ₐ[k] L, ∀ x, σ (ι x) = ι' x := by
  -- The two images are isomorphic, and there is a bijection between transcendence bases over them.
  obtain ⟨e, he⟩ := AlgHom.exists_algEquiv_range_of_ker_eq ker_eq
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ι.range L
  obtain ⟨B', hB'⟩ := exists_isTranscendenceBasis ι'.range L
  obtain ⟨b⟩ : Nonempty (B ≃ B') := by
    rw [← Cardinal.eq, hB.cardinalMk_eq_trdeg, hB'.cardinalMk_eq_trdeg, trdeg_eq]
  replace hB' := hB'.comp_equiv b
  -- So `L` is an algebraic closure of two isomorphic polynomial rings.
  have := isAlgClosure_of_transcendence_basis _ hB
  have := isAlgClosure_of_transcendence_basis _ hB'
  let ρ := hB.1.aevalEquiv.symm.toRingEquiv.trans <|
    (MvPolynomial.mapEquiv B e.toRingEquiv).trans hB'.1.aevalEquiv.toRingEquiv
  let σ := IsAlgClosure.equivOfEquiv L L ρ
  have value (x) : σ (ι x) = ι' x := by
    simpa [ρ, he] using! IsAlgClosure.equivOfEquiv_algebraMap L L ρ
      (algebraMap ι.range _ (ι.rangeRestrict x))
  exact ⟨.ofRingEquiv (f := σ) fun c ↦ by simpa using value (algebraMap k R c), value⟩

/-- Two homomorphisms with the same kernel, from a `k`-algebra of finite transcendence degree to an
algebraically closed field, differ by an automorphism of this field over `k`. -/
theorem exists_algEquiv_apply_eq_of_ker_eq {k : Type*} [Field k] [Algebra k R] [Algebra k L]
    (finite : Algebra.trdeg k R < ℵ₀) {ι ι' : R →ₐ[k] L} (ker_eq : RingHom.ker ι = RingHom.ker ι') :
    ∃ σ : Gal(L/k), ∀ x, σ (ι x) = ι' x := by
  -- Transcendence degrees add in the towers `k ⊆ ι R ⊆ L`, and the first ones cancel.
  obtain ⟨e, -⟩ := AlgHom.exists_algEquiv_range_of_ker_eq ker_eq
  have small : Algebra.trdeg k ι.range < ℵ₀ := lift_lt_aleph0.1 <|
    (lift_trdeg_le_of_surjective _ ι.rangeRestrict_surjective).trans_lt (lift_lt_aleph0.2 finite)
  refine exists_algEquiv_apply_eq_of_trdeg_eq ker_eq (Cardinal.eq_of_add_eq_add_left ?_ small)
  rw [trdeg_add_eq, e.trdeg_eq, trdeg_add_eq]

end IsAlgClosed

/-! ### Conjugates and fixed elements -/

variable {F : Type*} [Field F] [Algebra F L] {a b : L}

/-- Let `L` be algebraically closed and `E` an intermediate field of `L / F` that is algebraic over
`F`. Every embedding of `E` in `L` over `F` extends to an automorphism of `L`. -/
theorem IntermediateField.exists_algEquiv_extend_of_isAlgebraic {E : IntermediateField F L}
    [Algebra.IsAlgebraic F E] (ι : E →ₐ[F] L) : ∃ τ : Gal(L/F), ∀ a : E, τ a = ι a :=
  IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq (ι := E.val) (trdeg_eq_zero.trans_lt aleph0_pos)
    (Ideal.ext (by simp))

/-- Two elements of an algebraically closed field with the same minimal polynomial over `F` (which
is `0` if they are transcendental) are conjugate under an automorphism over `F`. -/
theorem IsConjRoot.exists_algEquiv_apply_eq (conj : IsConjRoot F a b) :
    ∃ σ : Gal(L/F), σ a = b := by
  have ker_eq : RingHom.ker (aeval (R := F) a) = RingHom.ker (aeval (R := F) b) := by
    rw [minpoly.ker_aeval_eq_span_minpoly, minpoly.ker_aeval_eq_span_minpoly, conj]
  obtain ⟨σ, hσ⟩ :=
    IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq trdeg_lt_aleph0_of_finiteType ker_eq
  exact ⟨σ, by simpa using hσ .X⟩

/-- Any two elements of an algebraically closed field that are transcendental over `F` are conjugate
under an automorphism over `F`. -/
theorem Transcendental.exists_algEquiv_apply_eq (ha : Transcendental F a)
    (hb : Transcendental F b) : ∃ σ : L ≃ₐ[F] L, σ a = b :=
  IsConjRoot.exists_algEquiv_apply_eq <| by
    rw [IsConjRoot, minpoly.eq_zero (ha ·.isAlgebraic), minpoly.eq_zero (hb ·.isAlgebraic)]

/-- In an algebraically closed field, a transcendental element `a` is conjugate to `a + b` for every
algebraic element `b`. -/
theorem Transcendental.exists_algEquiv_apply_eq_add (ha : Transcendental F a)
    (hb : IsAlgebraic F b) : ∃ σ : L ≃ₐ[F] L, σ a = a + b :=
  ha.exists_algEquiv_apply_eq fun sum ↦ ha (by simpa using sum.sub hb)

/-- In characteristic zero, an element of an algebraically closed field that is fixed by all
automorphisms over `F` lies in `F`. -/
theorem IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv [CharZero L]
    (fixed : ∀ φ : L ≃ₐ[F] L, φ a = a) : a ∈ range (algebraMap F L) := by
  have : CharZero F := (algebraMap F L).charZero
  -- The element is algebraic, since it is not conjugate to `a + 1`.
  have ha : IsAlgebraic F a := by
    by_contra transcendental
    obtain ⟨σ, moves⟩ : ∃ σ : Gal(L/F), σ a = a + 1 :=
      Transcendental.exists_algEquiv_apply_eq_add transcendental isAlgebraic_one
    simp [fixed] at moves
  -- Its minimal polynomial is separable, so outside `F` it would have a second conjugate.
  by_contra notMem
  obtain ⟨b, ne, conj⟩ : ∃ b, a ≠ b ∧ IsConjRoot F a b :=
    (notMem_iff_exists_ne_and_isConjRoot (minpoly.irreducible ha.isIntegral).separable
      (IsAlgClosed.splits _)).1 notMem
  obtain ⟨σ, rfl⟩ := conj.exists_algEquiv_apply_eq
  exact ne (fixed σ).symm

instance [CharZero L] : Algebra.IsInvariant F L Gal(L/F) :=
  ⟨fun _ ↦ IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv⟩

end

/- Original module Lib.Field.LinearDisjointness.RegularExtension -/
@[expose] public section

/-!
# Regular extensions

This file gives a criterion for a field extension `K / k` to be regular. In characteristic zero,
regular means that `k` is algebraically closed in `K`, which is written `IsIntegrallyClosedIn k K`.

The field `k` is algebraically closed in `K` if `k' ⊗[k] K` is a domain for an algebraically closed
field `k'` over `k` (`Algebra.TensorProduct.isIntegrallyClosedIn_of_isDomain`).
This is used for the constant fields of curves and varieties. A criterion for transcendence ends
the file.

Reference: Lang, Algebra, 3rd ed., ch. VIII, §4.
-/

open Polynomial
open scoped TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Regular extensions -/

namespace FunctionField

/-- The algebraic closure of `k` in `K` is algebraically closed in `K`. -/
instance : IsIntegrallyClosedIn (algebraicClosure k K) K :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)

end FunctionField

/-- An algebraically closed field is algebraically closed in every domain above it. -/
instance IsAlgClosed.isIntegrallyClosedIn {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [IsAlgClosed k] : IsIntegrallyClosedIn k A :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun {x} hx ↦
    minpoly.mem_range_of_degree_eq_one k x
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))⟩

/-- If `k' ⊗[k] K` is a domain for an algebraically closed extension `k'` of `k`, then `k` is
algebraically closed in `K`. -/
theorem Algebra.TensorProduct.isIntegrallyClosedIn_of_isDomain (k' : Type*) [Field k']
    [Algebra k k'] [IsAlgClosed k'] [IsDomain (k' ⊗[k] K)] : IsIntegrallyClosedIn k K := by
  -- For algebraic `a` we have `c ⊗ 1 = 1 ⊗ a`, and the two factors meet in `k`.
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap k K).injective, fun {a} ha ↦ ?_⟩
  let j : K →ₐ[k] k' ⊗[k] K := includeRight
  have integral : IsIntegral k' (j a) := (ha.map j).tower_top
  obtain ⟨c, eq : c ⊗ₜ 1 = j a⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral integral
  obtain ⟨l, constant⟩ : j a ∈ (⊥ : Subalgebra k _) :=
    (Subalgebra.LinearDisjoint.include_range k k' K).inf_eq_bot.le ⟨⟨c, eq⟩, a, rfl⟩
  exact ⟨l, j.injective ((j.commutes l).trans constant)⟩

/-! ### A criterion for transcendence -/

/-- An element is transcendental if and only if its powers are linearly independent. -/
theorem transcendental_iff_linearIndependent_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {t : A} : Transcendental R t ↔ LinearIndependent R fun n : ℕ ↦ t ^ n := by
  have powers := linearIndependent_powers_iff_aeval (Algebra.lmul R A t) 1
  simp only [← map_pow, aeval_algHom_apply] at powers
  simpa [transcendental_iff] using powers.symm

end

/- Original module Lib.Field.Transcendence.Basis -/
@[expose] public section

/-!
# Transcendence bases

This file gives criteria for a family to be a transcendence basis of a field extension `L / k`, and
the basic facts on finitely generated extensions.

Such an extension is finite over the field of a transcendence basis. Its subextensions satisfy the
ascending chain condition, since the ring `L ⊗[k] L` is noetherian, so they are finitely generated
(`Algebra.EssFiniteType.of_algHom`). A homomorphism from a domain is injective if the image of a
transcendence basis is algebraically independent
(`IsTranscendenceBasis.injective_of_algebraicIndependent_comp`), since every nonzero ideal contains
a nonzero polynomial in the basis. This is used for composita, embeddings and dimensions of points.

Reference: Lang, Algebra, 3rd ed., ch. VIII.
-/

open IntermediateField MvPolynomial Set

/-! ### Independent families and bases -/

variable {k L σ τ ι : Type*} [Field k] [Field L] [Algebra k L]

/-- A family in `L` that is algebraically independent over a domain `R` is algebraically independent
over every subfield `E` of `L` whose elements are algebraic over `R`. -/
theorem AlgebraicIndependent.of_forall_isAlgebraic {R E : Type*} [CommRing R] [IsDomain R]
    [Algebra R L] [Field E] [Algebra E L] {x : ι → L} (hx : AlgebraicIndependent R x)
    (algebraic : ∀ a, IsAlgebraic R (algebraMap E L a)) : AlgebraicIndependent E x :=
  let φ : E →+* Subalgebra.algebraicClosure R L := (algebraMap E L).codRestrict _ algebraic
  .of_ringHom_of_comp_eq φ (RingHom.id L) hx.subalgebraAlgebraicClosure φ.injective rfl

/-- An algebraically independent family `x` in an intermediate field `E` is a transcendence basis of
`E` if every element of `E` is algebraic over `k(x)`. -/
theorem IntermediateField.isTranscendenceBasis_of_isAlgebraic {E : IntermediateField k L}
    {x : σ → E} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ E, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x := by
  refine (AlgebraicIndependent.of_comp E.val independent).isTranscendenceBasis_iff_isAlgebraic.2
    ⟨fun a ↦ isAlgebraic_adjoin_iff.1 ?_⟩
  have in_L : IsAlgebraic ((adjoin k (range x)).map E.val) (a : L) := by
    rw [adjoin_map, ← range_comp]
    exact algebraic a a.2
  exact (isAlgebraic_ringHom_iff_of_comp_eq (equivMap _ E.val) E.val E.val.injective rfl).1 in_L

/-- An algebraically independent family `x` in `k(s)` is a transcendence basis of `k(s)` if every
element of `s` is algebraic over `k(x)`. -/
theorem IntermediateField.isTranscendenceBasis_of_forall_isAlgebraic {s : Set L}
    {x : σ → adjoin k s} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ s, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x :=
  isTranscendenceBasis_of_isAlgebraic independent fun _ ha ↦
    (IsAlgebraic.of_mem ha).of_intermediateField_adjoin algebraic

/-- The variables are algebraically independent in the algebraic closure of the field of rational
functions. -/
theorem MvPolynomial.algebraicIndependent_X_algebraicClosure (σ K : Type*) [Field K] :
    AlgebraicIndependent K
      (algebraMap (MvPolynomial σ K) (AlgebraicClosure (FractionRing (MvPolynomial σ K))) ∘ X) :=
  let F := FractionRing (MvPolynomial σ K)
  (algebraicIndependent_X σ K).map' (f := IsScalarTower.toAlgHom _ _ (AlgebraicClosure F))
    ((algebraMap F (AlgebraicClosure F)).injective.comp (IsFractionRing.injective _ F))

/-- Some algebraically closed extension of `K` holds indeterminates indexed by `σ`. -/
theorem exists_isAlgClosed_algebraicIndependent.{u, v} (σ : Type u) (K : Type v) [Field K] :
    ∃ (Ω : Type (max u v)) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (t : σ → Ω),
      AlgebraicIndependent K t :=
  ⟨_, _, _, inferInstance, _, MvPolynomial.algebraicIndependent_X_algebraicClosure σ K⟩

/-! ### Monomials -/

/-- A family is algebraically independent if and only if its monomials are linearly independent. -/
theorem algebraicIndependent_iff_linearIndependent_monomials {R A ι : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {x : ι → A} :
    AlgebraicIndependent R x ↔
      LinearIndependent R fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n := by
  have monomials : (fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n) =
      (aeval x).toLinearMap ∘ basisMonomials ι R := by
    ext m
    simp [aeval_monomial]
  rw [monomials]
  exact ⟨fun hx => (basisMonomials ι R).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hx),
    LinearMap.injective_of_linearIndependent (basisMonomials ι R).span_eq⟩

/-- **The tower law for independent families.** Let the family `a` be linearly independent over `k`
and lie in a subalgebra `S` over which `b` is linearly independent. Then the products `a i * b j`
are linearly independent over `k`. -/
theorem LinearIndependent.mul_of_forall_mem {A : Type*} [CommRing A] [Algebra k A] {a : σ → A}
    (ha : LinearIndependent k a) {S : Subalgebra k A} {b : ι → A} (hb : LinearIndependent S b)
    (mem : ∀ i, a i ∈ S) : LinearIndependent k fun p : σ × ι ↦ a p.1 * b p.2 := by
  lift a to σ → S using mem
  exact (linearIndependent_smul (.of_comp S.val.toLinearMap ha) hb :)

/-! ### Finitely generated extensions -/

section Tower

variable {W : Type*} [Field W] [Algebra k W] [Algebra W L] [IsScalarTower k W L]

/-- Finite generation of field extensions is transitive. -/
theorem Algebra.EssFiniteType.trans (base : EssFiniteType k W) (fibre : EssFiniteType W L) :
    EssFiniteType k L :=
  .comp k W L

/-- A finitely generated extension is finitely generated over each intermediate field. -/
theorem Algebra.EssFiniteType.tower_top (fg : EssFiniteType k L) : EssFiniteType W L :=
  .of_comp k W L

end Tower

/-- A finitely generated field is finite over the field generated by a transcendence basis. -/
theorem IsTranscendenceBasis.finiteDimensional_adjoin [Algebra.EssFiniteType k L] {z : σ → L}
    (hz : IsTranscendenceBasis k z) : FiniteDimensional (adjoin k (range z)) L :=
  have := hz.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range z)) L
  Algebra.finite_of_essFiniteType_of_isAlgebraic

open Algebra.TensorProduct in
open scoped TensorProduct in
/-- The intermediate fields of a finitely generated field extension satisfy the ascending chain
condition. -/
instance [Algebra.EssFiniteType k L] : WellFoundedGT (IntermediateField k L) := by
  -- The ring `L ⊗ L` is noetherian. Attach to `E` the ideal of the `d a = a ⊗ 1 - 1 ⊗ a` with
  -- `a ∈ E`. It suffices to show that `E ≤ F` if this holds for their ideals.
  let d := includeLeftSubRight k L
  have := Algebra.EssFiniteType.isNoetherianRing L (L ⊗[k] L)
  refine StrictMono.wellFoundedGT (f := fun E ↦ Ideal.span (d '' E))
    (strictMono_of_le_iff_le fun E F ↦ ⟨fun le ↦ Ideal.span_mono (image_mono le), fun le ↦ ?_⟩)
  -- The field `F` consists of the `a` for which `d a` vanishes in `L ⊗[F] L`, as `L` is free over
  -- it.
  let π := mapOfCompatibleSMul F k k L L
  have : Module.Free F L := .of_divisionRing F L
  have zero_iff (a) : d a ∈ RingHom.ker π ↔ a ∈ F :=
    (Algebra.IsEffective.of_faithfullyFlat F L a).trans (by simp)
  have le_iff (S) : Ideal.span (d '' S) ≤ RingHom.ker π ↔ S ⊆ F := by
    simp only [Ideal.span_le, subset_def, forall_mem_image, SetLike.mem_coe, zero_iff]
  exact (le_iff E).1 (le.trans ((le_iff F).2 subset_rfl))

/-- A field that embeds in a finitely generated extension of `k` is finitely generated. -/
theorem Algebra.EssFiniteType.of_algHom {W : Type*} [Field W] [Algebra k W]
    (fg : EssFiniteType k L) (j : W →ₐ[k] L) : EssFiniteType k W := by
  -- By the chain condition finitely many of the fields `k(j a)`, `a ∈ T`, generate all of them. So
  -- `k(T)` and `W` have the same image.
  obtain ⟨T, eq⟩ := Finset.exists_sup_eq_iSup fun a : W ↦ k⟮j a⟯
  have same : IntermediateField.adjoin k (j '' T) = .adjoin k (j '' univ) := by
    simpa only [← biSup_adjoin_simple (j '' _), iSup_image, iSup_univ, T.sup_eq_iSup] using! eq
  refine .of_adjoin_eq_top T.finite_toSet (map_injective j ?_)
  rwa [← IntermediateField.adjoin_univ, adjoin_map, adjoin_map]

/-- The lower step `W / k` of a finitely generated tower `L / W / k` is finitely generated. -/
theorem Algebra.EssFiniteType.tower_bot (fg : EssFiniteType k L) (W : Type*) [Field W] [Algebra k W]
    [Algebra W L] [IsScalarTower k W L] : EssFiniteType k W :=
  fg.of_algHom (IsScalarTower.toAlgHom k W L)

/-! ### Injectivity and base change -/

/-- A homomorphism of `K`-algebras from a domain is injective if it takes a transcendence basis to
an algebraically independent family. -/
theorem IsTranscendenceBasis.injective_of_algebraicIndependent_comp {K A B ι : Type*} [Field K]
    [CommRing A] [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B] {t : ι → A}
    (ht : IsTranscendenceBasis K t) {φ : A →ₐ[K] B} (hφ : AlgebraicIndependent K (φ ∘ t)) :
    Function.Injective φ := by
  -- It is injective on `K[t]`, over which `A` is algebraic.
  let P := Algebra.adjoin K (range t)
  algebraize [φ.toRingHom, (φ.comp P.val).toRingHom]
  have := ht.isAlgebraic
  have comp_eq : algebraMap P B ∘ ht.1.aevalEquiv = aeval (φ ∘ t) :=
    _root_.funext fun c ↦ comp_aeval_apply t φ c
  exact Algebra.IsAlgebraic.injective_tower_top A
    (.of_comp_right (comp_eq ▸ hφ) ht.1.aevalEquiv.surjective)

/-- A homomorphism of `K`-algebras from a domain of transcendence degree at most `n` is injective if
its image contains `n` algebraically independent elements. -/
theorem AlgHom.injective_of_algebraicIndependent {K A B ι : Type*} [Field K] [CommRing A]
    [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B] [Fintype ι] (φ : A →ₐ[K] B) {y : ι → B}
    (hy : AlgebraicIndependent K y) (mem : ∀ i, y i ∈ Set.range φ)
    (le : Algebra.trdeg K A ≤ Fintype.card ι) : Function.Injective φ := by
  obtain ⟨t, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 mem)
  have basis : IsTranscendenceBasis K t :=
    (hy.of_comp φ).isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using le)
  exact basis.injective_of_algebraicIndependent_comp hy

/-- Let `x` be a transcendence basis of `F / L` and `χ : F → B` a homomorphism over `L`. Every value
of `χ` is algebraic over each subalgebra `S` of `B` that contains the `χ (x i)`. -/
theorem IsTranscendenceBasis.isAlgebraic_apply {L F ι : Type*} [Field L] [Field F] [Algebra L F]
    {x : ι → F} {K B : Type*} [CommRing K] [CommRing B] [IsDomain B]
    [Algebra L K] [Algebra L B] [Algebra K B] [IsScalarTower L K B]
    (hx : IsTranscendenceBasis L x) (χ : F →ₐ[L] B) (S : Subalgebra K B) (mem : ∀ i, χ (x i) ∈ S)
    (f : F) : IsAlgebraic S (χ f) :=
  (hx.isAlgebraic.isAlgebraic f).algHom_of_forall_mem χ S (forall_mem_range.2 mem)

/-- Let `t` generate a field `E` between `k` and `L`, and let `t` and `y` together be a
transcendence basis of `L / k`. Then `t` is one of `E / k`, and `y` is one of `L / E`. -/
theorem IsTranscendenceBasis.of_sumElim {E : Type*} [Field E] [Algebra k E] [Algebra E L]
    [IsScalarTower k E L] {t : σ → E} {y : τ → L} (top : adjoin k (range t) = ⊤)
    (basis : IsTranscendenceBasis k (Sum.elim (algebraMap E L ∘ t) y)) :
    IsTranscendenceBasis k t ∧ IsTranscendenceBasis E y := by
  -- The `t` are independent, and the `y` are independent over `k[t]`, over which `E` is algebraic.
  let ι := IsScalarTower.toAlgHom k E L
  have swapped : AlgebraicIndependent k (Sum.elim y (ι ∘ t)) := by
    simpa [ι] using basis.1.comp _ (Equiv.sumComm τ σ).injective
  obtain ⟨base, fibre⟩ := AlgebraicIndependent.sumElim_iff.1 swapped
  have ht : IsTranscendenceBasis k t := (base.of_comp ι).isTranscendenceBasis_iff_isAlgebraic.2
    (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top)
  have free : AlgebraicIndependent E y := fibre.of_forall_isAlgebraic
    (ht.isAlgebraic_apply ι _ fun l ↦ Algebra.subset_adjoin ⟨l, rfl⟩)
  -- The field `L` is algebraic over `E[y]`, which contains `t` and `y`.
  have mem : ∀ l, Sum.elim (ι ∘ t) y l ∈ Algebra.adjoin E (range y) :=
    Sum.rec (fun l ↦ algebraMap_mem _ (t l)) fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩
  exact ⟨ht, free.isTranscendenceBasis_iff_isAlgebraic.2 ⟨basis.isAlgebraic_apply (.id k L) _ mem⟩⟩

/-- Let `t` and `y` together be a transcendence basis of `L / k`. Then `t` is one of `k(t) / k`, and
`y` is one of `L / k(t)`. -/
theorem IsTranscendenceBasis.adjoin_of_sumElim {t : σ → L} {y : τ → L}
    (basis : IsTranscendenceBasis k (Sum.elim t y)) :
    IsTranscendenceBasis k (fun l ↦ (⟨t l, subset_adjoin k _ ⟨l, rfl⟩⟩ : adjoin k (range t))) ∧
      IsTranscendenceBasis (adjoin k (range t)) y :=
  basis.of_sumElim (adjoin_range_coord_eq_top k t)

end

/- Original module Lib.Field.Embedding -/
@[expose] public section

/-!
# Homomorphisms to an algebraically closed field

This file extends ring homomorphisms whose target is an algebraically closed field.

An embedding in such a field extends along an algebraic extension of domains. Hence any homomorphism
to it extends along an integral extension of rings, by lying over for prime ideals
(`IsAlgClosed.exists_ringHom_extend_of_isIntegral`), and the values of an embedding on a
transcendence basis can be any algebraically independent elements
(`IsTranscendenceBasis.exists_algHom_comp_eq`). So an algebraically closed extension of a field `K`
contains a copy of every extension of `K` of at most the same transcendence degree
(`nonempty_algHom_of_trdeg_le`). This is used to embed fields in `ℂ` and to extend homomorphisms
to places (`Lib.Valuation.Place.Chevalley`).

Reference: Steinitz, *Algebraische Theorie der Körper*, 1910; Lang, *Algebra*, 3rd ed.; for
universal domains, Weil, *Foundations of Algebraic Geometry*, 1946.
-/

open Cardinal IntermediateField MvPolynomial Set

universe u

/-! ### Algebraic and integral extensions -/

/-- A nonzero element of a domain that is algebraic over `ℤ` has a nonzero image in every ring of
large characteristic `p`, as it divides a nonzero integer `n`: take `p > |n|`. -/
theorem eventually_map_ne_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R]
    {a : R} (ne : a ≠ 0) :
    ∀ᶠ p in Filter.atTop, ∀ (κ : Type) [CommRing κ] [CharP κ p] (ψ : R →+* κ), ψ a ≠ 0 := by
  obtain ⟨n, n_ne, dvd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero ne)
  filter_upwards [Filter.eventually_gt_atTop n.natAbs] with p lt κ _ _ ψ zero
  have p_dvd : (p : ℤ) ∣ n := by simpa [zero, CharP.intCast_eq_zero_iff κ p] using map_dvd ψ dvd
  exact n_ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs p_dvd lt)

/-- Let `R` be a domain that is algebraic over a subring `A`. Every embedding of `A` in an
algebraically closed field extends to a homomorphism on `R`. -/
theorem IsAlgClosed.exists_comp_eq_of_injective {A L : Type*} (R : Type*) [CommRing A]
    [CommRing R] [IsDomain R] [Algebra A R] [FaithfulSMul A R] [Algebra.IsAlgebraic A R] [Field L]
    [IsAlgClosed L] {f : A →+* L} (injective : Function.Injective f) :
    ∃ ι : R →+* L, ι.comp (algebraMap A R) = f := by
  let := f.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective A L).2 injective
  have := injective.isDomain
  exact ⟨_, (lift : R →ₐ[A] L).comp_algebraMap⟩

/-- A homomorphism `f` from `A` to an algebraically closed field extends to an integral `A`-algebra
`B`, provided that `f` vanishes on the kernel of `A → B`. -/
theorem IsAlgClosed.exists_ringHom_extend_of_isIntegral {A B E : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] [Field E] [IsAlgClosed E] (f : A →+* E)
    (ker_le : RingHom.ker (algebraMap A B) ≤ RingHom.ker f) :
    ∃ g : B →+* E, g.comp (algebraMap A B) = f := by
  -- Take a prime `Q` over the kernel of `f`, and extend `f` to the domain `B / Q`.
  have := RingHom.ker_isPrime f
  obtain ⟨Q, -, prime, under_eq⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) ⊥ ker_le
  obtain ⟨g, hg⟩ := exists_comp_eq_of_injective (B ⧸ Q)
    (RingHom.lift_injective_of_ker_le_ideal (Q.under A) under_eq.le under_eq.ge)
  exact ⟨g.comp (Ideal.Quotient.mk Q), RingHom.ext fun a ↦ congr($hg (Ideal.Quotient.mk _ a))⟩

/-! ### Embeddings and universal domains -/

/-- Let `z` be a transcendence basis of a domain `K` over `k`, and `x` an algebraically independent
family in an algebraically closed field `Ω`. Some homomorphism `K → Ω` over `k` sends `z` to `x`. -/
theorem IsTranscendenceBasis.exists_algHom_comp_eq {k K Ω ι : Type*} [Field k] [CommRing K]
    [IsDomain K] [Field Ω] [IsAlgClosed Ω] [Algebra k K] [Algebra k Ω] {z : ι → K}
    (hz : IsTranscendenceBasis k z) {x : ι → Ω} (hx : AlgebraicIndependent k x) :
    ∃ j : K →ₐ[k] Ω, j ∘ z = x := by
  -- The ring `k[z]` embeds in `Ω` by `x`, and `K` is algebraic over it.
  have := hz.isAlgebraic
  let e := hz.1.aevalEquiv
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_comp_eq_of_injective K
    (f := ((aeval x).comp e.symm.toAlgHom).toRingHom)
    (Function.Injective.comp (g := aeval x) hx e.symm.injective)
  have value (p : MvPolynomial ι k) : j (aeval z p) = aeval x p := by
    simpa [e] using congr($hj (e p))
  exact ⟨⟨j, fun c ↦ by simpa using value (C c)⟩, _root_.funext fun i ↦ by simpa using value (X i)⟩

/-- A field extension `M / K` embeds over `K` in every algebraically closed extension whose
transcendence degree is at least that of `M`. -/
theorem nonempty_algHom_of_trdeg_le {K L M : Type u} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra K M] [IsAlgClosed L] (le : Algebra.trdeg K M ≤ Algebra.trdeg K L) :
    Nonempty (M →ₐ[K] L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K M
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K L
  obtain ⟨e⟩ : #s ≤ #t := by rwa [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg]
  exact (hs.exists_algHom_comp_eq (ht.1.comp e e.injective)).nonempty

/-- A universal domain over `K` in the sense of Weil: the algebraic closure of the field of rational
functions over `K` in countably many variables. Every finitely generated extension of `K` embeds in
it. -/
abbrev UniversalDomain (K : Type u) [Field K] : Type u :=
  AlgebraicClosure (FractionRing (MvPolynomial ℕ K))

end

/- Original module Lib.Field.Automorphism.Complex -/
@[expose] public section

/-!
# Automorphisms of the complex numbers

This file sets up Galois theory with the group of all field automorphisms of `ℂ`, continuous or not.
Here `k` is a subfield of `ℂ`, `Gal(ℂ/k)` is the group of automorphisms that fix `k` pointwise, and
the conjugates of a number over `k` are its images under this group.

The field `ℂ` has infinite transcendence degree over each countable subfield, and the algebraic
closure and the finitely generated extensions of such a subfield are countable again. So `ℂ` serves
as a universal domain in Weil's sense. Two embeddings of a countable ring in `ℂ` differ by an
automorphism of `ℂ` (`Complex.exists_ringEquiv_apply_eq_of_injective`), by Steinitz's theorem.
A number with countably many conjugates over `k` is algebraic over `k`
(`Complex.isAlgebraic_of_countable_conjugates`), and the fixed field of `Gal(ℂ/k)` is `k`
(`Complex.mem_range_of_forall_ringEquiv_eq`). The results are used to find generic points and fields
of definition.

Reference: Steinitz, *Algebraische Theorie der Körper*, 1910.
-/

open Cardinal IntermediateField Set

/-! ### Countable fields in `ℂ` -/

/-- A countable set generates a countable subfield. -/
theorem Subfield.countable_closure {L : Type*} [Field L] {s : Set L} (hs : s.Countable) :
    Countable (closure s) :=
  mk_le_aleph0_iff.1 ((cardinalMk_closure_le_max s).trans (max_le hs.le_aleph0 le_rfl))

/-- A finitely generated extension of a countable field is countable. -/
theorem Algebra.EssFiniteType.countable (k L : Type*) [Field k] [Field L] [Algebra k L]
    [Countable k] [EssFiniteType k L] : Countable L := by
  obtain ⟨s, top⟩ := IntermediateField.fg_top k L
  have countable : Countable (IntermediateField.adjoin k (s : Set L)) :=
    Subfield.countable_closure ((countable_range _).union s.countable_toSet)
  rwa [top, topEquiv.countable_iff] at countable

/-- An algebraic extension of `ℚ` is countable. -/
instance Algebra.IsAlgebraic.countable_of_rat (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Countable K :=
  Algebra.IsAlgebraic.countable ℚ K

namespace AlgebraicNumbers

/-- An embedding of the algebraic numbers in `ℂ`, fixed once and for all. It makes every subfield of
`ℚ̄` a subfield of `ℂ`, in the files that open `AlgebraicNumbers`. -/
noncomputable scoped instance : Algebra (AlgebraicClosure ℚ) ℂ :=
  (IsAlgClosed.lift (R := ℚ)).toAlgebra

end AlgebraicNumbers

namespace Complex

instance uncountable : Uncountable ℂ := ofReal_injective.uncountable

variable {k : Type*} [Field k] [Algebra k ℂ] {z : ℂ}

/-- A field that embeds in `ℂ` has characteristic zero. -/
instance (priority := low) : CharZero k := (algebraMap k ℂ).charZero

instance [Countable k] : Fact (ℵ₀ ≤ Algebra.trdeg k ℂ) :=
  ⟨Algebra.aleph0_le_trdeg_of_uncountable k ℂ⟩

instance : IsAlgClosed (algebraicClosure k ℂ).toSubfield :=
  IsAlgClosure.isAlgClosed k (K := algebraicClosure k ℂ)

instance [Countable k] : Countable (algebraicClosure k ℂ).toSubfield :=
  Algebra.IsAlgebraic.countable k (algebraicClosure k ℂ)

instance {κ : Type} [Fintype κ] [Countable k] (t : κ → ℂ) :
    Countable (adjoin k (range t)).toSubfield :=
  Algebra.EssFiniteType.countable k (adjoin k (range t))

/-- A domain of characteristic zero with at most continuum many elements embeds in `ℂ`. -/
theorem exists_ringHom_injective_of_mk_le_continuum {A : Type} [CommRing A] [IsDomain A]
    [CharZero A] (card_le : #A ≤ 𝔠) : ∃ j : A →+* ℂ, Function.Injective j := by
  -- Independent sets of fractions have at most `𝔠` members, the transcendence degree of `ℂ`.
  obtain ⟨j⟩ : Nonempty (FractionRing A →ₐ[ℚ] ℂ) := nonempty_algHom_of_trdeg_le <| by
    rw [Algebra.trdeg_eq_cardinalMk_of_uncountable ℚ ℂ]
    exact ciSup_le' fun s ↦ (mk_set_le s.1).trans (by simpa [mk_complex])
  exact ⟨j.toRingHom.comp (algebraMap _ _), j.injective.comp (IsFractionRing.injective A _)⟩

/-- A countable field of characteristic zero embeds in `ℂ`. -/
theorem nonempty_ringHom_of_countable (K : Type) [Field K] [Countable K] [CharZero K] :
    Nonempty (K →+* ℂ) :=
  (exists_ringHom_injective_of_mk_le_continuum (mk_le_aleph0.trans aleph0_le_continuum)).nonempty

/-- Two embeddings of a countable ring into `ℂ` differ by an automorphism of `ℂ`. -/
theorem exists_ringEquiv_apply_eq_of_injective {A : Type*} [CommRing A] [Countable A]
    {ι ι' : A →+* ℂ} (hι : Function.Injective ι) (hι' : Function.Injective ι') :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x := by
  -- Both kernels vanish. The images are countable, so `ℂ` has transcendence degree `𝔠` over both.
  have ker_eq : RingHom.ker ι = RingHom.ker ι' := by simp_all [RingHom.injective_iff_ker_eq_bot]
  have (f : A →ₐ[ℤ] ℂ) : Countable f.range := (countable_range f).to_subtype
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_algEquiv_apply_eq_of_trdeg_eq
    (ι := ι.toIntAlgHom) (ι' := ι'.toIntAlgHom) ker_eq
    (by simp only [Algebra.trdeg_eq_cardinalMk_of_uncountable])
  exact ⟨σ, hσ⟩

/-- Two embeddings of a countable field into `ℂ` differ by an automorphism of `ℂ`. -/
theorem exists_ringEquiv_apply_eq {K : Type*} [Field K] [Countable K] (ι ι' : K →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x :=
  exists_ringEquiv_apply_eq_of_injective ι.injective ι'.injective

/-- Every embedding of a countable field into `ℂ` is a given one followed by an automorphism. -/
theorem surjective_comp {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ) :
    Function.Surjective fun σ : ℂ ≃+* ℂ ↦ σ.toRingHom.comp ι :=
  fun ι' ↦ (exists_ringEquiv_apply_eq ι ι').imp fun _ eq ↦ RingHom.ext eq

/-! ### Conjugates of a complex number -/

/-- A complex number whose conjugates over a subfield `k` all lie in a countable set is algebraic
over `k`. -/
theorem isAlgebraic_of_countable_conjugates {C : Set ℂ} (countable : C.Countable)
    (conjugates : ∀ σ : Gal(ℂ/k), σ z ∈ C) : IsAlgebraic k z := by
  -- Otherwise, for each `w`, one of `w` and `z + w` is a conjugate of `z`. So `ℂ` is countable.
  by_contra hz
  have translate : ((z + ·) ⁻¹' C).Countable := countable.preimage (add_right_injective z)
  refine not_countable_complex ((countable.union translate).mono fun w _ ↦ ?_)
  by_cases hw : IsAlgebraic k w
  · obtain ⟨σ, moves : σ z = z + w⟩ := Transcendental.exists_algEquiv_apply_eq_add hz hw
    simp [← moves, conjugates]
  · obtain ⟨σ, rfl : σ z = w⟩ := Transcendental.exists_algEquiv_apply_eq hz hw
    simp [conjugates]

/-! ### Subfields of `ℂ` are fixed fields -/

/-- Let `ι` embed a field in `ℂ`. A complex number lies in the image of `ι` if it is fixed by every
automorphism of `ℂ` that fixes this image pointwise. -/
theorem mem_range_of_forall_ringEquiv_eq {K : Type*} [Field K] (ι : K →+* ℂ)
    (hz : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) : z ∈ ι.range :=
  let := ι.toAlgebra
  IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (F := K) fun σ ↦ hz σ σ.commutes

/-- A subfield of `ℂ` holds each number that the automorphisms of `ℂ` over it fix. -/
theorem _root_.IntermediateField.mem_of_forall_ringEquiv_eq {K : IntermediateField k ℂ}
    (hz : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ z = z) : z ∈ K := by
  simpa using mem_range_of_forall_ringEquiv_eq (algebraMap K ℂ) fun σ fixes ↦
    hz σ (Subtype.forall.1 fixes)

instance : Algebra.IsInvariant ℚ ℂ (ℂ ≃+* ℂ) :=
  ⟨fun _ fixed ↦ mem_range_of_forall_ringEquiv_eq (algebraMap ℚ ℂ) fun σ _ ↦ fixed σ⟩

variable (k) in
/-- The index of `Gal(ℂ/k)` in the group of all automorphisms of `ℂ` is the degree `[k : ℚ]`. Both
sides are `0` when they are infinite. -/
theorem index_range_toRingAut :
    (MulSemiringAction.toRingAut Gal(ℂ/k) ℂ).range.index = Module.finrank ℚ k := by
  let e := (algebraMap k ℂ).toRatAlgHom
  rw [e.equivFieldRange.toLinearEquiv.finrank_eq,
    e.fieldRange.finrank_eq_index_fixingSubgroup (ℂ ≃+* ℂ)]
  refine congrArg _ (le_antisymm ?_ fun σ fixes ↦ ⟨.ofRingEquiv fun a ↦ fixes ⟨_, a, rfl⟩, rfl⟩)
  rintro _ ⟨g, rfl⟩ ⟨_, a, rfl⟩
  exact g.commutes a

end Complex

end
