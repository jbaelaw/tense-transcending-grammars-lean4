module
public import New.Model.Adelic.Defs
/- From abc-lean 6b1a33c. See NOTICE. The degree section of
New.Model.Adelic.Degree.SlopeInequality and the truncation bound from
New.Lift.Adelic.FiltrationHeight. Imports regrouped. -/
@[expose] public section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice Filter
  Topology Discrete
open Tensor (mass mass_nonneg)
open scoped House

noncomputable section

namespace AdelicModel

variable {K : Type} [Field K] [NumberField K] (𝒜 : AdelicModel K) {ι κ : Type} [Fintype ι]
  [Fintype κ] {s : Finset (HeightOneSpectrum (𝓞 K))}

/-- At each prime the indices modulo the `π ^ n` are bounded, by the law of heights for kernels. -/
theorem truncatedIndex_le (A : 𝒜.Definable) (p : Matrix κ A.ι (𝓞 K)) (𝔮 n) :
    (𝒜.lattices 𝔮).truncatedIndex p A.sub n ≤
      (𝒜.η A + p.hadamardSize - 𝒜.η (A.infKer p)) / 𝔮.normalizedLogNorm := by
  rw [le_div_iff₀' 𝔮.normalizedLogNorm_pos, le_sub_iff_add_le']
  simpa [GlobalLattices.index] using 𝒜.η_infKer_add_le A p {𝔮} n

/-- A presentation of the subspace `S` of `W ^ ι` as the image of a definable subspace under a
fraction `p / q`, with `p` an integral matrix. It imitates `S` with the quotient norm. -/
structure Presentation (S : 𝒜.M.Sub ι) where
  /-- The source. -/
  A : 𝒜.Definable
  /-- The numerator, an integral matrix. -/
  p : Matrix ι A.ι (𝓞 K)
  /-- The denominator. -/
  q : ℕ+
  /-- The image `p A` is `S`. -/
  map_eq : A.sub.map (p.mapAlgebraMap K) = S

namespace Presentation

variable {𝒜} {S : 𝒜.M.Sub ι} {U : 𝒜.M.Sub κ} (P : 𝒜.Presentation S) (t : Matrix κ ι (𝓞 K))
  (Q : 𝒜.Presentation U)

/-- The kernel `A ∩ ker p`. -/
abbrev kernel : 𝒜.Definable := P.A.infKer P.p

/-- The logarithmic index of the image of the integral points of `A` in the integral points of
`p A`: the sum over all primes of the local indices, with the weights `log N𝔮 / [K : ℚ]`. -/
def index : ℝ := ∑' 𝔮, 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub

/-- The degree of `S = p A` for the quotient norm under `p / q`: the height `η` of the kernel less
that of `A`, plus the index, less `log q` for each dimension. For `W = ℚ` the number `-η` is the
Arakelov degree, which adds in `0 → A ∩ ker p → A → S → 0` if `S` has the image of the integral
points of `A` and the quotient norm under `p`; all integral points of `S` add the index. Example:
the row `(a b)` with coprime entries on `ℚ ^ 2` has index `0` and a kernel of covolume `√(a² + b²)`,
and the quotient norm of `1` is `q / √(a² + b²)`. -/
def deg : ℝ := 𝒜.η P.kernel + P.index - 𝒜.η P.A - Real.log P.q * dim S

theorem hasFiniteIndex (𝔮) : (𝒜.lattices 𝔮).HasFiniteIndex P.p P.A.sub :=
  ⟨_, Set.forall_mem_range.2 (𝒜.truncatedIndex_le P.A P.p 𝔮)⟩

theorem mul_index_nonneg (𝔮) : 0 ≤ 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub :=
  mul_nonneg 𝔮.normalizedLogNorm_pos.le
    (Real.iSup_nonneg ((𝒜.lattices 𝔮).truncatedIndex_nonneg _ _))

/-- The law of heights for kernels passes to the limit `n → ∞`, for finitely many primes. -/
theorem sum_mul_index_le (s : Finset _) :
    ∑ 𝔮 ∈ s, 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub ≤
      𝒜.η P.A + P.p.hadamardSize - 𝒜.η P.kernel :=
  le_of_tendsto' (tendsto_finsetSum s fun 𝔮 _ => (tendsto_atTop_ciSup
    ((𝒜.lattices 𝔮).truncatedIndex_mono ..) (P.hasFiniteIndex 𝔮)).const_mul _) fun n =>
      le_sub_iff_add_le'.2 (𝒜.η_infKer_add_le _ P.p s n)

theorem hasSum_index :
    HasSum (fun 𝔮 => 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub) P.index :=
  (summable_of_sum_le P.mul_index_nonneg P.sum_mul_index_le).hasSum

open Classical in
/-- Degree change plus index is a sum over all primes, with the zero filtrations off `s`. -/
theorem hasSum_pair_indicator_add_index (x : _ → 𝒜.M.Filtration) :
    HasSum (fun 𝔮 => 𝔮.normalizedLogNorm *
      ((𝒜.lattices 𝔮).pairing.pair (.indicator (P.A.sub.map (P.p.mapAlgebraMap K)))
        (Filtration.pow (s.piecewise x 0 𝔮) ι) + (𝒜.lattices 𝔮).index P.p P.A.sub))
      (𝒜.lattices.pair s (.indicator S) x + P.index) := by
  have same : 𝒜.lattices.pair s (.indicator S) x =
      𝒜.lattices.pair s (.indicator S) (s.piecewise x 0) :=
    Finset.sum_congr rfl fun 𝔮 mem => by simp [mem]
  simp only [mul_add, map_eq, same]
  refine (hasSum_sum_of_ne_finset_zero fun 𝔮 notMem => ?_).add P.hasSum_index
  simp [notMem, Filtration.pi_zero, CatZeroCone.BusemannPairing.zero_right]

/-- The law of heights for kernels bounds the degree by the size of the numerator. -/
theorem deg_le : P.deg ≤ P.p.hadamardSize - Real.log P.q * dim S := by
  have index_le := hasSum_le_of_sum_le P.hasSum_index P.sum_mul_index_le
  unfold deg
  linarith

/-- A presentation of the subspace `S = 0` has degree zero: its kernel is all of `P.A`, and its
index vanishes. -/
theorem deg_eq_zero (eq : S = ⊥) : P.deg = 0 := by
  have image : P.A.sub.map (P.p.mapAlgebraMap K) = ⊥ := P.map_eq.trans eq
  have kernel_eq : P.A.sub.infKer (P.p.mapAlgebraMap K) = P.A.sub :=
    Sub.infComap_eq_left (Sub.map_le_iff_mem_hom.1 image.le)
  have truncated (𝔮 n) : (𝒜.lattices 𝔮).truncatedIndex P.p P.A.sub n = 0 := by
    refine le_antisymm ?_ (IntegralStructure.truncatedIndex_nonneg ..)
    rw [IntegralStructure.truncatedIndex, image, IntegralStructure.lattice_bot]
    exact sub_nonpos.2 (val_mono (Sub.right_le_mapSup ..))
  have index_eq : P.index = 0 := by simp [index, IntegralStructure.index, truncated]
  simp [deg, kernel, GaussianModel.Definable.infKer, kernel_eq, index_eq, eq, dim_bot]

/-! ### Supermodularity for presentations -/

/-- Let `p / q` on `A` present `S`, and `p' / q'` on `B` present `U`. Then `(t p, p') / q'` on
`A ⊕ B` presents `t S + U`. For `q' = q` this is the block row of `t p / q` and `p' / q'`. -/
abbrev mapSup : 𝒜.Presentation (S.mapSup (t.mapAlgebraMap K) U) where
  A := P.A.directSum Q.A
  p := (t * P.p).fromCols Q.p
  q := Q.q
  map_eq := by simp [fromCols_map, Sub.map_directSum_mul_fromCols, map_eq]

/-- The fraction `(p, 0) / q` on the kernel of `(t p, p')` presents `S ∩ t⁻¹ U`. -/
abbrev infComap : 𝒜.Presentation (S.infComap (t.mapAlgebraMap K) U) where
  A := (P.mapSup t Q).kernel
  p := P.p.fromCols 0
  q := P.q
  map_eq := by simp [kernel, fromCols_map, Sub.map_infKer_directSum, map_eq]

/-- The kernel of the presentation of `S ∩ t⁻¹ U` is the sum of the kernels of `p` and `p'`: once
`p x = 0`, the equation `t p x + p' y = 0` says `p' y = 0`. -/
theorem kernel_infComap : (P.infComap t Q).kernel = P.kernel.directSum Q.kernel := by
  refine GaussianModel.Definable.mk_congr (Sub.ext fun x => ?_)
  by_cases zero : (P.p.mapAlgebraMap K).onTuples (x ∘ .inl) = 0 <;>
    simp [fromCols_map, onTuples_fromCols, onTuples_mul, zero, and_assoc]

variable {t} in
/-- **Supermodularity**, the slope inequality for presentations. Let `P`, `Q` present `S`, `U` with
the denominators `q`, `q'`; then `infComap`, `mapSup` present `Z = S ∩ t⁻¹ U`, `V = t S + U`. Let
`j y` be the degree if at the primes `𝔭` of a finite set `s` the Rees lattices of filtrations `y 𝔭`
replace the integral points (`GlobalLattices.pair`). If on `S` the matrix `t` maps the lattices of
the `x 𝔭` into those of the `z 𝔭` (`reesHom`), then
`j x S + j z U ≤ j x Z + j z V + log (q' / q) dim (V / U)`. -/
theorem deg_add_deg_le {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, t ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    letI j {ι} [Fintype ι] {S : 𝒜.M.Sub ι} (y) (R : 𝒜.Presentation S) :=
      R.deg + 𝒜.lattices.pair s (.indicator S) y
    j x P + j z Q ≤ j x (P.infComap t Q) + j z (P.mapSup t Q) +
      (Real.log Q.q - Real.log P.q) * (dim (S.mapSup (t.mapAlgebraMap K) U) - dim U) := by
  classical
  set Z := P.infComap t Q
  set V := P.mapSup t Q
  -- At each prime index plus degree change is supermodular. Add up over all primes, with the zero
  -- filtrations off `s`, which change no lattice.
  have everywhere (𝔮) : t ∈ (𝒜.lattices 𝔮).reesHom S (s.piecewise x 0 𝔮) (s.piecewise z 0 𝔮) := by
    by_cases mem : 𝔮 ∈ s <;> simp [mem, maps, (𝒜.lattices 𝔮).mem_reesHom_self]
  let i {ι} [Fintype ι] {S : 𝒜.M.Sub ι} (y) (R : 𝒜.Presentation S) :=
    𝒜.lattices.pair s (.indicator S) y + R.index
  have indices : i x P + i z Q ≤ i x Z + i z V := by
    refine hasSum_le (fun 𝔮 => ?_)
      ((P.hasSum_pair_indicator_add_index x).add (Q.hasSum_pair_indicator_add_index z))
      ((Z.hasSum_pair_indicator_add_index x).add (V.hasSum_pair_indicator_add_index z))
    rw [← mul_add, ← mul_add, mul_le_mul_iff_right₀ 𝔮.normalizedLogNorm_pos]
    exact (𝒜.lattices 𝔮).pair_indicator_add_index_le (by simp only [map_eq, everywhere])
      (P.hasFiniteIndex 𝔮) (Q.hasFiniteIndex 𝔮) (Z.hasFiniteIndex 𝔮) (V.hasFiniteIndex 𝔮)
  -- The heights cancel: `V` leads from `A ⊕ B` to its kernel, `Z` from there to the sum of the
  -- kernels of `p` and `p'`, and `η` is additive. The dimensions that pass from `S` to `V` change
  -- their denominator from `q` to `q'`.
  have source : 𝒜.η V.A = 𝒜.η P.A + 𝒜.η Q.A := 𝒜.η_add P.A Q.A
  have target : 𝒜.η Z.kernel = 𝒜.η P.kernel + 𝒜.η Q.kernel := by rw [kernel_infComap, 𝒜.η_add]
  simp only [deg, source, target, i] at indices ⊢
  linear_combination indices + Real.log P.q * val_mapSup_add_val_infComap S (t.mapAlgebraMap K) U

/-- For `q' = q m` and the multiple `m t` of an integral matrix, which brings `t p / q` to the
denominator `q'`, the degrees are supermodular: divisibility by `m` pays for the term
`log (q' / q)`. -/
theorem deg_add_deg_le_smul {m : ℕ+} (hq : Q.q = P.q * m) :
    P.deg + Q.deg ≤ (P.infComap ((m : 𝓞 K) • t) Q).deg + (P.mapSup ((m : 𝓞 K) • t) Q).deg := by
  -- The values are divisible by `m`, whose orders add up to `log m` by the product formula.
  let e := divisor (m : 𝓞 K)
  have orders : ∑ 𝔭 ∈ e.support, 𝔭.normalizedLogNorm * e 𝔭 = Real.log Q.q - Real.log P.q := by
    simp [e, ← normalizedLogAbsNorm_eq_sum_of_subset, hq, Real.log_mul]
  have divisible (𝔭) (_ : 𝔭 ∈ e.support) :
      (m : 𝓞 K) • t ∈ (𝒜.lattices 𝔭).reesHom S 0 (.shift 0 (-e 𝔭)) := by
    simpa using (𝒜.lattices 𝔭).pow_smul_mem_reesHom (𝒜.lattices 𝔭).mem_reesHom_self m 1
  have unchanged {ι} [Fintype ι] (Y : 𝒜.M.Sub ι) :
      𝒜.lattices.pair e.support (.indicator Y) (fun _ => 0) = 0 := by
    simp [GlobalLattices.pair, Filtration.pi_zero,
      CatZeroCone.BusemannPairing.zero_right]
  -- So the lattices of the target lose `log m` for each dimension.
  have law := P.deg_add_deg_le Q divisible
  simp only [GlobalLattices.pair_indicator_shift_neg, orders, unchanged] at law
  linarith

/-! ### Fractions in a box -/

/-- The fraction `p / q` maps the unit cube into the box with the log radii `l j`: its row `j` has
mass (the sum of the houses of the entries) at most `exp (l j)`. -/
def FitsIn (l : ι → ℝ) : Prop := ∀ j, mass (P.p j) ≤ P.q * (l j).exp

variable {P} {l : ι → ℝ}

/-- **Expanding a fraction.** A presentation in a box can be given a denominator that is `k` times
as large, without lowering its degree. -/
theorem FitsIn.exists_expand (fits : P.FitsIn l) (k : ℕ+) :
    ∃ Q : 𝒜.Presentation S, Q.FitsIn l ∧ Q.q = P.q * k ∧ P.deg ≤ Q.deg := by
  -- Take supermodularity for the scalar `k` and the presentation `O` of zero by `0 / (q k)`.
  classical
  let O : 𝒜.Presentation (⊥ : 𝒜.M.Sub ι) := ⟨.zero, 0, P.q * k, Sub.map_bot _⟩
  let t := (k : 𝓞 K) • (1 : Matrix ι ι (𝓞 K))
  let V := P.mapSup t O
  have law : P.deg + O.deg ≤ (P.infComap t O).deg + V.deg := P.deg_add_deg_le_smul 1 O rfl
  -- Two of the four present zero. The last, `V = (k p, 0) / (q k)`, presents `k S + 0 = S`.
  have zero : S.infComap (t.mapAlgebraMap K) ⊥ = ⊥ := by
    simp [t, Matrix.map_smul', Sub.infComap_smul_of_isUnit]
  have same : S.mapSup (t.mapAlgebraMap K) ⊥ = S := by
    simp [t, Matrix.map_smul', Sub.mapSup_smul_of_isUnit]
  rw [O.deg_eq_zero rfl, deg_eq_zero _ zero, add_zero, zero_add] at law
  have rows (j) : mass (V.p j) ≤ V.q * (l j).exp := calc
    mass (V.p j) = k * mass (P.p j) := by simp [V, O, t]
    _ ≤ k * (P.q * (l j).exp) := by grw [fits j]
    _ = V.q * (l j).exp := by simp [V, O, field]
  exact ⟨{ V with map_eq := V.map_eq.trans same }, rows, rfl,
    by simpa only [deg, index, same] using law⟩

variable (𝒜) in
/-- A definable subspace presents itself, by the identity matrix over any denominator. -/
abbrev self [DecidableEq ι] (hS : IsDefinableFrom 𝒜.steps S) (q : ℕ+) : 𝒜.Presentation S :=
  ⟨⟨S, hS⟩, 1, q, by simp⟩

open Classical in
/-- **Upper bound for presentations.** A presentation that fits in the box with the log radii `l j`
has at most the degree `∑ log (2 (2 + exp (l j)))`, less that of the whole space presented by
`1 / 1`. The bound does not depend on the subspace or on the denominator, so the supremum `boxDeg`
is finite. -/
theorem FitsIn.deg_le (fits : P.FitsIn l) :
    P.deg ≤ ∑ j, (Real.log 2 + Real.log (2 + (l j).exp)) - (self (ι := ι) 𝒜 .top 1).deg := by
  -- Take supermodularity for the scalar `q`, the presentation `T` of the whole space by `1 / 1`,
  -- and `P`. It presents `S` by `Z = (1, 0) / 1` and the whole space by `V = (q, p) / q`.
  set T : 𝒜.Presentation (⊤ : 𝒜.M.Sub ι) := self 𝒜 .top 1
  let t := (P.q : 𝓞 K) • (1 : Matrix ι ι (𝓞 K))
  let Z := T.infComap t P
  let V := T.mapSup t P
  have law : T.deg + P.deg ≤ Z.deg + V.deg := T.deg_add_deg_le_smul 1 P (one_mul _).symm
  have whole : Sub.mapSup ⊤ (t.mapAlgebraMap K) S = ⊤ := by
    simp [t, Matrix.map_smul', Sub.mapSup_smul_of_isUnit]
  -- Bound both degrees by `∑ log (mass of row j + 1) - log (denominator) * dim` (`deg_le`). The
  -- rows of `Z` have mass `1`.
  have rows (j) : mass (V.p j) = P.q + mass (P.p j) := by simp [V, T, t]
  have meet : Z.deg ≤ ∑ _ : ι, Real.log 2 := by
    simpa [Z, T, hadamardSize, one_add_one_eq_two] using Z.deg_le
  have join := calc V.deg
    _ ≤ ∑ j, (Real.log (P.q + mass (P.p j) + 1) - Real.log P.q) := by
        simpa [hadamardSize, rows, whole, mul_comm] using V.deg_le
    _ ≤ ∑ j, Real.log (2 + (l j).exp) := Finset.sum_le_sum fun j _ => by
        have one_le : (1 : ℝ) ≤ P.q := Nat.one_le_cast.2 P.q.pos
        have nonneg : 0 ≤ mass (P.p j) := mass_nonneg
        rw [sub_le_iff_le_add, ← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by linarith [fits j])
  rw [Finset.sum_add_distrib]
  linarith

end Presentation

open Presentation

/-! ### The degree for a box -/

variable {l : ι → ℝ} {S : 𝒜.M.Sub ι}

variable (l S) in
/-- The supremum of the degrees of the presentations of `S` that fit in the box `{|yⱼ| ≤ exp (l j)}`
(`FitsIn`). It imitates the Arakelov degree of the lattices `lat S` for the norm on `W ^ ι` whose
unit ball is this box. Example: for coprime integers `a`, `b` and `W = ℚ`, the column `(a, b)`
presents a line in `ℚ ^ 2` and fits in the unit cube with `q = max |a| |b|`; the degree of the line
is `-log (max |a| |b|)` up to a bounded error. The notion is meant for definable `S`; other `S` have
no presentation, and the supremum of the empty set is `0`.

For `K ≠ ℚ` the box has the same radii at all infinite places, and one presentation pays the house,
the largest conjugate. The supremum still sees the mean over the conjugates, as Arakelov's degree
does. Take the line through `(1, ε)` with `ε ∈ 𝓞 K`. For each unit `u` it is also presented by
`(u, u ε)`. By Dirichlet's unit theorem some `u` makes the numbers `|σ u| max 1 |σ ε|` equal for all
embeddings `σ`, up to a factor that depends on `K` alone. So the degree is at least `-h(ε) - C(K)`,
for the Weil height `h`, and not only `-log (house ε)`. This is neither proved nor used here: later
steps apply the bounds to data whose houses are small (`IsSmallOnDisc`, `HasDominantDenominator`).
-/
def boxDeg : ℝ := ⨆ P : {P : 𝒜.Presentation S // P.FitsIn l}, P.1.deg

variable {𝒜}

/-- Each presentation in the box has at most the degree `boxDeg`. -/
theorem Presentation.FitsIn.le_boxDeg {P : 𝒜.Presentation S} (fits : P.FitsIn l) :
    P.deg ≤ 𝒜.boxDeg l S :=
  le_ciSup (f := fun P : {P // FitsIn P l} => P.1.deg) ⟨_, Set.forall_mem_range.2 (·.2.deg_le)⟩
    ⟨P, fits⟩

/-- A definable subspace has presentations in every box: divide the identity by a large number. -/
theorem nonempty_fitsIn (hS : IsDefinableFrom 𝒜.steps S) (l : ι → ℝ) :
    Nonempty {P : 𝒜.Presentation S // P.FitsIn l} := by
  classical
  obtain ⟨q, large⟩ := Finite.exists_le fun j => ⌈(l j).exp⁻¹⌉₊
  refine ⟨self 𝒜 hS q.succPNat, fun j => ?_⟩
  rw [mass_one, ← inv_le_iff_one_le_mul₀ (l j).exp_pos]
  exact Nat.ceil_le.1 ((large j).trans q.le_succ)

/-- **Scaling.** Dilating the unit cube by `exp c` adds `c dim S` to the degree. -/
theorem boxDeg_const (hS : IsDefinableFrom 𝒜.steps S) (c : ℝ) :
    𝒜.boxDeg (fun _ => c) S = 𝒜.boxDeg 0 S + c * dim S := by
  -- One inequality between two cubes is enough.
  suffices le : ∀ a c, 𝒜.boxDeg (fun _ => a + c) S ≤ 𝒜.boxDeg (fun _ => a) S + c * dim S from
    le_antisymm (by simpa using! le 0 c) (by simpa using! le c (-c))
  intro a c
  have nonempty := nonempty_fitsIn hS fun _ => a + c
  refine ciSup_le fun ⟨P, fits⟩ => ?_
  -- Expand `P` by `k`, and in the denominator replace the factor `k` by `m k = ⌈exp c * k⌉`. This
  -- gives a presentation in the cube `a`. Let `k` tend to infinity.
  let m (k : ℕ+) : ℕ+ := ⟨⌈c.exp * k⌉₊, by positivity⟩
  have ratio : Tendsto (fun k => Real.log (m k / k)) atTop (𝓝 c) := by
    simpa using! ((tendsto_nat_ceil_mul_div_atTop c.exp_pos.le).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)).log c.exp_ne_zero
  refine ge_of_tendsto' ((ratio.mul_const _).const_add _) fun k => ?_
  obtain ⟨Q, fits, hq, le⟩ := fits.exists_expand k
  let R : 𝒜.Presentation S := { Q with q := P.q * m k }
  have smaller : R.FitsIn fun _ => a := fun j => calc mass (Q.p j)
    _ ≤ P.q * (c.exp * k) * a.exp := (fits j).trans_eq (by simp [hq, Real.exp_add, field])
    _ ≤ ↑(P.q * m k) * a.exp := by
        push_cast
        gcongr
        exact Nat.le_ceil _
  have scaled : Q.deg = R.deg + Real.log (m k / k) * dim S := by
    simp [deg, R, hq, index, Real.log_mul, Real.log_div]
    ring
  linarith [smaller.le_boxDeg]

variable (𝒜)

@[simp] theorem boxDeg_bot : 𝒜.boxDeg l ⊥ = 0 := by simp [boxDeg, deg_eq_zero]

/-- **Degrees are bounded above.** For given radii the numbers `boxDeg l S` have a bound that does
not depend on `S` (`FitsIn.deg_le`). This imitates the fact that a subbundle of a trivial Hermitian
bundle has degree at most zero. It makes the heights of step 6 nonnegative, as these are divided by
a scale that tends to infinity (`New.Lift.Height.Limit`). In general there is no such bound from
below. -/
theorem bddAbove_boxDeg : BddAbove (Set.range (𝒜.boxDeg l)) :=
  ⟨max _ 0, Set.forall_mem_range.2 fun _ =>
    Real.iSup_le (le_max_of_le_left ·.2.deg_le) (le_max_right ..)⟩

/-- Like the height `η`, the degree for a box is invariant under local permutations `g`, those of
the sample space that involve finitely many sites (`localPerms`). They act on the subspaces through
the field `action` of the model. -/
theorem boxDeg_action (g : LocalPerm) : 𝒜.boxDeg l (g • S) = 𝒜.boxDeg l S := by
  -- The set `D S` of the degrees of presentations of `S` lies in `D (g S)`.
  let D (S) := Set.range fun P : {P : 𝒜.Presentation S // P.FitsIn l} => P.1.deg
  have subset (g : LocalPerm) (S) : D S ⊆ D (g • S) := by
    rintro _ ⟨⟨P, fits⟩, rfl⟩
    let σ := 𝒜.action (.ofLocalPerm g)
    let Q : 𝒜.Presentation (g • S) :=
      ⟨g • P.A, P.p, P.q, (σ.app_map ..).symm.trans (congrArg _ P.map_eq)⟩
    have kernel_eq : Q.kernel = g • P.kernel := (P.A.smul_infKer g P.p).symm
    have index_eq : Q.index = P.index :=
      tsum_congr fun 𝔮 => congrArg (_ * iSup ·) (𝒜.lattices.truncatedIndex_app 𝔮 _)
    have dim_eq : dim (g • S) = dim S := σ.dim_app _
    exact ⟨⟨Q, fits⟩, by simp only [deg, kernel_eq, index_eq, dim_eq, Q, η_smul]⟩
  have back : D (g • S) ⊆ D S := by simpa using subset g⁻¹ (g • S)
  exact congrArg sSup (back.antisymm (subset g S))

/-! ### Heights of filtrations and the slope inequality -/

/-- The height `-∫ deg (y_a) da` of a filtration `y` of `W` with steps `y_a`, where `deg` is the
degree for the radius one, less `deg W` for `a ≤ 0` (`RealFiltration.lovasz`). It is meant for
filtrations with finitely many steps, all definable. If `y` has the one proper step `S`, on the
interval `(0, r]`, this is `-r deg S`; for the line through `(a, b)` in the picture `W = ℚ ^ 2` it
is `r / 2` times the Weil height of `(a : b)`, up to `O(r)`. It is not the height `η` on
subspaces. -/
def height (y : 𝒜.M.Filtration) : ℝ := -RealFiltration.lovasz (𝒜.boxDeg 0) y
end AdelicModel
end
end
@[expose] public section
noncomputable section
open NumberField
open Discrete RealFiltration
open ValuedModule (IsDefinableFrom)
open scoped NNReal

namespace AdelicModel

variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)

@[simp] theorem height_zero : A.height 0 = 0 := by simp [height, lovasz_zero]

/-- Multiplying the jumps by `t ≥ 0` multiplies the height by `t`. -/
theorem height_smul (t : ℝ≥0) (y : A.M.Filtration) : A.height (t • y) = t * A.height y := by
  rw [height, height, lovasz_smul, mul_neg]

/-- A local permutation (`LocalPerm`: a permutation of the sample space that changes finitely many
coordinates; it acts on the subspaces of `W`) keeps the height. -/
theorem height_localPerm_smul (g : LocalPerm) (y : A.M.Filtration) :
    A.height (g • y) = A.height y := by
  have same (a) : A.boxDeg 0 ((g • y).step a) = A.boxDeg 0 (y.step a) := A.boxDeg_action g
  simp only [height, lovasz, same]

open Finset in
/-- There is a constant `C`, depending only on `A`, as follows. Let the jumps of `y` be integers in
`[-ρ, ρ]`, and move those outside `[-R, R]` to the nearer end (`truncate`), for a natural number
`R`. This raises the height by at most `C (ρ + R)`. For `R = 0` the truncation is the filtration
`0`, of height `0`, so `ht y ≥ -C ρ`. -/
theorem exists_height_truncate_le : ∃ C, ∀ {y : A.M.Filtration} {ρ}, y.HasIntegerJumps ρ →
    ∀ R : ℕ, A.height (y.truncate R) ≤ A.height y + C * (ρ + R) := by
  -- Some steps are replaced by `⊤` or `⊥`, whose degrees are within `D` of the largest.
  let χ : A.M.Sub Unit → ℝ := A.boxDeg 0
  obtain ⟨C, le⟩ : ∃ C, ∀ S, χ S ≤ C := A.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.1
  let D := C + |χ ⊤|
  refine ⟨2 * D, fun {y ρ} hy R => ?_⟩
  have near (a) : χ (y.step a) ≤ χ ((y.truncate R).step a) + D := by
    grind [step_truncate, boxDeg_bot, le ⊥, le (y.step a)]
  -- Both heights are sums over `2 (ρ + R)` steps.
  have cut : (y.truncate R).HasIntegerJumps (ρ + R) := (hy.truncate R).mono le_add_self
  have integrals : lovasz χ y ≤ lovasz χ (y.truncate R) + 2 * D * (ρ + R) := by
    grw [(hy.mono le_self_add).lovasz_eq_sum (R := ρ + R) A.boxDeg_bot,
      cut.lovasz_eq_sum A.boxDeg_bot, sum_le_sum fun j _ => near _]
    simp [sum_add_distrib]
    linarith
  unfold height
  linarith
end AdelicModel
