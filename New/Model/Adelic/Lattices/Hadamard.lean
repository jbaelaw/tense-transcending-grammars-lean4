module
import all Mathlib.Basic.Real.Basic
public import ArithmeticBlocks.Tensors
public import ArithmeticBlocks.Analysis
public import ArithmeticBlocks.Arithmetic
public import ArithmeticBlocks.Fields
public import ArithmeticBlocks.Foundations
public import New.Model.Adelic.Defs

/- Derived from abc-lean 6b1a33c. Imports grouped and file scopes isolated.
   See LICENSE, NOTICE and the provenance manifest. -/

/- Original module New.Model.Gaussian.Spreading.CutTightSet -/
@[expose] public section

/-!
# Cutting a tight set

This file proves the main step of the contraction lemma of step 3 (`Spreading.Contraction`); only
that file reads it, and it can be skipped at first. The setting is `𝒩 : PointedSpread F`
(`Spreading.TightSets`): Liouville's log bounds `P`, with the coefficient `λ` of the log mass,
survive copying each leg at `p` to `p + k p`; a point `q` is chosen, and `𝒩.copies = q + k q`. A
message is a tensor with its `P` and a function with `m` values known at `q`; to tell it to a set
(`told`) is to refine the partitions there by its fibres. A set `S` has the *price* `r` if the log
size is at most `P + r log m` after any message is told to it, and is *tight* if it has the price
`V(S) - λ`, for the GHZ rate `V`.

Main result (`IsTight.hasPrice_of_not_isTight`), for homogeneous `F`: let a convex tight set `S` be
the union of `R ⊇ q + k q` and `B` (in use a small cap `B` and the rest `R`). If `R` is not tight,
then `B` has the price `V(B)`. The idea is that `B` can be told a message `a` with `n` values in the
form of a row number of a table, and a row number is a random index, which costs `V(B) log n`.

Take messages `σ` whose values are *tables* `I → M`. Tell `R` the table, and `B` a random index `i`
and all entries but the `i`-th (`withheld`). With two entries of one bit each, `R` knows `(u₀, u₁)`
and `B` knows `i` and `u_(1 - i)`. The *excess* is the log size less the `baseline`, which is what a
table of independent random entries costs at most (`size_tableLayout_le`). For fixed `M` the excess
is bounded, as `S` is tight (`excessLE_of_isTight`). For a table with one entry it says how far `R`
is from being tight.

Suppose that `a`, told to `B`, has a log size well above `P + V(B) log n`. Let `σ` be the row with
the number given by `a` of a table with `n` rows, the others random (`hide`). Sort the samples by
the row of the index.
* The row of `σ`: the excess is well above that of `σ`, as the index tells `B` the value of `a`
  (`mul_le_size_ownRow`).
* The other rows: the excess is at most `y = (V(S) - λ) log n`, the price of telling `a` to `S`
  (`size_otherRow_le`).

The first tensor is the whole less the second. So if `x + 1` bounds all excesses and `x ≥ y`, then
`x` bounds them too (`excessLE_of_hide`). Hence no excess is above `y` (`excessLE_of_costly`), and
`R` is tight.
-/

open Finset Tensor Real TopologicalSpace NumberField
open Fintype (card)

noncomputable section

namespace Gaussian.PointedSpread

open Layout Message Classical

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} {𝒩 : PointedSpread F}

variable {M I : Type} {n : ℕ}

/-- Two pairs of a table `I → M` and an index are equivalent if they have the same index and the
same entries at all other indices. -/
@[simps] def eqOffIndex : Setoid ((I → M) × I) :=
  ⟨fun x y => x.2 = y.2 ∧ ∀ j ≠ x.2, x.1 j = y.1 j, by simp, by grind, by grind⟩

/-- The layout on pairs of a table and an index `i` in which `R` knows the table, and `B` knows `i`
and the entries off `i`. -/
abbrev tableLayout (R B : NonemptyCompacts Plane) : Layout ((I → M) × I) :=
  (on B fun _ => eqOffIndex).refineByFibres Prod.fst R

/-- The table with `u` in the row `α` and the rows of `w`, in their order, in the other rows. -/
def insertRow (α : Fin (n + 1)) (u : I → M) (w : Fin n × I → M) : Fin (n + 1) × I → M :=
  Function.uncurry (α.insertNth u w.curry)

section
variable {R B : NonemptyCompacts Plane} {p : Plane} {α α' : Fin (n + 1)} {u u' : I → M}
  {w w' : Fin n × I → M} {i i' : I}

/-- If an entry of the row `α` is withheld, the other rows are known on `R ∪ B`. -/
theorem partitionAt_of_insertRow (same : (tableLayout R B).partitionAt p
    (insertRow α u w, α, i) (insertRow α u' w', α, i')) :
    (tableLayout R B).partitionAt p (u, i) (u', i') ∧ (p ∈ R ⊔ B → w = w') := by
  simp [insertRow, funext_iff, Fin.forall_iff_succAbove α] at same ⊢
  tauto

/-- If `α` and the row `α` are known on `R ∪ B`, to withhold an entry of another row is to
withhold it from the table of the other rows. -/
theorem partitionAt_insertRow {γ γ'} (row : p ∈ R ⊔ B → (α, u) = (α', u'))
    (others : (tableLayout R B).partitionAt p (w, γ, i) (w', γ', i')) :
    (tableLayout R B).partitionAt p
      (insertRow α u w, α.succAbove γ, i) (insertRow α' u' w', α'.succAbove γ', i') := by
  -- On the support both tables have the same row `u` at the same place `α`.
  refine partitionAt_of_mem_imp fun hp : p ∈ B ⊔ R => ?_
  cases row hp.symm
  simpa [insertRow, funext_iff, Fin.forall_iff_succAbove α] using others

end

variable [Fintype M] [Fintype I]

/-- **A table with one entry withheld.** The samples are pairs of a table `u : I → M` and an index
`i ∈ I`, all with coefficient one; `R` knows `u`, and `B` knows `i` and the entries `u j` for
`j ≠ i` (`tableLayout`). Let `F` be homogeneous and `R ∪ B` convex. For the GHZ rate `V`, the log
size is at most that of the table on `R ∪ B` plus that of the index on `B`, less
`(V(R ∪ B) - V(R)) log #M` for the entry that is kept from `B`. -/
theorem size_tableLayout_le [F.IsHomogeneous] [DecidableEq I] [Nonempty M]
    {R B : NonemptyCompacts Plane} (convex : Convex ℝ (R ∪ B : Set Plane)) :
    (tableLayout R B).size F (1 : (I → M) × I → 𝓞 K) ≤
      exp (F.ghzRateOn (R ⊔ B) * log (card (I → M)) + F.ghzRateOn B * log (card I) -
        (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)) := by
  -- By convexity `R + B ⊆ (R ∪ B) + C` for some `C ⊆ R ∩ B`, and rates add.
  obtain ⟨C, left, right, sum_le⟩ := NonemptyCompacts.exists_add_le_sup_add convex
  have rates : F.ghzRateOn B - F.ghzRateOn C ≤ F.ghzRateOn (R ⊔ B) - F.ghzRateOn R := by
    linarith [F.ghzRateOn_mono sum_le, F.ghzRateOn_add R B, F.ghzRateOn_add (R ⊔ B) C]
  cases isEmpty_or_nonempty I
  · -- There are no samples, so the weights are zero and so is the size.
    grw [Subsingleton.elim 1 ((0 : 𝓞 K) • 0), size_smul_le]
    simp [exp_nonneg]
  -- In `N` the table is known on `R` and the index `i` on `B`. Tell `B` the other entries, numbered
  -- by a fixed set `J`; the points of `C` know them.
  inhabit I
  let N := (discreteOn R (I → M)).prod (discreteOn B I)
  let J := {j : I // j ≠ default}
  let c : (I → M) × I → J → M := fun (u, i) j => u (Equiv.swap default i j.1)
  have finer (p) : (N.refineByFibres c B).partitionAt p ≤ (tableLayout R B).partitionAt p := by
    rintro ⟨u, i⟩ ⟨u', i'⟩ ⟨⟨table, index : _ → i = i'⟩, others : _ → c (u, i) = c (u', i')⟩
    refine ⟨fun hp => ⟨index hp, fun j (ne : j ≠ i) => show u j = u' j from ?_⟩, table⟩
    simpa [c, ← index hp] using congrFun (others hp) ⟨Equiv.swap default i j, by grind⟩
  calc _ ≤ (N.refineByFibres c B).size F 1 := size_le_of_partitionAt F finer
    _ ≤ N.size F 1 * exp ((F.ghzRateOn B - F.ghzRateOn C) * log (card (J → M))) :=
        size_refineByFibres_le_mul_exp_sub F (le := right) fun _ hp _ _ ⟨table, index⟩ =>
          congrArg c (Prod.ext (table (left hp)) (index (right hp)))
    _ ≤ _ := by
        grw [show N.size F 1 = _ from size_prod_discreteOn F _ 1 B, size_discreteOn, rates]
        simp [J, ← exp_add, Fintype.card_pos]
        linarith

namespace Message

variable (σ : 𝒩.Message (I → M)) (a : 𝒩.Message (Fin (n + 1)))
  (R B : NonemptyCompacts Plane)

/-- Let the values of the message `σ` be functions `I → M`, called tables. On pairs of a sample and
an independent index `i ∈ I`, refine the partitions of the copied legs on `R` by the table, and on
`B` by `i` and the entries off `i`: one entry is withheld from `B`. If `I` is a point, only the
partitions on `R` are refined (`σ.told R`). Such layouts lie between telling `R`, which is not
tight, and telling `R ∪ B`, which is. -/
abbrev withheld : Layout (σ.Ω × I) :=
  (σ.partitions.spread 𝒩.Q 𝒩.k).twistedProd σ.value (tableLayout R B)

/-- The log size that `σ.withheld R B` has at most if the entries of the table are independent and
random (`size_tableLayout_le`); what the true log size has above it is called the *excess*. It is
the log bound `P` of `σ`, plus `V(R ∪ B) - λ` times the log of the number of tables, as for a tight
set `R ∪ B`, plus `V(B) log #I` for the index, less `(V(R ∪ B) - V(R)) log #M` because one entry is
kept from `B`. Here `V = F.ghzRateOn`. For a table with one entry it is the bound that would make
`R` tight. -/
def baseline : ℝ := σ.P + (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (card (I → M)) +
  F.ghzRateOn B * log (card I) - (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)

/-- The excess of `σ`, the log size of `σ.withheld R B` less the `baseline`, is at most `x`. -/
abbrev ExcessLE (x : ℝ) : Prop := (σ.withheld R B).size F (σ.weight ·.1) ≤ exp (σ.baseline R B + x)

variable [Nonempty M]

/-- For messages `a` with `n + 1` values and `σ` with values in tables, a message with larger
tables. The tensor is the product of `a`, `σ` and an independent table `w` of `n` rows known at `q`.
The value is the table with the value of `σ` in the row that `a` names, and `w` in the other rows.
A point that does not know `a` does not know which row comes from `σ`. -/
abbrev hide : 𝒩.Message (Fin (n + 1) × I → M) :=
  ((a.prod σ).prod (bareIndex 𝒩 (Fin n × I → M))).map fun ((α, u), w) => insertRow α u w

variable {R B}

/-- If `R ∪ B` is tight (`IsTight`), the excess is at most `(V(R ∪ B) - V(R)) log #M`, for all
nonempty `I` and all `σ`. -/
theorem excessLE_of_isTight [Nonempty I] (tight : 𝒩.IsTight (R ⊔ B)) :
    σ.ExcessLE R B ((F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)) :=
  -- Tell `B` the whole table.
  calc
    _ ≤ ((σ.told (R ⊔ B)).prod (discreteOn B I)).size F (σ.weight ·.1) :=
        size_le_of_partitionAt F (by simp +contextual [or_imp])
    _ ≤ _ := by grw [size_prod_discreteOn, tight _ σ, ← exp_add, baseline, sub_add_cancel]

variable [F.IsHomogeneous]

/-- **The index names the value of `a`.** Put the table of `σ` into the row with the number `a` of a
larger table whose other rows are random (`hide`), and keep from `B` the entry at a random index
(`withheld`). On the samples whose index lies in the row `a` the set `B` knows `a`. With the weights
zero on the other samples, the size is at least the product of three sizes: that of `a` with the
partitions on `B` refined by its value, that of `σ.withheld R B`, and that of the unit tensor on
`R ∪ B` for the random rows. -/
theorem mul_le_size_ownRow : (a.told B).size F a.weight * ((σ.withheld R B).size F (σ.weight ·.1) *
    exp (F.ghzRateOn (R ⊔ B) * log (card (Fin n × I → M)))) ≤
      ((σ.hide a).withheld R B).size F fun (s, β, _) =>
        if β = a.value s.1.1 then (σ.hide a).weight s else 0 := by
  -- `Y` shows what is seen of `σ`, the index and the other rows if `a` takes a value `α`.
  -- For fixed `α` it refines the product `X`, so these samples refine a twisted product `N`.
  let X := (σ.withheld R B).prod (discreteOn (R ⊔ B) (Fin n × I → M))
  let Y := ((σ.partitions.spread 𝒩.Q 𝒩.k).comap fun (_, (ω, _), _) => ω).commonRefinement <|
    (tableLayout R B).comap fun (α, (ω, i), w) => (insertRow (n := n) α (σ.value ω) w, α, i)
  have slice (p α x y) : Y.partitionAt p (α, x) (α, y) → X.partitionAt p x y :=
    fun ⟨old, seen⟩ => (partitionAt_of_insertRow seen).imp_left (⟨old, ·⟩)
  let N := (a.told B).twistedProd a.value Y
  -- The map `f` numbers the samples with an index in the row `a`.
  let f : a.Ω × (σ.Ω × I) × (Fin n × I → M) → (σ.hide a).Ω × Fin (n + 1) × I :=
    fun (ω₀, (ω, i), w) => (((ω₀, ω), w), a.value ω₀, i)
  calc _ = (a.told B).size F a.weight * X.size F ((σ.weight ·.1) ⊠ 1) := by
        rw [← size_discreteOn, size_prod]
    _ ≤ N.size F (a.weight ⊠ ((σ.weight ·.1) ⊠ 1)) :=
        size_mul_size_le_twisted F (refineByFibres_le_ker B.nonempty.some_mem) slice ..
    _ ≤ (((σ.hide a).withheld R B).comap f).size F (a.weight ⊠ ((σ.weight ·.1) ⊠ 1)) := by
        -- The copied legs of `a` and `σ` are still there, and `B` reads `a` off the index.
        refine size_le_of_partitionAt F fun p (ω₀, (ω, _), _) (ω₀', (ω', _), _) ⟨old, seen⟩ => ?_
        have legs_a : (a.partitions.spread 𝒩.Q 𝒩.k).partitionAt p ω₀ ω₀' :=
          fun q hq => (old q hq).1.1
        have legs_σ : (σ.partitions.spread 𝒩.Q 𝒩.k).partitionAt p ω ω' :=
          fun q hq => (old q hq).1.2
        have row : p ∈ B → a.value ω₀ = a.value ω₀' := fun hp => congrArg Prod.fst (seen.1 hp).1
        exact ⟨⟨legs_a, row⟩, legs_σ, seen⟩
    _ = _ := by
        -- The samples outside the image of `f` have the weight zero.
        refine (size_eq_of_injective F (f := f) ?inj ?onto ?weight fun _ _ _ _ _ => .rfl).symm
        case inj => exact fun (_, (_, _), _) => by simp +contextual [f]
        case onto => exact fun (((_, _), _), _, _) => by simp +contextual [f, and_assoc]
        case weight => simp [f]

variable [Nonempty I] (tight : 𝒩.IsTight (R ⊔ B))
  (convex : Convex ℝ (R ∪ B : Set Plane)) (hR : 𝒩.copies ≤ R)
include tight convex hR

/-- **The index lies in another row.** Let `R ∪ B` be convex and tight (`IsTight`), with
`q + k q ⊆ R`. Let `τ = σ.hide a` be the table with `n + 1` rows in which the row numbered by the
value of `a` comes from `σ`, and the others are random. In the tensor `τ.withheld R B` keep only the
terms whose index lies in one of the random rows. Then the log size is at most
`τ.baseline R B + (V(R ∪ B) - λ) log (n + 1)`. The last term is the price of telling `a` to the
tight set `R ∪ B`. -/
theorem size_otherRow_le :
    (((σ.hide a).withheld R B).size F fun (s, β, _) =>
      if β = a.value s.1.1 then 0 else (σ.hide a).weight s) ≤
      exp ((σ.hide a).baseline R B + (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) := by
  -- The map `g` numbers the samples with an index outside the row `a`.
  let g : (a.Ω × σ.Ω) × (Fin n × I → M) × Fin n × I → (σ.hide a).Ω × Fin (n + 1) × I :=
    fun (z, w, γ, i) => ((z, w), (a.value z.1).succAbove γ, i)
  -- Tell `R ∪ B` the values of `a` and `σ`. What is left is a random table, the other rows.
  set V := F.ghzRateOn
  set s := V (R ⊔ B) - 𝒩.𝒱.massCoeff
  have rows : log (card (Fin n × I)) ≤ log (card (Fin (n + 1) × I)) :=
    log_natCast_le_log_natCast (by simp [add_mul])
  calc _ = (((σ.hide a).withheld R B).comap g).size F ((a.prod σ).weight ⊠ 1) := by
        refine size_eq_of_injective F (f := g) ?inj ?onto ?weight fun _ _ _ _ _ => .rfl
        case inj => exact fun (_, _, _, _) => by simp +contextual [g]
        case onto =>
          exact fun ((_, _), _, _) => by simp +contextual [g, Fin.exists_succAbove_eq_iff]
        case weight => simp [g]
    _ ≤ ((a.prod σ).told (R ⊔ B)).size F (a.prod σ).weight * (tableLayout R B).size F 1 := by
        refine (size_le_of_partitionAt F ?_).trans_eq (size_prod ..)
        rintro p _ _ ⟨⟨old, value⟩, others⟩
        have copied := partitionAt_spread_bareIndex (others.2 <| hR ·)
        exact ⟨fun q hq => ⟨old q hq, copied q hq⟩, partitionAt_insertRow value others⟩
    _ ≤ exp (a.P + σ.P + s * log (card (Fin (n + 1) × (I → M)))) *
          exp (V (R ⊔ B) * log (card (Fin n × I → M)) + V B * log (card (Fin (n + 1) × I)) -
            (V (R ⊔ B) - V R) * log (card M)) := by
        grw [tight _ (a.prod σ), size_tableLayout_le convex, rows] <;> bound
    _ = _ := by
        simp [s, baseline, log_mul, Nat.cast_add_one_ne_zero, ← exp_add]
        ring

-- Suppose that `a`, told to `B`, exceeds the bound `P + V(B) log (n + 1)`. Of the surplus,
-- `V(E) log 2` pays for writing a tensor as a difference of two, and `1` is gained whenever a table
-- is hidden by `a`.
variable (costly : exp (a.P + F.ghzRateOn B * log (n + 1) +
  (F.ghzRateOn (spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)) * log 2 + 1)) ≤ (a.told B).size F a.weight)
include costly

/-- **Hiding raises the excess.** Let `R ∪ B` be convex and tight (`IsTight`), with `q + k q ⊆ R`,
and let `V = F.ghzRateOn`. Let the message `a`, with `n + 1` values and the log bound `P`, have a
log size of at least `P + V(B) log (n + 1) + V(E) log 2 + 1` when told to `B` (`costly`), where `E`
is the union of `R`, `B` and the support of the copied legs (`spreadSupport`). Let
`x ≥ (V(R ∪ B) - λ) log (n + 1)`. If the table with `σ` in the row that `a` names and random entries
elsewhere (`hide`) has an excess (`ExcessLE`) of at most `x + 1`, then `σ` has at most `x`. -/
theorem excessLE_of_hide {x : ℝ} (large : (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1) ≤ x)
    (all : (σ.hide a).ExcessLE R B (x + 1)) : σ.ExcessLE R B x := by
  set E := spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)
  set z := a.P + F.ghzRateOn B * log (n + 1) + (F.ghzRateOn E * log 2 + 1)
  set τ := σ.hide a
  let w := F.ghzRateOn (R ⊔ B) * log (card (Fin n × I → M))
  -- Multiply the claim by `exp w`, the size of the random rows, and by `exp z`.
  rw [ExcessLE, ← mul_le_mul_iff_left₀ (exp_pos w), ← mul_le_mul_iff_right₀ (exp_pos z)]
  calc exp z * ((σ.withheld R B).size F (σ.weight ·.1) * exp w)
    _ ≤ (a.told B).size F a.weight * ((σ.withheld R B).size F (σ.weight ·.1) * exp w) :=
        mul_le_mul_of_nonneg_right costly (by bound)
    _ ≤ (τ.withheld R B).size F fun (s, β, _) => if β = a.value s.1.1 then τ.weight s else 0 :=
        σ.mul_le_size_ownRow a
    _ ≤ exp (τ.baseline R B + (x + 1)) * exp (F.ghzRateOn E * log 2) :=
        -- The row of `σ` is all rows less the others. A difference of two tensors on `E` has at
        -- most `2 ^ V(E)` times the larger size.
        size_ite_le_of_compl F all <| (σ.size_otherRow_le a tight convex hR).trans <|
          exp_le_exp.2 (by linarith)
    _ = _ := by
        -- The baseline of `τ` is `P + V(B) log (n + 1)` plus that of `σ` plus `w`.
        simp [τ, w, z, baseline, log_mul, Nat.cast_add_one_ne_zero, ← exp_add]
        ring

/-- **One costly message bounds the excess of all tables.** Let `R ∪ B` be convex and tight
(`IsTight`), with `q + k q ⊆ R`, and let `V = F.ghzRateOn`. Let some message `a`, with `n + 1`
values and the log bound `P`, have a log size of at least `P + V(B) log (n + 1) + V(E) log 2 + 1`
when told to `B` (`costly`), where `E` is the union of `R`, `B` and the support of the copied legs
(`spreadSupport`). Then for every message `σ` with values in tables `I → M`, for any finite nonempty
`I` and `M`, the log size of `σ.withheld R B` is at most its `baseline` plus
`(V(R ∪ B) - λ) log (n + 1)`. -/
theorem excessLE_of_costly :
    σ.ExcessLE R B ((F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) := by
  set y := (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)
  -- If `y + j` bounds the excesses of all tables, then so does `y + j - 1`, by hiding; and so on.
  have lower (j : ℕ) (bound : ∀ (J : Type) [Fintype J] [Nonempty J] (τ : 𝒩.Message (J → M)),
      τ.ExcessLE R B (y + j)) : σ.ExcessLE R B y := by
    induction j with
    | zero => simpa using bound I σ
    | succ j ih =>
      refine ih fun J _ _ τ => τ.excessLE_of_hide a tight convex hR costly (by simp [y]) ?_
      simpa [add_assoc] using bound _ (τ.hide a)
  -- There is such a bound, as `R ∪ B` is tight.
  obtain ⟨j, large⟩ := exists_nat_ge ((F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M) - y)
  exact lower j fun _ _ _ τ => (τ.excessLE_of_isTight tight).trans (exp_le_exp.2 (by linarith))

end Message

/-- **Cutting a tight set.** Let `F` be homogeneous, let `R ∪ B` be convex and tight (`IsTight`),
and let `R` contain the set `q + k q` of copies of the chosen point `q` (`copies`). If `R` is not
tight, then `B` has the price `V(B)`: refining the partitions on `B` by a function with `n` values
that is constant on the classes at `q` gives a log size of at most `P + V(B) log n`, although `B`
may be far from `q`. -/
theorem IsTight.hasPrice_of_not_isTight [F.IsHomogeneous] {R B : NonemptyCompacts Plane}
    (tight : 𝒩.IsTight (R ⊔ B)) (convex : Convex ℝ (R ∪ B : Set Plane)) (hR : 𝒩.copies ≤ R)
    (loose : ¬𝒩.IsTight R) : 𝒩.HasPrice B (F.ghzRateOn B) := by
  -- Suppose that a message `a` exceeds the bound by a constant. Number its values.
  refine .of_le_add (F.ghzRateOn (spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)) * log 2 + 1)
    fun A _ _ a => le_of_not_ge fun costly => loose ?_
  obtain ⟨n, values⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := A))
  let a' := a.map (Fintype.equivFinOfCardEq values)
  have finer : (a.told B).size F a.weight ≤ (a'.told B).size F a.weight :=
    size_le_of_partitionAt F (by simp +contextual [a'])
  -- Then `R` is tight, as a message `c` told to `R` is a table with one entry.
  refine .of_le_add ((F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) fun M _ _ c => ?_
  let σ := c.map (Function.const Unit)
  calc (c.told R).size F c.weight
    _ ≤ (σ.withheld R B).size F (σ.weight ·.1) := size_le_of_isSimulatedBy F <|
        .of_equiv (Equiv.prodPUnit _).symm (fun _ => rfl) (by simp +contextual [σ])
    _ ≤ _ := σ.excessLE_of_costly a' tight convex hR (by simpa [values] using costly.trans finer)
    _ = _ := by
        simp [σ, Message.baseline]
        ring

end Gaussian.PointedSpread

end
end

/- Original module New.Model.Gaussian.Spreading.Contraction -/
@[expose] public section

/-!
# The contraction lemma

This file proves the inductive step of `Spreading.Main`, which step 3 (Gaussian model) needs to pass
from Liouville's bound to Hadamard's: the bound survives copying a leg to one more point. The name
refers to the proof, which shrinks an auxiliary set. Let `P = ∑ w i u i + λ log ∑ ‖μ‖` run over the
adelic log bounds of step 2 (`adelicLogBounds`), and let them survive copying the leg at each point
`p` of a finite set to `p + k p` (`SpreadSizeLE`). The unit tensor of `m` terms on `S` has size
`m ^ V(S)`.

Main result (`SpreadSizeLE.exists_update`), for homogeneous `F`: if `V(k q) < λ`, the bound
survives adding some new point to `k q`. Idea: a message is a spread tensor with a function of `m`
values known at `q`. Call `S` tight if the log size is at most `P + (V(S) - λ) log m` after any
message is told to `S`; a bare index attains this if `S ⊇ q + k q`. A large disc is tight
(`isTight_of_support_le`). Contract it to a minimal convex tight set `S ⊇ q + k q`. As
`V(S) ≥ λ > V(q + k q)` (`HasPrice.nonneg`), it has an extreme point `v` outside `q + k q`. Cut
off a small cap `B ∋ v`. The rest is not tight, by minimality, so telling `B` costs at most
`V(B) log m` (`Spreading.CutTightSet`). As the cap shrinks, `V(B) → 0` and telling `v` is free
(`exists_notMem_hasPrice_zero`). Telling `v` the class at `q` is adding `v - q` to `k q`.
-/

open Tensor Real Classical Metric TopologicalSpace NonemptyCompacts NumberField
open Function (update)

noncomputable section

namespace Gaussian

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} [F.IsHomogeneous]

namespace PointedSpread

variable {𝒩 : PointedSpread F}

/-- **One more point can learn what `q` knows, at no cost.** Let `F` be homogeneous. In the setting
`𝒩` (`PointedSpread`), Liouville's bound `P` on the log size of a tensor survives copying its factor
(leg) at each point `p` of a finite set to `p + k p`. Let the set `D = q + k q` of copies of the
chosen point `q` have `V(D) < λ`, where `m ^ V(D)` is the size of the unit tensor of `m` terms on
`D` (`ghzRateOn`) and `λ = 𝒩.𝒱.massCoeff` is the coefficient of the log mass in `P`. Then some point
`v ∉ D` has the price `0` (`HasPrice`): the log size is still at most `P` if the partition of the
samples at `v` is refined by the fibres of any function, to a finite set, that is constant on the
parts of the partition at `q`. -/
theorem exists_notMem_hasPrice_zero (narrow : F.ghzRateOn 𝒩.copies < 𝒩.𝒱.massCoeff) :
    ∃ v ∉ 𝒩.copies, 𝒩.HasPrice {v} 0 := by
  -- A large disc `E` contains `D` and all copies of legs, and has a rate above `λ`. It is tight.
  let E₀ := spreadSupport 𝒩.Q 𝒩.k
  obtain ⟨d, small⟩ := F.exists_forall_diam_le 𝒩.𝒱.massCoeff
  obtain ⟨ρ, large, contains⟩ := (𝒩.copies ⊔ E₀).isCompact.isBounded.subset_closedBall_lt d 0
  have radius : 0 ≤ ρ := nonempty_closedBall.1 ((𝒩.copies ⊔ E₀).nonempty.mono contains)
  let E : NonemptyCompacts Plane := ⟨⟨_, isCompact_closedBall 0 ρ⟩, nonempty_closedBall.2 radius⟩
  obtain ⟨left, right⟩ : 𝒩.copies ≤ E ∧ E₀ ≤ E := sup_le_iff.1 contains
  have wide : 𝒩.𝒱.massCoeff < F.ghzRateOn E := lt_of_not_ge fun le => by
    linarith [(diam_closedBall_eq 0 radius).symm.trans_le (small E le)]
  have pos : 0 < 𝒩.𝒱.massCoeff := (F.ghzRateOn_nonneg _).trans_lt narrow
  -- Take a minimal convex tight set `S ⊇ D` in `E`. Its rate exceeds that of `D`.
  have compact : IsCompact {S ∈ Set.Icc 𝒩.copies E | Convex ℝ (S : Set Plane) ∧ 𝒩.IsTight S} :=
    isCompact_Icc.inter_right (isClosed_setOf_convex.inter (isClosed_hasPrice (by fun_prop)))
  obtain ⟨S, inside, ⟨⟨holds, -⟩, convex, tight⟩, minimal⟩ := compact.exists_le_minimal
    ⟨⟨left, le_rfl⟩, convex_closedBall .., isTight_of_support_le pos wide.le right⟩
  have larger : F.ghzRateOn 𝒩.copies < F.ghzRateOn S := narrow.trans_le (sub_nonneg.1 tight.nonneg)
  obtain ⟨v, new, limit⟩ := exists_small_cap
    (mt F.ghzRateOn_le_of_subset_convexHull larger.not_ge) convex holds
  -- The point `v` is a limit of caps `B`. Each has the price `V(B)`, as the rest is not tight.
  suffices 𝒩.HasPrice {v} (F.ghzRateOn {v}) from ⟨v, new, by simpa⟩
  refine closure_minimal ?_ (isClosed_hasPrice F.continuous_ghzRateOn) limit
  rintro B ⟨R, ⟨rest, proper⟩, convex', rfl⟩
  have loose : ¬𝒩.IsTight R := fun tight' =>
    proper.not_ge (minimal ⟨⟨rest, proper.le.trans inside⟩, convex', tight'⟩ proper.le)
  exact tight.hasPrice_of_not_isTight convex rest loose

end PointedSpread

namespace Layout

variable {𝒱 : WeightedValuedPoints K} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane}
  {q : Plane}

/-- **A set of small rate takes one more point** (the contraction lemma). Let `F` be homogeneous.
Copy the partition of a tensor at each point `p` of a finite set `Q` to all points of `p + k p`.
Suppose that Liouville's bound `P = ∑ w i u i + λ log ∑ ‖μ‖` still holds for the logarithms of the
sizes (`SpreadSizeLE`). If for some point `q` the set `k q` has a GHZ rate below `λ`, then the bound
remains true when a suitable point `a ∉ k q` is added to `k q`. -/
theorem SpreadSizeLE.exists_update (keeps : SpreadSizeLE F 𝒱 Q k)
    (narrow : F.ghzRateOn (k q) < 𝒱.massCoeff) :
    ∃ a ∉ k q, SpreadSizeLE F 𝒱 Q (update k q (k q ⊔ {a})) := by
  -- The point `q` may tell its class to a point `v` outside `q + k q`.
  let 𝒩 : PointedSpread F := ⟨keeps, q⟩
  obtain ⟨v, new, free⟩ := 𝒩.exists_notMem_hasPrice_zero (by simpa [𝒩])
  refine ⟨v - q, mt mem_singleton_add.2 new, fun T P price => ?_⟩
  -- The message is the class at `q`, with one more value in case there are no samples.
  let σ : 𝒩.Message (Option (Quotient (T.partitions q))) :=
    { T with
      hasLogBound := price
      value s := some ⟦s⟧
      knows _ _ same := congrArg some (Quotient.sound same) }
  have told : (σ.told {v}).size F σ.weight ≤ exp P := by simpa using free _ σ
  -- A point `p` of the new set `q' + k q'` lies in the old set or is `v`; it knows the class at
  -- `q'`.
  refine (size_le_of_partitionAt F ?_).trans told
  rintro p s t ⟨old, same⟩ q' copied
  obtain rfl | ne := eq_or_ne q'.1 q
  · obtain now | before : p = v ∨ p ∈ 𝒩.copies := by simpa [𝒩, or_comm] using copied
    · exact Quotient.exact (Option.some.inj (same now))
    · exact old q' before
  · exact old q' (by simpa [ne] using copied)

end Layout

end Gaussian


end
end

/- Original module New.Model.Gaussian.Spreading.Main -/
@[expose] public section

/-!
# Liouville's bound survives spreading by one set

This file has the main theorem of the folder, which step 3 (Gaussian model) needs to pass from
Liouville's bound to Hadamard's. Let `F` be a homogeneous geodesic functional on tensors over a ring
of integers, with `log (F T) ≤ P` for every adelic log bound `P = ∑ w i u i + λ log ∑ ‖μ‖`
(`adelicLogBounds`: weights `w i`, local bounds `u i`, coefficients `μ` of `T`, the house `‖·‖`). To
spread `T` by compact sets `k q` is to copy the leg at each point `q` of a finite set `Q` to
`q + k q` and to drop the other legs; `SpreadSizeLE F 𝒱 Q k` says that the log size is still at most
`P`. The vector of `m` ones at `q` has size one and `P = λ log m`, a charge for the number of terms
that Hadamard's bound does not make. Spread, it is the unit tensor on `q + k q`, of log size
`V(k q) log m` for the GHZ rate `V`. So `V(k q) ≤ λ`, and if `V(k q) = λ` the gain on the left
cancels the charge.

Main result (`exists_spreadSizeLE`): one compact set `Λ` with `V(Λ) = λ` keeps the bound for all
`Q`. Idea: by `Spreading.Contraction` a set with `V(k q) < λ` takes one more point. Take an index of
`m` values known at `q`, and call `S ⊇ q + k q` tight if telling the index to all of `S` leaves the
log size at most `P + (V(S) - λ) log m`. A large disc is tight. A minimal convex tight set has
`V(S) ≥ λ`, so it has an extreme point `v` outside `q + k q`, and by minimality telling `v` is free:
`v - q` can be added to `k q`. So for each `Q` a maximal family has `V(k q) = λ` on `Q`
(`exists_forall_mem_ghzRateOn_eq`). Compactness gives families that serve all `Q`
(`spreadsOfFullRate_nonempty`). They form a compact set, convex for Minkowski combinations, on which
the translations `k ↦ k (· + b)` act. A common fixed point is constant; the Markov–Kakutani theorem
in `Lib` needs no subtraction, so it applies to compact sets. Used in
`ProductFormula.LocalFunctional` and `ProductFormula.Rank`.
-/

open Tensor Partitions Real Classical Metric Filter TopologicalSpace NonemptyCompacts NumberField
open Function (update)

noncomputable section

namespace Gaussian.Layout

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K}

variable (F 𝒱) in
/-- The families of compact sets `k q ∋ 0` whose GHZ rates `V(k q)` (`ghzRateOn`) have the largest
possible value `λ = 𝒱.massCoeff`, and for which Liouville's bound `log (F T) ≤ P` survives copying
the leg of `T` at each point `q` of any finite set `Q` to `q + k q` (`SpreadSizeLE`). -/
def spreadsOfFullRate : Set (Plane → NonemptyCompacts Plane) :=
  {k | (∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) = 𝒱.massCoeff) ∧ ∀ Q, SpreadSizeLE F 𝒱 Q k}

variable (F) in
/-- The families `q ↦ k q` of compact sets of the plane that contain zero and have their GHZ rates
(`ghzRateOn`) in a closed set `s` bounded above form a compact set, by the theorems of Blaschke and
Tychonoff. -/
theorem isCompact_forall_ghzRateOn_mem {s : Set ℝ} (hs : IsClosed s) (bounded : BddAbove s) :
    IsCompact {k : Plane → NonemptyCompacts Plane | ∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) ∈ s} := by
  -- The set is a power of `C`, so it is enough that `C` is compact. It is closed, and its members
  -- lie in one ball, because the rate bounds the diameter.
  let C := {S : NonemptyCompacts Plane | 0 ∈ S ∧ F.ghzRateOn S ∈ s}
  have closed : IsClosed C := (isClosed_setOfPred_mem.preimage (.prodMk_right 0)).inter
    (hs.preimage F.continuous_ghzRateOn)
  obtain ⟨l, le⟩ := bounded
  obtain ⟨d, diam_le⟩ := F.exists_forall_diam_le l
  have inside : C ⊆ {S | ↑S ⊆ closedBall (0 : Plane) d} := fun S ⟨zero, rate⟩ p hp =>
    (dist_le_diam_of_mem S.isCompact.isBounded hp zero).trans (diam_le S (le rate))
  have blaschke : IsCompact {S : NonemptyCompacts Plane | ↑S ⊆ closedBall (0 : Plane) d} :=
    isCompact_subsets_of_isCompact (isCompact_closedBall 0 d)
  exact isCompact_pi_infinite fun _ => blaschke.of_isClosed_subset closed inside

/-- The families of full rate form a compact set for pointwise convergence in the Hausdorff
metric. -/
theorem isCompact_spreadsOfFullRate : IsCompact (spreadsOfFullRate F 𝒱) := by
  -- Among the families with rates in `{λ}`, the bounds are a closed condition.
  have keeps : IsClosed {k | ∀ Q, SpreadSizeLE F 𝒱 Q k} :=
    Set.ofPred_forall _ ▸ isClosed_iInter fun _ => isClosed_spreadSizeLE
  exact (isCompact_forall_ghzRateOn_mem F isClosed_singleton bddAbove_singleton).inter_right keeps

variable [F.IsHomogeneous] (hF : F.ObeysLiouville)
include hF

/-- For a finite set `Q` there are compact sets `k q ∋ 0`, of GHZ rate (`ghzRateOn`) at most
`λ = 𝒱.massCoeff`, and equal to `λ` for `q ∈ Q`, such that Liouville's bound `log (F T) ≤ P`
survives copying the leg of `T` at each `q ∈ Q` to `q + k q` (`SpreadSizeLE`). -/
theorem exists_forall_mem_ghzRateOn_eq (Q : Finset Plane) :
    ∃ k, (∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) ≤ 𝒱.massCoeff) ∧ SpreadSizeLE F 𝒱 Q k ∧
      ∀ q ∈ Q, F.ghzRateOn (k q) = 𝒱.massCoeff := by
  -- The families `C` with the first two properties form a nonempty compact set. Take a maximal one.
  let C := {k : Plane → NonemptyCompacts Plane |
    (∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) ≤ 𝒱.massCoeff) ∧ SpreadSizeLE F 𝒱 Q k}
  have compact : IsCompact C :=
    (isCompact_forall_ghzRateOn_mem F isClosed_Iic bddAbove_Iic).inter_right isClosed_spreadSizeLE
  have zero_mem : 0 ∈ C := ⟨fun q => ⟨rfl,
    (spreadSizeLE_zero hF).ghzRateOn_le (Finset.mem_singleton_self q)⟩, spreadSizeLE_zero hF⟩
  obtain ⟨k, -, maximal⟩ : ∃ k, 0 ≤ k ∧ Maximal (· ∈ C) k :=
    compact.exists_le_minimal (α := (Plane → _)ᵒᵈ) zero_mem
  obtain ⟨bounded, keeps⟩ := maximal.prop
  -- If `k q` had a rate below `λ`, it would take one more point `a`; this gives a larger `k' ∈ C`.
  refine ⟨k, bounded, keeps, fun q hq => (bounded q).2.eq_of_not_lt fun narrow => ?_⟩
  obtain ⟨a, new, keeps'⟩ := SpreadSizeLE.exists_update keeps narrow
  set k' := update k q (k q ⊔ {a})
  have lt : k < k' := by simpa [k']
  have rate (q') : F.ghzRateOn (k' q') ≤ 𝒱.massCoeff := by
    obtain rfl | ne := eq_or_ne q' q
    · exact keeps'.ghzRateOn_le hq
    · simpa [k', ne] using (bounded q').2
  have mem : k' ∈ C := ⟨fun q' => ⟨lt.le q' (bounded q').1, rate q'⟩, keeps'⟩
  exact maximal.not_prop_of_gt lt mem

/-- Some family of compact sets `k q ∋ 0`, all of rate `λ`, keeps the bound `SpreadSizeLE` for all
finite sets of points. -/
theorem spreadsOfFullRate_nonempty : (spreadsOfFullRate F 𝒱).Nonempty := by
  -- The families `k Q` have a cluster point as `Q` grows, and closed conditions pass to it.
  choose k bounded keeps full using exists_forall_mem_ghzRateOn_eq (𝒱 := 𝒱) hF
  obtain ⟨k', bounded', limit⟩ :=
    (isCompact_forall_ghzRateOn_mem F isClosed_Iic bddAbove_Iic).exists_mapClusterPt
      (f := atTop) (tendsto_principal.2 (.of_forall bounded))
  refine ⟨k', fun q => ⟨(bounded' q).1, ?rate⟩, fun Q => ?keeps⟩
  case rate =>
    refine (isClosed_eq (f := (F.ghzRateOn <| · q)) (by fun_prop)
      continuous_const).mem_of_mapClusterPt limit ?_
    exact (eventually_finset_mem_atTop q).mono fun Q => full Q q
  case keeps =>
    -- Dropping legs does not raise the size.
    refine isClosed_spreadSizeLE.mem_of_mapClusterPt limit ?_
    filter_upwards [eventually_ge_atTop Q] with Q' le T P price
    exact (size_spread_mono le fun _ _ => le_rfl).trans (keeps Q' T P price)

variable (𝒱) in
/-- **Spreading by one set.** Let `F` be homogeneous and obey Liouville's inequality
`log (F T) ≤ P`, whose right side `P` charges `λ = 𝒱.massCoeff` times the log of the total mass of
the coefficients of the tensor `T`. Then there is one compact set `Λ ⊆ ℝ²` of rate `ghzRateOn Λ = λ`
such that, for all `T` and finite sets `Q`, the inequality remains true when on the left the factor
of `T` at each point `q ∈ Q` is copied to all points of `q + Λ` and the other factors are dropped
(`SpreadSizeLE`). -/
theorem exists_spreadSizeLE : ∃ Λ : NonemptyCompacts Plane,
    F.ghzRateOn Λ = 𝒱.massCoeff ∧ ∀ Q, SpreadSizeLE F 𝒱 Q fun _ => Λ := by
  -- The families of full rate form a convex set `C`, as sizes are log-convex and rates add.
  let C := spreadsOfFullRate F 𝒱
  have convex : Convex ℝ C := by
    intro k ⟨full, keeps⟩ k' ⟨full', keeps'⟩ θ θ' hθ hθ' sum
    refine ⟨fun q => ⟨?zero, ?rate⟩, fun Q T P price => ?keeps⟩
    case zero => exact mem_smul_add_smul.2 ⟨0, (full q).1, 0, (full' q).1, by simp⟩
    case rate => simp [F.ghzRateOn_add, F.ghzRateOn_smul, hθ, hθ', full, full', ← add_mul, sum]
    case keeps =>
      -- Sublevel sets of a convex function are convex.
      exact ((convexOn_size_spread ..).convex_le _ ⟨trivial, keeps Q T P price⟩
        ⟨trivial, keeps' Q T P price⟩ hθ hθ' sum).2
  -- Translations keep `C`, as they keep sizes and log bounds.
  have invariant (b) : ∀ k ∈ C, k ∘ (· + b) ∈ C := by
    refine fun k ⟨full, keeps⟩ => ⟨fun q => full _, fun Q T P price => ?_⟩
    -- Spreading by `k (· + b)` and moving by `b` is moving by `b` and spreading by `k`.
    calc _ ≤ ((T.partitions.push (· + b)).spread (Q.image (· + b)) k).size F T.weight :=
          size_le_of_add F b fun p s t known (q : Q) hq => push_apply.1 (known ⟨q + b, by simp⟩
            (by simpa using hq)) q rfl
      _ ≤ exp P := keeps _ ⟨T.partitions.push (· + b), T.weight⟩ P
          (F.push_add_mem_adelicLogBounds _ price b)
  -- By the Markov–Kakutani theorem `C` contains a family that all translations fix, a constant.
  obtain ⟨k, ⟨full, keeps⟩, fixed⟩ := isCompact_spreadsOfFullRate.exists_forall_comp_eq convex
    (spreadsOfFullRate_nonempty hF) (fun _ _ _ => add_right_comm ..) invariant
  have constant : k = fun _ => k 0 := funext fun q => by simpa using congrFun (fixed q) 0
  exact ⟨k 0, (full 0).2, by rwa [← constant]⟩

end Gaussian.Layout

end
end

/- Original module New.Model.Gaussian.Spreading.Triangle -/
@[expose] public section

/-!
# The gain from spreading a block in a thin triangle

This file, in step 3 (Gaussian model), bounds from below how much the size of a matrix tensor grows
when its legs are copied along a compact set `k`; the gain cancels the number of terms that
Liouville's bound counts in `λ log ∑ ‖μ‖` (`Spreading.Basic`). The unit tensor of `m` terms on `S`
has size `m ^ V(S)`. `Rank.MatrixLayout` draws a matrix on two short edges that run towards `0` from
`A = -(φ, 1 / 2)` and `B = (0, 1 / 2)`, with a random part of `M` patterns; `M φ²` stays fixed while
`M → ∞` (`lateStages`). The point `A` knows the column and `B` the row. A block (`Block`) is a part
of the `n`-th Kronecker power whose rows and columns are single `Sₙ`-orbits, and `N` is the smaller
of its numbers of rows and columns, so `log N = O(n M) = O(n / φ²)`.

Main result (`eventually_size_mul_exp_le`): let the functional `F` be homogeneous and curved, and
let `ε > 0`. At late stages, copying the leg at each `q` to `q + k` raises the log size by at least
`V(k) log N - n ε`. Idea: move `k` so that `0` is the lowest of its rightmost points. `Sₙ` keeps the
block and is transitive on its rows and on its columns, so telling them to `B + k` and `A + k` gains
as much as for a unit tensor of `N` terms, `log N` times the growth of `V`. For `0 < δ < 1` and
small `φ` the convex hull of the new points and `0` contains `k` plus the triangle `δ B, A, B`. So
the growth is at least `V(k)` less the Gromov product of `A` and `δ B` (`gromovProduct`), which is
`O(δ φ²)` by curvature; take `δ` small. Read by the folder `ProductFormula`.
-/

open Finset Tensor Real Topology Filter TopologicalSpace Discrete NumberField
open Fintype (card)
open scoped Pointwise Classical

noncomputable section

/-! ### Compact sets in thin triangles -/

/-- Move the compact set `k` so that the lowest `e` of its rightmost points is the origin. Let
`0 < δ < 1`, `A = -(φ, 1 / 2)` and `B = (0, 1 / 2)`. For small `φ > 0` and all `x ∈ k - e` the point
`δ B + x` lies in the triangle `0`, `A + x`, `B + x`.
```
        B + x
        /| ⋱
       / •   ⋱         • is δ B + x, straight below B + x
      /      0
     /   ⋰
   A + x
```
The point lies just to the right of the steep side from `A + x` to `B + x`, so the third vertex `0`
must lie on the right: the set is to the left of it. For `x` on the vertical axis the point must lie
between `0` and `B + x`, and it does as `x` is above `0`. -/
theorem TopologicalSpace.NonemptyCompacts.exists_eventually_mem_convexHull
    (k : NonemptyCompacts Plane) : ∃ e ∈ k, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ φ in 𝓝 0, 0 < φ →
      ∀ x ∈ {-e} + k, δ • (0, 2⁻¹) + x ∈ convexHull ℝ {0, -(φ, 2⁻¹) + x, (0, 2⁻¹) + x} := by
  obtain ⟨p, hp, right⟩ := k.isCompact.exists_isMaxOn k.nonempty continuousOn_fst
  have face : IsCompact (k ∩ {x | p.1 ≤ x.1} : Set Plane) :=
    k.isCompact.inter_right (isClosed_le continuous_const continuous_fst)
  obtain ⟨e, ⟨he, rightmost : p.1 ≤ e.1⟩, lowest⟩ :=
    face.exists_isMinOn ⟨p, hp, le_refl p.1⟩ continuousOn_snd
  -- No point of `k - e` lies to the right of the origin or straight below it.
  have side : ∀ x ∈ {-e} + k, x.1 ≤ 0 ∧ (0 ≤ x.1 → 0 ≤ x.2) := by
    rintro _ ⟨_, rfl, x, hx, rfl⟩
    simpa using ⟨(right hx).out.trans rightmost, fun le => lowest ⟨hx, rightmost.trans le⟩⟩
  -- So each point lies strictly above `-δ B` or strictly to the left of it. By compactness this
  -- remains true if the vertical through `-δ B` is tilted a little, to the direction `A`.
  refine ⟨e, he, fun δ ⟨pos, lt_one⟩ => ?_⟩
  have left : ∀ᶠ φ in 𝓝 0, ∀ x ∈ {-e} + k, 0 < max (2 * x.2 + δ) (φ * (2 * x.2 + δ) - x.1) :=
    (NonemptyCompacts.isCompact _).eventually_forall_of_forall_eventually fun x hx =>
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by grind [side x hx])
  filter_upwards [left] with φ left hφ x hx
  have nonpos : x.1 ≤ 0 := (side x hx).1
  have below : x.1 ≤ φ * (2 * x.2 + δ) :=
    (lt_max_iff.1 (left x hx)).elim (fun _ => nonpos.trans (by positivity)) (sub_pos.1 · |>.le)
  -- So the barycentric coordinates `w` are nonnegative.
  let w := ![φ * (1 - δ), -x.1 * (1 - δ), φ * (2 * x.2 + δ) - (1 + δ) * x.1]
  have nonneg (i) (_ : i ∈ univ) : 0 ≤ w i := by fin_cases i <;> simp [w] <;> nlinarith
  have total : 0 < ∑ i, w i := sum_pos' nonneg ⟨0, mem_univ _, mul_pos hφ (sub_pos.2 lt_one)⟩
  have mean : univ.centerMass w ![0, -(φ, 2⁻¹) + x, (0, 2⁻¹) + x] = δ • (0, 2⁻¹) + x := by
    rw [centerMass, inv_smul_eq_iff₀ total.ne']
    ext <;> simp [w, Fin.sum_univ_three] <;> ring
  exact mean ▸ centerMass_mem_convexHull _ nonneg total (by simp [Fin.forall_fin_succ])

namespace Gaussian

open Layout Partitions

variable {K κ ι : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} [F.IsHomogeneous]
  {k : NonemptyCompacts Plane}

/-- Let `F` be homogeneous. Let `P` (not a log bound) be the union of the segments from `a` and `b`
to `0`, and let `k` be a compact set such that `d + x` lies in the triangle `0`, `a + x`, `b + x`
for all `x ∈ k`. Adding `a + k` and `b + k` to `P` raises the rate `V = F.ghzRateOn` by at least
`V(k)` less the Gromov product `(‖a‖ + ‖d‖ - ‖d - a‖) / 2` at `0`, for the norm of `F`. -/
theorem ghzRateOn_sub_gromovProduct_le {a b d : Plane}
    (mean : ∀ x ∈ k, d + x ∈ convexHull ℝ {0, a + x, b + x}) :
    let P := edge 1 b ⊔ edge 1 a
    F.ghzRateOn k - F.gromovProduct 0 a d ≤
      F.ghzRateOn (P ⊔ ({a} + k) ⊔ ({b} + k)) - F.ghzRateOn P := by
  -- The convex hull of the union `Y` contains the sum of `k` and the triangle `d a b`.
  intro P
  set Y := P ⊔ ({a} + k) ⊔ ({b} + k)
  have sides : ↑P = segment ℝ b 0 ∪ segment ℝ a 0 := by simp [P, coe_edge]
  have spans : ↑({d, a, b} + k) ⊆ convexHull ℝ (Y : Set Plane) := by
    rintro _ ⟨p, hp, x, hx : x ∈ k, rfl⟩
    have corners : {0, a + x, b + x} ⊆ (Y : Set Plane) := by
      simp [Y, Set.insert_subset_iff, right_mem_segment, *]
    obtain rfl | vertex := hp
    · exact convexHull_mono corners (mean x hx)
    · exact subset_convexHull _ _ (corners (.inr (by simpa using vertex)))
  have sum : F.ghzRateOn {d, a, b} + F.ghzRateOn k ≤ F.ghzRateOn Y :=
    (F.ghzRateOn_add ..).ge.trans (F.ghzRateOn_le_of_subset_convexHull spans)
  -- Adding `0` to the triangle `d a b` costs at most half the detour from `a` to `d`.
  have corner := calc F.ghzRateOn P
    _ ≤ F.ghzRateOn {0, d, a, b} :=
        F.ghzRateOn_le_of_subset_convexHull (by simp [sides, segment_subset_convexHull])
    _ ≤ F.ghzRateOn {d, a, b} + F.gromovProduct 0 a d := by
        apply F.ghzRateOn_insert_le <;> simp
  linarith

/-! ### Blocks -/

variable [Fintype κ] [Fintype ι] {n : ℕ}

/-- The log of the smaller of the numbers of rows and of columns of the block of `x` in a Kronecker
power (`Block`). Here `x` is a sequence of triples (row, column, random part), and the type `A` of
the random parts is `Patterns S` in use. The rows of the block are the rearrangements of the
sequence `row ∘ x` of pairs (row, random part); likewise for the columns. -/
abbrev logCardMinRowsColumns {A : Type} [Fintype A] (x : Fin n → κ × ι × A) : ℝ :=
  min (log (card (rearrangements (row ∘ x)))) (log (card (rearrangements (Prod.snd ∘ x))))

/-- Let the stage `S` (`Stage`) draw the matrix `m`, with row labels `b` and column labels `a`, on
two edges in the plane. Take the block of the sequence `x` in the `n`-th Kronecker power (`Block`),
with its partition `E` of the samples at each point of the plane (`blockLayout`), and let `N` be the
smaller of its numbers of rows and columns. Let the compact set `P` contain the two edges, and let
`C` and `R` be compact sets. Refine the partitions at the points of `C` so that they separate
different columns, and those at the points of `R` so that they separate different rows. For
homogeneous `F` this multiplies the size (`Layout.size`) by at least `N ^ (V(P ∪ C ∪ R) - V(P))`,
for `V = F.ghzRateOn`. The model is an index with `N` values known on `P`, whose size grows from
`N ^ V(P)` to `N ^ V(P ∪ C ∪ R)`. -/
theorem size_mul_exp_le_size_refineByFibres_block {S b a} {x : Fin n → κ × ι × Patterns S}
    (m : Matrix κ ι (𝓞 K)) {P} (inside : S.fullEdges ≤ P) (C R) :
    let E := blockLayout b a x
    let μ := blockCoeff x m
    E.size F μ * exp ((F.ghzRateOn (P ⊔ C ⊔ R) - F.ghzRateOn P) * logCardMinRowsColumns x) ≤
      ((E.refineByFibres Block.column C).refineByFibres Block.row R).size F μ := by
  -- Permuting the positions is a symmetry, transitive on rows and on columns.
  intro E μ
  set L := E.refineByFibres Block.column C
  have coeff_smul (τ : Equiv.Perm (Fin n)) (y) : μ (τ • y) = μ y :=
    τ.symm.prod_comp fun l => m (y.1 l).1 (y.1 l).2.1
  have symmetric (τ : Equiv.Perm (Fin n)) (p s t) :
      E.partitionAt p s t ↔ E.partitionAt p (τ • s) (τ • t) := .symm <|
    τ.symm.forall_congr_right (q := fun l => (arrayLayout S b a).partitionAt p (s.1 l) (t.1 l))
  have symmetric' (τ : Equiv.Perm (Fin n)) (p s t) :
      L.partitionAt p s t ↔ L.partitionAt p (τ • s) (τ • t) :=
    and_congr (symmetric τ ..) (by simp)
  -- So each of the two steps gains the growth of the rate.
  set V := F.ghzRateOn
  let columns := log (card (rearrangements (Prod.snd ∘ x)))
  let rows := log (card (rearrangements (row ∘ x)))
  have first : E.size F μ * exp ((V (P ⊔ C) - V P) * columns) ≤ L.size F μ :=
    size_mul_exp_le_size_refineByFibres_of_smul F blockLayout_column inside symmetric coeff_smul
  have second : L.size F μ * exp ((V (P ⊔ C ⊔ R) - V (P ⊔ C)) * rows) ≤
      (L.refineByFibres Block.row R).size F μ :=
    size_mul_exp_le_size_refineByFibres_of_smul F (inf_le_left.trans blockLayout_row)
      (sup_le_sup_right inside _) symmetric' coeff_smul
  have gains : (V (P ⊔ C ⊔ R) - V P) * min rows columns ≤
      (V (P ⊔ C) - V P) * columns + (V (P ⊔ C ⊔ R) - V (P ⊔ C)) * rows := by
    rw [← sub_add_sub_cancel' (V (P ⊔ C)), add_mul]
    gcongr <;> simp [V, F.ghzRateOn_mono]
  grw [gains, exp_add, ← mul_assoc, first, second]
  exact size_nonneg ..

/-! ### Late stages -/

variable [F.IsCurved] {ε : ℝ} (hε : 0 < ε)
include hε

variable (κ k) in
/-- **The growth of the rate.** Let `F` be homogeneous and curved, `V = F.ghzRateOn` and `ε > 0`. A
compact set `k` has a point `e` with the following property; put `k' = k - e`. A `Stage` gives a
thin triangle `0 A B`, with `A = S.columnStart` and `B = rowStart`, and a finite set `Patterns S`
whose log cardinality grows like the inverse square of the width. Let `P` be the union of the sides
`A 0` and `B 0`. As the width tends to zero (`lateStages`),
`V(P ∪ (A + k') ∪ (B + k')) - V(P) ≥ V(k') - η` for some `η ≥ 0` with `η log D ≤ ε`, where
`D = #(κ × Patterns S)`. A block of an `n`-th Kronecker power has at most `D ^ n` rows, so the error
`η` costs it at most `n ε`. -/
theorem exists_eventually_ghzRateOn_sub_le : ∃ e ∈ k, ∀ᶠ S in lateStages, ∃ η ≥ 0,
    let P := edge 1 rowStart ⊔ edge 1 S.columnStart
    let k' := {-e} + k
    η * log (card (κ × Patterns S)) ≤ ε ∧ F.ghzRateOn k' - η ≤
      F.ghzRateOn (P ⊔ ({S.columnStart} + k') ⊔ ({rowStart} + k')) - F.ghzRateOn P := by
  -- Fix the share `2 u` that the edges cover and the sites `I`, and let the number `M` of patterns
  -- in a sample grow. The log is at most `M ℓ`.
  obtain ⟨e, he, inside⟩ := k.exists_eventually_mem_convexHull
  refine ⟨e, he, eventually_lateStages (.of_forall fun I => ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  let ℓ := log (card (κ × Pattern I))
  have log_card {M : ℕ} (hM : 1 ≤ M) : log (card (κ × (Fin M → Pattern I))) ≤ M * ℓ := by
    have count : card (κ × (Fin M → Pattern I)) ≤ card (κ × Pattern I) ^ M := by
      grw [Fintype.card_prod, Fintype.card_prod, mul_pow, ← Nat.le_self_pow (by omega),
        Fintype.card_pi_const]
    simpa only [Nat.cast_pow, log_pow] using log_natCast_le_log_natCast count
  -- Take for `η` the Gromov product of `A` and `δ B`. By curvature `M η` tends to `limit δ`, which
  -- vanishes at `δ = 0`.
  let limit (δ : ℝ) := 4 * δ / (1 + δ) / u ^ 4
  obtain ⟨δ, small, hδ⟩ : ∃ δ, limit δ * ℓ < ε ∧ δ ∈ Set.Ioo 0 1 := by
    have near : ∀ᶠ δ in 𝓝 0, limit δ * ℓ < ε :=
      ContinuousAt.eventually_lt (by fun_prop (disch := simp)) continuousAt_const (by simpa [limit])
    exact ((near.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  let η (M) := F.gromovProduct 0 (-(width u M, 2⁻¹)) (δ • rowStart)
  have converges : Tendsto (fun M : ℕ => M * η M) atTop (𝓝 (limit δ)) := by
    simpa only [one_smul, mul_one] using tendsto_mul_gromovProduct F u one_pos hδ.1
  -- For large `M` the error is small, and the triangle is thin enough for the growth of the rate.
  have error : ∀ᶠ M : ℕ in atTop, M * η M * ℓ ≤ ε :=
    (converges.mul_const ℓ).eventually_le_const small
  filter_upwards [error, (tendsto_width u).eventually (inside δ hδ), eventually_ge_atTop 1]
    with M error thin hM
  have nonneg : 0 ≤ η M := F.gromovProduct_nonneg ..
  refine ⟨η M, nonneg, ?_, ghzRateOn_sub_gromovProduct_le (thin (by positivity))⟩
  calc η M * log (card (κ × (Fin M → Pattern I)))
    _ ≤ η M * (M * ℓ) := by grw [log_card hM]
    _ ≤ ε := by linarith

variable (k) in
/-- **The gain from spreading.** Let `F` be homogeneous and curved. Let `k` be compact,
`V = F.ghzRateOn`, and `ε > 0` an allowed error (not the parameter `S.ε`). At late stages the
following holds for each block (`Block`, a type class) of each `n`-th Kronecker power of the
labelled matrix `m`; let `N` be the smaller of its numbers of rows and columns. Keep a finite set
`P` of its legs and spread them by `k` (`Partitions.spread`): give all points of `q + k` the
partition at `q`, for each `q ∈ P`. A bound `r` for the sizes (`Layout.size`) of all these tensors
is at least `exp (V(k) log N - n ε)` times the size of the block. -/
theorem eventually_size_mul_exp_le (b a) (m : Matrix κ ι (𝓞 K)) :
    ∀ᶠ S in lateStages, ∀ (n : ℕ) (x : Fin n → κ × ι × Patterns S) r,
      let E := blockLayout b a x
      let μ := blockCoeff x m
      (∀ P, (E.partitionAt.spread P fun _ => k).size F μ ≤ r) →
        E.size F μ * exp (F.ghzRateOn k * logCardMinRowsColumns x - n * ε) ≤ r := by
  obtain ⟨e, he, growth⟩ := exists_eventually_ghzRateOn_sub_le (F := F) κ k hε
  filter_upwards [growth, tendsto_ε.eventually (eventually_mem_Ioo 0)]
    with S ⟨η, hη, thin, grows⟩ ⟨_, (short : 2 * S.ε < 1)⟩ n x r E μ bound
  -- Tell the column to `A + k'` and the row to `B + k'`, for `k' = k - e`.
  set k' := {-e} + k
  set A := S.columnStart
  set B := rowStart
  let L := (E.refineByFibres Block.column ({A} + k')).refineByFibres Block.row ({B} + k')
  have rows : log (card (rearrangements (row ∘ x))) ≤ n * log (card (κ × Patterns S)) := by
    simpa using log_natCast_le_log_natCast (set_fintype_card_le_univ (rearrangements (row ∘ x)))
  have error : η * logCardMinRowsColumns x ≤ n * ε := by
    grw [← thin, mul_left_comm, ← rows, logCardMinRowsColumns, min_le_left]
  have gain : E.size F μ * exp (F.ghzRateOn k * logCardMinRowsColumns x - n * ε) ≤ L.size F μ := by
    have nonneg : 0 ≤ E.size F μ := size_nonneg ..
    grw [← error, ← sub_mul, ← F.ghzRateOn_singleton_add k (-e), grows]
    exact size_mul_exp_le_size_refineByFibres_block m
      (sup_le_sup (edge_mono short.le) (edge_mono short.le)) ..
  -- Take finitely many points `Q`. Keep the partitions at `Q`, `A` and `B`, and spread them by `k`.
  refine gain.trans (ciSup_le fun Q => ?_)
  let T := E.partitionAt.spread (Q ∪ {A, B}) fun _ => k
  -- Then `q + e` knows the class at `q ∈ Q`, as `e ∈ k`, and the row or column told to `q`.
  have moved {o q} (hq : q ∈ {o} + k') : q + e ∈ {o} + k := by
    simpa [k', ← SetLike.mem_coe, add_comm e, add_assoc] using hq
  have finer (q : Q) : T.partitionAt (q + e) ≤ L.partitionAt q := by
    refine fun s t known => ⟨⟨?own, fun hq => ?column⟩, fun hq => ?row⟩
    case own => exact spread_le (by simp) ⟨_, rfl, e, he, rfl⟩ known
    case column => exact blockLayout_column (spread_le (by simp [A]) (moved hq) known)
    case row => exact blockLayout_row (spread_le (by simp [B]) (moved hq) known)
  -- So `T` bounds the translate by `e` of the tensor on `Q`, which has the same value.
  have le := comap_le_size F (μ := μ) finer
  rw [F.comap_add_const] at le
  exact le.trans (bound _)

end Gaussian


end
end

/- Original module Definitions.NumberField.Place -/
@[expose] public section

/-!
# Places of a number field

One type for the infinite places and the primes of a number field `K`, with the normalised absolute
value `‖x‖_w`, for which the product formula `∏_w ‖x‖_w = 1` (`x ≠ 0`) holds without weights. At a
complex place `‖x‖_w = |σ x| ^ 2` is the square of an absolute value, not an absolute value. Local
heights (`Definitions.Variety.WeilFunction`) are functions of a place.
-/

open IsDedekindDomain

namespace NumberField

/-- A place of a number field: an infinite place or a nonzero prime of the ring of integers. -/
inductive Place (K : Type*) [Field K] [NumberField K]
  /-- A real or complex place. -/
  | infinite (v : InfinitePlace K)
  /-- A nonzero prime ideal of the ring of integers. -/
  | finite (v : HeightOneSpectrum (𝓞 K))

namespace Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
/-- The place of `K` below a place of an extension `L`: the restriction of an infinite place, or
the intersection of a prime with the ring of integers of `K`. -/
noncomputable def under : Place L → Place K
  | infinite v => infinite (v.comap (algebraMap K L))
  | finite v => finite (v.under (𝓞 K))

/-- The normalised absolute value `‖x‖_w`: it is `|σ x|` at a real place, `|σ x| ^ 2` at a complex
place (`σ` an embedding of the place), and `N(𝔭) ^ (-ord_𝔭 x)` at a prime `𝔭`; it is `0` for
`x = 0`. If `w` is a place of `L` above `v`, then `‖x‖_w = ‖x‖_v ^ [L_w : K_v]` for `x` in `K`. -/
noncomputable def norm : Place K → K → ℝ
  | infinite v, x => v x ^ v.mult
  | finite v, x => FinitePlace.mk v x

/-- The logarithm `log N(𝔭)` of the number of elements of the residue field of a prime `𝔭`, which is
`-log ‖π‖_𝔭` for a uniformiser `π`. It is `0` at an infinite place. -/
noncomputable def logNorm : Place K → ℝ
  | infinite _ => 0
  | finite v => v.logNorm

/-- The bound `max (‖N‖_w, ‖N‖_w⁻¹) ≥ 1` that a positive integer `N` gives at the place `w`. It is
`1` at the primes that do not divide `N`, so its logarithm is zero at almost all places, and the
same `N` gives a bound at the places of every number field. Conversely, for every function `γ` on
the places of `K` that is zero at almost all of them (an `M_K`-constant in the sense of Lang) some
`N` has `log (w.bound N) ≥ [L_w : K_v] γ v` at every place `w` above `v` of every finite extension
`L` of `K`. -/
noncomputable def bound (w : Place K) (N : ℕ+) : ℝ :=
  max (w.norm ((N : ℕ) : K)) (w.norm ((N : ℕ) : K))⁻¹

end Place

end NumberField

end

/- Original module Lib.NumberField.Place.Basic -/
@[expose] public section

/-!
# Places of a number field

This file lets a local estimate be stated once for the infinite places and the primes of a number
field `K`. Averages over the places and the product formula (`Lib.NumberField.Place.Average`),
heights and the other files of this folder are built on it. The absolute value `w.abs` of a place
`w` extends the usual real or `p`-adic one of `ℚ`, so it is compatible with field extensions
(`Place.abs_algebraMap`); the local degree `[K_w : ℚ_p]` is the weight of `w` in sums instead. The
exponent `w.arch` is `1` at an infinite place and `0` at a prime, so that the triangle inequality
reads `|x + y| ≤ 2 ^ w.arch * max |x| |y|` at every place
(`AbsoluteValue.add_le_two_pow_arch_mul_max`).

For a prime `v`, `v.ord x` is the order of `x`, `v.p` the prime number `p` below `v`, and
`v.logNorm` the logarithm of its norm (`Lib.NumberField.Order`). The numbers `log |x|_v` form the
*value group*, written additively: the integer multiples of its *step* `(log p) / e`
(`valueGroupStep`), for `e` the ramification index. So a strict inequality between two of them
improves by one step (`Place.le_sub_valueGroupStep`). The variants of this lemma are used for the
simple poles and truncated counts in the proofs of abc and Vojta's inequality.

Reference: Bombieri, Gubler, Heights in Diophantine Geometry, 2006.
-/

open Module Function Real IsDedekindDomain

/-- The Leibniz bound in exponential form. If the entries of an `n × n` matrix satisfy
`|A i j| ≤ exp (a i + b j)`, then `|det A| ≤ exp (∑ a i + ∑ b j)`, up to a factor `n!` if `w` is
archimedean. -/
theorem AbsoluteValue.det_le_exp {K ι : Type*} [Field K] (w : AbsoluteValue K ℝ) [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {a b : ι → ℝ} (hA : ∀ i j, w (A i j) ≤ exp (a i + b j)) :
    w A.det ≤ exp (∑ i, a i + ∑ j, b j + w.arch * log (Fintype.card ι).factorial) := by
  grw [w.apply_det_le (by simpa only [exp_add] using hA), ← exp_sum, ← exp_sum, ← exp_add,
    exp_add _ (_ * _), exp_nat_mul, ← le_exp_log, mul_comm]

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace Place

/-- The degree `[K_w : ℚ_p]` of the completion at `w` over the completion of `ℚ` below it. It is the
weight of `w` in the product formula and in heights. The local degrees of the places above a place
of `ℚ` add up to `[K : ℚ]`. It is defined without completions: as `mult` at an infinite place, and
as ramification index times inertia degree at a prime. -/
noncomputable def localDegree : Place K → ℕ
  | infinite v => v.mult
  | finite v => v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg ℤ

/-- The step of the value group. At a prime above `p` with ramification index `e` it is
`(log p) / e = -log |π|` for a uniformiser `π`, the positive generator of the group of the
`log |x|`. At an infinite place it is zero. -/
noncomputable def valueGroupStep : Place K → ℝ
  | infinite _ => 0
  | finite v => log v.p / v.asIdeal.ramificationIdx (𝓞 ℚ)

theorem valueGroupStep_finite_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < (finite v).valueGroupStep :=
  div_pos (log_pos (mod_cast v.prime_p.one_lt))
    (mod_cast v.asIdeal.ramificationIdx_pos _)

theorem valueGroupStep_nonneg : ∀ w : Place K, 0 ≤ w.valueGroupStep
  | infinite _ => le_rfl
  | finite v => (valueGroupStep_finite_pos v).le

/-- The absolute value of a place, extending the usual real or `p`-adic absolute value of `ℚ`. At an
infinite place it is `|σ x|` for a complex embedding `σ`. At a prime above `p` with ramification
index `e` it is `p ^ (-ord x / e)` for `x ≠ 0`; for example `|1 + i| = 2 ^ (-1 / 2)` at the prime of
`ℚ(i)` above `2`. -/
protected noncomputable def abs : Place K → AbsoluteValue K ℝ
  | infinite v => v.val
  | finite v => v.adicAbv (b := ⟨exp (finite v).valueGroupStep, (exp_pos _).le⟩)
      (by exact_mod_cast one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))

/-- The exponent `1` at infinite places and `0` at finite ones (`AbsoluteValue.arch`). -/
noncomputable abbrev arch (w : Place K) : ℕ := w.abs.arch

@[simp] theorem arch_infinite (v : InfinitePlace K) : (infinite v).arch = 1 :=
  AbsoluteValue.arch_eq_one (v.map_natCast 2)

@[simp] theorem arch_finite (v : HeightOneSpectrum (𝓞 K)) : (finite v).arch = 0 :=
  ite_eq_left (v.isNonarchimedean_adicAbv _)

@[simp] theorem valueGroupStep_infinite (v : InfinitePlace K) :
    (infinite v).valueGroupStep = 0 := rfl

@[simp] theorem abs_infinite (v : InfinitePlace K) (x : K) : (infinite v).abs x = v x := rfl

@[simp] theorem under_infinite (v : InfinitePlace L) :
    (infinite v).under K = infinite (v.comap (algebraMap K L)) := rfl

@[simp] theorem under_finite (v : HeightOneSpectrum (𝓞 L)) :
    (finite v).under K = finite (v.under (𝓞 K)) := rfl

theorem under_self (w : Place K) : w.under K = w := by
  cases w <;> rfl

@[simp] theorem arch_under (w : Place L) : (w.under K).arch = w.arch := by
  cases w <;> simp

theorem localDegree_pos (w : Place K) : 0 < w.localDegree := by
  cases w with
  | infinite v => exact v.mult_pos
  | finite v => exact mul_pos (v.asIdeal.ramificationIdx_pos _) (v.asIdeal.inertiaDeg_pos ℤ)

/-- The step of the prime below `w` is the step of `w` times the relative ramification index. -/
theorem valueGroupStep_under (w : HeightOneSpectrum (𝓞 L)) :
    ((finite w).under K).valueGroupStep = w.asIdeal.ramificationIdx (𝓞 K) *
    (finite w).valueGroupStep := by
  have he : 0 < w.asIdeal.ramificationIdx (𝓞 K) := w.asIdeal.ramificationIdx_pos (𝓞 K)
  simp only [under_finite, valueGroupStep, w.p_under,
    (w.under (𝓞 K)).asIdeal.ramificationIdx_tower (R := 𝓞 ℚ) w.asIdeal, Nat.cast_mul]
  field_simp

/-- The step of the prime `p` of `ℚ` below `v` is `log p`. -/
theorem valueGroupStep_under_rat (v : HeightOneSpectrum (𝓞 K)) :
    ((finite v).under ℚ).valueGroupStep = log v.p := by
  rw [valueGroupStep_under]
  exact mul_div_cancel₀ _ (mod_cast (v.asIdeal.ramificationIdx_pos _).ne')

/-- At a prime `v` the local degree `e f` times the step `(log p) / e` is `log N(v) = f log p`. -/
theorem localDegree_mul_valueGroupStep (v : HeightOneSpectrum (𝓞 K)) :
    (finite v).localDegree * (finite v).valueGroupStep = v.logNorm := by
  rw [localDegree, Nat.cast_mul, mul_right_comm, ← valueGroupStep_under, valueGroupStep_under_rat,
    v.logNorm_eq_inertiaDeg_mul, mul_comm]

variable (K) in
/-- The step of a place is at most that of the place below it. -/
theorem valueGroupStep_le_valueGroupStep_under (w : Place L) :
    w.valueGroupStep ≤ (w.under K).valueGroupStep := by
  cases w with
  | infinite v => exact valueGroupStep_nonneg _
  | finite v =>
    rw [valueGroupStep_under]
    exact le_mul_of_one_le_left (valueGroupStep_nonneg _)
      (mod_cast v.asIdeal.ramificationIdx_pos (𝓞 K))

/-! ### The values at a prime -/

section Finite

variable (v : HeightOneSpectrum (𝓞 K))

theorem isNonarchimedean_abs_finite : IsNonarchimedean (finite v).abs :=
  v.isNonarchimedean_adicAbv _

/-- The `v`-adic absolute value with base `b` of a nonzero number of order `n` is `b ^ (-n)`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.adicAbv_eq_exp {b : NNReal} (hb : 1 < b) {x : K}
    (hx : x ≠ 0) : v.adicAbv hb x = exp (-(v.ord x * log b)) :=
  calc v.adicAbv hb x = b ^ WithZero.log (v.valuation K x) :=
        congrArg NNReal.toReal (WithZeroMulInt.toNNReal_neg_apply hb.ne_bot (by simpa using hx))
    _ = _ := by
        rw [← rpow_intCast, rpow_def_of_pos (mod_cast hb.pos)]
        simp [HeightOneSpectrum.ord, Valuation.ord, mul_comm]

/-- At a prime, a nonzero number of order `n` has absolute value `exp (-n * step)`. -/
theorem abs_finite_eq_exp {x : K} (hx : x ≠ 0) :
    (finite v).abs x = exp (-(v.ord x * (finite v).valueGroupStep)) :=
  (v.adicAbv_eq_exp _ hx).trans congr(exp (-(_ * $(log_exp _))))

/-- At a prime, `log |x|` is minus the order of `x` times the step. For `x = 0` both sides are zero
by convention. -/
theorem log_abs_finite (x : K) :
    log ((finite v).abs x) = -(v.ord x * (finite v).valueGroupStep) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_finite_eq_exp v hx, log_exp]

/-- The absolute value of a prime `v` orders numbers as the `v`-adic valuation does. -/
theorem abs_finite_le_iff {x y : K} :
    (finite v).abs x ≤ (finite v).abs y ↔ v.valuation K x ≤ v.valuation K y :=
  (WithZeroMulInt.toNNReal_strictMono (one_lt_exp_iff.mpr (valueGroupStep_finite_pos v))).le_iff_le

theorem abs_finite_le_one_iff {x : K} : (finite v).abs x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using abs_finite_le_iff v (x := x) (y := 1)

theorem abs_finite_lt_one_iff {x : K} : (finite v).abs x < 1 ↔ v.valuation K x < 1 := by
  simpa using (abs_finite_le_iff v (x := 1) (y := x)).not

theorem abs_finite_eq_one_iff {x : K} : (finite v).abs x = 1 ↔ v.valuation K x = 1 := by
  simp only [eq_iff_le_not_lt, abs_finite_le_one_iff, abs_finite_lt_one_iff]

/-- A number has absolute value at most `exp (n * step)` at a prime if and only if it has a pole of
order at most `n` there. -/
theorem abs_finite_le_exp_mul_valueGroupStep_iff {x : K} {n : ℤ} :
    (finite v).abs x ≤ exp (n * (finite v).valueGroupStep) ↔ v.valuation K x ≤ WithZero.exp n := by
  -- Both bounds are the values of a number `y` of order `-n`.
  obtain ⟨y, ne, ord_eq⟩ := v.exists_ord_eq K (-n)
  simpa [abs_finite_eq_exp v ne, v.valuation_eq_exp_neg_ord ne, ord_eq] using
    abs_finite_le_iff v (y := y)

/-- An algebraic integer has absolute value at most `1` at every prime. -/
theorem abs_finite_le_one_of_isIntegral {x : K} (hx : IsIntegral ℤ x) : (finite v).abs x ≤ 1 :=
  (abs_finite_le_one_iff v).mpr (v.valuation_le_one (⟨x, hx⟩ : 𝓞 K))

/-! ### The value group and its step

Here `w` is any place, and `v` is a prime. -/

/-- The value group of a place, written additively: the group of the numbers `log |x|` for `x ≠ 0`
in the completion. At a prime it consists of the integer multiples of the step. At an infinite place
it is all of `ℝ` and the step is `0`, so that the lemmas on steps hold there trivially. -/
noncomputable def valueGroup : Place K → AddSubgroup ℝ
  | infinite _ => ⊤
  | finite v => .zmultiples (finite v).valueGroupStep

variable (w : Place K) {a b : ℝ}

@[simp] theorem log_abs_mem (x : K) : log (w.abs x) ∈ w.valueGroup := by
  cases w <;> simp [valueGroup, log_abs_finite]

@[simp] theorem log_iSup_abs_mem {ι : Type*} [Finite ι] (x : ι → K) :
    log (⨆ i, w.abs (x i)) ∈ w.valueGroup := by
  cases isEmpty_or_nonempty ι
  · simp
  -- The supremum is attained.
  obtain ⟨i, attained⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  simp [← attained]

@[simp] theorem valueGroupStep_mem : w.valueGroupStep ∈ w.valueGroup := by
  cases w <;> simp [valueGroup]

@[simp] theorem arch_mul_mem (t : ℝ) : w.arch * t ∈ w.valueGroup := by cases w <;> simp [valueGroup]

/-- The value group is closed under multiplication by natural numbers. -/
theorem natCast_mul_mem (ha : a ∈ w.valueGroup) (n : ℕ) : n * a ∈ w.valueGroup := by
  simpa using nsmul_mem ha n

/-- **A strict inequality gains a step.** If `a < b` both lie in the value group, then `a` is at
most `b` minus the step of the value group. At an infinite place the step is zero. The lemmas below
are variants of this one. -/
theorem le_sub_valueGroupStep (ha : a ∈ w.valueGroup) (hb : b ∈ w.valueGroup) (lt : a < b) :
    a ≤ b - w.valueGroupStep := by
  obtain w | v := w
  · simpa using lt.le
  obtain ⟨⟨m, rfl⟩, n, rfl⟩ := And.intro ha hb
  have pos := valueGroupStep_finite_pos v
  simpa [← sub_one_mul, pos, le_sub_iff_add_le] using mod_cast (zsmul_lt_zsmul_iff_left pos).1 lt

/-- A positive element of the value group is at least the step. -/
theorem valueGroupStep_le (ha : a ∈ w.valueGroup) (pos : 0 < a) : w.valueGroupStep ≤ a :=
  sub_nonneg.1 (w.le_sub_valueGroupStep (zero_mem _) ha pos)

/-- If `x ≠ 0` and `|x| ≠ 1`, then `|log |x||` is at least the step. -/
theorem valueGroupStep_le_abs_log {x : K} (hx : x ≠ 0) (ne : w.abs x ≠ 1) :
    w.valueGroupStep ≤ |log (w.abs x)| :=
  w.valueGroupStep_le (by simp) (abs_pos.2 (log_ne_zero_of_pos_of_ne_one (w.abs.pos hx) ne))

/-- A strict bound for an absolute value gains a step: if `|x| < exp a` with `a` in the value group,
then `|x| ≤ exp (a - step)`. -/
theorem abs_le_exp_sub_valueGroupStep {x : K} (ha : a ∈ w.valueGroup) (lt : w.abs x < exp a) :
    w.abs x ≤ exp (a - w.valueGroupStep) := by
  obtain rfl | ne := eq_or_ne x 0
  · simp [exp_nonneg]
  rw [← log_lt_iff_lt_exp (w.abs.pos ne)] at lt
  exact le_exp_of_log_le (w.le_sub_valueGroupStep (w.log_abs_mem x) ha lt)

/-- No absolute value lies strictly between `exp (-step)`, that of a uniformiser, and `1`. -/
theorem abs_le_exp_neg_valueGroupStep {x : K} (lt : w.abs x < 1) :
    w.abs x ≤ exp (-w.valueGroupStep) := by
  simpa using w.abs_le_exp_sub_valueGroupStep (zero_mem _) (by simpa)

/-- A number of absolute value less than `exp step`, that of a simple pole, is integral at `v`. -/
theorem valuation_le_one_of_abs_lt {c : K} (lt : (finite v).abs c < exp (finite v).valueGroupStep) :
    v.valuation K c ≤ 1 := by
  simpa [abs_finite_le_one_iff] using abs_le_exp_sub_valueGroupStep _ (valueGroupStep_mem _) lt

/-- **A ball of numbers of given size.** Let `σ` be the step `-log |π|` at a prime with uniformiser
`π`, and `1` at an infinite place. For every real `y` there is a ball of radius `exp (-y - 2 σ)`
whose members are nonzero and have an order `-log |u|` in `(y, y + σ]`. -/
theorem exists_ball_neg_log_abs_sub_mem_Ioc (y : ℝ) :
    ∃ c : K, ∀ u, w.abs (u - c) ≤ exp (-y - 2 * (w.valueGroupStep + w.arch)) →
      u ≠ 0 ∧ -log (w.abs u) - y ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) := by
  obtain w | v := w
  · -- At infinity the ball fits between `exp (-y - 1)` and `exp (-y)`, as `e + 2 < e ^ 2`. Take a
    -- rational centre.
    have room : exp (-y - 1) + exp (-y - 2) < exp (-y) - exp (-y - 2) := by
      simp only [exp_sub, show exp 2 = exp 1 ^ 2 by simp]
      field_simp
      nlinarith [exp_one_gt_two]
    obtain ⟨c, lower, upper⟩ := exists_rat_btwn room
    have abs_c : w c = c := by
      rw [w.map_ratCast, ← Rat.norm_cast_real, norm_of_nonneg (lower.le.trans' (by positivity))]
    refine ⟨c, fun u near ↦ ?_⟩
    have close : |w u - w c| ≤ exp (-y - 2) :=
      (w.1.abs_abv_sub_le_abv_sub u c).trans (by simpa using! near)
    have pos : 0 < w u := by grind [exp_pos (-y - 1)]
    have mem : -log (w u) - y ∈ Set.Ioc 0 1 := by
      grind [log_lt_iff_lt_exp (y := -y) pos, le_log_iff_exp_le (x := -y - 1) pos]
    simpa using And.intro (InfinitePlace.pos_iff.1 pos) mem
  · -- At a prime take a centre of the wanted order. The radius is smaller, so `|u| = |c|`.
    obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ioc (valueGroupStep_finite_pos v) (-y) 0).exists
    obtain ⟨c, ne, rfl⟩ := v.exists_ord_eq K m
    refine ⟨c, fun u near ↦ ?_⟩
    have lt : (finite v).abs (u - c) < (finite v).abs c := by
      grw [near, ← lt_log_iff_exp_lt ((finite v).abs.pos ne), log_abs_finite]
      grind [valueGroupStep_finite_pos v, arch_finite]
    have eq : (finite v).abs u = (finite v).abs c := by
      simpa using (isNonarchimedean_abs_finite v).add_eq_right_of_lt (by simp) lt
    exact ⟨fun zero ↦ by simpa [zero, ne] using eq.symm,
      by simpa [eq, log_abs_finite v c, neg_add_eq_sub] using hm⟩

/-- For every real `y` there is `c ≠ 0` such that `-log |c| - y` is positive, and at most the step
`(log p) / e` of the value group at a prime, and at most `1` at an infinite place. -/
theorem exists_neg_log_abs_sub_mem_Ioc (y : ℝ) :
    ∃ c : Kˣ, -log (w.abs c) - y ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) :=
  have ⟨c, ball⟩ := w.exists_ball_neg_log_abs_sub_mem_Ioc y
  have ⟨ne, order⟩ := ball c (by simp [exp_nonneg])
  ⟨.mk0 c ne, order⟩

/-! ### Comparison with the `p`-adic and with Mathlib's absolute value -/

/-- At a prime above `p` the absolute value of `p` is `1 / p`: its order is the ramification index
`e`, and the step is `(log p) / e`. -/
theorem abs_finite_p : (finite v).abs v.p = (v.p : ℝ)⁻¹ := by
  have prime := v.prime_p
  rw [abs_finite_eq_exp v (mod_cast prime.ne_zero), v.ord_p, Int.cast_natCast,
    ← valueGroupStep_under, valueGroupStep_under_rat, exp_neg, exp_log (mod_cast prime.pos)]

/-- Mathlib's absolute value `FinitePlace.mk v` is the absolute value of the place `v` raised to the
local degree. -/
theorem abs_finite_pow_localDegree (x : K) :
    (finite v).abs x ^ (finite v).localDegree = FinitePlace.mk v x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [(localDegree_pos _).ne']
  calc (finite v).abs x ^ (finite v).localDegree = exp (-(v.ord x * v.logNorm)) := by
        rw [abs_finite_eq_exp v hx, ← exp_nat_mul, ← localDegree_mul_valueGroupStep]
        ring_nf
    _ = FinitePlace.mk v x := ((FinitePlace.norm_embedding v x).trans (v.adicAbv_eq_exp _ hx)).symm

end Finite

/-! ### Algebraic integers -/

/-- A number is an algebraic integer if and only if its absolute value is at most `1` at every
prime. -/
theorem isIntegral_iff_abs_finite_le_one {x : K} :
    IsIntegral ℤ x ↔ ∀ v, (finite v).abs x ≤ 1 := by
  refine ⟨fun hx v ↦ abs_finite_le_one_of_isIntegral v hx, fun hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun v ↦ (abs_finite_le_one_iff v).mp (hx v)
  exact a.isIntegral_coe

/-! ### Extensions -/

/-- The absolute value of a place restricts to that of the place below it. -/
@[simp] theorem abs_algebraMap (w : Place L) (x : K) :
    w.abs (algebraMap K L x) = (w.under K).abs x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  cases w with
  | infinite w => rfl
  | finite w =>
    -- The ramification index multiplies the order and divides the step.
    rw [abs_finite_eq_exp w (by simpa), w.ord_algebraMap, under_finite, abs_finite_eq_exp _ hx,
      ← under_finite, valueGroupStep_under]
    push_cast
    ring_nf

end Place

end NumberField

end

/- Original module New.Model.Gaussian.ProductFormula.LocalFunctional -/
@[expose] public section

/-!
# Local functionals: Liouville's inequality split over the primes

This file belongs to step 3 of the overview (Gaussian model). It replaces the local terms in
Liouville's inequality of step 2 by values of functionals, from which `ProductFormula.Rank` builds
the ranks at the primes. A functional is a real function of tensors with legs at points of the
plane, multiplicative and monotone like rank. Let `F` be a `GeodesicFunctional` over a ring of
integers `𝓞 K` with the house `‖·‖`. Take non-archimedean absolute values `|·|_i ≤ 1` on an
`𝓞 K`-algebra (`ValuedPoint`), weights `w i` of sum one
and `λ` with `∑ w i log |z|_i + λ log ‖z‖ ≥ 0` for `z ≠ 0` (`WeightedValuedPoints`). Call `u` an
*implied bound* for `T` at `i` (`ValuedPoint.localLogBounds`) if, over the `i`-th valued ring,
`T / exp u` is an asymptotic restriction of finitely many `S / exp x` with `S` over `𝓞 K` and
`F S ≤ exp x`. For a scalar `z` with `|z|_i ≠ 0` the bound `log |z|_i` is implied; `ObeysLiouville`
has a matrix example.

Let `F` be homogeneous and obey Liouville's inequality (`ObeysLiouville`). By `Spreading.Main` some
compact set `k` of rate `λ` has `log F(T + k) ≤ ∑ w i u i + λ log ‖T‖` for implied bounds `u i`.
Here `T + k` repeats legs at their translates by `k`, and `‖T‖` is the sum of the houses of the
coefficients.

Implied bounds are a set of numbers for each tensor, while a rank at a prime is built from a
multiplicative, monotone function of tensors. A *local functional* at `i` (`LocalFunctional`, in
`Rank.MatrixLayout`) is such a function: a functional `G ≤ F` over the valued ring that equals `F`
on unit tensors. For a scalar `z ≠ 0` one has `F z = 1` and `G z = |z|_i`.

Main result (`size_spread_le`): for such `F` and `k` the inequality also
holds if `exp (u i)` exceeds the values `G T` of all local functionals at `i`. So the global value
`F(T + k)` is at most `‖T‖ ^ λ` times a product of local bounds. In the proof `u i` need not be
implied for `T`, but it is after a factor `S` is added that cancels again. Call `S` with a bound
`z ≥ log (F S)` a *pin* (`pins`) if spreading pays for its mass, `z + λ log ‖S‖ ≤ log F(S + k)`.
A unit tensor of two terms is one: `‖S‖ = 2`, and spreading multiplies `F S` by at least `2 ^ λ`. By
a theorem of Hahn–Banach type, some pin makes each `u i + z` an implied bound for `T ⊗ S`. In the
inequality for `T ⊗ S` the left side is at least `log F(T + k) + z + λ log ‖S‖`, and the last two
terms cancel against the right side. The sections are: the extension of `F` to the ring of a valued
point trivial on `𝓞 K` (`exists_localFunctional_eq`, for the rank over `K`); the main result; the
data for primes of a number field (`WeightedValuedPoints.ofPrimes`).
-/

open Finset Filter NumberField IsDedekindDomain Topology Tensor Real Bornology Classical
  TopologicalSpace Pointwise ValuedPoint
open Fintype (card)

noncomputable section

/-! ### Extension to a trivially valued ring -/

namespace Tensor.GeodesicFunctional

variable {K O' : Type} [Field K] [NumberField K] [CommRing O'] [Algebra (𝓞 K) O']
  {F : GeodesicFunctional (𝓞 K)}

variable (F) in
/-- Over the ring of a valued point the values of `F` imply a bound for each identity matrix, and so
for each tensor. So duality applies. -/
theorem exists_rel_map_boundBaseChange (v : ValuedPoint O') :
    ∀ b : TensorClass v.Ω Plane, ∃ x, (b, x) ≼ F.logBounds.map v.boundBaseChange :=
  exists_rel_of_wire_le 0 fun p =>
    ⟨_, ⟨(.wire _ 0 p, F.dist 0 p * log 2), by simp, rfl⟩, by simp [TensorClass.wire]⟩

/-- **Extension.** Let `F` obey Liouville's inequality (`ObeysLiouville`: a weighted mean of bounds
for a tensor at valued points, plus a term for its houses, bounds `log F`). If the absolute value
`v` is trivial on `𝓞 K`, then some local functional at `v` equals `F` on all tensors over `𝓞 K`. So
`F` extends to a ring with real powers, from which `ProductFormula.Rank` builds the rank over the
number field. -/
theorem exists_localFunctional_eq {v : ValuedPoint O'}
    (trivial : ∀ z ≠ 0, v.val (algebraMap (𝓞 K) O' z) = 1) (hF : F.ObeysLiouville) :
    ∃ G : F.LocalFunctional v, ∀ a, G.functional (.map (algebraMap (𝓞 K) v.Ω) a) = F a := by
  -- This point alone obeys the product formula with `λ = 0`. So no implied bound is below `log F`.
  let 𝒱 : WeightedValuedPoints K := {
    valuedPoint (_ : Unit) := v
    weight := 1
    sum_weight := by simp
    massCoeff := 0
    product_formula ne small _ := by simpa [trivial _ ne] using small () }
  have least (a y) (implied : (a, y) ∈ v.localLogBounds F.logBounds) : F a ≤ exp y := by
    have adelic : (a, y) ∈ F.adelicLogBounds 𝒱 :=
      ⟨log a.mass, le_exp_log _, fun _ => y, fun _ => implied, by simp [𝒱]⟩
    exact (hF 𝒱 adelic :)
  -- Hence duality gives a functional `G` over the valued ring that extends `F`.
  obtain ⟨G, -, eq⟩ : ∃ G : Functional v.Ω Plane,
      F.logBounds.map v.boundBaseChange ≤ G.logBounds ∧
        ∀ a, G (.map (algebraMap (𝓞 K) v.Ω) a) = F a :=
    F.exists_comp_eq (F.exists_rel_map_boundBaseChange v) _ (fun q hq => ⟨q, hq, rfl⟩) least
  -- An extension of `F` is a local functional.
  exact ⟨{ G with
    comap_ghz y := by simpa using eq (.push y (.ghz Bool))
    le a := (eq a).le }, eq⟩

end Tensor.GeodesicFunctional

/-! ### Spread tensors -/

namespace Gaussian.Layout

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K} {k : NonemptyCompacts Plane}

/-- The size of a spread tensor is supermultiplicative. -/
theorem size_spread_mul_le (S T : WeightedSamples (𝓞 K) Plane) (Q Q') :
    (S.partitions.spread Q fun _ => k).size F S.weight *
      (T.partitions.spread Q' fun _ => k).size F T.weight ≤
        ((S.kron T).partitions.spread (Q ∪ Q') fun _ => k).size F (S.kron T).weight :=
  (size_prod ..).ge.trans (size_le_of_partitionAt F (by simp +contextual [forall_and]))

variable (F k) in
/-- The tensors that can be cancelled in Liouville's inequality. A *pin* is a pair of a tensor `S`
and a number `z ≥ log (F S)` (`logBounds`) such that some weighted samples `T`, a number `h` and a
finite set `Q` of points have these properties:
* `T` represents `S` (`classOf`);
* `exp h` bounds the sum of the norms of the coefficients of `T` (`mass`);
* `z + V(k) h ≤ log F(T + k)`, where `V` is the GHZ rate (`ghzRateOn`) and `T + k` repeats the legs
  of `T` at the points of `Q` at their translates by `k` (`spread`).

So a pin cancels from both sides of Liouville's inequality for `T + k`. Duality is applied to the
functionals that have the value `exp z` on each pin. Example: a unit tensor `U` of two terms with
`z = log (F U)` and `h = log 2` (`push_ghz_mem_pins`); this pin forces `G U = F U`. -/
def pins : AddSubmonoid (TensorClass (𝓞 K) Plane × ℝ) := F.logBounds ⊓ {
  carrier := {(S, z) | ∃ (T : WeightedSamples (𝓞 K) Plane) (h : ℝ) (Q : Finset Plane),
    classOf T.partitions T.weight = S ∧
    mass T.weight ≤ exp h ∧
    exp (z + F.ghzRateOn k * h) ≤ (T.partitions.spread Q fun _ => k).size F T.weight}
  zero_mem' := ⟨⟨⊤, (1 : Unit → 𝓞 K)⟩, 0, ∅, rfl, by simp [mass, house], by simp [size]⟩
  add_mem' := by
    -- Take the product of the samples, the sum of the bounds and the union of the sets.
    rintro ⟨_, z⟩ ⟨_, z'⟩ ⟨S, h, Q, rfl, mass_le, large⟩ ⟨T, h', Q', rfl, mass_le', large'⟩
    refine ⟨S.kron T, h + h', Q ∪ Q', rfl, mass_kron_le_exp mass_le mass_le', ?_⟩
    grw [mul_add, add_add_add_comm, exp_add, large, large', size_spread_mul_le]
    bound }

variable [F.IsHomogeneous]

/-- The unit tensor `U = e₀ ⊗ ⋯ ⊗ e₀ + e₁ ⊗ ⋯ ⊗ e₁` with legs at the points `y v` and the log of its
value `F U = 2 ^ ghzRate y` form a pin. Repeating the legs at their translates by `k` adds at least
`ghzRateOn k` to the exponent, and the norms of the coefficients add up to two. -/
theorem push_ghz_mem_pins {V : Type} [Fintype V] [Nonempty V] (y : V → Plane) :
    (.push y (.ghz Bool), F.ghzRate y * log (card Bool)) ∈ pins F k := by
  -- The samples are the two values of a bit, known at the points `y v`. Let `S` be their set.
  let U : WeightedSamples (𝓞 K) Plane := ⟨.push ⊥ y, (1 : Bool → 𝓞 K)⟩
  let S : NonemptyCompacts Plane := ⟨⟨_, (Set.finite_range y).isCompact⟩, Set.range_nonempty y⟩
  let L := U.partitions.spread (univ.image y) fun _ => k
  have value : F (.push y (.ghz Bool)) = exp (F.ghzRate y * log (card Bool)) := F.comap_ghz ..
  -- Spreading tells the bit to each point of `S + k`, a translate of some `y v`.
  have discrete : ∀ p ∈ S + k, L.partitionAt p ≤ ⊥ := by
    rintro p ⟨_, ⟨v, rfl⟩, mem⟩
    calc L.partitionAt p ≤ U.partitions (y v) := Partitions.spread_le (by simp) ⟨_, rfl, mem⟩
      _ ≤ ⊥ := fun _ _ same => Partitions.push_apply.1 same v rfl
  refine ⟨value.le, U, log (card Bool), univ.image y, rfl, mass_one_le _, ?_⟩
  calc exp (F.ghzRate y * log (card Bool) + F.ghzRateOn k * log (card Bool))
    _ ≤ exp (F.ghzRateOn (S + k) * log (card Bool)) := by
        grw [F.ghzRateOn_add, add_mul, F.ghzRate_le_ghzRateOn (S := S) (⟨·, rfl⟩)]
    _ ≤ L.size F 1 := exp_le_size F discrete

variable (k) in
/-- **Duality at one valued point** `v`, an absolute value on an `𝓞 K`-algebra. Let `p = (T, x)`,
and let `G T < exp x` for all local functionals `G` at `v`. Then for some pin `e = (S, z)` the
tensor `T ⊗ S / exp (x + z)`, in Lean `p + e`, is over the ring of `v` an asymptotic restriction of
tensors `R / exp y` with `F R ≤ exp y` (`ValuedPoint.localLogBounds`). This is the local hypothesis
of Liouville's inequality. -/
theorem exists_add_mem_localLogBounds {O' : Type} [CommRing O'] [Algebra (𝓞 K) O']
    {v : ValuedPoint O'} {p : TensorClass (𝓞 K) Plane × ℝ}
    (small : ∀ G : F.LocalFunctional v, G.functional (p.1.map (algebraMap (𝓞 K) v.Ω)) < exp p.2) :
    ∃ e ∈ pins F k, p + e ∈ v.localLogBounds F.logBounds := by
  -- Let `ι` extend scalars. A functional under the bounds of `F` with equality on the pins is a
  -- local functional, so it is small at `p`.
  let ι : TensorClass (𝓞 K) Plane × ℝ →+ _ := v.boundBaseChange
  have lt (G : Functional v.Ω Plane) (obeys : F.logBounds.map ι ≤ G.logBounds)
      (eq : ∀ e ∈ (pins F k).map ι, G e.1 = exp e.2) : G (ι p).1 < exp p.2 :=
    small { G with
      comap_ghz y := by simpa [ι, F.comap_ghz] using eq _ ⟨_, push_ghz_mem_pins y, rfl⟩
      le T := le_of_forall_lt_exp (F.nonneg T) fun y lt => (obeys ⟨(T, y), lt.le, rfl⟩ :) }
  -- Duality gives the pin.
  obtain ⟨_, ⟨e, pin, rfl⟩, restriction⟩ : ∃ e' ∈ (pins F k).map ι, ι p + e' ≼ F.logBounds.map ι :=
    exists_add_rel_of_forall_lt (F.exists_rel_map_boundBaseChange v)
      (AddSubmonoid.monotone_map inf_le_left) lt
  rw [← map_add] at restriction
  exact ⟨e, pin, restriction⟩

/-- **Liouville's inequality with local functionals.** Let `T` be the tensor with the coefficients
`μ` whose legs are the partitions of the samples at the points of the plane (`L`); its size is the
supremum of the values of its finite parts. Write `T + k` for its legs at the points of `Q`,
repeated at their translates by a compact set `k` (`spread`). Let `w i` be the weights of `𝒱` and
`λ = 𝒱.massCoeff`. Let `F` be homogeneous, let Liouville's inequality hold with `T + k` on the left
(`keeps`), and let a unit tensor of `m` terms on `k` have the value `m ^ λ` (`rate`);
`exists_spreadSizeLE` gives such a `k`. Let the houses of the coefficients of `T` add up to at most
`exp h`, and let all local functionals at the point `i` give `T` a size below `exp (y i)`. Then
`T + k` has a size of at most `exp (∑ w i y i + λ h)`. -/
theorem size_spread_le (keeps : ∀ Q, SpreadSizeLE F 𝒱 Q fun _ => k)
    (rate : F.ghzRateOn k = 𝒱.massCoeff) {Ω : Type} [Fintype Ω] (L : Layout Ω) {μ : Ω → 𝓞 K} {h}
    {y : 𝒱.ι → ℝ} (mass_le : mass μ ≤ exp h)
    (small : ∀ i (G : F.LocalFunctional (𝒱.valuedPoint i)),
      L.size G.functional (algebraMap (𝓞 K) _ ∘ μ) < exp (y i)) (Q) :
    (L.partitionAt.spread Q fun _ => k).size F μ ≤
      exp (∑ i, 𝒱.weight i * y i + 𝒱.massCoeff * h) := by
  -- Spreading reads only the legs at `Q`, so it suffices to bound the tensor `T` with these legs.
  let T : WeightedSamples (𝓞 K) Plane := ⟨L.partitionAt.restrict Q, μ⟩
  refine (size_le_of_partitionAt F (L := T.partitions.spread Q fun _ => k)
    (by simp +contextual [T])).trans ?_
  -- Let `a` be its class. One pin `(b, z)` makes all `y i + z` implied bounds for `a ⊗ b`.
  let a := classOf T.partitions μ
  obtain ⟨⟨b, z⟩, pin, common⟩ : ∃ s ∈ pins F k,
      ∀ i, (a, y i) + s ∈ (𝒱.valuedPoint i).localLogBounds F.logBounds := by
    -- At `i` duality gives a pin `e i`, and their product serves all `i`.
    choose e pin cost using fun i => exists_add_mem_localLogBounds k (p := (a, y i))
      fun G => (apply_tensorOn_le_size ..).trans_lt (small i G)
    refine ⟨∑ j, e j, sum_mem fun j _ => pin j, fun i => ?_⟩
    have others : ∑ j ∈ univ.erase i, e j ∈ F.logBounds := sum_mem fun j _ => (pin j).1
    rw [← add_sum_erase _ e (mem_univ i), ← add_assoc]
    exact add_mem_localLogBounds (cost i) (subset_localLogBounds others) (by simp)
  -- Let `S` represent `b`. Apply Liouville's bound to `T ⊗ S`, and cancel the share of `S`.
  obtain ⟨S, h', Q', rfl, mass_le' : mass S.weight ≤ exp h', gain : exp (z + F.ghzRateOn k * h') ≤
      (S.partitions.spread Q' fun _ => k).size F S.weight⟩ := pin.2
  refine le_of_mul_le_mul_right ?_ (exp_pos (z + F.ghzRateOn k * h'))
  calc _ ≤ ((T.kron S).partitions.spread (Q ∪ Q') fun _ => k).size F (T.kron S).weight := by
        grw [gain, size_spread_mul_le]
        exact size_nonneg ..
    _ ≤ exp (∑ i, 𝒱.weight i * (y i + z) + 𝒱.massCoeff * (h + h')) :=
        keeps _ _ _ ⟨h + h', mass_kron_le_exp mass_le mass_le', (y · + z), common, rfl⟩
    _ = exp (∑ i, 𝒱.weight i * y i + 𝒱.massCoeff * h) * exp (z + F.ghzRateOn k * h') := by
        -- The weights add up to one.
        simp [mul_add, sum_add_distrib, ← sum_mul, ← exp_add, rate]
        ring

variable (𝒱) in
/-- If `F` is homogeneous and obeys Liouville's inequality, one of the valued points has a local
functional. -/
theorem exists_nonempty_localFunctional (hF : F.ObeysLiouville) :
    ∃ i, Nonempty (F.LocalFunctional (𝒱.valuedPoint i)) := by
  -- Otherwise the hypothesis on local functionals in `size_spread_le` is void, so any bounds `y`
  -- will do. For the scalar `1`, a layout on one sample, take `y = -1`.
  by_contra! none
  obtain ⟨k, rate, keeps⟩ := exists_spreadSizeLE 𝒱 hF
  have small : (1 : ℝ) ≤ exp (-1) := by
    simpa [size] using size_spread_le keeps rate (discreteOn 0 Unit) (μ := 1) (h := 0) (y := -1)
      (mass_le := by simp [mass, house]) (small := fun i => (none i).elim) ∅
  norm_num at small

/-! ### Primes

The ring of integers of a number field `K` with the house as norm, and the primes of `K` as weighted
valued points. The absolute value at `𝔭` is `exp (-t ord_𝔭)`, where `t > 0` is the scale of the
`RankFamily` to be built. -/

variable {K : Type} [Field K] [NumberField K] {h t : ℝ}

/-- For an extension `E` of `K`, a prime `𝔭` and `t > 0`, the ring `𝓞 E` has a valued point
whose absolute value on the nonzero `a ∈ 𝓞 K` is `exp (-t ord_𝔭 a)`. -/
theorem _root_.Tensor.exists_valuedPoint_val_eq_exp_ord (E : Type) [Field E] [Algebra K E]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (ht : 0 < t) :
    ∃ w : ValuedPoint (𝓞 E),
      ∀ a : 𝓞 K, a ≠ 0 → w.val (algebraMap _ _ a) = exp (-(t * 𝔭.ord (a : K))) := by
  -- Take the valuation `v` with the base `exp t`, whose values are those of `adicAbv`, and extend
  -- it to `E`.
  have base : 1 < NNReal.mk _ (exp_nonneg t) := one_lt_exp_iff.2 ht
  let v := (𝔭.valuation K).map ⟨_, (WithZeroMulInt.toNNReal_strictMono base).monotone⟩
  obtain ⟨u, hu⟩ := FunctionField.exists_valuation_comap_eq (K := E) v
  have integral (a : 𝓞 E) : u a ≤ 1 :=
    (Valuation.integer.integers u).mem_of_integral a.isIntegral_coe.tower_top
  refine ⟨⟨u.comap (algebraMap (𝓞 E) E), integral⟩, fun a ha => ?_⟩
  calc (u (algebraMap K E a) : ℝ) = 𝔭.adicAbv base (a : K) := congr($hu a)
    _ = _ := by simp [𝔭.adicAbv_eq_exp, ha, mul_comm]

variable {O' : Type} [CommRing O'] [Algebra (𝓞 K) O'] {v : HeightOneSpectrum (𝓞 K) → ValuedPoint O'}
  {P : Finset (HeightOneSpectrum (𝓞 K))}

/-- If a nonzero algebraic integer `z` has house at most `exp h`, then `∑ w_𝔭 ord_𝔭 z ≤ h` over any
finite set of primes, where `w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]`. -/
theorem sum_normalizedLogNorm_mul_ord_le {z : 𝓞 K} (ne : z ≠ 0) (le : ‖z‖ ≤ exp h) :
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * 𝔭.ord (z : K) ≤ h := by
  -- All orders of `z` are nonnegative, so this follows from the product formula.
  have one_le : 1 ≤ ‖z‖ := one_le_house_of_isIntegral z.isIntegral_coe (by simpa)
  calc _ ≤ normalizedLogAbsNorm (z : K) := sum_normalizedLogNorm_mul_divisor_le P z
    _ ≤ h := (normalizedLogAbsNorm_le_log_of_house_le (one_le.trans le) le).trans_eq (log_exp h)

/-- A nonempty finite set `P` of primes as weighted valued points. The point at `𝔭` has the absolute
value `exp (-t ord_𝔭)` and the weight `w_𝔭 / w`, where `w = ∑ 𝔭 ∈ P, w_𝔭` makes the weights add up
to one, and `λ = t / w`. The required inequality is `sum_normalizedLogNorm_mul_ord_le` times
`t / w`. -/
def _root_.Tensor.WeightedValuedPoints.ofPrimes (ht : 0 < t)
    (hv : ∀ 𝔭 (a : 𝓞 K), a ≠ 0 → (v 𝔭).val (algebraMap _ _ a) = exp (-(t * 𝔭.ord (a : K))))
    {w : ℝ} (total : ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm = w) (pos : 0 < w) :
    WeightedValuedPoints K where
  valuedPoint (𝔭 : P) := v 𝔭
  weight 𝔭 := w⁻¹ * 𝔭.1.normalizedLogNorm
  sum_weight := by simp [← mul_sum, sum_attach, total, pos.ne']
  massCoeff := w⁻¹ * t
  product_formula {z y h} ne small le := by
    have deep (𝔭 : P) : -(t * 𝔭.1.ord (z : K)) ≤ y 𝔭 := exp_le_exp.1 (hv _ z ne ▸ small 𝔭)
    grw [← sum_normalizedLogNorm_mul_ord_le (P := P) ne le, ← deep, mul_sum, ← sum_coe_sort P]
    · simp [mul_mul_mul_comm]
    · exact (mul_pos (inv_pos.2 pos) (HeightOneSpectrum.normalizedLogNorm_pos _)).le

end Gaussian.Layout



end
end

/- Original module New.Model.Gaussian.ProductFormula.Rank -/
@[expose] public section

/-!
# The product inequality for ranks

This file has the main theorem of the folder `ProductFormula`, in step 3 of the overview (Gaussian
model), and is the only user of the main theorem of step 2 (`exists_obeysLiouville`). It proves a
matrix analogue, the *product inequality*, of the inequality for `a ≠ 0` in `𝓞 K`
`∑ w_𝔭 ord_𝔭 a ≤ log (house a)`, `w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]`. Rows and
columns carry labels: a profile and a real shift, a log weight. A `Stage` draws the matrix as a
tensor along two sides of a thin triangle, and a functional gives it a size (`stageSize`). The limit
of the sizes along `lateStages`, as the triangle gets thinner, is a Gaussian rank
(`Rank.Existence`): `N` over `K` for the functional `F` of step 2, and `N_𝔭` for local functionals
at `𝔭`.

Main result (`RankFamily.frequently_weightedLoss_le`): fix a matrix `v` that is surjective over
`𝓞 K`, with at least one row and row labels zero, and a nonempty finite set `P` of primes. For some
arbitrarily small `t > 0`, with the column labels multiplied by `t`, there are ranks `N_𝔭 ≤ N` for
the absolute values `exp (-t ord_𝔭)`, which may depend on `v`, its labels and `P`, with
`∑ 𝔭 ∈ P, w_𝔭 (N - N_𝔭)(v) ≤ t (H + 4)`, where `H = ∑ j, log ∑ i, house (v j i)`.

The tool is Liouville's inequality of step 2, in the form of `ProductFormula.LocalFunctional`. It
has weights `wᵢ` of sum one on absolute values `|·|ᵢ` (here the primes of `P`) and a number `λ > 0`
(here `t / ∑ w_𝔭`). If all local sizes of a tensor `T` at `i` are below `exp yᵢ`, then
`log (size of T) ≤ ∑ wᵢ yᵢ + λ log (mass of T)`,
where the mass is the sum of the houses of the entries, and this stays true if on the left `T` is
*spread*: its legs are copied along a compact set of rate `λ` (`exists_spreadSizeLE`).

One entry `a ≠ 0` (surjective only if it is a unit) shows the use. Without labels the size is `1`
and the local sizes are `|a|ᵢ`. For `T = aⁿ` we get `0 ≤ n ∑ wᵢ log |a|ᵢ + λ n log (house a)`, and
`log Z ≤ Z - 1` gives `∑ wᵢ (1 - |a|ᵢ) ≤ λ log (house a)`. The `r × r` identity shows the
obstacle: `H = 0`, but its `n`-th Kronecker power has the mass `rⁿ`, the number of rows. Spreading
repairs this, as it raises the log size by about `λ` times the log of that number.

For a general `v` take as `T` a *block* of the `n`-th Kronecker power, the part whose rows and
columns are rearrangements of those of one entry. On a block the real weights of the labels are one
common factor, so without it `T` has integral entries, and `Sₙ` permutes its rows and its columns
transitively, which the gain from spreading needs. Let `exp ℓ` be the number of its rows or columns,
whichever is less, let `z` be just below the rank (which is near the number of rows of `v` for
small `t`), and let `Zᵢ` bound all local sizes of `v` at `i`.
* There are polynomially many blocks, so one has a size above `zⁿ`; its mass is at most
  `exp (n B / z + ℓ)` with `B = H + 2` (`eventually_exists_pow_lt_blockSize`). Its local sizes are
  at most `Zᵢⁿ ≤ zⁿ exp (n (Zᵢ - z) / z)`.
* Remove the common factor, and let `exp ζ` be what becomes of `zⁿ`. The log size of the spread
  block is at least about the left side (`Spreading.Triangle`) and at most the right side of
  `ζ + λ ℓ ≤ ζ + n (∑ wᵢ Zᵢ - z) / z + λ (n B / z + ℓ)`.
  So `ζ + λ ℓ` cancels, and `z < ∑ wᵢ Zᵢ + λ (B + 1)` (`lt_sum_of_stageSize_le`).
* The ranks `N_𝔭` are limits of nearly largest local sizes, so `Zᵢ = N_𝔭 + λ` serves
  (`exists_eventually_stageSize_le`).

Read by `ProductFormula.InvariantMean`.
-/

open Finset Tensor Real Filter Topology Discrete NumberField IsDedekindDomain
open Fintype (card)
open scoped NNReal Classical House

namespace Gaussian

open Layout

section Array

variable {K O O' κ ι : Type} [Field K] [NumberField K] [CommRing O] [CommRing O'] [Algebra (𝓞 K) O]
  [Algebra (𝓞 K) O'] [Fintype κ] [Fintype ι] {n : ℕ} {m : Matrix κ ι (𝓞 K)} {m' : Matrix κ ι O}
  {F : GeodesicFunctional (𝓞 K)} {σ : ValuedPoint O} {G : F.LocalFunctional σ} {S : Stage}
  {b : κ → Label} {a : ι → Label} {z B : ℝ}

/-! ### Blocks of powers

Setting: `𝓞 K` is the ring of integers of a number field, with the house as norm `‖·‖`, and `F` is
a geodesic functional over it. The `𝓞 K`-algebras `O` and `O'` are in use `K` and the ring
of all algebraic integers. A valued point `σ` of `O` has a valued ring, `TensorClass.map` extends
tensors to that ring, and `G` is a local functional there. The matrices `m` over `𝓞 K` and `m'` over
`O` have the row labels `b` and the column labels `a`. A sample is a row, a column and a random part
(`Patterns S`).

Example, without random part: in the Kronecker square of a `2 × 2` matrix `m` the block of the entry
`m₀₀ m₁₁` has the rows `01`, `10`, the columns `01`, `10`, and the entries `m₀₀ m₁₁` on the diagonal
and `m₀₁ m₁₀` off it. All rows of a block have the same total shift, and so have all columns; so the
weights multiply a block by one factor (`blockWeight`). -/

/-- A block of a matrix over `𝓞 K` has the size of a tensor over `𝓞 K`, extended to the valued
ring, times the common weight of the block (`blockWeight`). -/
theorem blockSize_mapAlgebraMap (x : Fin n → κ × ι × Patterns S) :
    blockSize b a (m.mapAlgebraMap O) G x = blockWeight F b a x *
      (blockLayout b a x).size G.functional (algebraMap (𝓞 K) σ.Ω ∘ blockCoeff x m) := by
  simp [blockSize, Function.comp_def, blockCoeff, ← IsScalarTower.algebraMap_apply]

variable (G) in
/-- A local functional gives a layout with coefficients in `𝓞 K` at most the size that `F` gives. -/
theorem size_algebraMap_le {Ω : Type} [Fintype Ω] (E : Layout Ω) (μ : Ω → 𝓞 K) :
    E.size G.functional (algebraMap (𝓞 K) σ.Ω ∘ μ) ≤ E.size F μ :=
  ciSup_le fun P => (G.le (E.tensorOn μ P)).trans (apply_tensorOn_le_size F P)

/-- Let `G` have the values of `F` on all tensors over `𝓞 K`. A local functional gives a matrix over
`𝓞 K` at most the size that `G` gives. -/
theorem stageSize_le_of_localFunctional
    (extension : ∀ a, G.functional (.map (algebraMap (𝓞 K) σ.Ω) a) = F a)
    {u : ValuedPoint O'} (G' : F.LocalFunctional u) :
    stageSize S b a (m.mapAlgebraMap O') G' ≤ stageSize S b a (m.mapAlgebraMap O) G := by
  refine stageSize_le_of_blockSize_le _ _ (stageSize_nonneg ..) fun n x => ?_
  -- The block has the same size for `G` as for `F`, and this bounds its size for `G'`.
  have same : (blockLayout b a x).size G.functional (algebraMap (𝓞 K) σ.Ω ∘ blockCoeff x m) =
      (blockLayout b a x).size F (blockCoeff x m) :=
    iSup_congr fun P => extension (tensorOn _ _ P)
  grw [← blockSize_le_pow _ G x, blockSize_mapAlgebraMap, blockSize_mapAlgebraMap, same,
    size_algebraMap_le G']

/-- If the size is at most `z + B` with `z > 0`, a block of the `n`-th power has size at most
`(z exp (B / z)) ^ n`. The block is that of a sequence `x` of triples of a row, a column and the
random part of a sample (`Patterns S`). -/
theorem blockSize_le_pow_mul_exp (hz : 0 < z) (le : stageSize S b a m' G ≤ z + B)
    (x : Fin n → κ × ι × Patterns S) : blockSize b a m' G x ≤ z ^ n * exp (n / z * B) := by
  have tangent : z + B ≤ z * exp (B / z) := by
    grw [← add_one_le_exp, mul_add_one, mul_div_cancel₀ _ hz.ne', add_comm]
  calc _ ≤ stageSize S b a m' G ^ n := blockSize_le_pow ..
    _ ≤ (z * exp (B / z)) ^ n := pow_le_pow_left₀ (stageSize_nonneg ..) (le.trans tangent) n
    _ = _ := by rw [mul_pow, ← exp_nat_mul, div_mul_comm, mul_comm _ (n : ℝ)]

/-- Let the row labels be zero and `z > 0`. Let the block (`Block`, a type class) of the sequence
`x` in the `n`-th Kronecker power have a size above `z ^ n`. Add `d` to the shifts (log weights) of
the rows and `e` to those of the columns, and suppose that the matrix then has a size of at most
`z + B`. Then the values of `d` and `e` at the rows and columns of `x` add up to at most
`n B / z`. -/
theorem sum_le_of_pow_lt_blockSize (hz : 0 < z) {x : Fin n → κ × ι × Patterns S}
    (large : z ^ n < blockSize 0 a m' G x) {d : κ → ℝ} {e : ι → ℝ}
    (le : stageSize S (0, d ·) (e +ᵥ a) m' G ≤ z + B) :
    ∑ l, (d (x l).1 + e (x l).2.1) ≤ n / z * B := by
  -- Raising the shifts multiplies the block by one factor `exp D`. So it gets a size above
  -- `exp D z ^ n`, and at most `(z + B) ^ n ≤ z ^ n exp (n B / z)`.
  set D := ∑ l, (d (x l).1 + e (x l).2.1)
  have raised : blockWeight F (0, d ·) (e +ᵥ a) x = exp D * blockWeight F 0 a x := by
    rw [← exp_add, ← sum_add_distrib]
    exact congrArg exp (sum_congr rfl fun _ _ => by simp [logWeight, Label.vadd_def]; ring)
  refine exp_le_exp.1 (le_of_mul_le_mul_right ?_ (pow_pos hz n))
  calc exp D * z ^ n ≤ exp D * blockSize 0 a m' G x := by grw [large]
    _ ≤ _ := by simpa only [blockSize, raised, mul_assoc, mul_comm (z ^ n)] using!
        blockSize_le_pow_mul_exp hz le x

variable {h : κ → ℝ} {c : ι → ℝ}

/-- **Scaling a matrix.** Let `exp (h j)` bound the sum of the norms in the row `j` of `m`
(`mass`), and divide each row by its bound. The sums of the norms in the columns then have
bounds `exp (c i)` whose sum exceeds the number of rows by less than one. -/
theorem exists_sum_exp_lt (rows : ∀ j, mass (m j) ≤ exp (h j)) :
    ∃ c : ι → ℝ, (∀ i, ∑ j, ‖m j i‖ / exp (h j) ≤ exp (c i)) ∧ ∑ i, exp (c i) < card κ + 1 := by
  let s (i) := ∑ j, ‖m j i‖ / exp (h j)
  have total : ∑ i, s i ≤ card κ := by
    simpa [s, mass, sum_comm (γ := ι), ← sum_div] using
      sum_le_sum (s := univ) fun j _ => (div_le_one (exp_pos _)).2 (rows j)
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt one_pos (card ι : ℝ)
  have pos (i) : 0 < s i + ε := by positivity
  refine ⟨(log <| s · + ε), fun i => by grw [exp_log (pos i), ← hε, add_zero], ?_⟩
  simpa [exp_log, pos, sum_add_distrib] using add_lt_add_of_le_of_lt total small

/-- Let `exp (g v)` bound the sum of the weights `u s ≥ 0` over the fibre `f s = v`, and let `g` add
up to at most `C` along `w`. Take any set of sequences `y` whose images `f ∘ y` are rearrangements
of `w`. Then the products of the weights along them add up to at most `exp C` times the number of
rearrangements of `w`. -/
theorem sum_prod_le_of_comp_mem_rearrangements {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
    {p : (Fin n → Ω) → Prop} [Fintype (Subtype p)] (f : Ω → α) {w : Fin n → α}
    (mem : ∀ y : Subtype p, f ∘ y.1 ∈ rearrangements w) {u : Ω → ℝ} (nonneg : ∀ s, 0 ≤ u s)
    {g : α → ℝ} (fibres : ∀ v, ∑ s with f s = v, u s ≤ exp (g v)) {C : ℝ}
    (total : ∑ l, g (w l) ≤ C) :
    ∑ y : Subtype p, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements w))) := by
  -- Sort the sequences `y` by their images `k y`. Those with the image `w'` are among all choices
  -- of an `s` in the fibre over `w' l` for each `l`.
  let k (y : Subtype p) : rearrangements w := ⟨f ∘ y.1, mem y⟩
  have same_image (w') : ∑ y with k y = w', ∏ l, u (y.1 l) ≤ exp C :=
    calc _ ≤ ∏ l, ∑ s with f s = w'.1 l, u s := by
          -- Expand the product.
          rw [prod_univ_sum]
          exact sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
            (by simp +contextual [image_subset_iff, k, Subtype.ext_iff, funext_iff])
            (fun _ _ => le_rfl) fun y _ _ => prod_nonneg fun l _ => nonneg (y l)
      _ ≤ exp (∑ l, g (w'.1 l)) := by
          rw [exp_sum]
          exact prod_le_prod₀ (fun _ _ => sum_nonneg fun s _ => nonneg s) fun _ _ => fibres _
      _ ≤ exp C := exp_le_exp.2 ((rearrangements.sum_comp w' g).trans_le total)
  grw [← sum_fiberwise _ k, same_image, sum_const, nsmul_eq_mul', exp_add, ← le_exp_log, card_univ]

/-- **The mass of a block**, as in Schur's test. Let `exp (h j)` bound the sum of the norms in the
row `j` of `m`, and `exp (c i)` that in the column `i` after the rows are divided by their bounds.
Let `h` and `c` add up to at most `H` and `C ≥ 0` along the sequence `x`. Then the norms of the
entries of the block of `x` add up to at most `exp (H + C)` times the number of its rows or of its
columns, whichever is less (`logCardMinRowsColumns` is the log of this number). -/
theorem mass_blockCoeff_le {A : Type} [Fintype A] {x : Fin n → κ × ι × A} {H C : ℝ} (hC : 0 ≤ C)
    (rows : ∀ j, mass (m j) ≤ exp (h j)) (columns : ∀ i, ∑ j, ‖m j i‖ / exp (h j) ≤ exp (c i))
    (rows_le : ∑ l, h (x l).1 ≤ H) (columns_le : ∑ l, c (x l).2.1 ≤ C) :
    mass (blockCoeff x m) ≤ exp (H + C + logCardMinRowsColumns x) := by
  -- Divide each row by its bound. On the block this is one factor.
  let u (s : κ × ι × A) := ‖m s.1 s.2.1‖ / exp (h s.1)
  have factor (y : Block x) : ‖blockCoeff x m y‖ ≤ exp H * ∏ l, u (y.1 l) := by
    have same : ∑ l, h (y.1 l).1 = ∑ l, h (x l).1 := rearrangements.sum_comp (Block.row y) (h ·.1)
    grw [← rows_le, prod_div_distrib, ← exp_sum, same, mul_div_cancel₀ _ (exp_ne_zero _)]
    exact Finset.norm_prod_le ..
  have nonneg (s) : 0 ≤ u s := by positivity
  -- After the division the entries in a row add up to at most one. Sum row by row.
  have row_le (v : κ × A) : ∑ s with row s = v, u s ≤ exp 0 := by
    simpa [u, sum_filter, Fintype.sum_prod_type, Prod.ext_iff, ite_and, ← sum_div,
      div_le_one (exp_pos _), mass] using rows v.1
  have byRows : ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements (row ∘ x)))) :=
    sum_prod_le_of_comp_mem_rearrangements row (fun y => (Block.row y).2) nonneg row_le (by simpa)
  -- The entries in the column `i` add up to at most `exp (c i)`. Sum column by column.
  have column_le (v : ι × A) : ∑ s with s.2 = v, u s ≤ exp (c v.1) := by
    simpa [u, sum_filter, Fintype.sum_prod_type (α₁ := κ)] using columns v.1
  have byColumns :
      ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements (Prod.snd ∘ x)))) :=
    sum_prod_le_of_comp_mem_rearrangements Prod.snd (fun y => (Block.column y).2) nonneg column_le
      columns_le
  have both : ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + logCardMinRowsColumns x) := by
    rw [← min_add_add_left, exp_monotone.map_min]
    exact le_min byRows byColumns
  grw [mass, factor, ← mul_sum, both, ← exp_add, add_assoc]

/-! ### Late stages -/

variable [F.IsCurved] [F.IsHomogeneous]

variable (a) in
/-- **Shifts along large blocks.** Let `F` be curved and homogeneous. Let `m'` be surjective with at
least one row, so that without labels its rank (`profileRank`) is `#κ`, and let the shifts (log
weights) `d` on the rows and `e` on the columns give a rank below `#κ + B`. Give `m'` the row labels
zero and the column labels `a`, multiplied by a small `t`, and let `z` be just below its rank. For
thin triangles (`lateStages`), if the block (`Block`, a type class) of `x` in the `n`-th Kronecker
power has a size above `z ^ n`, the values of `d` and `e` at the rows and columns of `x` add up to
at most `n B / z`. This bounds the mass of a large block (`eventually_exists_pow_lt_blockSize`). -/
theorem eventually_sum_le_of_rank_lt [Nonempty κ] (hm : m'.mulVec.Surjective) {d : κ → ℝ}
    {e : ι → ℝ} (lt : (profileRank fun _ => G).rank (0, d ·) (0, e ·) m' < card κ + B) :
    ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ᶠ z in 𝓝[<] (profileRank fun _ => G).rank 0 (t • a) m', 0 < z ∧
      ∀ᶠ S in lateStages, ∀ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
        z ^ n < blockSize 0 (t • a) m' G x → ∑ l, (d (x l).1 + e (x l).2.1) ≤ n / z * B := by
  -- Ranks are continuous at `t = 0`, and `r t` tends to `#κ > 0`. So for small `t` the bound holds
  -- with `r t` in place of `#κ`, and then with any `z` just below `r t`.
  set N := profileRank fun _ => G
  let r (t : ℝ≥0) := N.rank 0 (t • a) m'
  have limit : Tendsto r (𝓝 0) (𝓝 (card κ)) := by
    simpa [← N.rank_zero_zero hm] using! N.tendsto_rank_smul_add m' a 0 0
  filter_upwards [limit.eventually_const_lt (Nat.cast_pos.2 Fintype.card_pos),
    (N.tendsto_rank_smul_add m' a _ e).eventually_lt (limit.add_const B) lt]
    with t (pos : 0 < r t) (lt : N.rank (0, d ·) (e +ᵥ t • a) m' < r t + B)
  filter_upwards [Ioo_mem_nhdsLT pos,
    nhdsWithin_le_nhds ((tendsto_id.add_const B).eventually_const_lt lt)]
    with z ⟨hz, _⟩ (lt : N.rank (0, d ·) (e +ᵥ t • a) m' < z + B)
  -- The rank is the limit of the sizes, so the bound holds for the size at a late stage.
  exact ⟨hz, (tendsto_stageSize.eventually_le_const lt).mono fun S le n x large =>
    sum_le_of_pow_lt_blockSize hz large le⟩

variable (G a) in
/-- **A large block of small mass.** Let `F` be curved and homogeneous. Let `m` be surjective, with
at least one row and row labels zero, and let `exp (h j)` bound the sum of the norms in its row `j`.
Multiply the column labels `a` by a small `t > 0`, and let `z` be just below
the real-valued rank of `m` (`profileRank`). For thin triangles (`lateStages`) some block (`Block`,
a type class) of some `n`-th Kronecker power has a size (`blockSize`) above `z ^ n`, and the norms
of its entries add up to at most `exp (n (∑ h j + 2) / z)` times the number of its rows or of its
columns, whichever is less. -/
theorem eventually_exists_pow_lt_blockSize [Nonempty κ] (hm : m.mulVec.Surjective)
    (rows : ∀ j, mass (m j) ≤ exp (h j)) : ∀ᶠ t : ℝ≥0 in 𝓝 0,
      ∀ᶠ z in 𝓝[<] (profileRank fun _ => G).rank 0 (t • a) (m.mapAlgebraMap O), 0 < z ∧
      ∀ᶠ S in lateStages, ∃ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
        z ^ n < blockSize 0 (t • a) (m.mapAlgebraMap O) G x ∧
        mass (blockCoeff x m) ≤ exp (n / z * (∑ j, h j + 2) + logCardMinRowsColumns x) := by
  -- At `t = 0` the rank is `#κ`. Raising the shifts of the rows by `δ h`, for a small `δ`, adds
  -- less than `δ B`, and raising those of the columns by suitable bounds `c` adds less than
  -- one.
  set m' := m.mapAlgebraMap O
  let N := profileRank fun _ => G
  let B := ∑ j, h j + 1
  obtain ⟨δ, hδ, tangent⟩ : ∃ δ > 0, ∑ j, exp (δ * h j) < card κ + δ * B := by
    -- The left side has at `δ = 0` the value `#κ` and the slope `∑ h j < B`.
    have slope : Tendsto (fun δ => (∑ j, exp (δ * h j) - card κ) / δ) (𝓝[>] 0) (𝓝 (∑ j, h j)) := by
      simpa using tendsto_slope_sum_laplace (0, h ·)
    obtain ⟨δ, lt, pos : 0 < δ⟩ :=
      ((slope.eventually_lt_const (lt_add_one _)).and self_mem_nhdsWithin).exists
    exact ⟨δ, pos, by rwa [div_lt_iff₀' pos, sub_lt_iff_lt_add'] at lt⟩
  obtain ⟨c, columns, total : ∑ i, exp (c i) < card κ + 1⟩ := exists_sum_exp_lt rows
  -- No matrix has a larger rank than the identity on its rows or on its columns, and without
  -- profiles the identity has as its rank the sum of the exponentials of the shifts.
  have rows_lt := calc N.rank (0, δ * h ·) 0 m'
    _ ≤ ∑ j, exp (δ * h j) := by
        simpa [Function.comp_def] using! N.rank_const_le 1 (0, δ * h ·) 0 m'
    _ < card κ + δ * B := tangent
  have columns_lt := calc N.rank 0 (0, c ·) m'
    _ ≤ ∑ i, exp (c i) := by simpa [frames.eq_unfold] using! N.rank_zero_le m' 1 (0, c ·)
    _ < card κ + 1 := total
  -- Take `t`, `z` and a stage `S` at which the size exceeds `z`. Some block `x` is large.
  have onto : m'.mulVec.Surjective := m.mulVec_surjective_map _ hm
  filter_upwards [eventually_sum_le_of_rank_lt a onto (e := 0) rows_lt,
    eventually_sum_le_of_rank_lt a onto (d := 0) columns_lt] with t rows_sum columns_sum
  filter_upwards [self_mem_nhdsWithin, rows_sum, columns_sum]
    with z below ⟨hz, rows_sum⟩ ⟨_, columns_sum⟩
  refine ⟨hz, ?_⟩
  filter_upwards [tendsto_stageSize.eventually_const_lt below, rows_sum, columns_sum]
    with S (lt : z < stageSize S 0 (t • a) m' G) rows_sum columns_sum
  obtain ⟨n, x, large⟩ : ∃ (n : ℕ) (x : Fin n → _), z ^ n < blockSize 0 (t • a) m' G x := by
    by_contra! small
    exact lt.not_ge (stageSize_le_of_blockSize_le m' G hz.le small)
  -- The numbers `δ h` and `c` have small sums along `x`. Cancel `δ`.
  have rows_le : ∑ l, h (x l).1 ≤ n / z * B := by
    refine le_of_mul_le_mul_left ?_ hδ
    simpa [← mul_sum, mul_left_comm δ] using rows_sum n x large
  have columns_le : ∑ l, c (x l).2.1 ≤ n / z := by simpa using columns_sum n x large
  refine ⟨n, x, large, ?_⟩
  rw [show n / z * (∑ j, h j + 2) = n / z * B + n / z by ring]
  exact mass_blockCoeff_le (by positivity) rows columns rows_le columns_le

/-- **Product inequality for sizes**, the analogue for matrices of
`∑ w i log |a|_i + λ log ‖a‖ ≥ 0`. Let `F` be curved and homogeneous and obey Liouville's
inequality, as the `F` of step 2 does. Here `𝒱` consists of absolute values `|·|_i` and weights
`w i` for which this inequality holds on `𝓞 K`, with `λ = 𝒱.massCoeff > 0`, and `G ≤ F` is any local
functional. Let `m` have row labels zero, and let `z > 0`. Let the
following hold for all thin enough triangles (`lateStages`). A block of some `n`-th Kronecker power
of `m` has for `G` a size above `z ^ n`, and the norms of its entries add up to at most
`exp (n B / z)` times the number of its rows or of its columns, whichever is less. And `Z i`,
which takes the place of `|a|_i`, bounds the sizes of `m` (`stageSize`) for all functionals `G' ≤ F`
that belong to `|·|_i` (`LocalFunctional`). Then `z < ∑ w i Z i + λ (B + 1)`. The `1` pays
for the error in `eventually_size_mul_exp_le`. -/
theorem lt_sum_of_stageSize_le (hF : F.ObeysLiouville) {𝒱 : WeightedValuedPoints K}
    (price : 0 < 𝒱.massCoeff) (hz : 0 < z)
    (blocks : ∀ᶠ S in lateStages, ∃ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
      z ^ n < blockSize 0 a (m.mapAlgebraMap O) G x ∧
      mass (blockCoeff x m) ≤ exp (n / z * B + logCardMinRowsColumns x)) {Z : 𝒱.ι → ℝ}
    (le : ∀ i, ∀ᶠ S in lateStages, ∀ G' : F.LocalFunctional (𝒱.valuedPoint i),
      stageSize S 0 a (m.mapAlgebraMap _) G' ≤ Z i) :
    z < ∑ i, 𝒱.weight i * Z i + 𝒱.massCoeff * (B + 1) := by
  obtain ⟨k, rate, keeps⟩ := exists_spreadSizeLE 𝒱 hF
  set l := 𝒱.massCoeff
  have spreads := eventually_size_mul_exp_le (F := F) k (div_pos price hz) 0 a m
  obtain ⟨S, ⟨n, x, large, mass_le⟩, le, spreads⟩ :=
    (blocks.and ((eventually_all.2 le).and spreads)).exists
  let μ := blockCoeff x m
  let M := logCardMinRowsColumns x
  -- Without its weight the block `E` has a size above `z ^ n / weight`. Let `exp ζ` lie in between.
  let E := blockLayout 0 a x
  let weight := blockWeight F 0 a x
  have unweighted : z ^ n / weight < E.size F μ := by
    grw [div_lt_iff₀' (exp_pos _), large, blockSize_mapAlgebraMap, size_algebraMap_le]
  obtain ⟨s, below, above⟩ := exists_between unweighted
  obtain ⟨ζ, rfl⟩ : ∃ ζ, exp ζ = s := ⟨log s, exp_log (below.trans_le' (by positivity))⟩
  -- Local functionals at `i` give it a size below `exp (y i)`.
  let y (i) := ζ + n / z * (Z i - z)
  have small (i) (G' : F.LocalFunctional (𝒱.valuedPoint i)) :
      E.size G'.functional (algebraMap (𝓞 K) (𝒱.valuedPoint i).Ω ∘ μ) < exp (y i) := by
    refine lt_of_mul_lt_mul_left (a := weight) ?_ (exp_nonneg _)
    calc _ = blockSize 0 a (m.mapAlgebraMap _) G' x := (blockSize_mapAlgebraMap x).symm
      _ ≤ z ^ n * exp (n / z * (Z i - z)) := blockSize_le_pow_mul_exp hz (by simp [le]) x
      _ < weight * exp ζ * exp (n / z * (Z i - z)) := by grw [(div_lt_iff₀' (exp_pos _)).1 below]
      _ = _ := by rw [mul_assoc, ← exp_add]
  have mean : ∑ i, 𝒱.weight i * y i = ζ + n / z * (∑ i, 𝒱.weight i * Z i - z) := by
    simp [y, mul_add, mul_sub, sum_add_distrib, ← sum_mul, mul_left_comm _ (n / z), ← mul_sum]
  -- Spreading gains `λ M`, and keeps Liouville's bound for each finite part.
  have liouville := calc exp (ζ + (l * M - n * (l / z)))
    _ < E.size F μ * exp (F.ghzRateOn k * M - n * (l / z)) := by grw [exp_add, above, rate]
    _ ≤ exp (∑ i, 𝒱.weight i * y i + l * (n / z * B + M)) :=
        spreads n x _ (size_spread_le keeps rate E mass_le small)
  -- The terms `ζ` and `λ M` cancel. What is left is `n / z` times the claim.
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ n / z by positivity)
  linear_combination exp_lt_exp.1 liouville + mean

variable (b a m) in
/-- **Nearly largest local sizes.** Let `F` be curved and homogeneous (`IsCurved`, `IsHomogeneous`),
`m` an integral matrix with row labels `b` and column labels `a`, and `ε > 0`. Let `F` have a local
functional at `u`, an absolute value on `O'` (`ValuedPoint`). Then one can choose local functionals
`G' S` at `u`, one for each stage `S`, such that at late stages every local functional at `u` gives
`m` a size (`stageSize`) of at most `ε` plus the limit of the sizes for the `G' S` (`profileRank`).
The hypothesis `extension` says that a local functional `G` at another point `σ` agrees with `F` on
tensors over `𝓞 K`; the size for `G` bounds the local sizes at each stage. So the bounds `Z i` of
`lt_sum_of_stageSize_le` can be ranks, up to `ε`. -/
theorem exists_eventually_stageSize_le
    (extension : ∀ a, G.functional (.map (algebraMap (𝓞 K) σ.Ω) a) = F a)
    (u : ValuedPoint O') [Nonempty (F.LocalFunctional u)] {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Stage → F.LocalFunctional u, ∀ᶠ S in lateStages,
      ∀ G'' : F.LocalFunctional u, stageSize S b a (m.mapAlgebraMap O') G'' ≤
        (profileRank G').rank b a (m.mapAlgebraMap O') + ε := by
  -- The sizes at a stage are bounded by that for `G`, which has the values of `F`. Choose `G' S`
  -- within `ε / 2` of their supremum.
  let size (S) (G' : F.LocalFunctional u) := stageSize S b a (m.mapAlgebraMap O') G'
  have bounded (S) : BddAbove (.range (size S)) :=
    ⟨_, Set.forall_mem_range.2 (stageSize_le_of_localFunctional extension)⟩
  choose G' (near : ∀ S, iSup (size S) - ε / 2 < size S (G' S)) using
    fun S => exists_lt_of_lt_ciSup (sub_lt_self (iSup (size S)) (half_pos hε))
  have close : ∀ᶠ S in lateStages,
      size S (G' S) ≤ (profileRank G').rank b a (m.mapAlgebraMap O') + ε / 2 :=
    tendsto_stageSize.eventually_le_const (lt_add_of_pos_right _ (half_pos hε))
  exact ⟨G', close.mono fun S _ G'' => by linarith [le_ciSup (bounded S) G'', near S]⟩

end Array

/-- **The product inequality**, or Hadamard's bound up to a fixed error. Let `v` be a surjective
integral matrix with at least one row, `p` the labels of its columns, and `P` a nonempty finite set
of primes. Then for some families `(t, N, N_𝔭)` (`RankFamily`) with one rank `N` and arbitrarily
small scales `t > 0` the weighted loss (`weightedLoss`) obeys
`∑ 𝔭 ∈ P, w_𝔭 (N(t) - N_𝔭(t)) / t ≤ ∑ j, log ∑ i, house (v j i) + 4`, where
`w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]`, and `N(t)`, `N_𝔭(t)` are the ranks of `v` over `K` and at `𝔭`
after its column labels are multiplied by `t`. The rows, the columns, the spreading and the choice
of the local functionals cost one each; it matters only that the error does not depend on `v`, `p`
and `P`. -/
theorem RankFamily.frequently_weightedLoss_le {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ]
    [Fintype κ] [Nonempty ρ] {v : Matrix ρ κ (𝓞 K)} {P p} (hv : v.mulVec.Surjective)
    (hP : P.Nonempty) :
    ∃ᶠ i in smallScaleFilter K, weightedLoss P v p i ≤ ∑ j, log (mass (v j)) + 4 := by
  -- The rank `N` over `K` is that of an extension `G₀` of `F` to the trivial valued point.
  obtain ⟨F, _, _, hF : F.ObeysLiouville⟩ := exists_obeysLiouville K
  let w₀ : ValuedPoint K := ⟨1, Valuation.one_apply_le_one⟩
  have trivial (a : 𝓞 K) (ne : a ≠ 0) : w₀.val a = 1 := Valuation.one_apply_of_ne_zero (by simpa)
  obtain ⟨G₀, extension⟩ := F.exists_localFunctional_eq trivial hF
  let N := profileRank fun _ => G₀
  -- For each small scale `t` we need a family `L` with the rank `N`.
  let H := ∑ j, log (mass (v j))
  suffices ∀ᶠ t in 𝓝[>] 0, ∃ L : RankFamily K,
      (L.rank, L.scale) = (N, t) ∧ weightedLoss P v p L ≤ H + 4 from
    frequently_comap.2 <| (frequently_curry_iff _).2 <| frequently_top.2 ⟨N, this.frequently⟩
  -- Fix valued points `w 𝔭` above the primes. In `𝒱` those of `P` have the weights `w_𝔭 / W`, and
  -- the coefficient `λ` is `t / W`.
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds <|
    eventually_exists_pow_lt_blockSize G₀ p hv fun j => le_exp_log (mass (v j))]
    with t (ht : 0 < t) blocks
  choose w hw using fun 𝔭 =>
    exists_valuedPoint_val_eq_exp_ord (K := K) (t := t) (AlgebraicClosure K) 𝔭 ht
  obtain ⟨W, total⟩ : ∃ W, ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm = W := ⟨_, rfl⟩
  have pos : 0 < W := total ▸ sum_pos (fun 𝔭 _ => 𝔭.normalizedLogNorm_pos) hP
  let 𝒱 : WeightedValuedPoints K := .ofPrimes ht hw total pos
  have price : 0 < 𝒱.massCoeff := mul_pos (inv_pos.2 pos) ht
  -- At each prime, taken alone, there are local functionals. The ranks `M 𝔭` are limits for those
  -- that give `v` the largest size, up to `λ`.
  have nonempty (𝔭) : Nonempty (F.LocalFunctional (w 𝔭)) := by
    simpa [WeightedValuedPoints.ofPrimes] using! exists_nonempty_localFunctional
      (.ofPrimes ht hw (sum_singleton _ 𝔭) 𝔭.normalizedLogNorm_pos) hF
  choose G largest using fun 𝔭 => exists_eventually_stageSize_le v 0 (t • p) extension (w 𝔭) price
  let M (𝔭) := profileRank (G 𝔭)
  -- On integral matrices the `M 𝔭` lie below `N`, since at each stage a local functional gives at
  -- most the size that `G₀` gives.
  let L : RankFamily K :=
    { scale := t
      rank := N
      rankAt := M
      hasOrderGE 𝔭 e a mem := hasOrderGE_profileRank _ t fun ne => by
        -- For `a ≠ 0` in `𝔭 ^ e` the absolute value `exp (-t ord a)` is at most `exp (-t e)`.
        replace ne := ne_zero_of_map ne
        have order : e ≤ 𝔭.ord (a : K) := (𝔭.le_ord_iff_mem_pow ne).2 mem
        grw [hw 𝔭 a ne, ← order, Int.cast_natCast]
      rank_le 𝔭 b a m := le_of_tendsto_of_tendsto' tendsto_stageSize tendsto_stageSize fun S =>
        stageSize_le_of_localFunctional extension (G 𝔭 S) }
  -- Apply the product inequality for sizes to all `z` just below the rank `r`.
  let r := N.rank 0 (t • p) (v.mapAlgebraMap K)
  let Z (𝔭) := (M 𝔭).rank 0 (t • p) (v.mapAlgebraMap _)
  have product : r ≤ ∑ i, 𝒱.weight i * (Z i.1 + 𝒱.massCoeff) + 𝒱.massCoeff * (H + 2 + 1) :=
    le_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) <| blocks.mono fun z ⟨hz, blocks⟩ =>
      (lt_sum_of_stageSize_le hF price hz blocks (largest ·.1)).le
  -- Times `λ = t / W`, the loss is the mean of the `r - Z 𝔭` for the weights of `𝒱`, which add up
  -- to one. Cancel `λ`.
  have terms : weightedLoss P v p L = ∑ 𝔭 : P, 𝔭.1.normalizedLogNorm * ((r - Z 𝔭) / t) := by
    simp [weightedLoss, GaussianRank.dilationSlope, ← sum_coe_sort P, ← sub_div, L, r, Z]
  have loss := calc 𝒱.massCoeff * weightedLoss P v p L
    _ = ∑ 𝔭 : P, W⁻¹ * t * (𝔭.1.normalizedLogNorm * ((r - Z 𝔭) / t)) := terms ▸ mul_sum ..
    _ = ∑ 𝔭 : P, W⁻¹ * 𝔭.1.normalizedLogNorm * (r - Z 𝔭) := sum_congr rfl fun _ _ => by field
    _ = ∑ i : 𝒱.ι, 𝒱.weight i * (r - Z i.1) := rfl
    _ = r + 𝒱.massCoeff - ∑ i, 𝒱.weight i * (Z i.1 + 𝒱.massCoeff) := by
        simp [mul_sub, mul_add, sum_add_distrib, ← sum_mul]
    _ ≤ 𝒱.massCoeff * (H + 4) := by linear_combination product
  exact ⟨L, rfl, le_of_mul_le_mul_left loss price⟩

end Gaussian


end

/- Original module New.Model.Gaussian.Rank.Tails -/
@[expose] public section

/-!
# Tail bounds for dilation slopes

This file proves two probability estimates for step 3 (Gaussian model), which give the filtrations
of the model thin tails and keep them nonzero. Rows and columns of matrices over a commutative ring
`O` carry labels `(x, β)`: a profile `x`, which stands for a centred Gaussian `X` of variance `Q`,
and a real shift. On a row of ones a Gaussian rank (`GaussianRank`) plays `E maxⱼ exp (Xⱼ + βⱼ)`. On
the row `(1 1)` with labels `(x, β)`, `(0, h)` its dilation slope at a small scale `δ`
(`dilationSlope`) plays `E max (X + β, h)` (`pairLogVolume`), whose slope in `h` is `P (X + β < h)`.

Main results, used in `ProductFormula.MeanSlope`: a bound of Chernoff's type (`pairLogVolume_le`),
and for `Q = 12` a lower bound that plays one for `P (X < -1)` (`le_pairLogVolume_sub`). For the
second put `Y = max (X + 1, -5)`. Raising `h` from `-5` to `0` raises the rank at the scale `δ` by
`E max (1, e ^ (δ Y)) - E e ^ (δ Y) = E (1 - e ^ (δ Y))⁺`, and this is at most `5 δ P (X < -1)`. As
`δ (1 - e ^ Y)⁺ ≤ (1 - e ^ (δ Y))⁺` (`pairLogVolume_sub_le_of_small_scale`), a lower bound at the
scale one suffices. There it is Cramér's change of measure (`laplace_add_le_rankAllOnes_add`): a row
labelled `(x, d)` weights expectations by `exp (d - X)`, which favours negative `X`.
-/

open Real Discrete Set Matrix
open scoped NNReal

noncomputable section

namespace Gaussian.GaussianRank

variable {O κ κ' ι ι' : Type} [CommRing O] [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι']
    (N : GaussianRank O) (b : κ → Label) (a : ι → Label)

/-- The rank under `N` of the matrix with all entries one, as a function of its row labels `b` and
column labels `a`; a label is a pair of a profile and a real shift. Picture: a column labelled
`(x, β)` is the random variable `e ^ (X + β)`, with `X` the Gaussian variable of `x`, and for the
single row labelled `(0, 0)` the rank is the expectation of the largest of the columns. -/
abbrev rankAllOnes : ℝ := N.rank b a (.of fun _ _ => 1)

variable {b a} in
/-- If each label of `b'` lies below one of `b` (the same profile, at most the shift) and each of
`a'` below one of `a`, then `b'`, `a'` give at most the rank of `b`, `a`. -/
theorem rankAllOnes_mono {b' : κ' → _} {a' : ι' → _} (rows : ∀ k', ∃ k, b' k' ≤ b k)
    (columns : ∀ i', ∃ i, a' i' ≤ a i) : N.rankAllOnes b' a' ≤ N.rankAllOnes b a := by
  choose e rows using rows
  choose f columns using columns
  exact N.rank_submatrix_le b a _ e f rows columns

/-- One row or column with the label `(0, 0)`. -/
local notation "o" => (0 : Unit → Label)

/-- The slope of the row `(1 1)` with the labels `p` and `(0, r)`, in terms of its rank. -/
theorem pairLogVolume_dilationSlope (δ p r) : (N.dilationSlope δ).pairLogVolume p r =
    (N.rankAllOnes o (δ • Sum.elim (fun _ : Unit => p) fun _ : Unit => (0, r)) - 1) / δ := by
  have row : (1 : Matrix Unit Unit O).bordered = .of fun _ _ => 1 := by simp [← Matrix.ext_iff]
  simp [ValuedModule.LogVolume.pairLogVolume, dilationSlope, row]

/-- **Small scales.** Take the row `(1 1)` whose columns have the labels `p` and `(0, r)`, and raise
the shift `r` from `h ≤ 0` to `0`. The slope `(N(δ) - 1) / δ` (`dilationSlope`) rises at a scale
`0 < δ ≤ 1` by at least as much as at the scale one; `N(δ)` is the rank after the labels are
multiplied by `δ`. Let `Y` be the larger of `h` and the random variable that `p` names. Then the
claim is the mean of the inequality `(1 - e ^ Y)⁺ ≤ (1 - e ^ (δ Y))⁺ / δ`. -/
theorem pairLogVolume_sub_le_of_small_scale (p) {h : ℝ} (nonpos : h ≤ 0) {δ} (hδ : δ ∈ Ioc 0 1) :
    let M (δ) := (N.dilationSlope δ).pairLogVolume p
    M 1 0 - M 1 h ≤ M δ 0 - M δ h := by
  -- Let `A r` be the labels, and `R a` the rank of the columns `a` together with the columns
  -- `δ A h`.
  let A (r : ℝ) := Sum.elim (fun _ : Unit => p) fun _ : Unit => (0, r)
  let R (a : Unit → _) := N.rankAllOnes o (Sum.elim a (δ • A h))
  have submodular : N.rankAllOnes o (δ • A h) + N.rankAllOnes o (A 0) ≤ R (fun _ => p) + R o := by
    convert N.add_rank_fromCols_le (ι := Unit) o _ o (.of 1) (δ • A h) (.of 1) _ <;>
      simp [← Matrix.ext_iff]
  have convex : R (fun _ => p) ≤ (1 - δ) * N.rankAllOnes o (A 0) + δ * N.rankAllOnes o (A h) := by
    refine (N.rank_smul_le hδ.2 ..).trans ?_
    gcongr
    · simpa using hδ.2
    all_goals exact N.rankAllOnes_mono (by simp) (by simp [A, Prod.le_def])
  have raised : R o ≤ N.rankAllOnes o (δ • A 0) := N.rankAllOnes_mono (by simp)
    (by simp [A, Prod.le_def, smul_nonpos_of_nonneg_of_nonpos zero_le nonpos])
  simp only [pairLogVolume_dilationSlope, ← sub_div, one_smul, NNReal.coe_one, div_one]
  rw [le_div_iff₀' (mod_cast hδ.1)]
  linarith

variable (g : LocalPerm)

/-- One row or column whose label has the coefficients and the shift `p` in the frame of `g`. -/
local notation "⟦" p "⟧" => fun _ : Unit => frame g p

/-- **A bound of Chernoff's type**, `E max (Y, r) ≤ E e ^ Y + e ^ r - 1`, for the slope at a scale
`0 < δ ≤ 1`: the upper bound of `dilationSlope_mem_Icc` on the row `(1 1)`. -/
theorem pairLogVolume_le (y r) {δ} (hδ : δ ∈ Ioc 0 1) :
    (N.dilationSlope δ).pairLogVolume (frame g y) r ≤ laplace y + (exp r - 1) := by
  let c : Unit ⊕ Unit → _ := Sum.elim (fun _ => y) fun _ => (0, r)
  calc _ = N.dilationSlope δ _ (frames (fun _ => g) c) := congrArg _ (by simp [c, funext_iff])
    _ ≤ ∑ k, laplace (c k) - Fintype.card Unit :=
        (N.dilationSlope_mem_Icc _ c (bordered_mulVec_surjective 1) hδ).2
    _ = _ := by simp [c, add_sub_assoc]

/-- **Change of measure.** For real `Y` and `c = e ^ d` one has
`e ^ Y + 2 c e ^ (-Y / 2) ≤ max (e ^ Y) 1 + 2 c + c ^ 2 e ^ (-Y)`. This is the mean of that
inequality for the Gaussian variable `Y` with the coefficients and the shift `y`: `laplace (s • y)`
is `E e ^ (s Y)`, and the rank of the row `(1 1)` with the column labels `y` and `0` plays
`E max (e ^ Y) 1`. So this rank exceeds `E e ^ Y` if `E e ^ (-Y / 2) > 1` (take `c` small). -/
theorem laplace_add_le_rankAllOnes_add (y) (d : ℝ) :
    laplace y + 2 * (exp d * laplace (-((1 / 2 : ℝ) • y))) ≤
      N.rankAllOnes o (Sum.elim ⟦y⟧ o) + 2 * exp d + exp (2 * d) * laplace (-y) := by
  -- A column labelled `y` has the weight `e ^ Y`, and a row labelled `r` has `c e ^ (-Y)`. The rank
  -- `E s t` of the entry `1` with the labels `s r` and `t y` is the mean of the product of weights.
  let r := (y.1, d - y.2)
  let E (s t : ℝ) := N.rank ⟦s • r⟧ ⟦t • y⟧ 1
  have entry (s t) : E s t = exp (s * d) * laplace ((t - s) • y) := by
    simp [E, N.rank_frame_one, r, laplace, ← sub_smul, ← exp_add]
    ring
  -- Take a `2 × 2` matrix of ones. Move its second row from `0` to `2 r` and, at the same time, its
  -- second column from `0` to `y`. The rank is convex along the way.
  let z (θ : ℝ) : (Unit ⊕ Unit → _) × (Unit ⊕ Unit → _) :=
    (Sum.elim 0 fun _ => (2 * θ) • r, Sum.elim (fun _ => y) fun _ => θ • y)
  let R (θ) := N.rankAllOnes (frame g ∘ (z θ).1) (frame g ∘ (z θ).2)
  have convex : R (1 / 2) ≤ 1 / 2 * R 0 + 1 / 2 * R 1 := by
    have mean : z (1 / 2) = (1 / 2 : ℝ) • z 0 + (1 / 2 : ℝ) • z 1 := by
      norm_num [z, funext_iff, ← add_smul, smul_smul]
    simp only [R, mean]
    exact (N.convexOn_prod (fun _ => g) (fun _ => g) _).2 trivial trivial one_half_pos.le
      one_half_pos.le (add_halves 1)
  have start : R 0 ≤ N.rankAllOnes o (Sum.elim ⟦y⟧ o) :=
    N.rankAllOnes_mono (by simp [z]) (by simp [z])
  -- Halfway the matrix is triangular but for its lower left entry.
  have middle : E 0 1 + E 1 (1 / 2) ≤ R (1 / 2) + E 1 1 := by
    convert N.add_le_rank_fromBlocks_add _ _ _ _ _ _ (.of 1) _ <;>
      simp [z, funext_iff, ← Matrix.ext_iff]
  -- At the end both columns have the label `y`, so the matrix is made from the identity on its
  -- rows.
  have last : R 1 ≤ E 0 1 + E 2 1 := by
    simpa [R, E, z, N.rank_frame_one] using! N.rank_const_le g (z 1).1 y _
  -- The entries `E 0 1`, `E 1 (1 / 2)`, `E 1 1` and `E 2 1` are the four means of the claim.
  norm_num [entry, show laplace 0 = exp 0 from laplace_zero 0] at middle last
  linarith

/-- **Lower tail bound: a Gaussian variable is often negative.** Let `M h` be the dilation slope, at
a scale `0 < δ ≤ 1`, of the row `(1 1)` with the labels `(x, 1)` and `(0, h)` (`pairLogVolume`),
where `x` has the coefficients `ξ`. It imitates `E max (X + 1, h)` for the variable `X` of `x`,
whose derivative is `P (X + 1 < h)`, so `M 0 - M (-5)` stands for a number at most `5 P (X < -1)`.
If `X` has variance twelve, then `M 0 - M (-5) ≥ exp (-5)`. The numerals are one choice that works:
for `Y = X + 1` one has `E e ^ Y = e⁷`, `E e ^ (-Y / 2) = e` and `E e ^ (-Y) = e⁵`, and the change
of measure is used with `c = e⁻⁵`. -/
theorem le_pairLogVolume_sub {ξ} (variance : siteVariance ξ = 12) {δ : ℝ≥0} (hδ : δ ∈ Ioc 0 1) :
    let M (h) := (N.dilationSlope δ).pairLogVolume (frame g (ξ, 1)) h
    exp (-5) ≤ M 0 - M (-5) := by
  -- It is enough to compare the slopes `M₁ h` at the scale one, where `M₁ h + 1` is the rank.
  intro M
  let M₁ := (N.dilationSlope 1).pairLogVolume (frame g (ξ, 1))
  have rank : N.rankAllOnes o (Sum.elim ⟦(ξ, 1)⟧ o) = M₁ 0 + 1 := by
    simp [M₁, pairLogVolume_dilationSlope, Pi.zero_def, Prod.zero_eq_mk]
  have high : exp 7 + 2 * exp (-4) ≤ M₁ 0 + 1 + 2 * exp (-5) + exp (-5) := by
    convert rank ▸ N.laplace_add_le_rankAllOnes_add g (ξ, 1) (-5) using 2 <;>
      norm_num [laplace, variance, ← exp_add]
  have low : M₁ (-5) ≤ exp 7 + (exp (-5) - 1) := by
    convert N.pairLogVolume_le g (ξ, 1) (-5) (right_mem_Ioc.2 one_pos)
    norm_num [laplace, variance]
  calc exp (-5) ≤ 2 * exp (-4) - 4 * exp (-5) := by
        -- Here `e > 5 / 2` is used.
        grw [show (-4 : ℝ) = 1 + -5 by norm_num, exp_add, ← exp_one_gt_d9]
        linarith [exp_pos (-5)]
    _ ≤ M₁ 0 - M₁ (-5) := by linarith
    _ ≤ M 0 - M (-5) := N.pairLogVolume_sub_le_of_small_scale _ (by norm_num) hδ

end Gaussian.GaussianRank

end
end

/- Original module Lib.Analysis.RealVariable.FilterMean -/
@[expose] public section

/-!
# Generalised limits and invariant means

This file provides substitutes for the limit of a bounded function that need not converge.
A *generalised limit* along a filter `l` is a linear functional on real functions whose value at
`f` lies in each compact interval that eventually holds the values of `f`. If all members
of an additive monoid of functions frequently reach one fixed number, some generalised limit is
nonnegative on all its bounded members. It can be chosen invariant under commuting maps that keep
the filter and the monoid (`Filter.exists_isGeneralizedLimit_nonneg_invariant`). This minimax
theorem takes a fixed point among the additive functionals with these properties. It is used in
`New.Model.Gaussian`.

Reference: Banach, Théorie des opérations linéaires, 1932, ch. II §3; von Neumann, Zur allgemeinen
Theorie des Masses, 1929; Day, Amenable semigroups, 1957.
-/

open Topology

namespace Filter

variable {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {μ : (ι → ℝ) →ₗ[ℝ] ℝ}

variable (l μ) in
/-- The linear functional `μ` is a generalised limit along `l`. It is like a Banach limit, without
invariance under shifts. It is defined on all real functions, but is meant for those bounded along
`l`. -/
structure IsGeneralizedLimit : Prop where
  /-- If a function eventually lies in a compact interval, so does its generalised limit. -/
  mem_Icc {f a b} : (∀ᶠ i in l, f i ∈ Set.Icc a b) → μ f ∈ Set.Icc a b

/-- A function that eventually lies in a compact interval is bounded along the filter. -/
theorem Eventually.boundedAtFilter {a b} (mem : ∀ᶠ i in l, f i ∈ Set.Icc a b) :
    l.BoundedAtFilter f :=
  .of_bound (max |a| |b|) <| mem.mono fun _ ⟨lower, upper⟩ => by
    simpa using abs_le_max_abs_abs lower upper

/-- A function that is bounded along the filter is eventually at most some `B` in absolute value. -/
theorem BoundedAtFilter.exists_abs_le (hf : l.BoundedAtFilter f) : ∃ B, ∀ᶠ i in l, |f i| ≤ B := by
  simpa using Asymptotics.isBigO_iff.1 hf

namespace IsGeneralizedLimit

variable (hμ : l.IsGeneralizedLimit μ)
include hμ

/-- A generalised limit extends the limit. -/
theorem apply_eq_of_tendsto {a} (h : Tendsto f l (𝓝 a)) : μ f = a := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [← Metric.mem_closedBall, Real.closedBall_eq_Icc]
  exact hμ.mem_Icc (h.eventually (Icc_mem_nhds (sub_lt_self a hε) (lt_add_of_pos_right a hε)))

/-- The generalised limit of a constant is that constant. -/
theorem map_const (a) : μ (fun _ => a) = a := hμ.apply_eq_of_tendsto tendsto_const_nhds

/-- An eventual lower bound of a bounded function is a lower bound of its generalised limit. -/
theorem le_apply {a} (hf : l.BoundedAtFilter f) (le : ∀ᶠ i in l, a ≤ f i) : a ≤ μ f :=
  have ⟨_, bound⟩ := hf.exists_abs_le
  (hμ.mem_Icc ((le.and bound).mono fun _ => .imp_right le_of_abs_le)).1

/-- A generalised limit respects eventual inequalities between bounded functions. -/
theorem mono (hf : l.BoundedAtFilter f) (hg : l.BoundedAtFilter g) (le : f ≤ᶠ[l] g) :
    μ f ≤ μ g := by
  simpa using hμ.le_apply (f := g - f) (hg.sub hf) (le.mono fun _ => sub_nonneg.2)

/-- A generalised limit of convex functions that are bounded at each point is convex. -/
theorem convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : E → ι → ℝ}
    (bounded : ∀ a, l.BoundedAtFilter (s a)) (convex : ∀ i, ConvexOn ℝ .univ (s · i)) :
    ConvexOn ℝ .univ fun a => μ (s a) := by
  refine ⟨convex_univ, fun a _ b _ θ θ' hθ hθ' sum => ?_⟩
  rw [← map_smul, ← map_smul, ← map_add]
  exact hμ.mono (bounded _) (((bounded a).smul θ).add ((bounded b).smul θ'))
    (.of_forall fun i => (convex i).2 trivial trivial hθ hθ' sum)

end IsGeneralizedLimit

local notation "E" => boundedFilterSubmodule ℝ (β := ℝ) l

/-- An additive functional on the bounded functions extends to a generalised limit, if its value at
`f` lies in each compact interval that eventually holds the values of `f`. -/
theorem exists_isGeneralizedLimit_eq (ν : E →+ ℝ)
    (mem_Icc : ∀ f a b, (∀ᶠ i in l, f.1 i ∈ Set.Icc a b) → ν f ∈ Set.Icc a b) :
    ∃ μ, l.IsGeneralizedLimit μ ∧ (μ ·.1) = ν := by
  -- It is linear, as `t ↦ ν (t • f)` is additive and `O(t)`, hence continuous.
  have homogeneous (t : ℝ) (f : E) : ν (t • f) = t * ν f := by
    obtain ⟨B, hB⟩ := f.2.exists_abs_le
    let line : ℝ →+ ℝ := .mk' (ν <| · • f) (by simp [add_smul])
    have small (s : ℝ) : ∀ᶠ i in l, |s * f.1 i| ≤ B * |s| :=
      hB.mono fun i hi => by grw [abs_mul, hi, mul_comm]
    have continuous := AddMonoidHomClass.continuous_of_bound line B fun s =>
      abs_le.2 (mem_Icc _ _ _ ((small s).mono fun _ => abs_le.1))
    simpa [line] using map_real_smul line continuous t 1
  obtain ⟨μ, extension⟩ := ({ ν with map_smul' := homogeneous } : E →ₗ[ℝ] ℝ).exists_extend
  have eq : (μ ·.1) = ν := funext fun f => congr($extension f)
  rw [← eq] at mem_Icc
  exact ⟨μ, ⟨fun mem => mem_Icc ⟨_, mem.boundedAtFilter⟩ _ _ mem⟩, eq⟩

/-- **Invariant generalised limits with sign conditions.** Let `C` be an additive monoid of real
functions, each of which is frequently at least a fixed number `b` along `l`. Let `T a` be commuting
maps of the index set that tend to `l` along `l`, with `c ∘ T a ∈ C` for `c ∈ C`. Then some
generalised limit `μ` along `l` is nonnegative on the members of `C` that are bounded along `l`, and
`μ (f ∘ T a) = μ f` for all `a` and all `f` bounded along `l`. The number `b` may be negative:
applied to `k c`, the hypothesis says that `c` is frequently at least `b / k`. -/
theorem exists_isGeneralizedLimit_nonneg_invariant {A : Type*} {T : A → ι → ι}
    (comm : ∀ a a', (T a).Commute (T a')) (keeps : ∀ a, Tendsto (T a) l l)
    (C : AddSubmonoid (ι → ℝ)) (closed : ∀ a, ∀ c ∈ C, c ∘ T a ∈ C)
    {b : ℝ} (hC : ∀ c ∈ C, ∃ᶠ i in l, b ≤ c i) :
    ∃ μ, l.IsGeneralizedLimit μ ∧ (∀ c ∈ C, l.BoundedAtFilter c → 0 ≤ μ c) ∧
      ∀ a f, l.BoundedAtFilter f → μ (f ∘ T a) = μ f := by
  -- For bounded functions we want `μ g ≤ μ f + x` if eventually `g + c ≤ f + x` for some `c ∈ C`.
  let R (f g : E) (x : ℝ) := ∃ c ∈ C, ∀ᶠ i in l, g.1 i + c i ≤ f.1 i + x
  have of_le {f g : E} {x} (le : ∀ᶠ i in l, g.1 i ≤ f.1 i + x) : R f g x :=
    ⟨0, zero_mem _, by simpa⟩
  have prices : IsPriceList R := by
    constructor
    case trans =>
      rintro f g h x y ⟨c, hc, le⟩ ⟨c', hc', le'⟩
      exact ⟨c + c', add_mem hc hc', (le.and le').mono fun i le => by simp; linarith⟩
    case add_right =>
      rintro f g x ⟨c, hc, le⟩ e
      exact ⟨c, hc, le.mono fun i le => by simp; linarith⟩
    case add_right_comm => exact fun _ _ _ => of_le (by simp [add_right_comm])
    case zero_add => exact fun _ => ⟨of_le (by simp), of_le (by simp)⟩
    case exists_price =>
      -- A bound for `|g - f|` is a price.
      exact fun f g => (g - f).2.exists_abs_le.imp fun B hB =>
        of_le (hB.mono fun i hi => sub_le_iff_le_add'.1 (le_of_abs_le hi))
    case bddBelow =>
      -- No member of `C` stays below `b`.
      refine ⟨b, fun x ⟨c, hc, le⟩ => ?_⟩
      obtain ⟨i, ge, le : 0 + c i ≤ 0 + x⟩ := ((hC c hc).and_eventually le).exists
      linarith
  -- The maps act on the additive functionals that respect these prices, and fix one of them.
  let pull (a) (f : E) : E := ⟨f.1 ∘ T a, f.2.comp_tendsto (keeps a)⟩
  have kept (a) {f g x} : R f g x → R (pull a f) (pull a g) x :=
    fun ⟨c, hc, le⟩ => ⟨c ∘ T a, closed a c hc, (keeps a).eventually le⟩
  have commute (a a') : (pull a).Commute (pull a') :=
    fun f => Subtype.ext (congrArg (f.1 ∘ ·) (comm a' a).comp_eq)
  have maps (a) : ∀ ν ∈ additiveValues R, ν ∘ pull a ∈ additiveValues R :=
    fun ν hν => comp_mem_additiveValues hν rfl (fun _ _ => rfl) fun _ _ _ => kept a
  obtain ⟨ν, ⟨hν, additive⟩, fixed⟩ := prices.isCompact_additiveValues.exists_forall_comp_eq
    convex_additiveValues prices.additiveValues_nonempty commute maps
  -- Compare a function with values in `[a, b]` with zero.
  have mem_Icc (f a b) (mem : ∀ᶠ i in l, f.1 i ∈ Set.Icc a b) : ν f ∈ Set.Icc a b := by
    constructor
    · simpa [hν.1] using hν.2 f 0 (-a) (of_le (mem.mono (by simp +contextual)))
    · simpa [hν.1] using hν.2 0 f b (of_le (mem.mono (by simp +contextual)))
  obtain ⟨μ, limit, rfl : _ = ν⟩ := exists_isGeneralizedLimit_eq (.mk' ν additive) mem_Icc
  refine ⟨μ, limit, fun c hc bounded => ?_, fun a f bounded => congrFun (fixed a) ⟨f, bounded⟩⟩
  simpa using hν.2 ⟨c, bounded⟩ 0 0 ⟨c, hc, by simp⟩

end Filter

end

/- Original module New.Model.Gaussian.ProductFormula.MeanSlope -/
@[expose] public section

/-!
# Means of dilation slopes are log volumes

This file makes log volumes (analogues of log determinants) from real-valued ranks
of matrices over a field `K` or a commutative ring `O`. A column carries a label `(x, β)`: a profile
`x` names a centred Gaussian variable `X` of variance `Q`, and `β` is a real shift. A Gaussian rank
is a real-valued Sylvester rank of labelled matrices, convex in the labels. Its value `N(t)` for row
labels zero and column labels times `t` imitates the sum of the `t`-th powers of singular values,
so the dilation slope `(N(t) - #rows) / t` imitates a log determinant as `t → 0⁺`. One rank is not
enough: it need not be invariant under rotations `X ↦ a X + b X'` (`X'` an independent copy,
`a, b ≥ 0`, `a² + b² = 1`), and at a prime it is made for `exp (-t ord_𝔭)`, anew for each `t`. So
slopes are averaged over families of a scale `t` and ranks (`RankFamily`), by a Banach-type limit
`μ`.

Main results: for rotation invariant `μ` and ranks that rotate with the family, the mean slope is a
convex log volume (`meanDilationSlope`), and for the ranks over `K` it is also homogeneous with tail
bounds (`gaussianMeanSlope`): the laws of ranks give inequalities for slopes, and `μ` is linear and
monotone on bounded functions. `ProductFormula.InvariantMean` finds such a `μ`, and `Gaussian.Main`
applies both constructions to it.
-/

open Matrix Filter Topology Discrete PartitionProfile ValuedModule

noncomputable section

namespace Gaussian.RankFamily

open GaussianRank

variable {K O : Type} [Field K] [CommRing O] (N : RankFamily K → GaussianRank O)
  {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}

/-- If `f N t` tends to the same `l` as `t → 0⁺` for all ranks `N`, then its value at the rank and
the scale of a family tends to `l` along `smallScaleFilter`. -/
theorem tendsto_of_forall_rank {α} {l : Filter α} {f : GaussianRank K → NNReal → α}
    (h : ∀ N, Tendsto (f N) (𝓝[>] 0) l) :
    Tendsto (fun i => f i.rank i.scale) (smallScaleFilter K) l :=
  (Tendsto.curry (.of_forall h)).comp tendsto_comap

/-- The scale `t` of a family of ranks tends to zero from above along `smallScaleFilter`. -/
theorem tendsto_scale : Tendsto scale (smallScaleFilter K) (𝓝[>] 0) :=
  tendsto_of_forall_rank fun _ => tendsto_id

/-- Along `smallScaleFilter` the scale eventually lies in `(0, 1]`. -/
theorem eventually_scale_mem_Ioc : ∀ᶠ i in smallScaleFilter K, i.scale ∈ Set.Ioc 0 1 :=
  tendsto_scale.eventually (Ioc_mem_nhdsGT one_pos)

/-- For a surjective matrix with given labels, the dilation slope of `N i` at the scale of `i` is a
bounded function of the family `i` along `smallScaleFilter`: for scales in `(0, 1]` the bounds of
`dilationSlope_mem_Icc` do not depend on the rank. -/
theorem boundedAtFilter_dilationSlope ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ O⦄
    (hv : v.mulVec.Surjective) (p) :
    (smallScaleFilter K).BoundedAtFilter fun i => (N i).dilationSlope i.scale v p := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  exact (eventually_scale_mem_Ioc.mono fun i => (N i).dilationSlope_mem_Icc g a hv).boundedAtFilter

variable (hμ : (smallScaleFilter K).IsGeneralizedLimit μ)
  (invariant : ∀ a f, (smallScaleFilter K).BoundedAtFilter f → μ (f ∘ rotate a) = μ f)

/-- **Means of slopes are convex log volumes.** Each family of ranks `i`, of scale `t`, gives a
Gaussian rank `N i` and so the number `((N i)(t) - #rows) / t` (`dilationSlope`). The mean dilation
slope `J` applies the linear functional `μ` to this function of `i`; it replaces the derivative at
`t = 0`, which makes no sense if the rank varies with `t`. Here `μ` is a generalised limit along
`smallScaleFilter` (the scale tends to `0⁺` for each rank over `K`; the standing hypothesis `hμ`),
invariant on bounded functions under the rotations `RankFamily.rotate a` of families (the standing
hypothesis `invariant`), and `N i` rotates with the family `i`: the rank of the rotated family is
the rotated rank (`rotates`). In its uses `N i` is the rank of `i` over `K` or at a prime. The data
is the field `vol`, for a matrix `v` with column labels `p`. Each rule comes from a law of ranks, as
`μ` is linear, is monotone on bounded functions and extends limits.
* `J` is a log volume, as each slope is one.
* On the identity `J = ∑ β`, as `(∑ exp (t β + t² Q / 2) - #rows) / t → ∑ β` (`rank_zero_one`).
* `J` is invariant under local permutations, the permutations of the sample space that involve
  finitely many coordinates (`dilationSlope_localPerm_smul`), and under rotations of profiles
  on surjective matrices (`dilationSlope_rotate` and the invariance of `μ`).
* `J` is convex in the linear coordinates `frames g` of the labels (the coefficients of `X` in
  independent variables, and the shift) on surjective matrices: `convexOn_dilationSlope`. -/
def meanDilationSlope (rotates : ∀ a i, N (rotate a i) = (N i).rotate a) : ConvexLogVolume O where
  vol _ _ _ _ v p := μ fun i => (N i).dilationSlope i.scale v p
  mul_mul_le L v θ p p' respects card_eq hv hLvθ :=
    hμ.mono (boundedAtFilter_dilationSlope N hLvθ _) (boundedAtFilter_dilationSlope N hv _)
      (.of_forall fun i => ((N i).dilationSlope _).mul_mul_le L θ respects card_eq hv hLvθ)
  add_le u v' p p' hv hv' :=
    have bounded := boundedAtFilter_dilationSlope N
    (map_add ..).ge.trans <| hμ.mono ((bounded hv _).add (bounded hv' _))
      (bounded (mulVec_surjective_fromBlocks_zero₂₁ hv hv') _)
      (.of_forall fun i => ((N i).dilationSlope _).add_le u p p' hv hv')
  fromBlocks_eq p p' := by simp [LogVolume.fromBlocks_eq, ← map_add, Pi.add_def]
  one p := by
    -- The slopes tend to the sum of the shifts, the derivative at zero of a sum of Laplace
    -- transforms.
    obtain ⟨g, a, rfl⟩ := exists_frames p
    have small : Tendsto (·.scale : RankFamily K → ℝ) (smallScaleFilter K) (𝓝[>] 0) :=
      .comp (NNReal.map_coe_nhdsGT 0).le tendsto_scale
    exact hμ.apply_eq_of_tendsto <| ((tendsto_slope_sum_laplace a).comp small).congr fun i => by
      simp [dilationSlope, ← frames_smul, rank_zero_one, NNReal.smul_def]
  invariant g _ _ _ _ v hv := by
    -- Local permutations fix each slope and rotations fix the mean; they generate the symmetries.
    let r (p) (i : RankFamily K) := (N i).dilationSlope i.scale v p
    have renamed (g : LocalPerm) (p) : μ (r (g • p)) = μ (r p) :=
      congrArg μ (funext fun i => (N i).dilationSlope_localPerm_smul ..)
    refine g.induction_on renamed (fun a p => ?_) fun _ g' left right p =>
      (left (g' • p)).trans (right p)
    have slopes : r (Symmetry.rotation a • p) = r p ∘ rotate a := by
      ext i
      simp only [r, Function.comp, rotates, dilationSlope_rotate]
      rfl
    exact (congrArg μ slopes).trans (invariant _ _ (boundedAtFilter_dilationSlope N hv p))
  convexOn hv g := hμ.convexOn (fun _ => boundedAtFilter_dilationSlope N hv _)
    fun i => (N i).convexOn_dilationSlope _ _ g

/-- **The mean slope over `K` is a Gaussian log volume.** Let `μ` be a generalised limit along
`smallScaleFilter`, invariant on bounded functions under rotations of families. Then the mean `J`
of the dilation slopes of the ranks over `K` is a Gaussian log volume (`GaussianLogVolume`): it is a
convex log volume with the following three properties. Here `J.pairLogVolume (x, β) h`, the value on
the row `(1 1)` with the labels `(x, β)`, `(0, h)`, stands for `E max (X + β, h)`.
* `J v (c • p) = c J v p` for `c > 0` and surjective `v`, as each rank is homogeneous in the limit
  (`tendsto_dilationSlope_smul_sub`);
* `J.pairLogVolume (x, β) 0 ≤ exp (β + Q / 2)`, a bound of Chernoff's type for the upper tail,
  by `pairLogVolume_le`;
* `exp (-5) ≤ J.pairLogVolume (x, 1) 0 - J.pairLogVolume (x, 1) (-5)` for the variance `Q = 12`, by
  `le_pairLogVolume_sub`; this lower bound for the lower tail shows that `X` is not zero, and its
  numerals are not sharp. -/
def gaussianMeanSlope : GaussianLogVolume K :=
  have bounded := boundedAtFilter_dilationSlope rank (bordered_mulVec_surjective 1)
  { meanDilationSlope rank hμ invariant fun _ _ => rfl with
    homogeneous hv c pos p := by
      -- For each rank the failure of homogeneity tends to zero.
      refine .trans ?_ (map_smul μ (c : ℝ) _)
      refine sub_eq_zero.1 ((map_sub ..).symm.trans ?_)
      exact hμ.apply_eq_of_tendsto
        (tendsto_of_forall_rank (·.tendsto_dilationSlope_smul_sub p hv pos))
    pairLogVolume_zero_le g a := by
      refine (hμ.mono (bounded _) (const_boundedAtFilter ..) ?_).trans_eq (hμ.map_const _)
      filter_upwards [eventually_scale_mem_Ioc] with i hi
      simpa using! i.rank.pairLogVolume_le g a 0 hi
    le_pairLogVolume_sub g ξ variance := by
      refine (hμ.le_apply ((bounded _).sub (bounded _)) ?_).trans_eq (map_sub ..)
      exact eventually_scale_mem_Ioc.mono fun i => i.rank.le_pairLogVolume_sub g variance }

end Gaussian.RankFamily

end
end

/- Original module New.Model.Gaussian.ProductFormula.InvariantMean -/
@[expose] public section

/-!
# Hadamard's bound for an invariant mean of the slopes

This file ends the folder `ProductFormula`, in step 3 of the overview (Gaussian model). It
constructs the mean `μ` by which `Gaussian.Main` defines the log volumes `J` and `Δ_𝔭`. The goal is
`∑ w_𝔭 (J - Δ_𝔭)(v) ≤ H(v)` (`LocalLogVolumeFamily`) for matrices `v` surjective over `𝓞 K`, with
`w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]` and Hadamard's bound `H(v) = ∑ j, log ∑ i, house (v j i)`. The
columns of `v` carry labels, which name Gaussian variables `X + β`. For a Gaussian rank `N` let
`N(t)` be the rank of `v` with the labels multiplied by `t`. The slope `(N(t) - #rows) / t` plays
`log det`, as for `∑ (singular value) ^ t`. A `RankFamily` consists of `t`, `N` and ranks `N_𝔭` at
the primes with `N_𝔭 ≤ N`; the same `t` scales the absolute value `exp (-t ord_𝔭)` that `N_𝔭`
sees. Then `J = μ (slope of N)` and `Δ_𝔭 = μ (slope of N_𝔭)`.

`ProductFormula.Rank` gives families with `t` arbitrarily small and
`∑ w_𝔭 (N - N_𝔭)(t) / t ≤ H + 4`. The family depends on `v`, so `μ` is a generalised limit (a
positive linear extension of `lim`) over all families as `t → 0`. Main result
(`exists_isGeneralizedLimit_weightedLoss_le`): one `μ` obeys the bound without error for all `v` and
finite sets of primes, and is invariant under rotations, as `ConvexLogVolume` demands. The tool is a
theorem of Hahn–Banach and Markov–Kakutani type
(`Filter.exists_isGeneralizedLimit_nonneg_invariant`): if each member of an additive monoid of
functions is frequently at least `-4`, some `μ` is nonnegative on its bounded members, and invariant
under commuting maps that keep the data. The differences of both sides (`slack`) generate such a
monoid by block-diagonal sums (`k` copies of `v` give the error `4 / k`), and rotations commute.
-/

open Finset Real Filter NumberField IsDedekindDomain Discrete Tensor
open scoped House

noncomputable section

namespace Gaussian

open GaussianRank

/-! ### Families of ranks and their loss -/

variable {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ]
  {P : Finset (HeightOneSpectrum (𝓞 K))} {v : Matrix ρ κ (𝓞 K)} (p : κ → Label)

namespace RankFamily

/-- Rotating a family (`RankFamily.rotate`) keeps the scale, so it keeps the filter. -/
theorem tendsto_rotate (a) : Tendsto (rotate a) (smallScaleFilter K) (smallScaleFilter K) :=
  tendsto_comap_iff.2 <|
    tendsto_of_forall_rank (f := fun N t => (N.rotate a, t)) fun N _ mem => mem (N.rotate a)

variable [NumberField K]

/-- The loss does not decrease if the set of primes grows. -/
theorem weightedLoss_mono {Q} (subset : P ⊆ Q) : weightedLoss P v p ≤ weightedLoss Q v p :=
  sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
    smul_nonneg 𝔭.normalizedLogNorm_pos.le (sub_nonneg.2 (dilationSlope_le 𝔭 v p))

/-- The loss is nonnegative, as it is zero for the empty set of primes. -/
theorem weightedLoss_nonneg : 0 ≤ weightedLoss P v p := weightedLoss_mono p (empty_subset P)

/-- The loss of a surjective matrix is bounded at small scales, as the slopes are. -/
theorem boundedAtFilter_weightedLoss (hv : v.mulVec.Surjective) :
    (smallScaleFilter K).BoundedAtFilter (weightedLoss P v p) :=
  ((smallScaleFilter K).boundedFilterSubmodule ℝ).sum_mem fun _ _ => Submodule.smul_mem _ _ <|
    (boundedAtFilter_dilationSlope _ (v.mulVec_surjective_map _ hv) p).sub
      (boundedAtFilter_dilationSlope _ (v.mulVec_surjective_map _ hv) p)

/-! ### Hadamard's bound -/

variable (P v) in
/-- The slack of an integral matrix `v` with column labels `p` at a finite set `P` of primes:
Hadamard's bound less the weighted loss (`weightedLoss`). It is a function on families of ranks
(`RankFamily`: a scale, a rank over `K` and ranks at the primes). -/
def slack : RankFamily K → ℝ := (fun _ => ∑ j, log (mass (v j))) - weightedLoss P v p

/-- The slack on rotated families is the slack for the rotated labels. -/
theorem slack_comp_rotate (a) :
    slack P v p ∘ rotate a = slack P v (PartitionProfile.Symmetry.rotation a • p) := by
  ext i
  simp [slack, weightedLoss, rotate, dilationSlope_rotate]

open Classical in
/-- The slack of a block-diagonal sum, at the union of two sets of primes, is at most the sum of the
slacks of the blocks. -/
theorem slack_fromBlocks_le {ρ' κ' : Type} [Fintype ρ'] [Fintype κ'] {v' : Matrix ρ' κ' (𝓞 K)}
    {Q} (p') : slack (P ∪ Q) (.fromBlocks v 0 0 v') (Sum.elim p p') ≤ slack P v p + slack Q v' p' :=
  calc _ = slack (P ∪ Q) v p + slack (P ∪ Q) v' p' := by
        -- Hadamard's bound and the slopes are additive.
        ext i
        simp [slack, mass, house, weightedLoss, Matrix.fromBlocks_map,
          ValuedModule.LogVolume.fromBlocks_eq, mul_sub, mul_add, sum_add_distrib]
        ring
    -- The loss grows with the set of primes.
    _ ≤ _ := add_le_add (sub_le_sub_left (weightedLoss_mono p subset_union_left) _)
        (sub_le_sub_left (weightedLoss_mono p' subset_union_right) _)

/-- The slack of a surjective matrix is at least `-4` on some families with arbitrarily small scales
(`smallScaleFilter`). The error `4` is that of the product inequality,
`frequently_weightedLoss_le`. -/
theorem frequently_le_slack (hv : v.mulVec.Surjective) :
    ∃ᶠ i in smallScaleFilter K, -4 ≤ slack P v p i := by
  -- The product inequality asks for a row and a prime. Add the `1 × 1` identity and any prime.
  classical
  obtain ⟨𝔭⟩ : Nonempty (HeightOneSpectrum (𝓞 K)) := inferInstance
  let one : Matrix Unit Unit (𝓞 K) := 1
  have onto : (Matrix.fromBlocks v 0 0 one).mulVec.Surjective :=
    Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv (⟨·, Matrix.one_mulVec _⟩)
  refine (frequently_weightedLoss_le (P := P ∪ {𝔭}) (p := Sum.elim p 0) onto (by simp)).mono
    fun i bound => ?_
  calc -4 ≤ slack (P ∪ {𝔭}) (.fromBlocks v 0 0 one) (Sum.elim p 0) i :=
        neg_le_sub_iff_le_add.2 bound
    _ ≤ slack P v p i + slack {𝔭} one 0 i := slack_fromBlocks_le p 0 i
    -- For the identity Hadamard's bound is zero.
    _ ≤ _ := by simpa [slack, one] using weightedLoss_nonneg 0 i

/-- A real function `c` on families of ranks is at least the slack of some surjective matrix. -/
inductive DominatesSlack (c : RankFamily K → ℝ) : Prop
  | intro {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (𝓞 K)) (hv : v.mulVec.Surjective)
    (p P) (le : slack P v p ≤ c)

variable (K) in
/-- **A mean that respects Hadamard's bound.** There is a generalised limit `μ` over the families of
ranks at small scales with two further properties.
* On bounded functions it is invariant under the maps `RankFamily.rotate a`, which make all ranks of
  a family replace each profile `x` by `a₀ x ⊕ a₁ x`, for `a₀, a₁ ≥ 0` with `a₀² + a₁² = 1`.
* The mean of the weighted loss (`weightedLoss`) is at most Hadamard's bound
  `∑ j, log ∑ i, house (v j i)`, for every matrix `v` that is surjective over `𝓞 K`, all column
  labels and all finite sets of primes.

`Gaussian.Main` defines the log volumes `J` and `Δ 𝔭` by this `μ`; for them the mean of the weighted
loss is `∑ 𝔭 ∈ P, w_𝔭 (J - Δ 𝔭)(v)`. -/
theorem exists_isGeneralizedLimit_weightedLoss_le :
    ∃ μ, (smallScaleFilter K).IsGeneralizedLimit μ ∧
    (∀ a f, (smallScaleFilter K).BoundedAtFilter f → μ (f ∘ rotate a) = μ f) ∧
    ∀ P ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ (𝓞 K)⦄, v.mulVec.Surjective → ∀ p,
      μ (weightedLoss P v p) ≤ ∑ j, log (mass (v j)) := by
  -- The functions that dominate a slack form an additive monoid, by block sums. Rotations keep it,
  -- and each member is frequently at least `-4`. So some invariant mean is nonnegative on all
  -- bounded members.
  let C : AddSubmonoid (RankFamily K → ℝ) :=
    { carrier := {c | DominatesSlack c}
      -- Zero is the slack of the empty matrix.
      zero_mem' := ⟨(0 : Matrix Empty Empty _), Function.surjective_to_subsingleton _, 0, ∅,
        by simp [slack, weightedLoss, Pi.le_def]⟩
      add_mem' := by
        rintro c c' ⟨v, hv, p, P, le⟩ ⟨v', hv', p', Q, le'⟩
        exact ⟨_, Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv hv', _, _,
          (slack_fromBlocks_le p p').trans (add_le_add le le')⟩ }
  have kept (a) : ∀ c ∈ C, c ∘ rotate a ∈ C := by
    rintro c ⟨v, hv, p, P, le⟩
    exact ⟨v, hv, _, P, (slack_comp_rotate p a).ge.trans fun i => le _⟩
  have often : ∀ c ∈ C, ∃ᶠ i in smallScaleFilter K, -4 ≤ c i := by
    rintro c ⟨v, hv, p, P, le⟩
    exact (frequently_le_slack p hv).mono fun i => (·.trans (le i))
  obtain ⟨μ, hμ, nonneg, invariant⟩ :=
    Filter.exists_isGeneralizedLimit_nonneg_invariant rotate_comm tendsto_rotate C kept often
  refine ⟨μ, hμ, invariant, fun P _ _ _ _ v hv p => ?_⟩
  -- The slack itself is a bounded member.
  have mean : 0 ≤ μ (slack P v p) := nonneg _ ⟨v, hv, p, P, le_rfl⟩
    ((const_boundedAtFilter ..).sub (boundedAtFilter_weightedLoss p hv))
  rwa [slack, map_sub, hμ.map_const, sub_nonneg] at mean

end RankFamily

end Gaussian

end
end

/- Original module New.Model.Gaussian.Main -/
@[expose] public section

/-!
# The Gaussian model and its local log volumes

This is the main file of step 3 of the overview, *Gaussian model*. A *Gaussian model*
(`GaussianModel`) is a module whose subspaces have a real dimension, with a filtration `F(x)` for
each of a family of Gaussian variables `X`; the member `F(x)_b`, a *step* of the filtration, plays
the event `{X ≥ b}`. The model is made from numbers alone: a function `J` of matrices over a number
field `K`, a kind of log determinant, with the rules of a log volume. The chain, with the file for
each link:

1. A functional on tensors in the plane (step 2) gives sizes of partitions spread over the plane
   (`Layout`),
2. hence sizes of matrices with labels (`Rank.MatrixLayout`),
3. and in the limit a real-valued rank `N` (`Rank.Existence`).
4. A mean of slopes as `t → 0`, for labels times `t` and varying `N`, is the log volume `J`
   (`ProductFormula.MeanSlope`).
5. There are lattices whose log volumes are the values of `J` (`LogVolume.Realization`).
6. Limits of lattices are subspaces (`Model.Steps`), and these generate the model
   (`Model.OfLogVolume`).

From step 2 the folder needs this (`Geodesic.Basic`, `Geodesic.Main`): a real function `F` of
tensors with legs at points of a normed plane, multiplicative under Kronecker products, monotone,
log-convex in the positions, equal to `m ^ ‖p - q‖` on the `m × m` identity with legs at `p`, `q`,
homogeneous under dilations, for a curved norm, and subject
to Liouville's inequality (`exists_obeysLiouville`). There are two results. The theorem below gives
`J` with local versions `Δ 𝔭 ≤ J` at the primes, and bounds the weighted sum of the losses
`J - Δ 𝔭`, as the product formula bounds `∑ ord_𝔭 a log N𝔭`. `GaussianLogVolume.model` turns `J`
into a model; so every number field has one, which is stated as part of `AdelicModel.nonempty`. The
module comes from the values of `J` over `K`, with no form over `𝓞 K` that could be localised.
This is why each prime gets its own log volume `Δ 𝔭`, from which step 4 (`Adelic`) makes the
lattices at `𝔭`; the bound for the losses is what ties the primes together.

`J` and `Δ 𝔭` are functions of surjective matrices with columns `vᵢ` labelled by `(xᵢ, βᵢ)`, a name
`xᵢ` for a Gaussian variable `Xᵢ` and a real shift. Without the `xᵢ` the picture is this: `J` is the
maximum of `∑ i ∈ I, βᵢ` over the nonzero maximal minors `v_I`, and `Δ 𝔭` is that of
`∑ i ∈ I, βᵢ - ord_𝔭 (det v_I)`. For the `I` that gives `J` one has `J - Δ 𝔭 ≤ ord_𝔭 (det v_I)`. So
`∑ (log N𝔭 / [K : ℚ]) (J - Δ 𝔭)` is at most the log of the house of `det v_I` (product formula), so
at most `∑ j, log ∑ i, house (v j i)` (Hadamard). Thus `J` belongs to the trivial valuation of `K`
and is homogeneous in the labels, while `Δ 𝔭` is not. With the `xᵢ`, the value of `J` on the row
`(1 1)` plays `E max (X₁ + β₁, X₂ + β₂)`. The profiles are what produces subspaces, which play the
events `{X ≥ b}`; steps 5 and 6 read digits of random integers through them. `J` is constructed as a
mean of slopes at `t = 0` of real-valued ranks of `v` with the labels multiplied by `t`, as
`∑ σᵢ ^ t = #rows + t ∑ log σᵢ + ⋯` for the singular values of a surjective real matrix.

Why tensors in the plane? `N` must be invariant under permutations of the sample space that involve
finitely many sites, convex in the labels, and Gaussian on one entry. True Gaussian variables fail
the first demand (see `GaussianModel`). Here a name `x` is a chain of partitions of the samples,
indexed by a real parameter, and the chain is laid out along a segment. The tensor of a matrix sees
only these partitions, so a permutation merely renames the samples, and invariance is free
(`stageSize_smul`). The parameter is an affine function on the segment, so log-convexity in the
positions gives convexity in the labels (`eventually_mean_le`), which forces the inclusions that
make `F(x)` additive (`Model.Steps`). The curvature `‖(t, 1)‖ = 1 + t² + o(t²)` of the norm gives
the exponent `(s - t)² / 2` of a Gaussian (`tendsto_netRate`). Invariance under rotations comes
last, from a mean (`RankFamily.rotate`).

## Reading order

Start from `Profile` (the labels). First strand: `Layout`, `LogVolume.Basic`, `Rank`, then
`Spreading` and `ProductFormula` (Liouville's inequality bounds what ranks, then log volumes, lose
at the primes). Second strand, without the plane: `LogVolume.Realization` and `Model`.

## Glossary

* `PartitionProfile` (profile): sites `n` carry independent uniform symbols, and after a local
  permutation (`LocalPerm`, a permutation of the samples that involves finitely many sites) the
  partition with the parameter `t` remembers the symbols with `t ≤ ξ n`. It stands for a Gaussian
  variable `∑ ξ n X n` with the coefficients `ξ n` and the variance `siteVariance ξ`.
* `Symmetry.rotation`, `copy`: the sites split into two copies of themselves; `a x ⊕ b x` has
  `a x` on the first and `b x` on the second, so variances add. A rotation is a map `x ↦ a x ⊕ b x`
  with `a, b ≥ 0` and `a ^ 2 + b ^ 2 = 1` (`UnitPair`); the copies of `x` are `x ⊕ 0` and `0 ⊕ x`.
  `Symmetry`: the monoid generated by local permutations and rotations.
* Label of a row or column: a profile `x` and a real shift `β`, for the variable `X + β`.
* `frame`: the labels with one local permutation, a real vector space with coordinates `(ξ, β)`.
* `Layout`: a partition of a finite sample set at each point of the plane, trivial outside a
  compact set. With weights on the samples, each finite set of points carries a tensor, and
  `Layout.size` is the supremum of the values of a geodesic functional on these tensors.
* `ValuedPoint`: a non-archimedean absolute value `≤ 1` on a ring, such as `exp (-t ord_𝔭)`; not a
  point of the plane. `LocalFunctional` (in `Rank.MatrixLayout`): a functional for it, below `F`,
  with the rates of `F`.
* `ghzRateOn`, the rate `V(S)`: an index with `m` values known exactly on `S` has size `m ^ V(S)`.
* `GaussianRank`: a Sylvester rank function on matrices with labelled rows and columns, convex in
  the labels, and on the matrix `(1)` with both labels in one frame the Laplace transform of a
  Gaussian.
* `stageSize`: the size of a matrix whose weighted rows and columns are drawn, with the partitions
  of their profiles, on two sides of a thin triangle (`Stage`). `profileRank`: the ultralimit of
  such sizes for ever thinner triangles and shorter edges, a Gaussian rank.
* `dilationSlope`: `(N(t) - ρ) / t`, for the rank `N(t)` of a matrix with `ρ` rows labelled zero and
  column labels times `t`. `meanDilationSlope`: a generalised limit as `t → 0`, for varying ranks.
* `ConvexLogVolume` (convex log volume): a function of surjective matrices with labelled columns
  that obeys the rules of the log volume of the lattice `∑ vᵢ π ^ (-βᵢ) U(xᵢ)`, over a valuation
  ring with real powers of a uniformiser `π`, is convex in the labels and is invariant under the
  symmetries; `pairLogVolume` is its value on the row `(1 1)`. `GaussianLogVolume`: one that is also
  homogeneous, with bounds for the upper and the lower tail.
* `ConvexLogVolume.placeModule`: lattices `U(x, β)` that play `π ^ (-β) U(x)`, with the base
  lattice `o = U(0, 0)` and an action of the symmetries, whose log volumes are the values of a
  convex log volume.
* `stepLattice`: the limit, modulo `π ^ n o`, of `o ∩ U(c x, c β)` as `c → ∞`; it stands for the
  step `F(x)_(-β)`, the event `{X + β ≥ 0}`.
* `GaussianModel`: a rank module of dimension one with an equivariant filtration `F(x)` for each
  profile, additive in the coefficients, with a fixed scale; it imitates an isonormal Gaussian
  process.
* *Definable* subspaces (`IsDefinableFrom G.steps`): those obtained from the steps `F(x)_b` by sums,
  intersections, images and preimages; a model is generated if they are dense.
* *Product inequality*: the bound for the losses of ranks at the primes (`ProductFormula.Rank`);
  for log volumes it is called *Hadamard's bound*.
* `RankFamily`: a scale `t`, a Gaussian rank `N` over `K` and ranks `N_𝔭 ≤ N` at the primes.
  `LocalLogVolumeFamily`: the conclusion of the theorem below. The *loss* at `𝔭` is `N - N_𝔭` for
  ranks and `J - Δ 𝔭` for log volumes.

Letters: `x` profile, `ξ` coefficients, `α`, `β` shifts, `N` rank, `t` scale, `V` rate, `λ` the
coefficient in Liouville's bound. In the first strand `F` and `G` are functionals on tensors; in the
second `G` is a model and `F(x)`, always with a profile, its filtration.
-/

namespace Gaussian

open RankFamily in
/-- **Global and local log volumes.** Over every number field `K` there are a Gaussian log volume
`J` on matrices over `K` and, for each prime `𝔭` of `𝓞 K`, a convex log volume `Δ 𝔭` on matrices
over the ring of all algebraic integers, with these properties (`LocalLogVolumeFamily`, defined in
`ProductFormula.Defs`).
* For `a ∈ 𝔭 ^ e` the value of `Δ 𝔭` on the row `(a 1)` with the labels `(0, 0)`, `(0, -e)` is `-e`,
  that of the second column alone (`HasOrderGE`). In terms of lattices, `a o ≤ π ^ e o` for the
  base lattice `o` and the uniformiser `π` of `ConvexLogVolume.placeModule`.
* For every labelled matrix `v` that is surjective over `𝓞 K` and every finite set of primes,
  `0 ≤ ∑ (log N𝔭 / [K : ℚ]) (J - Δ 𝔭) ≤ ∑ j, log ∑ i, house (v j i)`. In particular `Δ 𝔭 ≤ J`.

The `Δ 𝔭` are defined over all algebraic integers so that `o / π o` becomes a module over the
algebraic closure of `𝔽_p`, for `𝔭` over `p` (`AdelicModel.fibre`). The Gaussian model of step 3 is
`GaussianLogVolume.model` of this `J`. -/
theorem LocalLogVolumeFamily.nonempty (K : Type) [Field K] [NumberField K] :
    Nonempty (LocalLogVolumeFamily K) := by
  -- A family has a scale `t`, a Gaussian rank `N` over `K` and ranks `N_𝔭` at the primes. For a
  -- generalised limit `μ` over the families, along `t → 0`, that respects Hadamard's bound, put
  -- `J = μ ((N(t) - #rows) / t)` and `Δ 𝔭 = μ ((N_𝔭(t) - #rows) / t)`.
  obtain ⟨μ, hμ, invariant, hadamard⟩ := exists_isGeneralizedLimit_weightedLoss_le K
  -- The rotation of a family rotates each of its ranks, so their mean slopes are convex log
  -- volumes.
  let J := gaussianMeanSlope hμ invariant
  let Δ 𝔭 := meanDilationSlope (·.rankAt 𝔭) hμ invariant fun _ _ => rfl
  -- The orders hold for each family, so they hold in the mean.
  refine ⟨{
    J with
    Δ
    hasOrderGE 𝔭 e a mem := congrArg μ (funext (·.hasOrderGE 𝔭 e a mem))
    sum_loss_mem_Icc P _ _ _ _ v hv p := ?_ }⟩
  -- The weighted sum of the `J - Δ 𝔭` is the mean of the weighted loss, as `μ` is linear.
  have mean_eq : μ (weightedLoss P v p) = ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
      (J.vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) := by
    simp [weightedLoss, J, Δ, gaussianMeanSlope, meanDilationSlope]
  have nonneg : 0 ≤ μ (weightedLoss P v p) :=
    hμ.le_apply (boundedAtFilter_weightedLoss p hv) (.of_forall (weightedLoss_nonneg p))
  exact mean_eq ▸ ⟨nonneg, hadamard P hv p⟩

end Gaussian

end

/- Original module New.Model.Adelic.Lattices.StepLattice -/
@[expose] public section

/-!
# Lattices at a prime for the Gaussian model

This file gives the Gaussian model `W` of step 3 its lattices at a prime `𝔭` of the number field
`K`, the first datum of the adelic model: each `S ⊆ W ^ ι` gets `lat S n`, in the role of
`S ∩ o ^ ι + π ^ n o ^ ι` (`localLattices`). The model is generated by the members `F(x)_b`
(*steps*) of decreasing filtrations, where `F(x)_b` imitates the event `{X ≥ b}`. Two valuations
occur: the trivial one of `K`, where `o` is a lattice over `K⟦π⟧`, and `𝔭`, where it is one over a
valuation ring above `𝔭`. Step 3 gives for them functions `J` and `Δ 𝔭` of matrices whose columns
`vᵢ` carry labels `pᵢ = (xᵢ, βᵢ)`: log volumes (`val`) of sums `∑ vᵢ U(pᵢ)` of lattices
`U(x, β)`. Picture a basis `eᵢ` of `o`, real `aᵢ` and `U(t x, β) = ⨁ π ^ (-t aᵢ - β) o eᵢ`.
A label `p` gives three objects.
* `stepInClosure p` is the subspace `F(c⁻¹ x)_(-β)` of `W`, where `c > 0` is the constant
  `normalizingFactor`; these are the steps of the model (`steps_model`).
* `stepLattice p n` is the limit of `o ∩ U(t p) + π ^ n o` as `t → ∞`, for either valuation; in the
  picture it is spanned by `π ^ n o` and the `eᵢ` with `aᵢ ≥ -β`.
* `ConvexLogVolume.step p` is the sequence of these, a *ray*, which counts as a subspace over the
  completion (`genericFibre`): `h.step p` for `K`, `(h.Δ 𝔭).step p` for `𝔭`, where `h` is the
  family of `J` and the `Δ 𝔭` (`LocalLogVolumeFamily`).

Main results: on products of step lattices of depth `n`, the counts of congruences of order at most
`n` over `K` and at the primes differ by an amount bounded in terms of their matrix (`countDefect`,
`abs_countDefect_le`, for `Lattices.Hadamard`). The dimension of the image `v A` of a ray is the
limit of `1 / n` times the length of `v (A n)` modulo `π ^ n`. So spans of steps and of rays have
equal dimensions, and the map from steps to rays extends to all subspaces
(`exists_integralStructure`, whence `localLattices`, for `Adelic.Main`).
-/

open NumberField IsDedekindDomain ValuedModule RankModule Discrete Filter Topology PlaceModule
  MetricLattice Matrix

noncomputable section

namespace Gaussian.LocalLogVolumeFamily

variable {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ] [Fintype κ]
  (h : LocalLogVolumeFamily K) (𝔭 : HeightOneSpectrum (𝓞 K)) (s : Finset (HeightOneSpectrum (𝓞 K)))

/-- The count defect measures how much easier congruences are to meet at the primes of `s` than for
the trivial valuation of `K`. Let `X` be a lattice for the trivial valuation and `Y 𝔭` one at each
prime, and impose `vⱼ x ≡ 0` modulo `π ^ dⱼ`. Take the number of conditions (`Sub.conditions`) on
`X` less that on `Y 𝔭`, and add up with the weights `log N𝔭 / [K : ℚ]`. Example: for `a x ≡ 0`
modulo `π ^ d` on `o`, `a ≠ 0`, the numbers are `d`, as `a` is a unit of `K`, and
`d - min (ord_𝔭 a) d`; their difference is `min (ord_𝔭 a) d`. -/
def countDefect {P : HeightOneSpectrum (𝓞 K) → PlaceModule (𝓞 (AlgebraicClosure K))}
    (X : h.placeModule.Sub κ) (Y : ∀ 𝔭, (P 𝔭).Sub κ) (v : Matrix ρ κ (𝓞 K)) (d : ρ → ℕ) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm *
    (X.conditions (v.mapAlgebraMap K) (.box fun j => ball _ (d j) Unit) -
      (Y 𝔭).conditions (v.mapAlgebraMap _) (.box fun j => ball _ (d j) Unit))

open ConvexLogVolume

/-- **The count defect on steps is bounded.** For congruences `vⱼ x ≡ 0` modulo `π ^ dⱼ`, `dⱼ ≤ n`,
on a product of step lattices of depth `n` one has `|countDefect| ≤ |κ| log 2 + ∑ log (|vⱼ| + 1)`.
The right side is the size of the matrix with the rows of the identity and of `v`. -/
theorem abs_countDefect_le (v : Matrix ρ κ (𝓞 K)) (p : κ → _) {n : ℕ} {d : ρ → ℕ}
    (le : ∀ j, d j ≤ n) :
    |h.countDefect s ((Sub.box fun i => h.step (p i)).1 n)
      (fun 𝔭 => (Sub.box fun i => (h.Δ 𝔭).step (p i)).1 n) v d| ≤
        Fintype.card κ * Real.log 2 + v.hadamardSize := by
  -- The defect is the limit of the defects `δ t` on `o ^ κ ∩ ∏ U(t pᵢ)`. So bound these.
  classical
  let δ (t : NNReal) := h.countDefect s (ball _ 0 κ ⊓ .box (h.lattice ∘ (t • p)))
    (fun 𝔭 => ball _ 0 κ ⊓ .box ((h.Δ 𝔭).lattice ∘ (t • p))) v d
  have limit : Tendsto δ atTop (𝓝 _) := tendsto_finsetSum s fun 𝔭 _ => .const_mul _ <|
    (h.tendsto_conditions _ p (ball_le_box le)).sub (tendsto_conditions _ _ p (ball_le_box le))
  refine le_of_tendsto' limit.abs fun t => ?_
  -- By step 3 the weighted sum of the `J - Δ 𝔭` at `[w | 1]` lies between zero and the size of `w`.
  let loss {ι} [Fintype ι] [DecidableEq ι] (w : Matrix ι κ (𝓞 K)) (q) :=
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (h.vol (w.mapAlgebraMap K).bordered (Sum.elim 0 q) -
      (h.Δ 𝔭).vol (w.mapAlgebraMap _).bordered (Sum.elim 0 q))
  have loss_mem {ι} [Fintype ι] [DecidableEq ι] (w : Matrix ι κ (𝓞 K)) q :
      0 ≤ loss w q ∧ loss w q ≤ w.hadamardSize := by
    simpa [loss, fromCols_map] using!
      h.sum_loss_mem_Icc s w.bordered_mulVec_surjective (Sum.elim 0 q)
  -- A count on `o ^ κ ∩ ∏ U(t pᵢ)` is a difference of two counts on `o ^ κ`. Each is a value of `J`
  -- or `Δ 𝔭` less its shifts, and the shifts for `K` and for `𝔭` cancel.
  have split : δ t = loss (fromRows 1 v) (Sum.elim (t • p) (0, -d ·)) - loss 1 (t • p) := by
    rw [← Finset.sum_sub_distrib]
    refine s.sum_congr rfl fun 𝔭 _ => ?_
    simp [ball_eq_lattice, conditions_inf_box, conditions_ball, fromRows_map]
    ring
  -- Both losses lie between zero and the size of the rows of the identity and of `v`.
  rw [split, ← hadamardSize_one (K := K), ← hadamardSize_fromRows]
  refine abs_sub_le_of_nonneg_of_le (loss_mem ..).1 (loss_mem ..).2 (loss_mem ..).1 ?_
  grw [(loss_mem ..).2, hadamardSize_fromRows, ← v.hadamardSize_nonneg, add_zero]

/-- Passing from `K` to the prime `𝔭` keeps the dimension of a span `∑ vᵢ Sᵢ`, for integral vectors
`vᵢ` and steps `Sᵢ`. At `𝔭` the step `F(x)_b` is replaced by its ray of lattices modulo the powers
of `π` (`ConvexLogVolume.step`). -/
theorem dim_span_step_eq (v : Matrix ρ κ (𝓞 K)) (p : κ → Label) :
    dim ((Sub.box fun i => (h.Δ 𝔭).step (p i)).map (v.mapAlgebraMap _)) =
      dim ((Sub.box fun i => h.stepInClosure (p i)).map (v.mapAlgebraMap K)) := by
  -- Both dimensions are growth rates of counts modulo `π ^ m`, whose difference is bounded.
  let A := Sub.box fun i => h.step (p i)
  let A' (𝔭) := Sub.box fun i => (h.Δ 𝔭).step (p i)
  let δ (m : ℕ) := h.countDefect {𝔭} (A.1 m) (fun 𝔭 => (A' 𝔭).1 m) v fun _ => m
  have near (m) : |δ m| ≤ Fintype.card κ * Real.log 2 + v.hadamardSize :=
    h.abs_countDefect_le {𝔭} v p fun _ => le_rfl
  have zero : Tendsto (fun m => δ m / m) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => by simpa using div_le_div_of_nonneg_right (near m) m.cast_nonneg)
      (tendsto_const_div_atTop_nhds_zero_nat _)
  have rates : Tendsto (fun m => δ m / m) atTop (𝓝 (𝔭.normalizedLogNorm *
      (dim (A.map (v.mapAlgebraMap K)) - dim ((A' 𝔭).map (v.mapAlgebraMap _))))) := by
    refine (((tendsto_conditions_div ..).sub (tendsto_conditions_div ..)).const_mul _).congr ?_
    simp [δ, countDefect, mul_div_assoc, sub_div, ball_eq_box (ι := ρ)]
  rw [h.dim_span_step, eq_comm]
  simpa [𝔭.normalizedLogNorm_pos.ne', sub_eq_zero] using tendsto_nhds_unique rates zero

/-- **The lattices at a prime.** There is a map from subspaces `S` of the model to rays of lattices
`lat S n` at `𝔭` (an `IntegralStructure`) with two properties. It takes each step to its ray at `𝔭`
(`ConvexLogVolume.step`), and it commutes with the symmetries of the model. -/
theorem exists_integralStructure :
    ∃ L : (h.Δ 𝔭).placeModule.IntegralStructure (𝓞 K) h.model.M,
      (∀ g, L.IsEquivariant (h.model.action g) (rayAction _ ((h.Δ 𝔭).action g))) ∧
        ∀ p, L.app (h.stepInClosure p) = (h.Δ 𝔭).step p := by
  -- The steps generate the model, and their spans keep their dimensions.
  obtain ⟨r, steps, moves⟩ := exists_reduction h.dense_isDefinableFrom
    (h.model.steps_union_bot_top.trans h.steps_model).le _ (h.dim_span_step_eq 𝔭)
  -- A symmetry `g` moves the steps and their rays alike, from the label `p` to `g • p`.
  have source (g p) : h.stepInClosure (g • p) = (h.model.action g).app (h.stepInClosure p) :=
    Subtype.ext (h.step_smul g p)
  exact ⟨⟨r⟩, fun g => moves (g • ·) (source g) ((h.Δ 𝔭).step_smul g), steps⟩

/-- The lattices of `W` at the prime `𝔭`. There is a base lattice `o` in the role of the integral
points of `W`, among lattices whose sums have the log volumes `Δ 𝔭`, and each subspace `S ⊆ W ^ ι`
has lattices `lat S n`, like `S ∩ o ^ ι + π ^ n o ^ ι`. These commute with the symmetries of the
model and are chosen by `exists_integralStructure`. -/
def localLattices : LocalLattices h.model 𝔭 where
  place := (h.Δ 𝔭).placeModule
  toIntegralStructure := (h.exists_integralStructure 𝔭).choose
  pow_le_annihilator e a mem := (h.Δ 𝔭).smul_mem_hom (h.hasOrderGE 𝔭 e a mem)
  placeAction := (h.Δ 𝔭).action
  isEquivariant := (h.exists_integralStructure 𝔭).choose_spec.1

/-- The lattices `lat S n` of the step `S` of `p` are the limits `stepLattice p n`. -/
theorem localLattices_step (p : Label) :
    (h.localLattices 𝔭).app (h.stepInClosure p) = (h.Δ 𝔭).step p :=
  (h.exists_integralStructure 𝔭).choose_spec.2 p

end Gaussian.LocalLogVolumeFamily

end
end

/- Original module New.Model.Adelic.Lattices.Hadamard -/
@[expose] public section

/-!
# Hadamard's bound for products of steps

This file proves the one inequality from which the degree of the step *Adelic model* (step 4) is
built. By Hadamard's inequality and the product formula, an invertible integral matrix `v` over a
number field `K` has `∑ w_𝔭 ord_𝔭 (det v) ≤ ∑ log |vⱼ|`, where `w_𝔭 = log N𝔭 / [K : ℚ]` and `|vⱼ|`
sums the houses in row `j`; the left side is the index of `v` on the whole space. The analogue is
for the Gaussian model `W` with its lattices `lat S` at the primes (`Lattices.StepLattice`).

Main result (`LocalLogVolumeFamily.hadamardBound`): take `k` steps and cut their product `Z₀` by
integral equations in turn, `Zᵢ = Zᵢ₋₁ ∩ ker pᵢ`. The size of `p` is `∑ log (|pⱼ| + 1)`, and the
index of `pᵢ` is the sum of `w_𝔭` times the length of `lat (pᵢ Zᵢ₋₁) / pᵢ (lat Zᵢ₋₁)`. Then
`∑ (index of pᵢ - size of pᵢ) ≤ k log 2`, also if coordinates are dropped on the way (`Builds`).
In the words of `Builds`, zero is not built from zero at a negative price.

Idea: attach to a subspace `A` numbers, its *Hadamard constants*, that are `≥ 0` and that equations
and selections raise by at most their price; the steps are all taken at the start.
A system of congruences `v x ≡ 0` imposes some number of conditions on
the lattices of `A` for the trivial valuation of `K`, and another number on those at `𝔭`. The
differences, summed with the weights `w_𝔭`, are the *count defect* (`countDefect`), and `y` is a
Hadamard constant if the defect never exceeds `y` plus the size of `v`. Step 3 gives `k log 2` for
`Z₀`. Congruences on `A ∩ ker p` are congruences on `A`, with `p` read modulo a higher power of `π`;
then the primes lose the index of `p`, while the trivial valuation loses nothing. `Adelic.Main` uses
the result.
-/

open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  Finset GlobalLattices MetricLattice

noncomputable section

namespace Gaussian.LocalLogVolumeFamily

open ConvexLogVolume GaussianModel.Definable

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (h : LocalLogVolumeFamily K)

/-! ### The trivial valuation -/

/-- The lattices `lat S n` for the trivial valuation of `K`. A subspace `S` of the model is by
construction a ray (`IsRay`): a sequence of lattices in the place module of the log volume `J` of
`h` over `K`, with base lattice `o` and uniformiser `π`. Take `lat S n` to be its `n`-th member
(the inclusion `toRays`). It imitates `S ⊗ K⟦π⟧ + π ^ n o ^ ι` for `o = K⟦π⟧`. -/
def trivialLattices : h.placeModule.IntegralStructure (𝓞 K) h.model.M where
  __ := h.toRays
  isLax := ⟨fun t _ _ => h.toRays.isLax.mem_hom (t.mapAlgebraMap K)⟩

/-- For the trivial valuation the ray of a product of steps of the model is the product of the steps
of `J` with the same labels. -/
theorem trivialLattices_app_box (a : ι → Label) :
    h.trivialLattices.app (.box fun i => h.stepInClosure (a i)) = .box fun i => h.step (a i) :=
  h.trivialLattices.isLax.map_box _

/-- **For the trivial valuation no index is lost**: the index modulo `π ^ n` of an integral matrix
`p` on a definable subspace `A` is at most `0`. -/
theorem truncatedIndex_trivialLattices_le (A : h.model.Definable) (p : Matrix ι A.ι (𝓞 K)) (n) :
    h.trivialLattices.truncatedIndex p A.sub n ≤ 0 := by
  -- Write `A = out (V ∩ ker eqn)` for a product `V` of steps and integral matrices. The index of
  -- `p` on `A` is at most that of `v = (eqn, p out)` on `V`, which vanishes.
  obtain ⟨w, defines⟩ : ∃ w : PPFormula (𝓞 K) Label A.ι,
      w.eval (algebraMap _ K) h.stepInClosure = A.sub :=
    PPFormula.exists_eval_eq (h.model.steps_union_bot_top.trans h.steps_model).le A.mem
  set L := h.trivialLattices
  let V : h.model.M.Sub _ := .box (h.stepInClosure <| w.label ·)
  let v := w.eqn.fromRows (p * w.out)
  -- On `V` counts are multiples of dimensions, as `J` is homogeneous.
  have count : (L.lattice V n).conditions (v.mapAlgebraMap K) (ball _ n _) =
      n * dim (V.map (v.mapAlgebraMap K)) := by
    rw [IntegralStructure.lattice, trivialLattices_app_box, h.conditions_eq_mul]
    exact congrArg _ (h.dim_span_step ..).symm
  calc
    _ ≤ L.truncatedIndex (p * w.out) (V.infKer (w.eqn.mapAlgebraMap K)) n :=
        defines ▸ L.truncatedIndex_map_le ..
    _ ≤ L.truncatedIndex v V n := L.truncatedIndex_infKer_le ..
    -- The count is `n dim (v V)` less the index (`conditions_lattice`), so the index vanishes.
    _ = 0 := by linarith [L.conditions_lattice v V n]

/-! ### Hadamard constants -/

variable (L : GlobalLattices h.model)

-- The count defect on the lattices `lat A n` of `A`, at the primes of `s`.
local notation "δ[" s ", " A ", " n "]" =>
  countDefect h s (IntegralStructure.lattice (trivialLattices h) (sub A) n) fun 𝔭 =>
    IntegralStructure.lattice (LocalLattices.toIntegralStructure (L 𝔭)) (sub A) n

/-- A number `y` is a *Hadamard constant* of the definable subspace `A`, for the lattices `L` at the
primes, if the count defect (`countDefect`) of any congruences `vⱼ x ≡ 0` modulo `π ^ dⱼ` on the
lattices `lat A n`, `n ≥ dⱼ`, is at most `y + ∑ log (|vⱼ| + 1)` for all large finite sets `s` of
primes. Example: for the line through a primitive vector `(a, b)` in `ℚ ^ 2` a row `v` with
`v (a, b) ≠ 0` has the defect at most `log |v (a, b)|`, and `log max (|a|, |b|)` is a Hadamard
constant. -/
def IsHadamardConst (A : h.model.Definable) (y : ℝ) : Prop :=
  ∀ ⦃ρ : Type⦄ [Fintype ρ] (v : Matrix ρ A.ι (𝓞 K)) (n : ℕ) (d : ρ → ℕ), (∀ j, d j ≤ n) →
    ∀ᶠ s in .atTop, δ[s, A, n] v d ≤ y + v.hadamardSize

/-- A product of `k` steps has the Hadamard constant `k log 2`. -/
theorem isHadamardConst_box (U : ι → h.model.steps) :
    h.IsHadamardConst h.localLattices (box U) (Fintype.card ι * Real.log 2) := by
  -- Let `a i` be the label of `U i`. The rays of the product, over `K` and at the primes, are the
  -- products of the steps with these labels, whose defect `abs_countDefect_le` bounds.
  intro _ _ v n d le
  choose a ha using fun i => h.steps_model.le (U i).2
  have over_K : h.trivialLattices.app (box U).sub = .box fun i => h.step (a i) := by
    simpa only [← ha] using h.trivialLattices_app_box a
  have at_prime (𝔭) : (h.localLattices 𝔭).app (box U).sub =
      .box fun i => (h.Δ 𝔭).step (a i) :=
    ((Reduction.isLax _).map_box _).trans (by simp only [← ha, localLattices_step])
  filter_upwards with s
  simpa only [IntegralStructure.lattice, over_K, at_prime] using!
    le_of_abs_le (h.abs_countDefect_le s v a le)

namespace IsHadamardConst

variable {h L} {A B : h.model.Definable} {y : ℝ} (bound : h.IsHadamardConst L A y)
include bound

/-- A Hadamard constant is not negative: impose nothing. -/
theorem nonneg : 0 ≤ y := by
  obtain ⟨s, le⟩ := (bound (0 : Matrix Empty A.ι _) 0 0 nofun).exists
  simpa [countDefect, Sub.conditions_eq, hadamardSize] using le

/-- Selecting coordinates keeps a Hadamard constant: if `y` is one for `A` and `B` is the image of
`A` under `x ↦ x ∘ f`, then `y` is one for `B`. The map `f` may omit or repeat coordinates. -/
theorem map (f : B.ι → A.ι) (eq : B.sub = A.sub.map (selectionMatrix K f)) :
    h.IsHadamardConst L B y := fun _ _ v n d le => by
  -- Read the congruences on `A`, through the matrix `w` of `f`.
  let w := selectionMatrix (𝓞 K) f
  rw [← selectionMatrix_map (algebraMap (𝓞 K) K)] at eq
  filter_upwards [bound (v * w) n d le] with s bound
  calc δ[s, B, n] v d
    _ ≤ δ[s, A, n] (v * w) d := by
        -- The count of `v` on `B = w A` less that of `v w` on `A` lies between `0` and the index of
        -- `w`. So it is at most `0` over `K`, where the index vanishes, and at least `0` at `𝔭`.
        rw [eq]
        refine sum_le_sum fun 𝔭 _ => mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
        obtain ⟨-, le_index⟩ :=
          h.trivialLattices.conditions_map_sub_mem_Icc w A.sub (ball_le_box le) v
        obtain ⟨nonneg, -⟩ := (L 𝔭).conditions_map_sub_mem_Icc w A.sub (ball_le_box le) v
        linarith [h.truncatedIndex_trivialLattices_le A w n]
    _ ≤ y + (v * w).hadamardSize := bound
    _ ≤ y + v.hadamardSize := by grw [hadamardSize_mul_selectionMatrix_le]

/-- **Equations raise a Hadamard constant by at most their size less their index.** If `A` has the
constant `y`, then `A ∩ ker p` has `∑ log (|pⱼ| + 1) - (index of p on A) + y`, the index taken
modulo `π ^ k` at the primes of the finite set `s`. -/
theorem infKer (p : Matrix ι A.ι (𝓞 K)) (s k) : h.IsHadamardConst L (A.infKer p)
    (p.hadamardSize - L.index s k p A.sub + y) := fun _ _ v n d le => by
  -- On `A` impose the congruences for `v` and `p x ≡ 0` modulo `π ^ (n + k)`; `w` has all rows.
  let w := p.fromRows v
  let d' : ι ⊕ _ → ℕ := Sum.elim (fun _ => n + k) d
  have le' : ∀ j, d' j ≤ n + k := by simpa [d'] using fun j => le_add_right (le j)
  filter_upwards [bound w (n + k) d' le', Filter.eventually_ge_atTop s]
    with s' bound subset
  calc δ[s', A.infKer p, n] v d
    _ ≤ δ[s', A, n + k] w d' - L.index s' k p A.sub := by
        -- All three terms are sums over `𝔭 ∈ s'` with the weights `w_𝔭`: compare prime by prime.
        simp only [countDefect, index, ← sum_sub_distrib, ← mul_sub]
        refine sum_le_sum fun 𝔭 _ => mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
        -- One expects `(n + k) dim (p A)` conditions from `p`, then those of `v` on the kernel.
        -- None is lost over `K`, and the index modulo `π ^ k` or more at `𝔭`. Subtract; the number
        -- `(n + k) dim (p A)` cancels.
        linarith! [(h.trivialLattices.conditions_infKer_sub_mem_Icc (k := k) p A.sub le v).2,
          h.truncatedIndex_trivialLattices_le A p (n + k),
          ((L 𝔭).conditions_infKer_sub_mem_Icc (k := k) p A.sub le v).1]
    _ ≤ y + w.hadamardSize - L.index s k p A.sub := by grw [bound, index_mono _ subset]
    _ = p.hadamardSize - L.index s k p A.sub + y + v.hadamardSize := by
        linarith! [hadamardSize_fromRows p v]

end IsHadamardConst

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix Sum.elim_eq_iff Sum.comp_elim Sum.elim_comp_map

/-- **A bound of Hadamard type.** Let `h` consist of a log volume `J` over `K` and log volumes
`Δ 𝔭 ≤ J` at the primes with `∑ w_𝔭 (J - Δ 𝔭) (v) ≤ ∑ log |vⱼ|` for integral `v` that are surjective
over `𝓞 K` (`LocalLogVolumeFamily`). If a chain of moves (`Builds`) in the model of `J` leads from
zero, the subspace of `W ^ ∅`, back to zero, then its price `x` is at least `0`. For a chain that
adds `k` steps and imposes the equations `pᵢ` the price is `k log 2 + ∑ (size - index of pᵢ)`, so
this says `∑ (index of pᵢ - size of pᵢ) ≤ k log 2`. Analogy with `W = ℚ`: add `W ^ k`, impose a
nonsingular `k × k` matrix `p`, of index `log |det p|`, and drop all coordinates. The price
`k log 2 + ∑ log (|pⱼ| + 1) - log |det p|` is `≥ 0` as `|det p| ≤ ∏ |pⱼ|` (Hadamard). -/
theorem hadamardBound (x) (built : Builds h.localLattices zero zero x) : 0 ≤ x := by
  -- Say `C A y` if `A ⊕ V` has the Hadamard constant `y + k log 2` for all products `V` of `k`
  -- steps.
  let C (A : h.model.Definable) (y : ℝ) := ∀ ⦃μ : Type⦄ [Fintype μ] (V : μ → h.model.steps),
    h.IsHadamardConst h.localLattices (A.directSum (box V)) (y + Fintype.card μ * Real.log 2)
  -- A move raises `y` by its price.
  have moves {A B x y} (built : Builds h.localLattices A B x) (bound : C A y) : C B (x + y) := by
    induction built generalizing y with
    | trans _ _ first second => simpa only [add_assoc] using second (first bound)
    | @box ν _ B U =>
      -- Up to the names of the coordinates `(B ⊕ U) ⊕ V = B ⊕ (U ⊕ V)`: count the new steps `U`
      -- with those of `V`.
      intro μ _ V
      have regrouped : h.IsHadamardConst h.localLattices ((B.directSum (box U)).directSum (box V))
          (y + Fintype.card (ν ⊕ μ) * Real.log 2) :=
        (bound (Sum.elim U V)).map (Equiv.sumAssoc ..)
          (by simp [Equiv.sumAssoc, ← Function.comp_assoc, and_assoc])
      simpa [add_mul, add_assoc, add_left_comm y] using regrouped
    | map f eq =>
      -- Select by `f` in the first summand, and keep all coordinates of `V`.
      intro μ _ V
      simpa only [zero_add] using (bound V).map _ (directSum_eq_map eq (box V))
    | infKer p s n =>
      -- The rows `(p 0)` cut `B ⊕ V` down to `(B ∩ ker p) ⊕ V`, at the price of `p` on `B`.
      intro μ _ V
      rw [← infKer_fromCols_zero, ← price_fromCols_zero p s n (box V), add_assoc]
      exact (bound V).infKer ..
  -- At the start `y = 0`, and at the end take no steps.
  have start : C zero 0 := fun μ _ V => by
    rw [zero_add]
    exact (h.isHadamardConst_box V).map _ (zero_directSum_eq_map _)
  simpa using (moves built start (nofun : Empty → _)).nonneg

end Gaussian.LocalLogVolumeFamily

end
end
