# Tense-Transcending Grammars and Self-Observing Transitions in Lean 4

Author: Ji Ho Bae. License: Apache-2.0 (see `LICENSE`, `NOTICE`, and `ATTRIBUTION.md`).

This repository contains the Lean 4.36.0 formalization and companion English manuscripts studying realization systems, non-cancellative abstract price systems, adelic model heights on definable subspaces, fixed-order cumulative grammars on ordered binary strings, interval-partition splicing lower bounds beyond bounded treewidth, Möbius/homological characterizations of finite extinction, and second-order finite-character equivalences.

## Manuscripts

- **12-page self-contained summary:** [`paper/ttg-summary-en-v6-general-def.pdf`](paper/ttg-summary-en-v6-general-def.pdf) ([TeX source](paper/ttg-summary-en-v6-general-def.tex))
- **79-page full monograph (with Lean 4 traceability map in Appendix A):** [`paper/ttg-research-note-en-v6-revised-general-def.pdf`](paper/ttg-research-note-en-v6-revised-general-def.pdf) ([TeX source](paper/ttg-research-note-en-v6-revised-general-def.tex))

## Scope and verification footprint

- **Empty-kernel replay:** All **212 modules** (`12,196` theorem roots including generated equation lemmas; `141,956` reachable declarations) compile under **Lean 4.36.0** and pass standalone empty-kernel replay via `Replay234.lean` and `verify234.py`.
- **Axioms and soundness:** Zero occurrences of `sorry`, `admit`, user-declared `axiom`, `unsafe`, `partial`, or `native_decide` appear in the verified dependency closure. Every replayed theorem depends solely on Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
- **Strict dependency isolation (`AdelicRecords`):** Adapting `abc-lean` (rev. `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`; see `NOTICE` and `ATTRIBUTION.md`), the adelic model construction excludes upstream model-existence declarations (`AdelicModel.nonempty` and `GlobalLattices.exists_invariant_height` are explicitly banned in `Replay234.lean`), bypassing Markov–Kakutani separation and Zorn's lemma and relying solely on the Hadamard consistency bound.
- **External boundary:** Only the MSO Feferman–Vaught balanced-separator proposition (Theorem 5.3(i) of the summary / Theorem 8.3 of the monograph) invokes an external composition hypothesis outside Lean; its elementary, MSO-free interval-partition strengthening (`Side.Experiment.strict_tree`, `Side.Experiment.problem_four`, `Side.Experiment.simultaneous`) is proved unconditionally in Lean. Neither the manuscripts nor this repository resolve `P` versus `NP`; the uniform realization statement `Note.X` is formalized strictly through its exact equivalences (`Note.main_equiv`, `Note.nine`, `Note.ProblemFive.problem_five`).

## Build and check

Use the Lean version in `lean-toolchain` (`leanprover/lean4:v4.36.0`) and the pinned revisions in `lake-manifest.json` (`vendor/np-complete` is vendored in-tree).

To verify file hashes and audit the stored build and empty-kernel replay logs without rebuilding Mathlib:

```sh
python3 verify234.py --saved
```

To perform a full clean build and replay all 212 modules from an empty kernel environment:

```sh
python3 verify234.py
```

Equivalently, run the individual build, empty-kernel replay, and axiom-print commands directly:

```sh
LEAN_NUM_THREADS=1 lake build
lake env lean -j1 -s65536 --run Replay234.lean verification/questions/modules.txt
lake env lean Audit.lean
```

## Representative formalized statements

- **Single-orbit additivity criterion for the pointwise minimum height** (`Side.PriceLaw.problem_two`, [`Side/Prices.lean`](Side/Prices.lean)):
  ```lean
  theorem problem_two :
      (∀ x y : L.model.Definable, minimum L (x.directSum y) = minimum L x + minimum L y) ↔
      ∀ (x y : L.model.Definable) (q r : ℚ), Cheap L (x.directSum y) ((q:ℝ) + r) →
          Cheap L x q ∨ Cheap L y r
  ```
- **Repetition absorption in the adelic system `Builds`** (`Side.PriceLaw.problem_three`, [`Side/Prices.lean`](Side/Prices.lean); `Side.Actual.normalize`, [`Side/Budget.lean`](Side/Budget.lean)):
  ```lean
  theorem problem_three (x y : L.model.Definable) :
      (∀ s : Finset LocalPerm, Block s → ∀ n : ℕ, 0 < n →
        ∃ t : Finset LocalPerm, Block t ∧ s ⊆ t ∧ t.card = n*s.card ∧
          rate (P L).relation ((P L).tag x) ((P L).tag y) t 1 =
          rate (P L).relation ((P L).tag x) ((P L).tag y) s n) ∧
      (∀ α β : ℕ → ℝ, (∀ i, 0 ≤ α i) →
        (∀ s : Finset LocalPerm, Block s → ∀ n : ℕ, 0 < n →
          Prices.ceiling LocalPerm (P L).relation ((P L).tag x) ((P L).tag y) +
            (α s.card + β n) ≤ rate (P L).relation ((P L).tag x) ((P L).tag y) s n) →
        ∀ n : ℕ, 0 < n → β n ≤ 0)
  ```
- **Non-r.e. undecidability of certificate existence, including at a fixed subgroup** (`Side.Decision.not_enumerable` and `Side.Decision.fixed_block`, [`Side/Decision.lean`](Side/Decision.lean)):
  ```lean
  theorem not_enumerable :
      ∃ (H : Family) (A : H.model.Definable) (q : ℚ), 0 < q ∧
        (∀ c : Code, Cheap H (slice H A (level (digit c))) q ↔ ¬(c.eval 0).Dom) ∧
        ¬ REPred fun c : Code => Cheap H (slice H A (level (digit c))) q
  ```
- **Strict extension beyond bounded treewidth via MSO-free interval splicing** (`Side.Experiment.strict_tree`, [`Side/Tree.lean`](Side/Tree.lean); `Side.Experiment.problem_four`, [`Side/Strict.lean`](Side/Strict.lean); `Side.Experiment.simultaneous`, [`Side/Uniform.lean`](Side/Uniform.lean)):
  ```lean
  theorem strict_tree :
      {g | BoundedTreewidth g} ⊂ {g | WideClass g}
  ```

## Repository architecture

| Path | Role and monograph correspondence |
|---|---|
| `InvariantPrices/` | Non-cancellative abstract price systems, finite-support elimination, splitting, attained maximum-difference duality, compactness, transfinite SOT selection, two-parameter slow rates (§3) |
| `AdelicRecords/`, `ArithmeticBlocks/`, `New/` | Definable subspaces, Schmidt covolume identity, Hadamard consistency bound, Pasch–Hausdorff filtration envelope, adelic height construction (§4) |
| `Note/`, `Side/` | Simultaneous minimality, unconditional non-additivity in `Builds`, repetition absorption, single-orbit additivity test, bit-stream undecidability, interval-partition splicing lower bounds (`W_row ⊋ B_tw`), uniform common inputs, and unified umbrella theorems (§2–§11) |
| `TTG/`, `WordRule/`, `EtaVoyage/`, `UniversalSatNote/` | Boolean information states, cube rigidity, fixed-order cumulative grammars (`C = P`), return relations, Möbius integer diagonalization, unit determinants, augmented relative homology, staircase matrix rank, and finite-character selection (§2, §6–§10) |
| `UniformTests/` | Normal-form and trace verification suites |
| `vendor/np-complete/` | Vendored `lean-np-complete` v0.7.0 (`TM0` polynomial-time complexity definitions) |
| `Replay234.lean`, `Audit.lean`, `verify234.py` | Standalone empty-kernel declaration replay, dependency-isolation enforcement, and manifest verifier (Appendix A) |
| `paper/` | Self-contained 12-page summary and 79-page full monograph (PDF and XeLaTeX source) |
