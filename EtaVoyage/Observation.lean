import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.SplitIfs

/-!
# 자관전: positive first-order observation over ordered inputs

The universe of an input of size `m` is `Fin m`. The relation symbols, their
arities, the update formulae and the final formula are parts of the program,
independent of the input size and its relation tables.
-/

namespace EtaVoyage.Observation

/-- A fixed finite vocabulary of input relations and accumulated relations. -/
structure Signature where
  inputCount : ℕ
  recordCount : ℕ
  inputArity : Fin inputCount → ℕ
  recordArity : Fin recordCount → ℕ

/-- The arbitrary input relations, over the fixed ordered carrier `Fin m`. -/
abbrev Input (L : Signature) (m : ℕ) :=
  (i : Fin L.inputCount) → (Fin (L.inputArity i) → Fin m) → Bool

/-- A finite table of the true tuples of each input symbol. -/
abbrev InputTables (L : Signature) (m : ℕ) :=
  (i : Fin L.inputCount) → Finset (Fin (L.inputArity i) → Fin m)

def inputFromTables {L : Signature} {m : ℕ} (tables : InputTables L m) : Input L m :=
  fun i args => decide (args ∈ tables i)

@[simp] theorem inputFromTables_true_iff {L : Signature} {m : ℕ} (tables : InputTables L m)
    (i : Fin L.inputCount) (args : Fin (L.inputArity i) → Fin m) :
    inputFromTables tables i args = true ↔ args ∈ tables i := by
  simp [inputFromTables]

/-- A fact address consists of a record symbol and its tuple of input addresses. -/
abbrev Address (L : Signature) (m : ℕ) :=
  (i : Fin L.recordCount) × (Fin (L.recordArity i) → Fin m)

abbrev Records (L : Signature) (m : ℕ) := Finset (Address L m)

/-- First-order formulae in negation normal form. A quantified variable is
placed at de Bruijn index zero. Negative record atoms are available only in
the final observation, where `negRecords` is true. -/
inductive Formula (L : Signature) (negRecords : Bool) : ℕ → Type
  | truth {n} : Formula L negRecords n
  | falsity {n} : Formula L negRecords n
  | equal {n} (x y : Fin n) : Formula L negRecords n
  | unequal {n} (x y : Fin n) : Formula L negRecords n
  | less {n} (x y : Fin n) : Formula L negRecords n
  | notLess {n} (x y : Fin n) : Formula L negRecords n
  | input {n} (i : Fin L.inputCount) (args : Fin (L.inputArity i) → Fin n) :
      Formula L negRecords n
  | notInput {n} (i : Fin L.inputCount) (args : Fin (L.inputArity i) → Fin n) :
      Formula L negRecords n
  | record {n} (i : Fin L.recordCount) (args : Fin (L.recordArity i) → Fin n) :
      Formula L negRecords n
  | notRecord {n} (allowed : negRecords = true)
      (i : Fin L.recordCount) (args : Fin (L.recordArity i) → Fin n) :
      Formula L negRecords n
  | conj {n} (p q : Formula L negRecords n) : Formula L negRecords n
  | disj {n} (p q : Formula L negRecords n) : Formula L negRecords n
  | all {n} (p : Formula L negRecords (n + 1)) : Formula L negRecords n
  | ex {n} (p : Formula L negRecords (n + 1)) : Formula L negRecords n

namespace Formula

/-- Effective evaluation, including explicit finite-domain quantification. -/
def eval {L : Signature} {m : ℕ} {negRecords : Bool}
    (input : Input L m) (records : Records L m) {n : ℕ} :
    Formula L negRecords n → (Fin n → Fin m) → Bool
  | .truth, _ => true
  | .falsity, _ => false
  | .equal x y, env => decide (env x = env y)
  | .unequal x y, env => decide (env x ≠ env y)
  | .less x y, env => decide (env x < env y)
  | .notLess x y, env => decide (¬ env x < env y)
  | .input i args, env => input i (env ∘ args)
  | .notInput i args, env => !(input i (env ∘ args))
  | .record i args, env => decide (⟨i, env ∘ args⟩ ∈ records)
  | .notRecord _ i args, env => decide (⟨i, env ∘ args⟩ ∉ records)
  | .conj p q, env => eval input records p env && eval input records q env
  | .disj p q, env => eval input records p env || eval input records q env
  | .all p, env => (List.finRange m).all fun x => eval input records p (Fin.cases x env)
  | .ex p, env => (List.finRange m).any fun x => eval input records p (Fin.cases x env)

/-- Logical semantics on the same ordered input, independent of enumeration order. -/
def Holds {L : Signature} {m : ℕ} {negRecords : Bool}
    (input : Input L m) (records : Records L m) {n : ℕ} :
    Formula L negRecords n → (Fin n → Fin m) → Prop
  | .truth, _ => True
  | .falsity, _ => False
  | .equal x y, env => env x = env y
  | .unequal x y, env => env x ≠ env y
  | .less x y, env => env x < env y
  | .notLess x y, env => ¬ env x < env y
  | .input i args, env => input i (env ∘ args) = true
  | .notInput i args, env => input i (env ∘ args) = false
  | .record i args, env => ⟨i, env ∘ args⟩ ∈ records
  | .notRecord _ i args, env => ⟨i, env ∘ args⟩ ∉ records
  | .conj p q, env => Holds input records p env ∧ Holds input records q env
  | .disj p q, env => Holds input records p env ∨ Holds input records q env
  | .all p, env => ∀ x, Holds input records p (Fin.cases x env)
  | .ex p, env => ∃ x, Holds input records p (Fin.cases x env)

theorem eval_true_iff_holds {L : Signature} {m n : ℕ} {negRecords : Bool}
    (input : Input L m) (records : Records L m) (f : Formula L negRecords n)
    (env : Fin n → Fin m) :
    f.eval input records env = true ↔ f.Holds input records env := by
  induction f with
  | truth | falsity | equal | unequal | less | notLess | input | notInput | record
  | notRecord => simp [eval, Holds]
  | conj p q ihp ihq => simp [eval, Holds, ihp, ihq]
  | disj p q ihp ihq => simp [eval, Holds, ihp, ihq]
  | all p ih => simp [eval, Holds, ih, List.mem_finRange]
  | ex p ih => simp [eval, Holds, ih, List.mem_finRange]

/-- Positivity makes each update predicate monotone in the accumulated records. -/
theorem eval_true_mono {L : Signature} {m n : ℕ} (input : Input L m)
    {S T : Records L m} (incl : S ⊆ T) (f : Formula L false n)
    (env : Fin n → Fin m) (h : f.eval input S env = true) :
    f.eval input T env = true := by
  induction f with
  | truth | falsity | equal | unequal | less | notLess | input | notInput => exact h
  | record i args =>
    simp only [eval, decide_eq_true_eq] at h ⊢
    exact incl h
  | notRecord allowed => contradiction
  | conj p q ihp ihq =>
    simp only [eval, Bool.and_eq_true] at h ⊢
    exact ⟨ihp env h.1, ihq env h.2⟩
  | disj p q ihp ihq =>
    simp only [eval, Bool.or_eq_true] at h ⊢
    exact h.elim (fun hp => Or.inl (ihp env hp)) (fun hq => Or.inr (ihq env hq))
  | all p ih =>
    simp only [eval, List.all_eq_true] at h ⊢
    intro x hx
    exact ih _ (h x hx)
  | ex p ih =>
    simp only [eval, List.any_eq_true] at h ⊢
    obtain ⟨x, hx, hx'⟩ := h
    exact ⟨x, hx, ih _ hx'⟩

/-- Upper bound on the formula-tree visits under full enumeration of quantified
variables. Short-circuit branches may reduce the visits of the evaluator. -/
noncomputable def evaluationPolynomial {L : Signature} {negRecords : Bool} {n : ℕ} :
    Formula L negRecords n → Polynomial ℕ
  | .conj p q | .disj p q => 1 + evaluationPolynomial p + evaluationPolynomial q
  | .all p | .ex p => 1 + Polynomial.X * evaluationPolynomial p
  | _ => 1

/-- Syntactic count of formula visits, charging all quantified assignments
and both branches of each connective. -/
def fullVisits {L : Signature} (m : ℕ) {negRecords : Bool} {n : ℕ} :
    Formula L negRecords n → ℕ
  | .conj p q | .disj p q => 1 + fullVisits m p + fullVisits m q
  | .all p | .ex p => 1 + m * fullVisits m p
  | _ => 1

theorem evaluationPolynomial_eval {L : Signature} (m : ℕ)
    {negRecords : Bool} {n : ℕ} (f : Formula L negRecords n) :
    f.evaluationPolynomial.eval m = f.fullVisits m := by
  induction f with
  | truth | falsity | equal | unequal | less | notLess | input | notInput | record
  | notRecord => simp [evaluationPolynomial, fullVisits]
  | conj p q ihp ihq | disj p q ihp ihq =>
    simp [evaluationPolynomial, fullVisits, ihp, ihq]
  | all p ih | ex p ih => simp [evaluationPolynomial, fullVisits, ih]

/-- Full evaluator with one charged visit per formula node and assignment. -/
def evalWithVisits {L : Signature} {m : ℕ} {negRecords : Bool}
    (input : Input L m) (records : Records L m) {n : ℕ} :
    Formula L negRecords n → (Fin n → Fin m) → Bool × ℕ
  | .conj p q, env =>
    let x := evalWithVisits input records p env
    let y := evalWithVisits input records q env
    (x.1 && y.1, 1 + x.2 + y.2)
  | .disj p q, env =>
    let x := evalWithVisits input records p env
    let y := evalWithVisits input records q env
    (x.1 || y.1, 1 + x.2 + y.2)
  | .all p, env =>
    let children := (List.finRange m).map fun x => evalWithVisits input records p (Fin.cases x env)
    (children.all Prod.fst, 1 + (children.map Prod.snd).sum)
  | .ex p, env =>
    let children := (List.finRange m).map fun x => evalWithVisits input records p (Fin.cases x env)
    (children.any Prod.fst, 1 + (children.map Prod.snd).sum)
  | f, env => (eval input records f env, 1)

theorem evalWithVisits_eq {L : Signature} {m n : ℕ} {negRecords : Bool}
    (input : Input L m) (records : Records L m) (f : Formula L negRecords n)
    (env : Fin n → Fin m) :
    f.evalWithVisits input records env = (f.eval input records env, f.fullVisits m) := by
  induction f with
  | truth | falsity | equal | unequal | less | notLess | input | notInput | record
  | notRecord => rfl
  | conj p q ihp ihq | disj p q ihp ihq =>
    simp [evalWithVisits, eval, fullVisits, ihp, ihq]
  | all p ih | ex p ih =>
    simp [evalWithVisits, eval, fullVisits, Function.comp_def, ih]

end Formula

/-- Simultaneous inflationary updates with a closed first-order observation. -/
structure Program (L : Signature) where
  rule : (i : Fin L.recordCount) → Formula L false (L.recordArity i)
  readout : Formula L true 0

namespace Program

variable {L : Signature} {m : ℕ}

/-- Address capacity of all records on an input with `m` positions. -/
def budget (L : Signature) (m : ℕ) : ℕ :=
  ∑ i : Fin L.recordCount, m ^ L.recordArity i

theorem card_address (L : Signature) (m : ℕ) :
    Fintype.card (Address L m) = budget L m := by
  simp [Address, budget]

/-- An entire round reads the preceding snapshot. -/
def update (P : Program L) (input : Input L m) (S : Records L m) : Records L m :=
  S ∪ Finset.univ.filter (fun a : Address L m =>
    (P.rule a.1).eval input S a.2 = true)

theorem mem_update_iff (P : Program L) (input : Input L m) (S : Records L m)
    (a : Address L m) :
    a ∈ P.update input S ↔ a ∈ S ∨ (P.rule a.1).Holds input S a.2 := by
  simp [update, Formula.eval_true_iff_holds]

theorem subset_update (P : Program L) (input : Input L m) (S : Records L m) :
    S ⊆ P.update input S := by
  intro a ha
  exact Finset.mem_union_left _ ha

theorem update_mono (P : Program L) (input : Input L m) {S T : Records L m}
    (h : S ⊆ T) : P.update input S ⊆ P.update input T := by
  intro a ha
  simp only [update, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ha.elim (fun hs => Or.inl (h hs))
    (fun hs => Or.inr (Formula.eval_true_mono input h _ _ hs))

/-- Iteration starts with no accumulated facts. -/
def stage (P : Program L) (input : Input L m) : ℕ → Records L m
  | 0 => ∅
  | t + 1 => P.update input (P.stage input t)

theorem stage_subset_succ (P : Program L) (input : Input L m) (t : ℕ) :
    P.stage input t ⊆ P.stage input (t + 1) :=
  P.subset_update input _

private theorem card_stage_of_strict (P : Program L) (input : Input L m) (t : ℕ)
    (astrict : P.stage input t ≠ P.stage input (t + 1)) :
    t ≤ (P.stage input t).card := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hprev : P.stage input t ≠ P.stage input (t + 1) := by
      intro h
      exact astrict (congrArg (P.update input) h)
    have hcard : (P.stage input t).card < (P.stage input (t + 1)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨P.stage_subset_succ input t, hprev⟩)
    exact Nat.succ_le_of_lt ((ih hprev).trans_lt hcard)

/-- At most `∑ i, m ^ recordArity i` rounds can strictly add facts. -/
theorem stabilizes (P : Program L) (input : Input L m) :
    P.stage input (budget L m + 1) = P.stage input (budget L m) := by
  by_contra h
  have hle := P.card_stage_of_strict input (budget L m) (Ne.symm h)
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨P.stage_subset_succ input (budget L m), Ne.symm h⟩)
  have hmax := Finset.card_le_univ (s := P.stage input (budget L m + 1))
  rw [card_address] at hmax
  omega

def leastFixedPoint (P : Program L) (input : Input L m) : Records L m :=
  P.stage input (budget L m)

theorem update_leastFixedPoint (P : Program L) (input : Input L m) :
    P.update input (P.leastFixedPoint input) = P.leastFixedPoint input :=
  P.stabilizes input

theorem state_bounded_by_invariant (P : Program L) (input : Input L m)
    (S : Records L m) (invariant : P.update input S ⊆ S) (t : ℕ) :
    P.stage input t ⊆ S := by
  induction t with
  | zero => exact Finset.empty_subset _
  | succ t ih => exact (P.update_mono input ih).trans invariant

/-- This fixed point is least, even among pre-fixed record sets. -/
theorem leastFixedPoint_least (P : Program L) (input : Input L m)
    (S : Records L m) (invariant : P.update input S ⊆ S) :
    P.leastFixedPoint input ⊆ S :=
  P.state_bounded_by_invariant input S invariant _

theorem stage_after_budget (P : Program L) (input : Input L m) (extra : ℕ) :
    P.stage input (budget L m + extra) = P.leastFixedPoint input := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [Nat.add_succ, stage, ih, update_leastFixedPoint]

/-- The implementation with the source definition's stopping test. -/
def runAtMost (P : Program L) (input : Input L m) : ℕ → Records L m → Records L m
  | 0, S => S
  | k + 1, S =>
      let next := P.update input S
      if next = S then S else P.runAtMost input k next

theorem stage_stays_fixed (P : Program L) (input : Input L m) (t : ℕ)
    (h : P.update input (P.stage input t) = P.stage input t) (extra : ℕ) :
    P.stage input (t + extra) = P.stage input t := by
  induction extra with
  | zero => rfl
  | succ extra ih => rw [Nat.add_succ, stage, ih, h]

theorem runAtMost_stage (P : Program L) (input : Input L m) (k t : ℕ) :
    P.runAtMost input k (P.stage input t) = P.stage input (t + k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [runAtMost]
    split_ifs with h
    · exact (P.stage_stays_fixed input t h (k + 1)).symm
    · change P.runAtMost input k (P.stage input (t + 1)) = P.stage input (t + (k + 1))
      rw [ih, show t + 1 + k = t + (k + 1) by omega]

def saturate (P : Program L) (input : Input L m) : Records L m :=
  P.runAtMost input (budget L m + 1) ∅

theorem saturate_eq_leastFixedPoint (P : Program L) (input : Input L m) :
    P.saturate input = P.leastFixedPoint input := by
  change P.runAtMost input (budget L m + 1) (P.stage input 0) = P.leastFixedPoint input
  rw [runAtMost_stage, Nat.zero_add, P.stabilizes]
  rfl

/-- The effective final observation at the saturated record. -/
def output (P : Program L) (input : Input L m) : Bool :=
  P.readout.eval input (P.saturate input) Fin.elim0

theorem output_true_iff (P : Program L) (input : Input L m) :
    P.output input = true ↔ P.readout.Holds input (P.leastFixedPoint input) Fin.elim0 := by
  rw [output, saturate_eq_leastFixedPoint, Formula.eval_true_iff_holds]

/-- The fixed polynomial for the number of address candidates scanned in a round. -/
noncomputable def budgetPolynomial (L : Signature) : Polynomial ℕ :=
  ∑ i : Fin L.recordCount, Polynomial.X ^ L.recordArity i

theorem eval_budgetPolynomial (L : Signature) (m : ℕ) :
    (budgetPolynomial L).eval m = budget L m := by
  simp [budgetPolynomial, budget, Polynomial.eval_finsetSum]

/-- The charge for a full pass: one formula-tree evaluation for every possible
fact tuple, with all subformula branches visited. -/
def roundVisits (P : Program L) (m : ℕ) : ℕ :=
  ∑ i : Fin L.recordCount, m ^ L.recordArity i * (P.rule i).fullVisits m

theorem roundVisits_eq_sum_addresses (P : Program L) (m : ℕ) :
    P.roundVisits m = ∑ a : Address L m, (P.rule a.1).fullVisits m := by
  simp [roundVisits, Address, Fintype.sum_sigma]

theorem roundVisits_eq_measured (P : Program L) (input : Input L m) (S : Records L m) :
    P.roundVisits m =
      ∑ a : Address L m, ((P.rule a.1).evalWithVisits input S a.2).2 := by
  rw [P.roundVisits_eq_sum_addresses m]
  apply Finset.sum_congr rfl
  intro a _
  rw [Formula.evalWithVisits_eq]

noncomputable def roundVisitsPolynomial (P : Program L) : Polynomial ℕ :=
  ∑ i : Fin L.recordCount, Polynomial.X ^ L.recordArity i * (P.rule i).evaluationPolynomial

theorem roundVisitsPolynomial_eval (P : Program L) (m : ℕ) :
    P.roundVisitsPolynomial.eval m = P.roundVisits m := by
  simp [roundVisitsPolynomial, Polynomial.eval_finsetSum, Formula.evaluationPolynomial_eval,
    roundVisits]

/-- Formula visits charged for the bounded iteration and final observation.
This is a syntax-tree visit count, not a bit-level machine cost. -/
def totalVisits (P : Program L) (m : ℕ) : ℕ :=
  (budget L m + 1) * P.roundVisits m + P.readout.fullVisits m

noncomputable def totalVisitsPolynomial (P : Program L) : Polynomial ℕ :=
  (budgetPolynomial L + 1) * P.roundVisitsPolynomial + P.readout.evaluationPolynomial

theorem totalVisitsPolynomial_eval (P : Program L) (m : ℕ) :
    P.totalVisitsPolynomial.eval m = P.totalVisits m := by
  simp [totalVisitsPolynomial, totalVisits, eval_budgetPolynomial,
    roundVisitsPolynomial_eval, Formula.evaluationPolynomial_eval]

/-- The same run, recording the number of rounds that were actually attempted. -/
def runWithRounds (P : Program L) (input : Input L m) : ℕ → Records L m → Records L m × ℕ
  | 0, S => (S, 0)
  | k + 1, S =>
      let next := P.update input S
      if next = S then (S, 1)
      else
        let rest := P.runWithRounds input k next
        (rest.1, rest.2 + 1)

theorem runWithRounds_state (P : Program L) (input : Input L m) (k : ℕ)
    (S : Records L m) :
    (P.runWithRounds input k S).1 = P.runAtMost input k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [runWithRounds, runAtMost]
    split_ifs
    · rfl
    · exact ih _

theorem runWithRounds_bound (P : Program L) (input : Input L m) (k : ℕ)
    (S : Records L m) :
    (P.runWithRounds input k S).2 ≤ k := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [runWithRounds]
    split_ifs
    · omega
    · exact Nat.add_le_add_right (ih _) 1

/-- Output and measured formula visits for the full-scan implementation. -/
def outputWithVisits (P : Program L) (input : Input L m) : Bool × ℕ :=
  let run := P.runWithRounds input (budget L m + 1) ∅
  let read := P.readout.evalWithVisits input run.1 Fin.elim0
  (read.1, run.2 * P.roundVisits m + read.2)

theorem outputWithVisits_correct (P : Program L) (input : Input L m) :
    (P.outputWithVisits input).1 = P.output input := by
  simp [outputWithVisits, Formula.evalWithVisits_eq, P.runWithRounds_state, output, saturate]

theorem outputWithVisits_bound (P : Program L) (input : Input L m) :
    (P.outputWithVisits input).2 ≤ P.totalVisitsPolynomial.eval m := by
  rw [P.totalVisitsPolynomial_eval]
  simp only [outputWithVisits, Formula.evalWithVisits_eq, totalVisits]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (P.runWithRounds_bound input _ ∅)) _

end Program

end EtaVoyage.Observation
