import EtaVoyage.UniversalSatObservation
import UniversalSatNote.Machine.Formula
import UniversalSatNote.Machine.Table
import NPComplete.RAMToTM.Generic.Api.BoundedWhileDecider

/-! Realization of input predicates and snapshot membership by memory reads. -/
namespace UniversalSatNote.Machine

open EtaVoyage
open UniversalSatObservation (wordInput wordSignature)
open NPComplete.BoundedWhile
open NPComplete.RAMToTM

/-- The length cell and the bits fixed by the canonical word loader. -/
def InputMatches (x : List Bool) (σ : Store) : Prop :=
  σ 0 = x.length ∧ ∀ i, ∀ hi : i < x.length, σ (i + 1) = boolNat x[i]

/-- Every occupied or unoccupied fact address represents the given snapshot. -/
def SnapshotMatches {L : Observation.Signature} (x : List Bool) (heap t : ℕ)
    (R : Observation.Records L (x.length + 2)) (σ : Store) : Prop :=
  ∀ a, σ (addressOf x.length heap t a) = boolNat (decide (a ∈ R))

def ObservationState {L : Observation.Signature} (x : List Bool) (heap t : ℕ)
    (R : Observation.Records L (x.length + 2)) (σ : Store) : Prop :=
  InputMatches x σ ∧ σ (localIndex x.length 0) = t ∧ SnapshotMatches x heap t R σ

theorem inputMatches_frame {x : List Bool} {σ τ : Store} {W : ℕ → Prop}
    (h : InputMatches x σ) (fr : SameOff W σ τ)
    (outside : ∀ a ≤ x.length, ¬ W a) : InputMatches x τ := by
  refine ⟨(fr 0 (outside 0 (Nat.zero_le _))).trans h.1, ?_⟩
  intro i hi
  exact (fr (i + 1) (outside _ (by omega))).trans (h.2 i hi)

theorem snapshotMatches_frame {L : Observation.Signature} {x : List Bool} {heap t : ℕ}
    {R : Observation.Records L (x.length + 2)} {σ τ : Store} {W : ℕ → Prop}
    (h : SnapshotMatches x heap t R σ) (fr : SameOff W σ τ)
    (outside : ∀ a : Observation.Address L (x.length + 2), ¬ W (addressOf x.length heap t a)) :
    SnapshotMatches x heap t R τ :=
  fun a => (fr _ (outside a)).trans (h a)

theorem observationState_frame {L : Observation.Signature} {x : List Bool} {heap t : ℕ}
    {R : Observation.Records L (x.length + 2)} {σ τ : Store} {W : ℕ → Prop}
    (h : ObservationState x heap t R σ) (fr : SameOff W σ τ)
    (scratch : ∀ a, W a → localIndex x.length 0 < a ∧ a < localIndex x.length heap) :
    ObservationState x heap t R τ := by
  refine ⟨inputMatches_frame h.1 fr ?_, (fr _ ?_).trans h.2.1,
    snapshotMatches_frame h.2.2 fr ?_⟩
  · intro a le writes
    have lt := (scratch a writes).1
    unfold localIndex at lt
    omega
  · intro writes
    exact (Nat.lt_irrefl _) (scratch _ writes).1
  · intro a writes
    exact (Nat.not_lt_of_ge (heap_le_address x.length heap t a)) (scratch _ writes).2

theorem initialObservationState (L : Observation.Signature) (x : List Bool) (heap : ℕ) :
    ObservationState x heap 0 (∅ : Observation.Records L (x.length + 2)) (bitInputStore x) := by
  refine ⟨⟨bitInputStore_zero x, fun i hi => bitInputStore_succ_of_lt x i hi⟩,
    bitInputStore_eq_zero_of_ge_inputEnd x _ (by simp [localIndex]), ?_⟩
  intro a
  have enough := heap_le_address x.length heap 0 a
  simp only [Finset.notMem_empty, decide_false, boolNat_false]
  exact bitInputStore_eq_zero_of_ge_inputEnd x _ (by unfold localIndex at enough; omega)

private def bitExpr (p : Expr) : Expr :=
  bAnd (.lt (.const 0) p) (bAnd (.lt p (localAddr 0)) (.eq (.regInd p) (.const 1)))

/-- Compile the unary word predicates and fixed-arity record predicates. -/
def wordAtoms {r : ℕ} (arity : Fin r → ℕ) (heap : ℕ) : AtomCode (wordSignature arity) where
  input i args :=
    let p := args ⟨0, Nat.zero_lt_one⟩
    if i.val = 0 then bitExpr p
    else if i.val = 1 then .eq p (.const 0)
    else .eq p (localAddr 0)
  record i args := .regInd (recordExpr (wordSignature arity) heap (localRead 0) i args)

private theorem bxEq {B : ℕ} {σ : Store} {e f : Expr} {u v : ℕ}
    (he : ExprBoundedIn B σ e) (hf : ExprBoundedIn B σ f)
    (hu : e.eval σ = u) (hv : f.eval σ = v) : BX B σ (decide (u = v)) (.eq e f) := by
  refine ⟨⟨he, hf⟩, ?_⟩
  rw [Expr.eval_eq, hu, hv]
  split <;> simp [*]

private theorem bxLt {B : ℕ} {σ : Store} {e f : Expr} {u v : ℕ}
    (he : ExprBoundedIn B σ e) (hf : ExprBoundedIn B σ f)
    (hu : e.eval σ = u) (hv : f.eval σ = v) : BX B σ (decide (u < v)) (.lt e f) := by
  refine ⟨⟨he, hf⟩, ?_⟩
  rw [Expr.eval_lt, hu, hv]
  split <;> simp [*]

private theorem decide_nat_eq (u v : ℕ) : decide (u = v) = (u == v) := by
  by_cases equal : u = v <;> simp [equal]

private theorem bxBit {B : ℕ} {σ : Store} {x : List Bool} {e : Expr}
    (hin : InputMatches x σ) (domain : x.length + 2 ≤ B) (p : Fin (x.length + 2))
    (he : ExprBoundedIn B σ e) (hp : e.eval σ = p.val) :
    BX B σ (p.val != 0 && (x[p.val - 1]?).getD false) (bitExpr e) := by
  have addr : ExprBoundedIn B σ (localAddr 0) := by
    apply localAddr_bounded
    rw [hin.1]
    unfold localIndex
    omega
  have endEval : (localAddr 0).eval σ = x.length + 1 := by
    simp [hin.1, localIndex]
  have one : 1 ≤ B := by omega
  have hpos : BX B σ (decide (0 < p.val)) (.lt (.const 0) e) :=
    bxLt (Nat.zero_le B) he rfl hp
  have hend : BX B σ (decide (p.val < x.length + 1)) (.lt e (localAddr 0)) :=
    bxLt he addr hp endEval
  have indirect : ExprBoundedIn B σ (.regInd e) :=
    ⟨he, by rw [hp]; exact p.isLt.le.trans domain⟩
  have hread : BX B σ (decide (σ p.val = 1)) (.eq (.regInd e) (.const 1)) :=
    bxEq indirect one (by rw [Expr.eval_regInd, hp]) rfl
  have mask := hpos.bAnd (hend.bAnd hread one) one
  have value : (decide (0 < p.val) &&
        (decide (p.val < x.length + 1) && decide (σ p.val = 1))) =
      (p.val != 0 && (x[p.val - 1]?).getD false) := by
    by_cases zero : p.val = 0
    · simp [zero]
    by_cases before : p.val < x.length + 1
    · have positive := Nat.pos_of_ne_zero zero
      have nonzero : (p.val != 0) = true := bne_iff_ne.mpr zero
      have inside : p.val - 1 < x.length := by omega
      have index : p.val - 1 + 1 = p.val := by omega
      have cell := hin.2 (p.val - 1) inside
      rw [index] at cell
      simp [positive, nonzero, before, cell, inside]
    · have outside : x.length ≤ p.val - 1 := by omega
      simp [before, List.getElem?_eq_none outside]
  rw [value] at mask
  exact mask

theorem wordAtom_input_ok {r : ℕ} (arity : Fin r → ℕ) (x : List Bool) (heap : ℕ)
    (σ : Store) (hin : InputMatches x σ) (i : Fin (wordSignature arity).inputCount)
    (es : Fin ((wordSignature arity).inputArity i) → Expr)
    (xs : Fin ((wordSignature arity).inputArity i) → Fin (x.length + 2))
    (h : ∀ j, ExprBoundedIn (storageLimit (wordSignature arity) heap x.length) σ (es j) ∧
      (es j).eval σ = (xs j).val) :
    BX (storageLimit (wordSignature arity) heap x.length) σ
      (wordInput (arity := arity) x i xs) ((wordAtoms arity heap).input i es) := by
  let j : Fin ((wordSignature arity).inputArity i) := ⟨0, Nat.zero_lt_one⟩
  have domain := storageLimit_domain (wordSignature arity) heap x.length
  by_cases isBit : i.val = 0
  · simpa only [wordInput, wordAtoms, isBit, ite_true] using
      bxBit hin domain (xs j) (h j).1 (h j).2
  by_cases isFirst : i.val = 1
  · simpa only [wordInput, wordAtoms, isFirst, Nat.one_ne_zero, ite_false, ite_true, j,
      decide_nat_eq] using
      bxEq (h j).1 (Nat.zero_le _) (h j).2 (Expr.eval_const 0 σ)
  have addr : ExprBoundedIn (storageLimit (wordSignature arity) heap x.length) σ
      (localAddr 0) := by
    apply localAddr_bounded
    rw [hin.1]
    exact storageLimit_local (wordSignature arity) (Nat.zero_le heap)
  have endEval : (localAddr 0).eval σ = x.length + 1 := by simp [hin.1, localIndex]
  simpa only [wordInput, wordAtoms, isBit, isFirst, ite_false, j, decide_nat_eq] using
    bxEq (h j).1 addr (h j).2 endEval

theorem wordAtom_record_ok {r : ℕ} (arity : Fin r → ℕ) (x : List Bool) (heap t : ℕ)
    (R : Observation.Records (wordSignature arity) (x.length + 2)) (σ : Store)
    (hstate : ObservationState x heap t R σ)
    (ht : t ≤ slots (wordSignature arity) (x.length + 2) + 1)
    (i : Fin (wordSignature arity).recordCount)
    (es : Fin ((wordSignature arity).recordArity i) → Expr)
    (xs : Fin ((wordSignature arity).recordArity i) → Fin (x.length + 2))
    (h : ∀ j, ExprBoundedIn (storageLimit (wordSignature arity) heap x.length) σ (es j) ∧
      (es j).eval σ = (xs j).val) :
    BX (storageLimit (wordSignature arity) heap x.length) σ
      (decide (⟨i, xs⟩ ∈ R)) ((wordAtoms arity heap).record i es) := by
  have clock : (localRead 0).eval σ = t := by
    rw [localRead_eval, hstate.1.1, hstate.2.1]
  have clockBound : ExprBoundedIn (storageLimit (wordSignature arity) heap x.length) σ
      (localRead 0) := by
    apply localRead_bounded
    rw [hstate.1.1]
    exact storageLimit_local (wordSignature arity) (Nat.zero_le heap)
  have address := recordExpr_eval hstate.1.1 heap (localRead 0) i es xs (fun j => (h j).2)
  rw [clock] at address
  refine ⟨⟨recordExpr_bounded hstate.1.1 heap (localRead 0) i es xs h clockBound
    (by rw [clock]; exact ht), ?_⟩, ?_⟩
  · rw [address]
    exact addressOf_le_storageLimit x.length heap t ⟨i, xs⟩ ht
  · change (Expr.regInd (recordExpr (wordSignature arity) heap (localRead 0) i es)).eval σ = _
    rw [Expr.eval_regInd, address]
    exact hstate.2.2 ⟨i, xs⟩

/-- The scratch region of the formula compiler preserves input, clock, and
the snapshot. Boolean atom expressions read those cells directly. -/
def wordContext {r : ℕ} {arity : Fin r → ℕ} (x : List Bool) (heap t : ℕ)
    (R : Observation.Records (wordSignature arity) (x.length + 2)) (W : ℕ → Prop)
    (ht : t ≤ slots (wordSignature arity) (x.length + 2) + 1)
    (scratch : ∀ a, W a → localIndex x.length 0 < a ∧ a < localIndex x.length heap) :
    FormulaContext (wordAtoms arity heap) x.length (storageLimit (wordSignature arity) heap x.length)
      (wordInput (arity := arity) x) R W where
  holds := ObservationState x heap t R
  stable h fr := observationState_frame h fr scratch
  input_ok σ h _ _ := wordAtom_input_ok arity x heap σ h.1
  record_ok σ h _ _ := wordAtom_record_ok arity x heap t R σ h ht

end UniversalSatNote.Machine
