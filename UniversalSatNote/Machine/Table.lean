import UniversalSatNote.Machine.Tuples
import EtaVoyage.Observation
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! An injective layout of successive observation tables in the machine store. -/
namespace UniversalSatNote.Machine

open EtaVoyage
open NPComplete.BoundedWhile (Expr Store)
open NPComplete.RAMToTM (ExprBoundedIn)

/-- The greatest record arity in a fixed signature. -/
def greatestArity (L : Observation.Signature) : ℕ := Finset.univ.sup L.recordArity

theorem recordArity_le (L : Observation.Signature) (i : Fin L.recordCount) :
    L.recordArity i ≤ greatestArity L := Finset.le_sup (Finset.mem_univ i)

/-- Rectangular rows leave unused entries when a record has smaller arity. -/
def stride (L : Observation.Signature) (m : ℕ) : ℕ := m ^ greatestArity L

def slots (L : Observation.Signature) (m : ℕ) : ℕ := L.recordCount * stride L m

theorem budget_le_slots (L : Observation.Signature) {m : ℕ} (hm : 1 ≤ m) :
    Observation.Program.budget L m ≤ slots L m := by
  calc
    Observation.Program.budget L m = ∑ i : Fin L.recordCount, m ^ L.recordArity i := rfl
    _ ≤ ∑ _ : Fin L.recordCount, stride L m :=
      Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right hm (recordArity_le L i)
    _ = slots L m := by simp [slots, Nat.mul_comm]

def recordRank {L : Observation.Signature} {m : ℕ} (a : Observation.Address L m) : ℕ :=
  a.1.val * stride L m + tupleRank a.2

theorem tupleRank_lt_stride {L : Observation.Signature} {m : ℕ} (hm : 1 ≤ m)
    (a : Observation.Address L m) : tupleRank a.2 < stride L m :=
  (tupleRank_lt a.2).trans_le (Nat.pow_le_pow_right hm (recordArity_le L a.1))

theorem recordRank_lt_slots {L : Observation.Signature} {m : ℕ} (hm : 1 ≤ m)
    (a : Observation.Address L m) : recordRank a < slots L m := by
  have h := tupleRank_lt_stride hm a
  have shift := Nat.mul_le_mul_right (stride L m) (Nat.succ_le_of_lt a.1.isLt)
  simp only [Nat.succ_mul] at shift
  unfold recordRank slots
  omega

theorem recordRank_injective {L : Observation.Signature} {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (@recordRank L m) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ same
  have inj : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · have hu := tupleRank_lt_stride hm (⟨i, u⟩ : Observation.Address L m)
      have h := Nat.mul_le_mul_right (stride L m) (Nat.succ_le_of_lt lt)
      simp only [Nat.succ_mul] at h
      change tupleRank u < stride L m at hu
      simp only [recordRank] at same
      omega
    · exact eq
    · have hv := tupleRank_lt_stride hm (⟨j, v⟩ : Observation.Address L m)
      have h := Nat.mul_le_mul_right (stride L m) (Nat.succ_le_of_lt gt)
      simp only [Nat.succ_mul] at h
      change tupleRank v < stride L m at hv
      simp only [recordRank] at same
      omega
  subst j
  apply congrArg (Sigma.mk i)
  apply tupleRank_injective (by omega : 0 < m)
  exact Nat.add_left_cancel same

def addressOf {L : Observation.Signature} (N heap t : ℕ)
    (a : Observation.Address L (N + 2)) : ℕ :=
  localIndex N heap + t * slots L (N + 2) + recordRank a

theorem heap_le_address {L : Observation.Signature} (N heap t : ℕ)
    (a : Observation.Address L (N+2)) : localIndex N heap ≤ addressOf N heap t a := by
  unfold addressOf
  omega

theorem address_lt_next_snapshot {L : Observation.Signature} (N heap t : ℕ)
    (a : Observation.Address L (N + 2)) :
    addressOf N heap t a < localIndex N heap + (t+1) * slots L (N+2) := by
  have h := recordRank_lt_slots (by omega : 1 ≤ N+2) a
  unfold addressOf
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem address_lt_later {L : Observation.Signature} (N heap : ℕ) {t u : ℕ} (later : t < u)
    (a b : Observation.Address L (N+2)) : addressOf N heap t a < addressOf N heap u b := by
  have h := address_lt_next_snapshot N heap t a
  have hmul : (t+1) * slots L (N+2) ≤ u * slots L (N+2) :=
    Nat.mul_le_mul_right (slots L (N+2)) (Nat.succ_le_of_lt later)
  exact h.trans_le ((Nat.add_le_add_left hmul _).trans (Nat.le_add_right _ _))

theorem address_injective {L : Observation.Signature} (N heap t : ℕ) :
    Function.Injective (@addressOf L N heap t) := by
  intro a b h
  exact recordRank_injective (by omega : 1 ≤ N+2) (Nat.add_left_cancel h)

/-- A fixed exponent is compiled as repeated multiplication, with no machine-dependent opcode. -/
def powerExpr (e : Expr) : ℕ → Expr
  | 0 => .const 1
  | k + 1 => .mul (powerExpr e k) e

@[simp] theorem powerExpr_eval (e : Expr) (k : ℕ) (σ : Store) :
    (powerExpr e k).eval σ = e.eval σ ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [powerExpr, Expr.eval_mul, ih, pow_succ]

theorem powerExpr_bounded {B : ℕ} {σ : Store} {e : Expr} {k : ℕ}
    (hB : 1 ≤ B) (he : ExprBoundedIn B σ e) (hne : 1 ≤ e.eval σ)
    (bound : e.eval σ ^ k ≤ B) : ExprBoundedIn B σ (powerExpr e k) := by
  induction k with
  | zero => exact hB
  | succ k ih =>
    have sub : e.eval σ ^ k ≤ B :=
      (Nat.pow_le_pow_right hne (Nat.le_succ k)).trans bound
    refine ⟨ih sub, he, ?_⟩
    simpa only [powerExpr_eval, pow_succ] using bound

def strideExpr (L : Observation.Signature) : Expr := powerExpr wordSize (greatestArity L)
def slotsExpr (L : Observation.Signature) : Expr := .mul (.const L.recordCount) (strideExpr L)

@[simp] theorem strideExpr_eval (L : Observation.Signature) (σ : Store) :
    (strideExpr L).eval σ = stride L (σ 0 + 2) := by simp [strideExpr, stride]

@[simp] theorem slotsExpr_eval (L : Observation.Signature) (σ : Store) :
    (slotsExpr L).eval σ = slots L (σ 0 + 2) := by simp [slotsExpr, slots, Expr.eval_mul, Expr.eval_const]

/-- Memory address of one fact in one time slice. -/
def recordExpr (L : Observation.Signature) (heap : ℕ) (t : Expr) (i : Fin L.recordCount)
    (args : Fin (L.recordArity i) → Expr) : Expr :=
  .add (.add (localAddr heap) (.mul t (slotsExpr L)))
    (.add (.mul (.const i.val) (strideExpr L)) (tupleExpr wordSize args))

theorem recordExpr_eval {L : Observation.Signature} {σ : Store} {N : ℕ} (len : σ 0 = N)
    (heap : ℕ) (t : Expr) (i : Fin L.recordCount)
    (args : Fin (L.recordArity i) → Expr) (a : Fin (L.recordArity i) → Fin (N + 2))
    (hv : ∀ j, (args j).eval σ = (a j).val) :
    (recordExpr L heap t i args).eval σ = addressOf N heap (t.eval σ) ⟨i, a⟩ := by
  have radix : wordSize.eval σ = N + 2 := by simp [len]
  have rank := tupleExpr_eval (radix := wordSize) (env := args) (σ := σ) (xs := a) radix hv
  simp only [recordExpr, Expr.eval_add, Expr.eval_mul, Expr.eval_const, rank, localAddr_eval,
    slotsExpr_eval, strideExpr_eval, len, addressOf, recordRank]

/-- A safe numerical bound for addresses in the initial slice and the first
`slots + 1` rounds, for scratch below `heap` and intermediate table expressions. -/
def storageLimit (L : Observation.Signature) (heap N : ℕ) : ℕ :=
  localIndex N heap + (slots L (N+2) + 3)^2 + stride L (N+2) + N + L.recordCount + 10

noncomputable def storagePolynomial (L : Observation.Signature) (heap : ℕ) : Polynomial ℕ :=
  let m := Polynomial.X + Polynomial.C 2
  let w := m ^ greatestArity L
  Polynomial.X + Polynomial.C (heap + 1) + (Polynomial.C L.recordCount * w + Polynomial.C 3)^2 +
    w + Polynomial.X + Polynomial.C L.recordCount + Polynomial.C 10

theorem storagePolynomial_eval (L : Observation.Signature) (heap N : ℕ) :
    (storagePolynomial L heap).eval N = storageLimit L heap N := by
  simp [storagePolynomial, storageLimit, localIndex, slots, stride, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm]

theorem storageLimit_domain (L : Observation.Signature) (heap N : ℕ) :
    N + 2 ≤ storageLimit L heap N := by unfold storageLimit; omega

theorem storageLimit_local (L : Observation.Signature) {heap N k : ℕ} (h : k ≤ heap) :
    localIndex N k ≤ storageLimit L heap N := by unfold storageLimit localIndex; omega

theorem storageLimit_time (L : Observation.Signature) (heap N : ℕ) :
    slots L (N+2) + 1 ≤ storageLimit L heap N := by
  unfold storageLimit
  have mono := Nat.mul_le_mul_left (slots L (N+2) + 3)
    (show 1 ≤ slots L (N+2) + 3 by omega)
  rw [Nat.mul_one, ← pow_two] at mono
  have h : slots L (N+2) + 1 ≤ (slots L (N+2) + 3)^2 :=
    (show slots L (N+2) + 1 ≤ slots L (N+2) + 3 by omega).trans mono
  omega

theorem addressOf_le_storageLimit {L : Observation.Signature} (N heap t : ℕ)
    (a : Observation.Address L (N+2)) (ht : t ≤ slots L (N+2) + 1) :
    addressOf N heap t a ≤ storageLimit L heap N := by
  have h := address_lt_next_snapshot N heap t a
  have t_le : t + 1 ≤ slots L (N+2) + 3 := by omega
  have bound := Nat.mul_le_mul t_le (show slots L (N+2) ≤ slots L (N+2) + 3 by omega)
  rw [← pow_two] at bound
  unfold storageLimit
  omega

theorem slotsExpr_bounded {L : Observation.Signature} {σ : Store} {N heap : ℕ} (h0 : σ 0 = N) :
    ExprBoundedIn (storageLimit L heap N) σ (slotsExpr L) := by
  have hw : stride L (N+2) ≤ storageLimit L heap N := by unfold storageLimit; omega
  have hm := storageLimit_domain L heap N
  have he : ExprBoundedIn (storageLimit L heap N) σ wordSize := wordSize_bounded (by simpa [h0])
  have pw : ExprBoundedIn (storageLimit L heap N) σ (strideExpr L) :=
    powerExpr_bounded (by omega) he (by simp [h0]) (by simpa [h0, stride] using hw)
  have hrelations : L.recordCount ≤ storageLimit L heap N := by unfold storageLimit; omega
  refine ⟨hrelations, pw, ?_⟩
  have bounded := storageLimit_time L heap N
  rw [Expr.eval_const, strideExpr_eval, h0]
  unfold slots at bounded
  omega

theorem recordExpr_bounded {L : Observation.Signature} {σ : Store} {N : ℕ} (len : σ 0 = N)
    (heap : ℕ) (t : Expr) (i : Fin L.recordCount)
    (args : Fin (L.recordArity i) → Expr) (a : Fin (L.recordArity i) → Fin (N + 2))
    (hv : ∀ j, ExprBoundedIn (storageLimit L heap N) σ (args j) ∧ (args j).eval σ = (a j).val)
    (tBound : ExprBoundedIn (storageLimit L heap N) σ t) (ht : t.eval σ ≤ slots L (N+2) + 1) :
    ExprBoundedIn (storageLimit L heap N) σ (recordExpr L heap t i args) := by
  let B := storageLimit L heap N
  have hw : stride L (N+2) ≤ B := by unfold B storageLimit; omega
  have hm : N + 2 ≤ B := storageLimit_domain L heap N
  have hradix : ExprBoundedIn B σ wordSize := wordSize_bounded (by simpa [len])
  have hpos : 1 ≤ wordSize.eval σ := by simp [len]
  have pw : ExprBoundedIn B σ (strideExpr L) :=
    powerExpr_bounded (by omega) hradix hpos (by simpa [len, stride] using hw)
  have tuple : ExprBoundedIn B σ (tupleExpr wordSize args) := by
    apply tupleExpr_bounded wordSize args σ hradix hpos
    · intro j
      exact ⟨(hv j).1, by simpa only [wordSize_eval, len, (hv j).2] using (a j).isLt⟩
    · rw [wordSize_eval, len]
      exact (Nat.pow_le_pow_right (by omega) (recordArity_le L i)).trans hw
  have hx : (recordExpr L heap t i args).eval σ ≤ B :=
    (recordExpr_eval len heap t i args a (fun j => (hv j).2)).symm ▸
      addressOf_le_storageLimit N heap _ ⟨i, a⟩ ht
  have hid : i.val ≤ B := by
    have := i.isLt
    unfold B storageLimit
    omega
  have hh : localIndex (σ 0) heap ≤ B := by
    rw [len]
    exact storageLimit_local L le_rfl
  simp only [recordExpr, NPComplete.RAMToTM.exprBoundedIn_add_iff,
    NPComplete.RAMToTM.exprBoundedIn_mul_iff, Expr.eval_add, Expr.eval_mul,
    Expr.eval_const] at hx ⊢
  exact ⟨⟨localAddr_bounded hh, ⟨tBound, slotsExpr_bounded len, by omega⟩, by omega⟩,
    ⟨⟨hid, pw, by omega⟩, tuple, by omega⟩, hx⟩

end UniversalSatNote.Machine
