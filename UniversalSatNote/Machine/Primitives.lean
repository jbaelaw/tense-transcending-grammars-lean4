import NPComplete.RAMToTM.Generic.Api.CountedLoop

/-! Scratch registers and counted iteration over a loaded binary word. -/
namespace UniversalSatNote.Machine

open NPComplete.BoundedWhile
open NPComplete.RAMToTM

/-- Scratch starts one cell past the input. Cell zero stores its length. -/
def localIndex (N r : ℕ) : ℕ := N + 1 + r

def localAddr (r : ℕ) : Expr := .add (.reg 0) (.const (r + 1))

def localRead (r : ℕ) : Expr := .regInd (localAddr r)

def localWrite (r : ℕ) (e : Expr) : Program := .assignInd (localAddr r) e

def wordSize : Expr := .add (.reg 0) (.const 2)

def boolNat (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem boolNat_false : boolNat false = 0 := rfl
@[simp] theorem boolNat_true : boolNat true = 1 := rfl

theorem boolNat_le_one (b : Bool) : boolNat b ≤ 1 := by cases b <;> decide

@[simp] theorem boolNat_eq_one (b : Bool) : boolNat b = 1 ↔ b = true := by
  cases b <;> decide

@[simp] theorem boolNat_eq_zero (b : Bool) : boolNat b = 0 ↔ b = false := by
  cases b <;> decide

theorem boolNat_not (b : Bool) : boolNat (!b) = 1 - boolNat b := by cases b <;> rfl

theorem boolNat_and (a b : Bool) : boolNat (a && b) = boolNat a * boolNat b := by
  cases a <;> cases b <;> rfl

theorem boolNat_or (a b : Bool) :
    boolNat (a || b) = 1 - (1 - boolNat a) * (1 - boolNat b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem localAddr_eval (r : ℕ) (σ : Store) :
    (localAddr r).eval σ = localIndex (σ 0) r := by
  simp only [localAddr, localIndex, Expr.eval_add, Expr.eval_reg, Expr.eval_const]
  omega

@[simp] theorem localRead_eval (r : ℕ) (σ : Store) :
    (localRead r).eval σ = σ (localIndex (σ 0) r) := by
  rw [localRead, Expr.eval_regInd, localAddr_eval]

@[simp] theorem localWrite_eval (r : ℕ) (e : Expr) (σ : Store) :
    (localWrite r e).eval σ = writeReg σ (localIndex (σ 0) r) (e.eval σ) := by
  rw [localWrite, eval_assignInd, localAddr_eval]

@[simp] theorem wordSize_eval (σ : Store) : wordSize.eval σ = σ 0 + 2 := rfl

theorem localIndex_pos (N r : ℕ) : 0 < localIndex N r := by
  unfold localIndex
  omega

theorem localIndex_injective (N : ℕ) : Function.Injective (localIndex N) := by
  intro r s h
  unfold localIndex at h
  omega

theorem localWrite_frame (r : ℕ) (e : Expr) (σ : Store) (a : ℕ)
    (h : a ≠ localIndex (σ 0) r) : (localWrite r e).eval σ a = σ a := by
  rw [localWrite_eval, writeReg_diff _ _ _ _ h]

theorem localWrite_input (r : ℕ) (e : Expr) (σ : Store) (a : ℕ)
    (h : a ≤ σ 0) : (localWrite r e).eval σ a = σ a := by
  apply localWrite_frame
  unfold localIndex
  omega

@[simp] theorem localWrite_cell0 (r : ℕ) (e : Expr) (σ : Store) :
    (localWrite r e).eval σ 0 = σ 0 :=
  localWrite_input r e σ 0 (Nat.zero_le _)

@[simp] theorem localWrite_local_same (r : ℕ) (e : Expr) (σ : Store) :
    (localRead r).eval ((localWrite r e).eval σ) = e.eval σ := by
  rw [localRead_eval, localWrite_cell0, localWrite_eval, writeReg_same]

theorem localWrite_local_diff (r s : ℕ) (e : Expr) (σ : Store) (h : s ≠ r) :
    (localRead s).eval ((localWrite r e).eval σ) = (localRead s).eval σ := by
  rw [localRead_eval, localWrite_cell0, localRead_eval]
  apply localWrite_frame
  exact fun equal => h (localIndex_injective _ equal)

theorem localAddr_bounded {r B : ℕ} {σ : Store} (h : localIndex (σ 0) r ≤ B) :
    ExprBoundedIn B σ (localAddr r) := by
  simp only [localAddr, exprBoundedIn_add_iff, exprBoundedIn_reg_iff,
    exprBoundedIn_const_iff, Expr.eval_reg, Expr.eval_const]
  unfold localIndex at h
  omega

theorem localRead_bounded {r B : ℕ} {σ : Store} (h : localIndex (σ 0) r ≤ B) :
    ExprBoundedIn B σ (localRead r) := by
  exact ⟨localAddr_bounded h, (localAddr_eval r σ).symm ▸ h⟩

theorem localWrite_bounded {r B : ℕ} {σ : Store} {e : Expr}
    (hr : localIndex (σ 0) r ≤ B) (he : ExprBoundedIn B σ e) :
    ProgramBoundedIn B σ (localWrite r e) := by
  exact ⟨localAddr_bounded hr, he, (localAddr_eval r σ).symm ▸ hr⟩

theorem wordSize_bounded {B : ℕ} {σ : Store} (h : σ 0 + 2 ≤ B) :
    ExprBoundedIn B σ wordSize := by
  exact ⟨Nat.zero_le _, (show 2 ≤ B by omega), h⟩

theorem localWrite_storeBound {r B : ℕ} {σ : Store} {e : Expr}
    (hs : StoreValuesLe B σ) (he : e.eval σ ≤ B) :
    StoreValuesLe B ((localWrite r e).eval σ) := by
  rw [localWrite_eval]
  exact storeValuesLe_writeReg hs _ he

@[simp] theorem localWrite_scanFree (r : ℕ) (e : Expr) : ScanFree (localWrite r e) := trivial

/-- Increment a scratch register after performing a loop body. -/
def localCounterStep (r : ℕ) (body : Program) : Program :=
  .seq body (localWrite r (.add (localRead r) (.const 1)))

/-- The bound is evaluated once, after the counter is initialized. -/
def localCounter (r : ℕ) (bound : Expr) (body : Program) : Program :=
  .seq (localWrite r (.const 0)) (.forN bound (localCounterStep r body))

theorem localCounterStep_eval (r : ℕ) (body : Program) (σ : Store) :
    (localCounterStep r body).eval σ =
      writeReg (body.eval σ) (localIndex (body.eval σ 0) r)
        ((localRead r).eval (body.eval σ) + 1) := by
  simp only [localCounterStep, eval_seq, localWrite_eval, Expr.eval_add, Expr.eval_const]

theorem localCounterStep_cell0 (r : ℕ) (body : Program) (σ : Store) :
    (localCounterStep r body).eval σ 0 = body.eval σ 0 := by
  rw [localCounterStep, eval_seq, localWrite_cell0]

theorem localCounterStep_local (r : ℕ) (body : Program) (σ : Store) :
    (localRead r).eval ((localCounterStep r body).eval σ) =
      (localRead r).eval (body.eval σ) + 1 := by
  rw [localCounterStep, eval_seq, localWrite_local_same, Expr.eval_add, Expr.eval_const]

theorem localCounterStep_bounded {r B : ℕ} {body : Program} {σ : Store}
    (hb : ProgramBoundedIn B σ body) (hr : localIndex (body.eval σ 0) r ≤ B)
    (next : (localRead r).eval (body.eval σ) + 1 ≤ B) :
    ProgramBoundedIn B σ (localCounterStep r body) := by
  exact ⟨hb, localWrite_bounded hr ⟨localRead_bounded hr, (show 1 ≤ B by omega), next⟩⟩

theorem localCounter_eval (r : ℕ) (bound : Expr) (body : Program) (start : Store) :
    (localCounter r bound body).eval start =
      loopEval (localCounterStep r body) (bound.eval ((localWrite r (.const 0)).eval start))
        ((localWrite r (.const 0)).eval start) := by
  rw [localCounter, eval_seq, eval_forN]

theorem localCounter_scanFree (r : ℕ) (bound : Expr) {body : Program} (h : ScanFree body) :
    ScanFree (localCounter r bound body) :=
  ⟨trivial, h, trivial⟩

/-- An indexed invariant and a bound for each reached iteration establish the
output and resource bound of the whole loop. -/
theorem localCounter_invariant (r : ℕ) (bound : Expr) (body : Program)
    (start : Store) (B : ℕ) (I : ℕ → Store → Prop)
    (hinit : I 0 ((localWrite r (.const 0)).eval start))
    (hb : ExprBoundedIn B ((localWrite r (.const 0)).eval start) bound)
    (hzero : localIndex (start 0) r ≤ B)
    (hstep : ∀ i < bound.eval ((localWrite r (.const 0)).eval start), ∀ τ, I i τ →
      I (i + 1) ((localCounterStep r body).eval τ) ∧
        ProgramBoundedIn B τ (localCounterStep r body)) :
    I (bound.eval ((localWrite r (.const 0)).eval start)) ((localCounter r bound body).eval start) ∧
      ProgramBoundedIn B start (localCounter r bound body) := by
  let init := (localWrite r (.const 0)).eval start
  let step := localCounterStep r body
  have inv : ∀ k ≤ bound.eval init, I k (loopEval step k init) :=
    loopEval_indexed step (bound.eval init) I init hinit (fun i hi τ hτ => (hstep i hi τ hτ).1)
  refine ⟨?_, localWrite_bounded hzero (Nat.zero_le _), hb, ?_⟩
  · rw [localCounter_eval]
    exact inv _ le_rfl
  · intro i hi
    exact (hstep i hi _ (inv i (Nat.le_of_lt hi))).2

end UniversalSatNote.Machine
