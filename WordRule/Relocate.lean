import NPComplete.RAMToTM.Generic.ForwardCopy
import NPComplete.RAMToTM.Generic.Api.OperandBoundOfBounded

/-! Input relocation for a general binary word. -/
namespace WordRule

open NPComplete.BoundedWhile
open NPComplete.BitEncoding (Bits encodeNat encodeList)
open NPComplete.RAMToTM

def producerOutputBase : ℕ := 64

/-- Place the original word above both the fixed controls and the complete output. -/
def producerSourceBase (N : ℕ) : ℕ := producerOutputBase + 8 * (N + 1)

def producerSourceExpr : Expr :=
  .add (.const producerOutputBase) (.mul (.const 8) (.add (.reg 0) (.const 1)))

@[simp] theorem producerSourceExpr_eval (σ : Store) :
    producerSourceExpr.eval σ = producerSourceBase (σ 0) := rfl

theorem producerSourceBase_gap (N : ℕ) : N + 2 < producerSourceBase N := by
  simp only [producerSourceBase, producerOutputBase]
  omega

theorem producerSourceBase_output_room (N : ℕ) :
    producerOutputBase + (4 * N + 6) ≤ producerSourceBase N := by
  simp only [producerSourceBase]
  omega

private def relocate : Program := forwardCopyProg 1 0 1 2 producerSourceExpr

/-- Relocate the input and initialize the output cursor, input cursor and output arity. -/
def producerPrelude : Program :=
  .seq relocate <|
    .seq (.assign 2 (.const producerOutputBase)) <|
      .seq (.assign 3 producerSourceExpr) (.assign 9 (.add (.reg 0) (.const 1)))

theorem producerPrelude_scanFree : ScanFree producerPrelude := by
  simp only [producerPrelude, relocate, scanFree_seq_iff, scanFree_assign_iff,
    scanFree_forwardCopyProg, and_self]

private theorem relocate_bits (bits : Bits) :
    BitsFrom (relocate.eval (bitInputStore bits)) (producerSourceBase bits.length) bits ∧
      (relocate.eval (bitInputStore bits)) 0 = bits.length := by
  have h := forwardCopyProg_correct_bitInputStore bits producerSourceExpr
    (by simpa only [producerSourceExpr_eval, bitInputStore_zero] using producerSourceBase_gap bits.length)
  exact ⟨by simpa only [relocate, producerSourceExpr_eval, bitInputStore_zero] using h.1,
    (h.2 0 (Nat.zero_le _)).trans (bitInputStore_zero bits)⟩

theorem producerPrelude_correct (bits : Bits) :
    let σ := producerPrelude.eval (bitInputStore bits)
    BitsFrom σ (producerSourceBase bits.length) bits ∧ σ 0 = bits.length ∧
      σ 2 = producerOutputBase ∧ σ 3 = producerSourceBase bits.length ∧ σ 9 = bits.length + 1 := by
  obtain ⟨hcopy, hlen⟩ := relocate_bits bits
  let τ := relocate.eval (bitInputStore bits)
  have hτ (r : ℕ) (hr : producerSourceBase bits.length ≤ r) :
      (producerPrelude.eval (bitInputStore bits)) r = τ r := by
    have hbase : 9 < producerSourceBase bits.length := by
      simp only [producerSourceBase, producerOutputBase]; omega
    simp only [producerPrelude, eval_seq, eval_assign, Expr.eval_const, τ,
      writeReg_diff _ _ _ _ (show r ≠ 9 by omega),
      writeReg_diff _ _ _ _ (show r ≠ 3 by omega),
      writeReg_diff _ _ _ _ (show r ≠ 2 by omega)]
  refine ⟨bitsFrom_of_eq_on (fun i _ => hτ _ (by omega)) hcopy, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [producerPrelude, eval_seq, eval_assign, Expr.eval_add, Expr.eval_reg,
      Expr.eval_const, producerSourceExpr_eval, writeReg, hlen]

theorem producerPrelude_bounded (bits : Bits) {B : ℕ}
    (hB : producerSourceBase bits.length + bits.length ≤ B) :
    ProgramBoundedIn B (bitInputStore bits) producerPrelude := by
  have hscale : 8 * (bits.length + 1) ≤ B := by
    simp only [producerSourceBase, producerOutputBase] at hB
    omega
  have hsource (σ : Store) (hσ : σ 0 = bits.length) :
      ExprBoundedIn B σ producerSourceExpr := by
    simp only [producerSourceExpr, producerOutputBase, ExprBoundedIn, Expr.eval, hσ]
    simp only [producerSourceBase, producerOutputBase] at hB
    omega
  have hcopy : ProgramBoundedIn B (bitInputStore bits) relocate :=
    forwardCopyProg_programBoundedIn_bitInputStore bits producerSourceExpr B
      (by simpa only [producerSourceExpr_eval, bitInputStore_zero] using producerSourceBase_gap bits.length)
      (hsource _ (bitInputStore_zero bits))
      (by simpa only [producerSourceExpr_eval, bitInputStore_zero] using hB)
  have hlen := (relocate_bits bits).2
  have hlow : producerOutputBase ≤ B := by
    simp only [producerSourceBase] at hB
    omega
  simp only [producerPrelude, programBoundedIn_seq_iff]
  refine ⟨hcopy, ?_, ?_, ?_⟩
  · exact ⟨by simp only [producerOutputBase] at hlow; omega, hlow⟩
  · exact ⟨by simp only [producerOutputBase] at hlow; omega,
      hsource _ (by simp [eval_assign, writeReg, hlen])⟩
  · simp only [ProgramBoundedIn, ExprBoundedIn, Expr.eval_reg, Expr.eval_const,
      eval_assign, writeReg_diff _ _ _ 0 (by decide : (0 : ℕ) ≠ 3),
      writeReg_diff _ _ _ 0 (by decide : (0 : ℕ) ≠ 2), hlen]
    simp only [producerSourceBase, producerOutputBase] at hB
    omega

theorem producerPrelude_frame (bits : Bits) (r : ℕ)
    (h₂ : r ≠ 2) (h₃ : r ≠ 3) (h₉ : r ≠ 9)
    (hcopy₁ : r ≠ bits.length + 1) (hcopy₂ : r ≠ bits.length + 2)
    (hr : r < producerSourceBase bits.length ∨ producerSourceBase bits.length + bits.length ≤ r) :
    producerPrelude.eval (bitInputStore bits) r = bitInputStore bits r := by
  have hl : ForwardCopyLayout 1 0 1 2 (bitInputStore bits 0)
      (producerSourceExpr.eval (bitInputStore bits)) := by
    have hgap := producerSourceBase_gap bits.length
    simp only [ForwardCopyLayout, producerSourceExpr_eval, bitInputStore_zero, max_lt_iff]
    omega
  simp only [producerPrelude, eval_seq, eval_assign, writeReg_diff _ _ _ _ h₂,
    writeReg_diff _ _ _ _ h₃, writeReg_diff _ _ _ _ h₉, relocate]
  apply forwardCopyProg_frame 1 0 1 2 producerSourceExpr (bitInputStore bits) hl r
  · simpa only [bitInputStore_zero] using hcopy₁
  · simpa only [bitInputStore_zero] using hcopy₂
  · simpa only [producerSourceExpr_eval, bitInputStore_zero] using hr

theorem producerPrelude_storeValuesLe (bits : Bits) {B : ℕ}
    (hB : producerSourceBase bits.length + bits.length ≤ B) :
    StoreValuesLe B (producerPrelude.eval (bitInputStore bits)) := by
  have hlen : bits.length ≤ B := by omega
  have hB1 : 1 ≤ B := by
    simp only [producerSourceBase, producerOutputBase] at hB
    omega
  apply program_eval_storeValuesLe _ _ hB1 _ (producerPrelude_bounded bits hB) producerPrelude_scanFree
  intro r
  cases r with
  | zero => exact hlen
  | succ r =>
    change (if bits.getD r false then 1 else 0) ≤ B
    split <;> omega


end WordRule
