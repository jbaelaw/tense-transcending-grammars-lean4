import NPComplete.RAMToTM.Generic.Api.BoundedWhileDecider
import NPComplete.RAMToTM.Generic.Api.CompileExecBounded

/-! Remove the final ABI bit without changing the input prefix. -/
namespace UniversalSatNote.Machine

open NPComplete.BoundedWhile
open NPComplete.BitEncoding (Bits)
open NPComplete.RAMToTM

/-- Clear the last input cell, then decrease the length by one. Both operations
also leave the empty input store unchanged. -/
def stripLast : Program :=
  .seq (.assignInd (.reg 0) (.const 0)) (.assign 0 (.sub (.reg 0) (.const 1)))

private theorem clearLast_zero (x : Bits) :
    writeReg (bitInputStore x) x.length 0 0 = x.length := by
  by_cases h : x.length = 0
  · simp [writeReg, h]
  · rw [writeReg_diff _ _ _ _ (Ne.symm h), bitInputStore_zero]

theorem stripLast_eval (x : Bits) :
    stripLast.eval (bitInputStore x) = bitInputStore (x.take (x.length - 1)) := by
  funext r
  simp only [stripLast, eval_seq, eval_assignInd, eval_assign, Expr.eval,
    bitInputStore_zero, clearLast_zero]
  cases r with
  | zero =>
    rw [writeReg_same, bitInputStore_zero, List.length_take_of_le (Nat.sub_le _ _)]
  | succ r =>
    rw [writeReg_diff _ _ _ _ (Nat.succ_ne_zero _)]
    by_cases h : r < x.length - 1
    · rw [writeReg_diff _ _ _ _ (show r + 1 ≠ x.length by omega)]
      simp only [bitInputStore, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left h]
    · have hz : bitInputStore (x.take (x.length - 1)) (r + 1) = 0 := by
        simp only [bitInputStore, List.getD_eq_getElem?_getD,
          List.getElem?_take_eq_none (Nat.le_of_not_lt h), Option.getD_none, Bool.false_eq_true,
          ite_false]
      rw [hz]
      by_cases last : r + 1 = x.length
      · simp [writeReg, last]
      · rw [writeReg_diff _ _ _ _ last]
        simp only [bitInputStore, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show x.length ≤ r by omega), Option.getD_none, Bool.false_eq_true,
          ite_false]

theorem stripLast_eval_append_singleton (x : Bits) (b : Bool) :
    stripLast.eval (bitInputStore (x ++ [b])) = bitInputStore x := by
  simpa only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
    using stripLast_eval (x ++ [b])

theorem stripLast_bound (x : Bits) {B : ℕ} (hB : x.length + 1 ≤ B) :
    ProgramBoundedIn B (bitInputStore x) stripLast := by
  simp only [stripLast, ProgramBoundedIn, ExprBoundedIn, Expr.eval, eval_assignInd,
    bitInputStore_zero, clearLast_zero]
  omega

theorem stripLast_scanFree : ScanFree stripLast := by
  simp [stripLast, ScanFree]

end UniversalSatNote.Machine
