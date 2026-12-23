import WordRule.Emit
import WordRule.Unpair

/-! From a verifier to the verifier of all its continuation questions. -/
namespace WordRule.Coding

open NPComplete.CookLevin NPComplete.BoundedWhile NPComplete.RAMToTM
open Polynomial

def finish := Program.seq (.assign 1 (.sub (.reg 2) (.const 64))) (.assign 0 (.const 64))
noncomputable def afterLoad (p : Bound) := counters.seq ((writer p).seq finish)
noncomputable def adapter (p : Bound) := producerPrelude.seq (afterLoad p)

theorem adapter_scan (p : Bound) : ScanFree (adapter p) :=
  ⟨producerPrelude_scanFree,counters_scan,writer_scan _,trivial,trivial⟩

theorem finish_correct (z w out : Word) (s : Store)
    (view : View z w out s) (room : 64 + out.length ≤ src z w) :
    let τ := finish.eval s
    τ 0 = 64 ∧ τ 1 = out.length ∧ BitsFrom τ 64 out ∧ Small (maxCell z w) s finish := by
  have size : out.length ≤ maxCell z w := by unfold maxCell;omega
  have update := limit_write view.values size 1
  simp only [finish,eval_seq,eval_assign,Expr.eval_sub,Expr.eval_reg,view.pos,Nat.add_sub_cancel_left,
    Expr.eval_const,Small,writeReg_same]
  refine ⟨trivial,by rw [writeReg_diff _ _ _ _ (by decide),writeReg_same],?_,view.values,update⟩
  apply bitsFrom_of_eq_on _ view.output
  intro i _
  rw [writeReg_diff _ _ _ _ (by omega),writeReg_diff _ _ _ _ (by omega)]

theorem loaded_correct (p : Bound) (z w : Word) (s : Store) (old : Loaded z w s) :
    let τ := (afterLoad p).eval s
    τ 0 = 64 ∧ τ 1 = (frame p z w).length ∧ BitsFrom τ 64 (frame p z w) ∧
      Small (maxCell z w) s (afterLoad p) := by
  obtain ⟨a,b,c,safe⟩ := preamble z w s old
  have empty : View z w [] (counters.eval s) :=
    ⟨a.bits,a.num,a.base,b,c,a.out,by intro i h; simp at h,a.bounded⟩
  have room : 64 + (frame p z w).length ≤ src z w := by
    have h := frame_bound p z w
    have ok := enough z w
    omega
  obtain ⟨endState,safeWrite⟩ := writer_correct p z w _ [] empty room
  have ready : View z w (frame p z w) ((writer p).eval (counters.eval s)) := endState
  obtain ⟨base,len,bits,safeLast⟩ := finish_correct _ _ _ _ ready room
  simp only [afterLoad,eval_seq,Small]
  exact ⟨base,len,bits,safe,safeWrite,safeLast⟩

noncomputable def space := (C 72 + C 9 * X : Polynomial ℕ)
noncomputable def resources (p : Bound) := space + (cost (afterLoad p)).comp space

theorem adapter_correct (p : Bound) (z w : Word) :
    let σ := bitInputStore (pairBits z w)
    let τ := (adapter p).eval σ
    τ 0=64 ∧ τ 1=(frame p z w).length ∧ BitsFrom τ 64 (frame p z w) ∧
      ProgramBoundedIn ((resources p).eval (length z w)) σ (adapter p) := by
  obtain ⟨first,second,third,small⟩ := loaded_correct p z w _ (start z w)
  have eq : space.eval (length z w) = maxCell z w := by
    simp only [space,Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,
      maxCell,src,producerSourceBase,producerOutputBase]
    omega
  have capacity := limited _ _ _ small
  have load := producerPrelude_bounded (pairBits z w) (le_refl _)
  simp only [adapter,eval_seq,resources,Polynomial.eval_add,eval_comp,eq]
  exact ⟨first,second,third,programBoundedIn_mono _ (Nat.le_add_right _ _) load,
    programBoundedIn_mono _ (Nat.le_add_left _ _) capacity⟩

noncomputable def tempMachine (p : Bound) :
    TM0ComputableInPolyTime paired
      (fun z : (Word × Word) × Word => pairBits (paired z.1) z.2)
      (fun z => (flatten p z,[true])) := by
  let d := BoundedWhileDecider.ofProgramBoundedIn paired (adapter p) 0
    (fun n => (resources p).eval n) (resources p) (fun _ => le_rfl)
    (adapter_scan p) (fun z => (adapter_correct p z.1 z.2).2.2.2)
  apply TM0ComputableInPolyTime.of_forwardBitProducer d 64 (C 4 * X + C 6)
  · exact fun z => (adapter_correct p z.1 z.2).1
  · exact fun z => (adapter_correct p z.1 z.2).2.1
  · exact fun z => (adapter_correct p z.1 z.2).2.2.1
  · intro z
    simp only [Polynomial.eval_add,Polynomial.eval_mul,eval_C,eval_X]
    exact frame_bound p z.1 z.2
  · exact fun z => (frame_end p z.1 z.2).1
  · exact fun z => (frame_end p z.1 z.2).2

noncomputable def prefixMachine (p : Bound) :
    TM0ComputableInPolyTime paired paired (flatten p) :=
  (tempMachine p).comp (certificateProjection paired)

theorem questions_inNP (p : Bound) (V : Verifier) (live : Efficient V) :
    InNP id (language p V) := by
  obtain ⟨machine⟩ := live
  exact ⟨p,test p V,fun _ => Iff.rfl,⟨(prefixMachine p).comp machine⟩⟩

end WordRule.Coding
