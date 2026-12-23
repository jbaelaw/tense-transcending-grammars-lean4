import Note.Words

/-! Real bit-string output. The tape contains the requested bits in order
when the machine halts. The terminal one is part of the file format. -/
noncomputable section
open scoped Classical
open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin Polynomial
namespace Note
variable {α β : Type} {enc : α → Word} {u : α → Bool}

theorem Bit.tm (h : Bit (input enc) u) : TTG.Poly enc u := by
  let r : Bound := X+1
  obtain ⟨p,c,s,v⟩ := Calc.emit h r (fun _ => le_rfl)
  let out := Program.seq p (.assign 0 (get r))
  let q := c + cost r + r
  have data (x : α) := v x (bitInputStore (enc x)) (fun _ _ => rfl)
    (q.eval (enc x).length) (show c.eval (enc x).length ≤ q.eval (enc x).length by
      simp only [q,eval_add];omega)
  have len (x : α) : p.eval (bitInputStore (enc x)) 0 = (enc x).length :=
    (data x).frame 0 (by change 0 < r.eval (enc x).length; simp [r])
  have good (x : α) : ProgramBoundedIn (q.eval (enc x).length) (bitInputStore (enc x)) out := by
    refine ⟨(data x).safe,Nat.zero_le _,get_bound _ _ ?_ ?_⟩ <;>
      rw [len] <;> simp only [q,eval_add] <;> omega
  let d := BoundedWhileDecider.ofProgramBoundedIn enc out 0 q.eval q (fun _ => le_rfl)
    ⟨s,trivial⟩ good
  refine TM0ComputableInPolyTime.nonempty_of_boundedWhileDecider d (fun x => ?_)
  have e : p.eval (bitInputStore (enc x)) (r.eval (enc x).length) = if u x then 1 else 0 :=
    (data x).exactVal
  simp [out,get_eval,len,e]

def transferOne (r : Bound) := Program.seq
  (.assignInd (.add (.const 2) (.reg 1)) (.regInd (.add (.add (addr r) (.const 2)) (.reg 1))))
  (.assign 1 (.add (.reg 1) (.const 1)))

def transfer (r : Bound) := Program.seq (.assign 1 (.const 0))
  (.seq (.forN (get (r+1)) (transferOne r)) (.assign 0 (.const 2)))

theorem transfer_spec (r : Bound) (σ : Store) (v : ℕ → ℕ) (n L B : ℕ)
    (len : σ 0 = n) (cnt : σ (r.eval n+1) = L)
    (data : ∀ j < L, σ (r.eval n+2+j) = v j)
    (low : L+2 ≤ r.eval n) (bound : (cost (r+1)+cost r+r+r+4).eval n ≤ B) :
    ProgramBoundedIn B σ (transfer r) ∧
    let τ := (transfer r).eval σ
    τ 0 = 2 ∧ τ 1 = L ∧ ∀ j < L, τ (2+j)=v j := by
  simp only [eval_add,eval_ofNat] at bound
  let s := writeReg σ 1 0
  have init : (Program.assign 1 (.const 0)).eval σ = s := by rw [eval_assign,Expr.eval_const]
  let J (k : ℕ) (τ : Store) := τ 0=n ∧ τ 1=k ∧
    (∀ j < k, τ (2+j)=v j) ∧ ∀ j < L, τ (r.eval n+2+j) = v j
  have js : J 0 s := by
    refine ⟨(writeReg_diff _ _ _ _ (by omega)).trans len,writeReg_same _ _ _,by simp,?_⟩
    exact fun j h => (writeReg_diff _ _ _ _ (by omega)).trans (data j h)
  have l : (get (r+1)).eval s = L := by
    rw [get_eval,js.1,eval_add,eval_one]
    exact (writeReg_diff _ _ _ _ (by omega)).trans cnt
  have b := get_bound (r+1) s (B:=B) (by rw [js.1];omega)
    (by rw [js.1,eval_add,eval_one];omega)
  have step (k : ℕ) (lt : k < L) (τ : Store) (j : J k τ) :
      ProgramBoundedIn B τ (transferOne r) ∧ J (k+1) ((transferOne r).eval τ) := by
    obtain ⟨z,y,w,d⟩ := j
    have h1 : ExprBoundedIn B τ (.add (.const 2) (.reg 1)) :=
      ⟨show 2 ≤ B by omega,show 1 ≤ B by omega,by rw [Expr.eval_const,Expr.eval_reg,y];omega⟩
    let a := Expr.add (.add (addr r) (.const 2)) (.reg 1)
    have h2 : ExprBoundedIn B τ a := by
      refine ⟨⟨addr_bound _ _ (by rw [z];omega),show 2 ≤ B by omega,?_⟩,show 1 ≤ B by omega,?_⟩
      all_goals simp only [Expr.eval_add,addr_eval,z,Expr.eval_const,Expr.eval_reg,y];omega
    have a1 : a.eval τ = r.eval n + 2+k := by
      simp only [a,Expr.eval_add,addr_eval,z,Expr.eval_const,Expr.eval_reg,y]
    let t := writeReg τ (2+k) (v k)
    have eq : (Program.assignInd (.add (.const 2) (.reg 1)) (.regInd a)).eval τ = t := by
      rw [eval_assignInd,Expr.eval_add,Expr.eval_const,Expr.eval_reg,y,Expr.eval_regInd,a1,d k lt]
    have k1 : t 1=k := (writeReg_diff _ _ _ _ (by omega)).trans y
    have whole : (transferOne r).eval τ = writeReg t 1 (k+1) := by
      rw [transferOne,eval_seq,eq,eval_assign,Expr.eval_add,Expr.eval_reg,k1,Expr.eval_const]
    constructor
    · rw [transferOne,programBoundedIn_seq_iff,eq]
      exact ⟨⟨h1,⟨h2,by rw [a1];omega⟩,by simp [Expr.eval,y];omega⟩,
        by omega,show 1 ≤ B by omega,show 1 ≤ B by omega,by rw [Expr.eval_reg,k1,Expr.eval_const];omega⟩
    rw [whole]
    refine ⟨?_,writeReg_same _ _ _,?_,?_⟩
    · exact (writeReg_diff _ _ _ _ (by omega)).trans ((writeReg_diff _ _ _ _ (by omega)).trans z)
    · intro i hi
      rw [writeReg_diff _ _ _ _ (by omega)]
      unfold t
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
      · rw [h,writeReg_same]
      · rw [writeReg_diff _ _ _ _ (by omega),w i h]
    · intro i hi
      rw [writeReg_diff _ _ _ _ (by omega)]
      exact (writeReg_diff _ _ _ _ (by omega)).trans (d i hi)
  obtain ⟨safety,out⟩ := counted _ _ _ _ _ J l b js step
  rw [transfer,programBoundedIn_seq_iff,init,eval_seq,init,eval_seq,eval_assign,Expr.eval_const]
  exact ⟨⟨⟨by omega,show 0 ≤ B by omega⟩,safety,Nat.zero_le _,show 2 ≤ B by omega⟩,
    writeReg_same _ _ _,(writeReg_diff _ _ _ _ (by omega)).trans out.2.1,
    fun i hi => (writeReg_diff _ _ _ _ (by omega)).trans (out.2.2.1 _ hi)⟩

theorem producer {out : β → Word} {f : α → β} (w : W (input enc) (fun i => out (f i)))
    (ends : ∀ i, ∃ x, out (f i) = x ++ [true]) (two : ∀ i, 2 ≤ (out (f i)).length) :
    Nonempty (TM0ComputableInPolyTime enc out f) := by
  obtain ⟨b,bn⟩ := w.len.small
  let r : Bound := X+1+b+2
  let v := fun i j => if atB (out (f i)) j then 1 else 0
  have st : Step (input enc) (fun i => (out (f i)).length) v :=
    fun m j c _ _ => w.at' m j c
  have hr : ∀ n, (input enc).cap.eval n ≤ r.eval n := by
    intro n;change (X+1 : Bound).eval n ≤ _
    simp only [r,eval_add,eval_ofNat];omega
  obtain ⟨p,c,sp,s⟩ := tabulate w.len st ⟨1,by
    intro i j h; unfold v;rw [eval_one];split <;> decide⟩ hr bn
  let q := c+(cost (r+1)+cost r+r+r+4)
  let P := p.seq (transfer r)
  have spec (i : α) :
      ProgramBoundedIn (q.eval (enc i).length) (bitInputStore (enc i)) P ∧
      let τ := P.eval (bitInputStore (enc i))
      τ 0=2 ∧ τ 1=(out (f i)).length ∧ ∀ j < (out (f i)).length, τ (2+j)=v i j := by
    let l := (enc i).length
    obtain ⟨h,_,t⟩ := s i (bitInputStore (enc i)) (fun _ _ => rfl) (q.eval l)
      (show c.eval l ≤ q.eval l by unfold q;rw [eval_add];omega)
    have a : (out (f i)).length ≤ b.eval l := bn i
    have top : (out (f i)).length+2 ≤ r.eval l := by
      simp only [r,eval_add,eval_ofNat];omega
    obtain ⟨hs,facts⟩ := transfer_spec r _ (v i) l _ _ ((input enc).len t.ok) t.num t.past top
      (show (cost (r+1)+cost r+r+r+4).eval l ≤ q.eval l by unfold q;simp only [eval_add];omega)
    exact ⟨⟨h,hs⟩,by unfold P; rw [eval_seq];exact facts⟩
  let d := BoundedWhileDecider.ofProgramBoundedIn enc P 0 q.eval q (fun _ => le_rfl)
    ⟨sp,trivial,⟨trivial,trivial⟩,trivial⟩ (fun i => (spec i).1)
  exact ⟨TM0ComputableInPolyTime.of_forwardBitProducer d 2 b
    (fun i => (spec i).2.1) (fun i => (spec i).2.2.1)
    (fun i j hj => by
      have h := (spec i).2.2.2 j hj
      unfold v at h
      rw [inB _ _ hj] at h
      exact h) bn ends two⟩

end Note
