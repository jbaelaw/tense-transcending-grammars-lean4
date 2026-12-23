import Note.Array

noncomputable section
open scoped Classical
open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin Polynomial
namespace Note

variable {A : World} {v : A.I → ℕ → ℕ} {n : A.I → ℕ} {r b : Bound}

def push (p : Program) (r b : Bound) :=
  Program.seq p (storeStep r b)

theorem tabulate (hn : Calc A n) (step : Step A n v)
    (sm : ∃ a : Bound, ∀ i j, j < n i → v i j ≤ a.eval (A.size i))
    (hr : ∀ k, A.cap.eval k ≤ r.eval k) (bn : ∀ i, n i ≤ b.eval (A.size i)) :
    ∃ (p : Program) (q : Bound), ScanFree p ∧ ∀ i σ, A.ok i σ → ∀ B, q.eval (A.size i) ≤ B →
      ProgramBoundedIn B σ p ∧ Same (r.eval (A.size i)) σ (p.eval σ) ∧
      Table A v r i (n i) (p.eval σ) := by
  obtain ⟨l,u,sl,hl⟩ := hn.emit r hr
  obtain ⟨p,t,sp,hp⟩ := stage_step hr bn step sm
  let init := Program.assignInd (addr (r+1)) (.const 0)
  let all := Program.seq l (.seq init (.forN (get r) (push p r b)))
  refine ⟨all,u+t+overhead r b,⟨sl,trivial,sp,trivial,trivial⟩,?_⟩
  intro i σ h B c
  let j := A.size i
  have a := hr j
  have m := bn i
  rw [eval_add,eval_add] at c
  have z := hl i σ h B (by omega)
  have bnd : (overhead r b).eval j ≤ B := by unfold j;omega
  have d := bnd
  simp only [overhead,eval_add,room_eval] at d
  let τ := l.eval σ
  have ok := valid_after h z.frame a
  have e : τ 0 = j := A.len ok
  have safe : ProgramBoundedIn B τ init :=
    ⟨addr_bound _ _ (by rw [e];omega), Nat.zero_le _,by rw [addr_eval,e,eval_add,eval_one];omega⟩
  have ini : init.eval τ = writeReg τ (r.eval j + 1) 0 := by
    unfold init; rw [eval_assignInd,addr_eval,e,eval_add,eval_one,Expr.eval_const]
  let J := fun k ρ => Same (r.eval j) σ ρ ∧ Table A v r i k ρ
  have iniJ : J 0 (init.eval τ) := by
    have fr : Same (r.eval j) σ (init.eval τ) := by
      rw [ini]; exact z.frame.trans (same_write τ _ (n:=r.eval j)) le_rfl
    exact ⟨fr,valid_after h fr a,by rw [ini]; exact writeReg_same _ _ _,by simp⟩
  have start : (init.eval τ) 0 = j := A.len iniJ.2.ok
  have eq : (get r).eval (init.eval τ) = n i := by
    rw [get_eval,start,ini,writeReg_diff _ _ _ _ (by omega)]
    exact z.exactVal
  have bound := get_bound r (init.eval τ) (B:=B) (by rw [start];omega) (by rw [start];omega)
  have body (k) (lt : k < n i) (ρ) (state : J k ρ) :
      ProgramBoundedIn B ρ (push p r b) ∧ J (k+1) ((push p r b).eval ρ) := by
    have f := hp _ _ lt _ state.2 B (by omega)
    have keep := f.frame
    rw [room_eval] at keep
    have mid : Table A v r i k (p.eval ρ) := by
      have ax := hr (A.size i)
      refine ⟨valid_after state.2.ok keep (by omega),
        (keep _ (by omega)).trans state.2.num,?_⟩
      exact fun q hq => (keep _ (by omega)).trans (state.2.past _ hq)
    obtain ⟨s,tab,fr⟩ := record mid a (lt.trans_le m) f.exactVal bnd
    unfold push
    rw [eval_seq]
    exact ⟨⟨f.safe,s⟩,(state.1.trans keep (by unfold j;omega)).trans fr le_rfl,tab⟩
  obtain ⟨loop,fr,tab⟩ := counted _ _ _ _ _ J eq bound iniJ body
  exact ⟨⟨z.safe,safe,loop⟩,by unfold all;rw [eval_seq,eval_seq];exact fr,
    by unfold all;rw [eval_seq,eval_seq];exact tab⟩

theorem Calc.table (nC : Calc A n) (step : Step A (fun i => n i+1) v)
    (sm : ∃ a : Bound, ∀ i j, j ≤ n i → v i j ≤ a.eval (A.size i)) :
    Calc A (fun i => v i (n i)) := by
  obtain ⟨b,hb⟩ := nC.small
  obtain ⟨a,ha⟩ := sm
  refine ⟨⟨a,fun i => ha i _ le_rfl⟩,?_⟩
  intro r hr
  have len := nC.add (.const 1)
  obtain ⟨p,q,sp,c⟩ := tabulate len step ⟨a,fun i j hj => ha i j (Nat.le_of_lt_succ hj)⟩
    hr (b:=b+1) (fun i => by simp;exact hb i)
  let loc := Expr.add (.add (addr r) (.const 2)) (.sub (get (r+1)) (.const 1))
  let out := Program.assignInd (addr r) (.regInd loc)
  refine ⟨.seq p out,q+cost r+cost (r+1)+r+b+2,⟨sp,trivial⟩,?_⟩
  intro i σ h B e
  simp only [eval_add,eval_ofNat] at e
  obtain ⟨s,fr,d⟩ := c i σ h B (by omega)
  let τ := p.eval σ
  have z : τ 0 = A.size i := A.len d.ok
  have num : (get (r+1)).eval τ = n i + 1 := by rw [get_eval,z,eval_add,eval_one];exact d.num
  have y : loc.eval τ = r.eval (A.size i)+2+n i := by
    simp only [loc,Expr.eval_add,Expr.eval_sub,Expr.eval_const,num,addr_eval,z,Nat.add_sub_cancel]
  have ad := addr_bound r τ (B:=B) (by rw [z];omega)
  have ub := hb i
  have smL : ExprBoundedIn B τ loc := by
    refine ⟨⟨ad,show 2 ≤ B by omega,by rw [addr_eval,z,Expr.eval_const];omega⟩,⟨get_bound _ _
      (by rw [z];omega) (by rw [z,eval_add,eval_one];omega),show 1 ≤ B by omega,by rw [num];omega⟩,?_⟩
    simp only [Expr.eval_add,Expr.eval_const,Expr.eval_sub,addr_eval,z,num];omega
  have save : (p.seq out).eval σ = writeReg τ (r.eval (A.size i)) (v i (n i)) := by
    unfold out
    rw [eval_seq,eval_assignInd]
    change writeReg τ ((addr r).eval τ) ((Expr.regInd loc).eval τ) = _
    rw [addr_eval,z,Expr.eval_regInd,y]
    exact congrArg (writeReg τ (r.eval (A.size i))) (d.past _ (Nat.lt_succ_self _))
  refine ⟨⟨s,ad,⟨smL,by rw [y];omega⟩,by rw [addr_eval,A.len d.ok];omega⟩,?_,?_⟩
  · rw [save];exact fr.trans (same_write _ _ (n:=r.eval (A.size i))) le_rfl
  · rw [save,writeReg_same]

end Note
