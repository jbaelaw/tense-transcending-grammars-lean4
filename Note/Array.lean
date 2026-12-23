import Note.Branch

/-! An indexed loop can read all earlier entries of its table. No scan,
oracle or assumed time bound occurs in the loop primitive. -/
noncomputable section
open scoped Classical
open NPComplete.BoundedWhile NPComplete.RAMToTM
open Polynomial
namespace Note

theorem counted (p : Program) (σ : Store) (e : Expr) (n B : ℕ) (J : ℕ → Store → Prop)
    (len : e.eval σ = n) (small : ExprBoundedIn B σ e) (init : J 0 σ)
    (step : ∀ k < n, ∀ τ, J k τ → ProgramBoundedIn B τ p ∧ J (k+1) (p.eval τ)) :
    ProgramBoundedIn B σ (.forN e p) ∧ J n ((Program.forN e p).eval σ) := by
  have inv := loopEval_indexed p n J σ init (fun k hk τ h => (step _ hk τ h).2)
  refine ⟨⟨small,fun i hi => ?_⟩,?_⟩
  · rw [len] at hi
    exact (step i hi _ (inv _ hi.le)).1
  · rw [eval_forN,len]; exact inv _ le_rfl

structure Table (A : World) (v : A.I → ℕ → ℕ) (r : Bound)
    (i : A.I) (k : ℕ) (σ : Store) : Prop where
  ok : A.ok i σ
  num : σ (r.eval (A.size i)+1) = k
  past : ∀ j < k, σ (r.eval (A.size i)+2+j) = v i j

variable {A : World} {v : A.I → ℕ → ℕ} {n : A.I → ℕ} {r b : Bound}

def Step (A : World) (n : A.I → ℕ) (v : A.I → ℕ → ℕ) :=
  ∀ {D : World} (m : Map A D) (k : D.I → ℕ), Calc D k → (∀ i, k i < n (m i)) →
    (∀ {E : World} (p : Map D E) (j : E.I → ℕ), Calc E j → (∀ i, j i < k (p i)) →
      Calc E (fun i => v (m (p i)) (j i))) →
    Calc D (fun i => v (m i) (k i))

def room (r b : Bound) := r + 2 + b
@[simp] theorem room_eval (m : ℕ) : (room r b).eval m = r.eval m + 2 + b.eval m := by
  simp [room]

def stage (A : World) (n : A.I → ℕ) (v : A.I → ℕ → ℕ) (r b : Bound)
    (above : ∀ m, A.cap.eval m ≤ r.eval m) (bound : ∀ i, n i ≤ b.eval (A.size i)) : World where
  I := (i : A.I) × Fin (n i)
  size p := A.size p.1
  cap := room r b
  pos m := by simp
  ok p σ := Table A v r p.1 p.2 σ
  len h := A.len h.ok
  keep := by
    rintro ⟨i,k⟩ σ τ h same
    change Table A v r i k σ at h
    change Same ((room r b).eval (A.size i)) σ τ at same
    change Table A v r i k τ
    rw [room_eval] at same
    have u := bound i
    exact ⟨valid_after h.ok same (by have := above (A.size i);omega),
      (same _ (by omega)).trans h.num,fun j hj => (same _ (by omega)).trans (h.past j hj)⟩

theorem stage_step (above : ∀ m, A.cap.eval m ≤ r.eval m)
    (bound : ∀ i, n i ≤ b.eval (A.size i)) (step : Step A n v)
    (sm : ∃ a : Bound, ∀ i j, j < n i → v i j ≤ a.eval (A.size i)) :
    ∃ (p : Program) (q : Bound), ScanFree p ∧ ∀ i k, k < n i → ∀ σ, Table A v r i k σ →
      ∀ B, q.eval (A.size i) ≤ B → Works σ p ((room r b).eval (A.size i)) (v i k) B := by
  let D := stage A n v r b above bound
  let m : Map A D := ⟨fun x => x.1,fun _ => rfl,fun ok => ok.ok,fun l => by
      rw [show D.cap=room r b from rfl,room_eval]; have := above l;omega⟩
  let k : D.I → ℕ := fun x => x.2.val
  have lt (x : D.I) : k x < n (m x) := x.2.isLt
  have fast : Calc D k := by
    apply Calc.atSlot (r+1) ⟨b,fun x => (lt x).le.trans (bound _)⟩
    intro x σ h
    rw [eval_add,eval_one]; exact h.num
  have old {E : World} (p : Map D E) (j : E.I → ℕ) (hj : Calc E j) (le : ∀ x, j x < k (p x)) :
      Calc E (fun x => v (m (p x)) (j x)) := by
    obtain ⟨a,ha⟩ := sm
    apply ((((Calc.poly r (Calc.size D)).add (.const 2)).pull p).add hj).read
      ⟨a,fun x => by rw [←p.size];exact ha _ _ ((le x).trans (lt _))⟩
    exact fun x σ h => (p.ok h).past _ (le x)
  obtain ⟨p,t,h,e⟩ := (step m k fast lt old).emit (room r b) (fun _ => le_rfl)
  exact ⟨p,t,h,fun i k hk σ ok B le => e ⟨i,⟨k,hk⟩⟩ σ ok B le⟩

def storeStep (r b : Bound) : Program :=
  .seq (.assignInd (.add (.add (addr r) (.const 2)) (get (r+1))) (get (room r b)))
    (.assignInd (addr (r+1)) (.add (get (r+1)) (.const 1)))

def overhead (r b : Bound) := cost r + cost (r+1) + cost (room r b) + room r b

theorem record {i k σ} (h : Table A v r i k σ) (above : A.cap.eval (A.size i) ≤ r.eval (A.size i))
    (cap : k < b.eval (A.size i))
    (val : σ ((room r b).eval (A.size i)) = v i k)
    {B : ℕ} (e : (overhead r b).eval (A.size i) ≤ B) :
    ProgramBoundedIn B σ (storeStep r b) ∧
    Table A v r i (k+1) ((storeStep r b).eval σ) ∧
    Same (r.eval (A.size i)) σ ((storeStep r b).eval σ) := by
  let a := r.eval (A.size i)
  have pos : 0 < a := (A.pos _).trans_le above
  let τ := writeReg σ (a+2+k) (v i k)
  have z := A.len h.ok
  have y : τ 0 = A.size i := (writeReg_diff _ _ _ _ (by omega)).trans z
  have tk : τ (a+1) = k := (writeReg_diff _ _ _ _ (by omega)).trans h.num
  have s : (get (r+1)).eval σ = k := by rw [get_eval,z,eval_add,eval_one,h.num]
  have t : (get (r+1)).eval τ = k := by rw [get_eval,y,eval_add,eval_one];exact tk
  have m : (get (room r b)).eval σ = v i k := by rw [get_eval,z,val]
  simp only [overhead,eval_add,room_eval] at e
  have a1 : (r+1).eval (A.size i) = a+1 := by simp [a]
  unfold storeStep
  simp only [programBoundedIn_seq_iff,eval_seq,eval_assignInd,Expr.eval_add,Expr.eval_const,
    addr_eval,z,s,m]
  change (ProgramBoundedIn B σ _ ∧ ProgramBoundedIn B τ _) ∧ _
  have bd : ProgramBoundedIn B τ (.assignInd (addr (r+1)) (.add (get (r+1)) (.const 1))) := by
    refine ⟨addr_bound _ _ (by rw [y];omega),⟨get_bound _ _ (by rw [y];omega)
      (by rw [y];unfold a at *;omega),by exact (show 1 ≤ B by omega),?_⟩,?_⟩
    · rw [t,Expr.eval_const]; omega
    · rw [addr_eval,y];unfold a at *;omega
  refine ⟨⟨?_,bd⟩,?_⟩
  · refine ⟨⟨⟨addr_bound _ _ (by rw [z];omega),by exact (show 2 ≤ B by omega),?_⟩,
       get_bound _ _ (by rw [z];omega) (by rw [z,eval_add,eval_one];omega),?_⟩,
       get_bound _ _ (by rw [z];omega) (by rw [z,room_eval];omega),?_⟩
    all_goals simp only [Expr.eval_add,Expr.eval_const,addr_eval,z,s];omega
  · have u : (writeReg σ (r.eval (A.size i)+2+k) (v i k)) = τ := rfl
    rw [u,y,a1,t]
    have fr : Same a σ (writeReg τ (a+1) (k+1)) :=
      (same_write σ _ (r:=a+2+k) (n:=a)).trans (same_write τ _ (n:=a)) le_rfl
    refine ⟨⟨valid_after h.ok fr above,writeReg_same _ _ _,?_⟩,fr⟩
    intro j hj
    change writeReg τ (a+1) (k+1) (a+2+j) = _
    rw [writeReg_diff _ _ _ _ (by omega)]
    unfold τ
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with e|le
    · rw [e,writeReg_same]
    · rw [writeReg_diff _ _ _ _ (by omega)]
      exact h.past _ le

end Note
