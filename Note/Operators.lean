import Note.Base

noncomputable section
open scoped Classical
open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin
open Polynomial
namespace Note

variable {A : World} {f g : A.I → ℕ} {p q : A.I → Prop}

theorem Calc.congr (h : Calc A f) (e : ∀ i, f i = g i) : Calc A g := funext e ▸ h

theorem Calc.expr (e : Expr) (u : Small A f) (c : Bound)
    (spec : ∀ i σ, A.ok i σ → e.eval σ = f i ∧ ExprBoundedIn (c.eval (A.size i)) σ e) :
    Calc A f := by
  refine ⟨u,fun r hr => ⟨.assignInd (addr r) e,c+cost r+r,trivial,?_⟩⟩
  intro i σ ok B h
  simp only [eval_add] at h
  have a := A.len ok
  obtain ⟨res,b⟩ := spec _ _ ok
  constructor
  · exact ⟨addr_bound _ _ (by rw [a];omega),exprBoundedIn_mono _ (by omega) b,
      by rw [addr_eval,a];omega⟩
  · rw [eval_assignInd,addr_eval,a]; exact same_write _ _
  · rw [eval_assignInd,addr_eval,a,writeReg_same,res]

theorem Calc.const (k : ℕ) : Calc A (fun _ => k) :=
  expr (.const k) ⟨C k,by simp⟩ (C k) (fun _ _ _ => ⟨rfl,by simp [ExprBoundedIn]⟩)

theorem Calc.size (A : World) : Calc A A.size :=
  expr (.reg 0) ⟨X,by simp⟩ 0 (fun _ _ h => ⟨A.len h,Nat.zero_le _⟩)

theorem Calc.atSlot (r : Bound) (u : Small A f)
    (v : ∀ i σ, A.ok i σ → σ (r.eval (A.size i)) = f i) : Calc A f :=
  expr (get r) u (cost r+r) fun i σ h =>
    ⟨by rw [get_eval,A.len h,v _ _ h],
     get_bound _ _ (by rw [A.len h,eval_add];omega) (by rw [A.len h,eval_add];omega)⟩

theorem Calc.read (h : Calc A f) (u : Small A g)
    (read : ∀ i σ, A.ok i σ → σ (f i) = g i) : Calc A g := by
  refine ⟨u,?_⟩
  intro r hr
  obtain ⟨a,ha⟩ := h.small
  obtain ⟨p,c,s,hp⟩ := h.emit r hr
  refine ⟨.seq p (.assignInd (addr r) (.regInd (get r))),c+cost r+r+a,⟨s,trivial⟩,?_⟩
  intro i σ ok B b
  simp only [eval_add] at b
  have k := hp i σ ok B (by omega)
  have v := valid_after ok k.frame (hr _)
  have l := A.len v
  have e : (get r).eval (p.eval σ) = f i := by rw [get_eval,l,k.exactVal]
  have aa := addr_bound r (p.eval σ) (B:=B) (by rw [l];omega)
  have ab : (addr r).eval (p.eval σ) ≤ B := by rw [addr_eval,l];omega
  constructor
  · exact ⟨k.safe,aa,⟨⟨aa,ab⟩,by rw [e];exact (ha i).trans (by omega)⟩,ab⟩
  · rw [eval_seq,eval_assignInd,addr_eval,l]
    exact k.frame.trans (same_write _ _ (n:=r.eval (A.size i)))
  · rw [eval_seq,eval_assignInd,addr_eval,l,writeReg_same,Expr.eval_regInd,e,read _ _ v]

theorem Calc.two (h : Calc A f) (k : Calc A g) (op : ℕ → ℕ → ℕ) (expr : Expr → Expr → Expr)
    (sm : Small A (fun i => op (f i) (g i)))
    (rule : ∀ a b σ B, ExprBoundedIn B σ a → ExprBoundedIn B σ b →
      a.eval σ ≤ B → b.eval σ ≤ B → op (a.eval σ) (b.eval σ) ≤ B →
      ExprBoundedIn B σ (expr a b) ∧ (expr a b).eval σ = op (a.eval σ) (b.eval σ)) :
    Calc A (fun i => op (f i) (g i)) := by
  refine ⟨sm,?_⟩
  intro r hr
  obtain ⟨a,ha⟩ := h.small
  obtain ⟨b,hb⟩ := k.small
  obtain ⟨d,hd⟩ := sm
  obtain ⟨p,c,s,hp⟩ := h.emit r hr
  obtain ⟨q,t,u,hq⟩ := k.emit (r+1) (fun n => by simp;exact (hr n).trans (by omega))
  let last := Program.assignInd (addr r) (expr (get r) (get (r+1)))
  refine ⟨.seq p (.seq q last),c+t+a+b+d+cost r+cost (r+1)+r+1,⟨s,u,trivial⟩,?_⟩
  intro i σ ok B e
  simp only [eval_add,eval_one] at e
  have f1 := hp i σ ok B (by omega)
  have a1 := valid_after ok f1.frame (hr _)
  have f2 := hq i _ a1 B (by omega)
  have o : (r+1).eval (A.size i) = r.eval (A.size i)+1 := by simp
  have fr := f1.frame.trans f2.frame (by omega)
  let τ := q.eval (p.eval σ)
  have z : τ 0 = A.size i := A.len (valid_after ok fr (hr _))
  have h1 : (get r).eval τ = f i := by
    rw [get_eval,z]; exact (f2.frame _ (by omega)).trans f1.exactVal
  have h2 : (get (r+1)).eval τ = g i := by rw [get_eval,z]; exact f2.exactVal
  have sa := addr_bound r τ (B:=B) (by rw [z];omega)
  have sb : (addr r).eval τ ≤ B := by rw [addr_eval,z];omega
  have both := rule (get r) (get (r+1)) τ B ⟨sa,sb⟩
    (get_bound _ _ (by rw [z];omega) (by rw [z];omega))
    (by rw [h1];exact (ha i).trans (by omega)) (by rw [h2];exact (hb i).trans (by omega))
    (by rw [h1,h2];exact (hd i).trans (by omega))
  have update : last.eval τ = writeReg τ (r.eval (A.size i)) (op (f i) (g i)) := by
    unfold last; rw [eval_assignInd,addr_eval,z,both.2,h1,h2]
  constructor
  · exact ⟨f1.safe,f2.safe,sa,both.1,sb⟩
  · rw [eval_seq,eval_seq]
    change Same _ σ (last.eval τ)
    rw [update]
    exact fr.trans (same_write _ _ (n:=r.eval (A.size i)))
  · rw [eval_seq,eval_seq]
    change last.eval τ _ = _
    rw [update,writeReg_same]

theorem Calc.add (h : Calc A f) (k : Calc A g) : Calc A (fun i => f i + g i) := by
  obtain ⟨a,ha⟩ := h.small; obtain ⟨b,hb⟩ := k.small
  exact h.two k (· + ·) .add ⟨a+b,fun i => by rw [eval_add];exact Nat.add_le_add (ha i) (hb i)⟩
    (fun _ _ _ _ x y _ _ z => ⟨⟨x,y,z⟩,rfl⟩)

theorem Calc.mul (h : Calc A f) (k : Calc A g) : Calc A (fun i => f i * g i) := by
  obtain ⟨a,ha⟩ := h.small; obtain ⟨b,hb⟩ := k.small
  exact h.two k (· * ·) .mul ⟨a*b,fun i => by rw [eval_mul];exact Nat.mul_le_mul (ha i) (hb i)⟩
    (fun _ _ _ _ x y _ _ z => ⟨⟨x,y,z⟩,rfl⟩)

theorem Calc.sub (h : Calc A f) (k : Calc A g) : Calc A (fun i => f i - g i) := by
  obtain ⟨a,ha⟩ := h.small
  exact h.two k (· - ·) .sub ⟨a,fun i => (Nat.sub_le _ _).trans (ha i)⟩
    (fun _ _ _ _ x y z _ _ => ⟨⟨x,y,z⟩,rfl⟩)

theorem oneSmall {g : A.I → ℕ} (h : ∀ i, g i ≤ 1) : Small A g :=
  ⟨1,fun i => by rw [eval_one];exact h i⟩

theorem Calc.lt (h : Calc A f) (k : Calc A g) : Test A (fun i => f i < g i) :=
  (h.two k (fun a b => if a<b then 1 else 0) .lt
    (oneSmall (by intro; split <;> decide)) (fun _ _ _ _ x y _ _ _ => ⟨⟨x,y⟩,rfl⟩)).congr (fun _ => by split_ifs <;> rfl)
theorem Calc.eq (h : Calc A f) (k : Calc A g) : Test A (fun i => f i = g i) :=
  (h.two k (fun a b => if a=b then 1 else 0) .eq
    (oneSmall (by intro; split <;> decide)) (fun _ _ _ _ x y _ _ _ => ⟨⟨x,y⟩,rfl⟩)).congr (fun _ => by split_ifs <;> rfl)

theorem Test.iff (h : Test A p) (e : ∀ i, p i ↔ q i) : Test A q :=
  (funext fun i => propext (e i)) ▸ h

theorem Test.neg (h : Test A p) : Test A (fun i => ¬p i) :=
  ((Calc.const 1).sub h).congr (fun i => by by_cases k : p i <;> simp [k])
theorem Test.and (h : Test A p) (k : Test A q) : Test A (fun i => p i ∧ q i) :=
  (Calc.mul h k).congr (fun i => by by_cases a : p i <;> by_cases b : q i <;> simp [a,b])
theorem Test.or (h : Test A p) (k : Test A q) : Test A (fun i => p i ∨ q i) :=
  (h.neg.and k.neg).neg.iff (by intro;tauto)
theorem Calc.le (h : Calc A f) (k : Calc A g) : Test A (fun i => f i ≤ g i) :=
  (k.lt h).neg.iff (fun _ => not_lt)
theorem Test.const (p : Prop) : Test A (fun _ => p) := Calc.const _
theorem Test.bit (h : Test A p) [DecidablePred p] : Bit A (fun i => decide (p i)) :=
  Calc.congr h (fun i => by simp)
theorem Bit.test {f : A.I → Bool} (h : Bit A f) : Test A (fun i => f i = true) :=
  Calc.congr h (fun i => by split_ifs <;> rfl)
theorem Bit.congr {f g : A.I → Bool} (h : Bit A f) (e : ∀ i, f i = g i) : Bit A g :=
  funext e ▸ h
theorem Bit.not {f : A.I → Bool} (h : Bit A f) : Bit A (fun i => !(f i)) :=
  Calc.congr h.test.neg (fun i => by cases h1 : f i <;> simp)
theorem Bit.const (b : Bool) : Bit A (fun _ => b) := Calc.const _
end Note
