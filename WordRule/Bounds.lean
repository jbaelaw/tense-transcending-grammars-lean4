import WordRule.Relocate
import NPComplete.RAMToTM.Generic.Api.CountedLoop
import NPComplete.RAMToTM.Generic.Api.ResourceBounds
import NPComplete.CookLevin.Entry

/-! A uniform resource lemma for the finite word adapters. -/
namespace WordRule.Coding

open NPComplete.RAMToTM NPComplete.BoundedWhile Polynomial

noncomputable def expCost : Expr → Polynomial ℕ
  | .const n => C n
  | .reg r => C r + X
  | .regInd e => expCost e + X
  | .add a b | .sub a b | .mul a b | .lt a b | .eq a b =>
    expCost a + expCost b + expCost a * expCost b + 1

private theorem upper (a b : Expr) (s : Store) (n : ℕ)
    (left : ExprBoundedIn ((expCost a).eval n) s a ∧ a.eval s ≤ (expCost a).eval n)
    (right : ExprBoundedIn ((expCost b).eval n) s b ∧ b.eval s ≤ (expCost b).eval n) :
    let M := (expCost a).eval n + (expCost b).eval n +
      (expCost a).eval n * (expCost b).eval n + 1
    ExprBoundedIn M s a ∧ ExprBoundedIn M s b ∧
      a.eval s + b.eval s ≤ M ∧ a.eval s*b.eval s ≤ M ∧ 1 ≤ M := by
  have l := left.2
  have r := right.2
  have m := Nat.mul_le_mul l r
  refine ⟨exprBoundedIn_mono _ ?_ left.1,exprBoundedIn_mono _ ?_ right.1,?_,?_,?_⟩ <;> omega

theorem exp_bound (e : Expr) (n : ℕ) (s : Store) (small : StoreValuesLe n s) :
    ExprBoundedIn ((expCost e).eval n) s e ∧ e.eval s ≤ (expCost e).eval n := by
  induction e with
  | const j => simp [expCost,ExprBoundedIn,Expr.eval_const]
  | reg j =>
    have := small j
    simp only [expCost,eval_add,eval_C,eval_X,ExprBoundedIn,Expr.eval_reg]
    omega
  | regInd a ih =>
    have := small (a.eval s)
    simp only [expCost,eval_add,eval_X,ExprBoundedIn,Expr.eval_regInd]
    exact ⟨⟨exprBoundedIn_mono _ (Nat.le_add_right _ _) ih.1,by omega⟩,by omega⟩
  | add a b i j | sub a b i j | mul a b i j | lt a b i j | eq a b i j =>
    obtain ⟨ha,hb,plus,times,one⟩ := upper a b s n i j
    simp only [expCost,Polynomial.eval_add,Polynomial.eval_mul,eval_one,
      ExprBoundedIn,Expr.eval_add,Expr.eval_sub,Expr.eval_mul,Expr.eval_lt,Expr.eval_eq]
    first
      | exact ⟨⟨ha,hb,plus⟩,plus⟩
      | exact ⟨⟨ha,hb,times⟩,times⟩
      | exact ⟨⟨ha,hb,by omega⟩,by omega⟩
      | exact ⟨⟨ha,hb⟩,by split <;> omega⟩

def Small (M : ℕ) (s : Store) : Program → Prop
  | .skip => True
  | .assign _ _ | .assignInd _ _ => StoreValuesLe M s
  | .seq p q => Small M s p ∧ Small M (p.eval s) q
  | .forN e p => StoreValuesLe M s ∧ ∀ i < e.eval s, Small M (loopEval p i s) p
  | _ => False

noncomputable def cost : Program → Polynomial ℕ
  | .assign r e => C r + expCost e
  | .assignInd a v => expCost a + expCost v
  | .seq p q => cost p + cost q
  | .forN e p => expCost e + cost p
  | _ => 0

theorem limited (p : Program) (M : ℕ) (s : Store) (h : Small M s p) :
    ProgramBoundedIn ((cost p).eval M) s p := by
  induction p generalizing s with
  | skip => trivial
  | assign r e =>
    rw [cost,Polynomial.eval_add,eval_C]
    exact ⟨Nat.le_add_right _ _,exprBoundedIn_mono _ (Nat.le_add_left _ _) (exp_bound _ _ _ h).1⟩
  | assignInd a e =>
    rw [cost,Polynomial.eval_add]
    have one := exp_bound a M s h
    have two := exp_bound e M s h
    exact ⟨exprBoundedIn_mono _ (Nat.le_add_right _ _) one.1,
      exprBoundedIn_mono _ (Nat.le_add_left _ _) two.1,one.2.trans (Nat.le_add_right _ _)⟩
  | seq p q ih jh =>
    rw [cost,Polynomial.eval_add]
    exact ⟨programBoundedIn_mono _ (Nat.le_add_right _ _) (ih s h.1),
      programBoundedIn_mono _ (Nat.le_add_left _ _) (jh _ h.2)⟩
  | forN e p ih =>
    rw [cost,Polynomial.eval_add]
    exact ⟨exprBoundedIn_mono _ (Nat.le_add_right _ _) (exp_bound e M s h.1).1,
      fun i hi => programBoundedIn_mono _ (Nat.le_add_left _ _) (ih _ (h.2 i hi))⟩
  | ifNZ | scanList | lookup => exact False.elim h

theorem limit_write {M : ℕ} {s : Store} {value : ℕ} (old : StoreValuesLe M s)
    (h : value ≤ M) (r : ℕ) : StoreValuesLe M (writeReg s r value) := by
  intro j
  by_cases e : j=r
  · subst j;simpa using h
  rw [writeReg_diff _ _ _ _ e]
  exact old j

theorem repeat_checked (p : Program) (s : Store) (e : Expr) (M : ℕ) (I : Nat → Store → Prop)
    (old : StoreValuesLe M s) (init : I 0 s)
    (advance : ∀ j < e.eval s, ∀ τ, I j τ → I (j+1) (p.eval τ) ∧ Small M τ p) :
    I (e.eval s) ((Program.forN e p).eval s) ∧ Small M s (.forN e p) := by
  have inv := loopEval_indexed p (e.eval s) I s init (fun i hi u h => (advance i hi u h).1)
  exact ⟨by rw [eval_forN];exact inv _ le_rfl,old,fun i hi => (advance i hi _ (inv i hi.le)).2⟩

end WordRule.Coding
