import TTG.Capture
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Inductions

/-! A compositional interface to the verified bounded WHILE → TM0 compiler.
The read-only part of memory contains the length at location zero. An
expression can be emitted above any reserved polynomial-size prefix. -/
noncomputable section
open scoped Classical
open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin
namespace Note
abbrev Word := List Bool
abbrev Bound := Polynomial ℕ
open Polynomial

structure Code (p : Bound) where
  expr : Expr
  bound : Bound
  value : ∀ σ : Store, expr.eval σ = p.eval (σ 0)
  small : ∀ σ : Store, ExprBoundedIn (bound.eval (σ 0)) σ expr

namespace Code
def const (n : ℕ) : Code (C n) where
  expr := .const n
  bound := C n
  value := by simp [Expr.eval_const]
  small := fun σ => by simp [ExprBoundedIn]

def size : Code X where
  expr := .reg 0
  bound := 0
  value := by simp [Expr.eval_reg]
  small := fun _ => Nat.zero_le _

variable {p q : Bound}
def plus (a : Code p) (b : Code q) : Code (p+q) where
  expr := .add a.expr b.expr
  bound := a.bound+b.bound+(p+q)
  value := fun σ => by rw [Expr.eval_add,a.value,b.value,eval_add]
  small := by
    intro σ
    simp only [exprBoundedIn_add_iff,eval_add,a.value,b.value]
    exact ⟨exprBoundedIn_mono _ (by omega) (a.small σ),
      exprBoundedIn_mono _ (by omega) (b.small σ),by omega⟩

def mul (a : Code p) (b : Code q) : Code (p*q) where
  expr := .mul a.expr b.expr
  bound := a.bound+b.bound+p*q
  value := fun σ => by rw [Expr.eval_mul,a.value,b.value,eval_mul]
  small := by
    intro σ
    simp only [exprBoundedIn_mul_iff,eval_add,eval_mul,a.value,b.value]
    exact ⟨exprBoundedIn_mono _ (by omega) (a.small σ),
      exprBoundedIn_mono _ (by omega) (b.small σ),by omega⟩

theorem exists_code (p : Bound) : Nonempty (Code p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b => exact ⟨a.some.plus b.some⟩
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction i with
    | zero => simpa using (show Nonempty (Code (C a)) from ⟨const a⟩)
    | succ i ih =>
      rw [pow_succ, ←mul_assoc]
      exact ⟨ih.some.mul size⟩
end Code

def addr (p : Bound) := (Classical.choice (Code.exists_code p)).expr
def cost (p : Bound) := (Classical.choice (Code.exists_code p)).bound
def get (p : Bound) := Expr.regInd (addr p)

@[simp] theorem addr_eval (p : Bound) (σ : Store) : (addr p).eval σ = p.eval (σ 0) :=
  (Classical.choice (Code.exists_code p)).value _
@[simp] theorem get_eval (p : Bound) (σ : Store) : (get p).eval σ = σ (p.eval (σ 0)) := by
  rw [get,Expr.eval_regInd,addr_eval]

theorem addr_bound (p : Bound) (σ : Store) {B : ℕ} (h : (cost p).eval (σ 0) ≤ B) :
    ExprBoundedIn B σ (addr p) :=
  exprBoundedIn_mono _ h ((Classical.choice (Code.exists_code p)).small _)

theorem get_bound (p : Bound) (σ : Store) {B : ℕ} (h : (cost p).eval (σ 0) ≤ B)
    (v : p.eval (σ 0) ≤ B) : ExprBoundedIn B σ (get p) :=
  ⟨addr_bound p σ h,by rw [addr_eval];exact v⟩

def Same (n : ℕ) (σ τ : Store) := ∀ i < n, τ i = σ i

theorem Same.trans {n m : ℕ} {σ τ ρ : Store} (a : Same n σ τ) (b : Same m τ ρ)
    (le : n ≤ m := by omega) : Same n σ ρ :=
  fun i h => (b i (h.trans_le le)).trans (a i h)

theorem same_write (σ : Store) {r n : ℕ} (v : ℕ) (le : n ≤ r := by omega) :
    Same n σ (writeReg σ r v) := fun _ hi => writeReg_diff _ _ _ _ (hi.trans_le le).ne

structure World where
  I : Type
  size : I → ℕ
  cap : Bound
  pos : ∀ n, 0 < cap.eval n
  ok : I → Store → Prop
  len : ∀ {i σ}, ok i σ → σ 0 = size i
  keep : ∀ {i σ τ}, ok i σ → Same (cap.eval (size i)) σ τ → ok i τ

structure Works (σ : Store) (p : Program) (r result B : ℕ) : Prop where
  safe : ProgramBoundedIn B σ p
  frame : Same r σ (p.eval σ)
  exactVal : p.eval σ r = result

variable {A : World}

def Small (A : World) (f : A.I → ℕ) := ∃ q : Bound, ∀ i, f i ≤ q.eval (A.size i)

structure Calc (A : World) (f : A.I → ℕ) : Prop where
  small : Small A f
  emit : ∀ r : Bound, (∀ n, A.cap.eval n ≤ r.eval n) →
    ∃ (p : Program) (q : Bound), ScanFree p ∧ ∀ i σ, A.ok i σ →
      ∀ B, q.eval (A.size i) ≤ B → Works σ p (r.eval (A.size i)) (f i) B

def Test (A : World) (p : A.I → Prop) := Calc A (fun i => if p i then 1 else 0)
def Bit (A : World) (p : A.I → Bool) := Calc A (fun i => if p i then 1 else 0)

structure Map (A D : World) where
  toFun : D.I → A.I
  size : ∀ i, A.size (toFun i) = D.size i
  ok : ∀ {i σ}, D.ok i σ → A.ok (toFun i) σ
  cap : ∀ n, A.cap.eval n ≤ D.cap.eval n

instance {A D} : CoeFun (Map A D) (fun _ => D.I → A.I) := ⟨Map.toFun⟩
def Map.id (A : World) : Map A A := ⟨fun x => x,fun _ => rfl,fun a => a,fun _ => le_rfl⟩
def Map.comp {A D E} (f : Map A D) (g : Map D E) : Map A E :=
  ⟨fun i => f (g i),fun i => (f.size _).trans (g.size i),fun h => f.ok (g.ok h),
    fun n => (f.cap n).trans (g.cap n)⟩

theorem extend {D : World} (f : D.I → A.I) (hsize : ∀ i, A.size (f i) = D.size i)
    (hok : ∀ i σ, D.ok i σ → A.ok (f i) σ)
    (hcap : ∀ n, A.cap.eval n ≤ D.cap.eval n) {u} (v : Calc A u) :
    Calc D (fun i => u (f i)) := by
  obtain ⟨b,hb⟩ := v.small
  refine ⟨⟨b,fun i => by rw [←hsize i];exact hb _⟩,?_⟩
  intro r hr
  obtain ⟨p,q,s,h⟩ := v.emit r (fun n => (hcap _).trans (hr n))
  refine ⟨p,q,s,fun i σ ok B a => ?_⟩
  rw [←hsize i] at a ⊢
  exact h _ σ (hok _ _ ok) _ a

theorem Map.lift {D : World} (m : Map A D) {f} (h : Calc A f) :
    Calc D (fun i => f (m i)) := extend m m.size (fun _ _ e => m.ok e) m.cap h

def World.sub (A : World) (P : A.I → Prop) : World where
  I := Subtype P
  size i := A.size i.val
  cap := A.cap
  pos := A.pos
  ok i σ := A.ok i.val σ
  len h := A.len h
  keep h k := A.keep h k

def restrict (A : World) (P : A.I → Prop) : Map A (A.sub P) :=
  ⟨fun i => i.val,fun _ => rfl,fun a => a,fun _ => le_rfl⟩

theorem valid_after {i : A.I} {σ τ : Store} {r} (h : A.ok i σ)
    (e : Same r σ τ) (hr : A.cap.eval (A.size i) ≤ r) : A.ok i τ :=
  A.keep h (fun _ a => e _ (a.trans_le hr))

end Note
