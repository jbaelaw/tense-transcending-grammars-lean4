import InvariantPrices.Presentation
import Note.Free
open Prices Prices.Exchange
open scoped Prices.Exchange
namespace Note.Pricing
noncomputable section
section
variable {G X : Type*} [Group G] [Zero X] [Add X] [MulAction G X] {R : Rel X}
variable (p : Presented G R)
theorem cost_eq (x y : X) :
    cost p.relation (p.tag x) (p.tag y) = sInf {c | R x y c} := rfl

theorem pullback (h : X → ℝ) : Compatible G R h ↔
    ∃! f : p.Space → ℝ, Value G p.relation f ∧ h = f ∘ p.tag := by
  constructor
  · intro v
    have eq : ∀ x y, p.setoid.r x y → h x = h y := by
      intro x y k
      change Equiv0 R x y at k
      linarith [v.2.2.2 x y 0 k.1,v.2.2.2 y x 0 k.2]
    let F : p.Space → ℝ := Quotient.lift h eq
    refine ⟨F,⟨⟨v.1,?_,?_,?_⟩,rfl⟩,?_⟩
    · intro a b
      obtain ⟨x,rfl⟩ := p.reps a
      obtain ⟨y,rfl⟩ := p.reps b
      exact v.2.1 x y
    · intro g a
      obtain ⟨x,rfl⟩ := p.reps a
      exact v.2.2.1 g x
    · intro a b c e
      obtain ⟨x,rfl⟩ := p.reps a
      obtain ⟨y,rfl⟩ := p.reps b
      exact v.2.2.2 x y c ((p.represented x y c).mp e)
    · intro f a
      funext b
      obtain ⟨x,rfl⟩ := p.reps b
      exact (congrFun a.2 x).symm
  · rintro ⟨f,⟨v,rfl⟩,_⟩
    exact ⟨v.zero,fun x y => v.plus (p.tag x) (p.tag y),fun g x => v.inv g (p.tag x),
       fun x y c h => v.pay ((p.represented x y c).mpr h)⟩
end
section
variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable {R : Rel A} {a b x y : A} {q r : ℝ}
def batch (s : List G) (x : A) := (s.map (· • x)).sum

theorem raw_elimination (l : Rules G R) (t : Extend G R a b q x y r) :
    ∃ s : List G, R (x+batch s b) (y+batch s a) (r - s.length*q) := by
  induction t with
  | old h => exact ⟨[],by simpa [batch] using h⟩
  | ask g => exact ⟨[g],by simpa [batch,add_comm] using l.refl (g • a + g • b)⟩
  | @beside x y r _ w ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s,by simpa [add_right_comm] using l.frame h w⟩
  | @chain x y z u v _ _ ih jh =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨t,k⟩ := jh
    have d := l.frame k (batch s a)
    rw [add_right_comm y] at d
    have f := l.trans (l.frame h (batch t b)) d
    refine ⟨s++t,?_⟩
    rw [List.length_append,Nat.cast_add,show u+v-((s.length:ℝ)+t.length)*q =
      (u-s.length*q)+(v-t.length*q) by ring]
    simpa only [batch,List.map_append,List.sum_append,add_assoc,add_comm,add_left_comm] using f

theorem catalytic (l : Rules G R) (s : List G)
    (h : R (x+batch s b) (y+batch s a) (r-s.length*q)) :
    Extend G R a b q (x+batch s a) (y+batch s a) r := by
  have p := l.extend a b q
  have all : Extend G R a b q (batch s a) (batch s b) (s.length*q) := by
    clear h
    induction s with
    | nil => simpa [batch] using p.refl 0
    | cons g s ih =>
      have k := ih
      simpa [batch,add_mul,add_comm] using p.pair (.ask g) k
  have r1 := p.frame all x
  rw [add_comm _ x,add_comm _ x] at r1
  simpa using p.trans r1 (.old h)
end
namespace Catalyst
open Note.Free
abbrev Pair := ℕ × ℕ
def e : Pair := (1,0)
def f : Pair := (0,1)
inductive Move : Rel Pair where
  | cat : Move (f+e) f (-1)
  | left : Move 0 e 1
  | right : Move 0 f 1
abbrev R := Generated Move

theorem rules : Rules Single R := by
  apply Generated.rules _ (fun h _ => h)
  rintro ⟨m,n⟩
  have mk (x : Pair) (h : Move 0 x 1) (k : ℕ) : ∃ c, R 0 (k • x) c := by
    induction k with
    | zero => exact ⟨0,by rw [zero_smul];exact .erase _⟩
    | succ k ih =>
      obtain ⟨c,t⟩ := ih
      exact ⟨_,by rw [succ_nsmul];simpa using t.add (Generated.step h)⟩
  obtain ⟨c,x⟩ := mk e .left m
  obtain ⟨d,y⟩ := mk f .right n
  have h : m • e + n • f = (m,n) := by ext <;> simp [e,f,smul_eq_mul]
  exact ⟨c+d,by rw [←h];simpa using x.add y⟩

theorem value : Value Single R (fun x => (x.1:ℝ)) := by
  refine ⟨rfl,by simp,fun _ _ => rfl,
    Generated.pay (fun x : Pair => (x.1:ℝ)) rfl (by simp) (fun x => Nat.cast_nonneg _) ?_⟩
  intro a b c h;cases h <;> norm_num [e,f]

def v (x : Pair) := (x.1:ℝ) - if x.2=0 ∧ x.1≠0 then 1 else 0

theorem pay {a b c} (h : R a b c) (z : Pair) : v (b+z) - v (a+z) ≤ c := by
  induction h generalizing z with
  | step h =>
    cases h <;> simp [v,e,f] <;> split_ifs <;> try linarith
    omega
  | erase a =>
    simp [v]
    split_ifs <;> try linarith [Nat.cast_nonneg (α:=ℝ) a.1]
    have k : 1 ≤ (a.1:ℝ) := by exact_mod_cast (show 1 ≤ a.1 by omega)
    linarith
  | frame _ x ih => simpa only [add_assoc] using ih (x+z)
  | trans _ _ i j => linarith [i z,j z]

theorem converse_fails :
    Safe R ∧ R (e+f) (0+f) (-1) ∧ cost R e 0 = 0 ∧ Extend Single R f f 0 = R ∧
    ¬Extend Single R f f 0 e 0 (-1) := by
  have eq : Extend Single R f f 0 = R := by
    funext a b c;apply propext
    refine ⟨?_,.old⟩
    intro p
    induction p with
    | old h => exact h
    | ask _ => exact rules.refl _
    | chain _ _ i j => exact rules.trans i j
    | beside _ w i => exact rules.frame i w
  have lb {r} (p : R e 0 r) : 0 ≤ r := by simpa [v,e] using pay p 0
  refine ⟨value.safe,by rw [add_comm e,zero_add];exact .step .cat,?_,eq,?_⟩
  · exact le_antisymm (rules.cost_le value.safe (rules.erase _))
      (le_csInf (show {r | R e 0 r}.Nonempty from rules.reachable _ _) (fun _ p => lb p))
  · rw [eq];intro p;linarith [lb p]
end Catalyst
end
end Note.Pricing
