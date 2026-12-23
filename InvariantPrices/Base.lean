module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Zorn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A price is a real label on a transition. No cancellation of objects is assumed.
In particular this is not restricted to submonoids of abelian groups. -/
noncomputable section
namespace Prices
open scoped Classical

abbrev Rel (A : Type*) := A → A → ℝ → Prop

variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]

/-- A finite subgroup, represented by its carrier. -/
structure Block (s : Finset G) : Prop where
  unit : 1 ∈ s
  mul : ∀ g ∈ s, ∀ h ∈ s, g * h ∈ s
  inv : ∀ g ∈ s, g⁻¹ ∈ s

def LF (G : Type*) [Group G] : Prop :=
  ∀ t : Finset G, ∃ s : Finset G, Block s ∧ t ⊆ s

def orb (s : Finset G) (a : A) : A := ∑ g ∈ s, g • a

theorem Block.positive {s : Finset G} (h : Block s) : (0:ℝ) < s.card :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,h.unit⟩)

theorem Block.reindex {s : Finset G} (h : Block s) (g : G) (hg : g ∈ s) (a : A) :
    orb s (g • a) = orb s a := by
  unfold orb
  refine Finset.sum_nbij' (fun b => b*g) (fun b => b*g⁻¹)
    (fun b hb => h.mul _ hb _ hg) (fun b hb => h.mul _ hb _ (h.inv g hg)) ?_ ?_ ?_
  · intro b _; simp
  · intro b _; simp
  · intro b _; exact (mul_smul b g a).symm

theorem orb_add (s : Finset G) (a b : A) :
    orb s (a+b) = orb s a + orb s b := by
  simp only [orb, smul_add, Finset.sum_add_distrib]

/-- The actual transition hypotheses, with background objects and free erasure. -/
structure Rules (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A) : Prop where
  trans : ∀ {a b d c e}, R a b c → R b d e → R a d (c+e)
  frame : ∀ {a b c}, R a b c → ∀ d, R (a+d) (b+d) c
  act : ∀ {a b c}, R a b c → ∀ g : G, R (g • a) (g • b) c
  build : ∀ a, ∃ c, R 0 a c
  erase : ∀ a, R a 0 0

def Safe (R : Rel A) : Prop := ∀ {c : ℝ}, R 0 0 c → 0 ≤ c

structure Value (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A) (f : A → ℝ) : Prop where
  zero : f 0 = 0
  plus : ∀ a b, f (a+b) = f a + f b
  inv : ∀ (g : G) a, f (g • a) = f a
  pay : ∀ {a b c}, R a b c → f b - f a ≤ c

variable {R S : Rel A} {a b d e : A} {c p : ℝ} {f : A → ℝ}

theorem Value.safe (h : Value G R f) : Safe R := by
  intro z w
  simpa using h.pay w

theorem Value.restrict (h : Value G S f) (incl : R ≤ S) : Value G R f :=
  ⟨h.zero,h.plus,h.inv,fun {_ _ _} r => h.pay (incl _ _ _ r)⟩

theorem Value.nonneg (h : Value G R f) (l : Rules G R) (a : A) : 0 ≤ f a := by
  have s := h.pay (l.erase a)
  rw [h.zero] at s
  linarith

theorem Rules.refl (l : Rules G R) (a : A) : R a a 0 := by
  simpa only [zero_add] using l.frame (l.erase 0) a

theorem Rules.pair (l : Rules G R) (u : R a b c) (v : R d e p) :
    R (a+d) (b+e) (c+p) := by
  have m := l.frame v b
  rw [add_comm d b,add_comm e b] at m
  exact l.trans (l.frame u d) m

theorem Rules.copies (l : Rules G R) (u : R a b c) (n : ℕ) :
    R (n • a) (n • b) (n*c) := by
  induction n with
  | zero => simpa using l.erase 0
  | succ n ih =>
    simpa only [succ_nsmul, Nat.cast_succ, add_mul, one_mul] using l.pair ih u

theorem Rules.sum (l : Rules G R) (u : R a b c) (s : Finset G) :
    R (orb s a) (orb s b) (s.card*c) := by
  induction s using Finset.induction_on with
  | empty => simpa [orb] using l.erase 0
  | @insert g s hg ih =>
    simpa [orb, hg, add_mul, add_comm c] using l.pair (l.act u g) ih

theorem Rules.loop (l : Rules G R) (safe : Safe R) (u : R a a c) : 0 ≤ c := by
  by_contra! neg
  obtain ⟨d,hd⟩ := l.build a
  obtain ⟨n,hn⟩ := exists_nat_gt (d / (-c))
  have bad := (div_lt_iff₀ (neg_pos.mpr neg)).mp hn
  have it (k : ℕ) : R a a (k*c) := by
    induction k with
    | zero => simpa using l.refl a
    | succ k ih => simpa only [Nat.cast_succ, add_mul, one_mul] using l.trans ih u
  have z := safe (l.trans (l.trans hd (it n)) (l.erase a))
  linarith

/-- Adjoin just one inequality, with every translate and background.
The inductive relation contains only finite derivations. -/
inductive Extend (G : Type*) [Group G] [DistribMulAction G A]
    (R : Rel A) (a b : A) (q : ℝ) : Rel A
  | old {x y r} : R x y r → Extend G R a b q x y r
  | ask (g : G) : Extend G R a b q (g • a) (g • b) q
  | chain {x y z r t} : Extend G R a b q x y r → Extend G R a b q y z t →
      Extend G R a b q x z (r+t)
  | beside {x y r} : Extend G R a b q x y r → (w : A) →
      Extend G R a b q (x+w) (y+w) r

variable {x y : A} {q r : ℝ}

theorem Extend.move (l : Rules G R) (w : Extend G R a b q x y r) (g : G) :
    Extend G R a b q (g • x) (g • y) r := by
  induction w with
  | old u => exact .old (l.act u g)
  | ask h => simpa only [mul_smul] using Extend.ask (R:=R) (q:=q) (a:=a) (b:=b) (g*h)
  | chain _ _ ih jh => exact .chain ih jh
  | beside _ z ih => simpa only [smul_add] using Extend.beside ih (g • z)

theorem Rules.extend (l : Rules G R) (a b : A) (q : ℝ) : Rules G (Extend G R a b q) where
  trans := .chain
  frame := .beside
  act := fun h g => Extend.move l h g
  build x := by obtain ⟨c,h⟩ := l.build x; exact ⟨c,.old h⟩
  erase x := .old (l.erase x)

theorem Extend.contains (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A)
    (a b : A) (q : ℝ) : R ≤ Extend G R a b q :=
  fun _ _ _ h => .old h

theorem Extend.single (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A)
    (a b : A) (q : ℝ) : Extend G R a b q a b q := by
  simpa only [one_smul] using Extend.ask (R:=R) (q:=q) (a:=a) (b:=b) (1:G)

theorem Extend.least (l : Rules G S) (sub : R ≤ S) (u : S a b q)
    (v : Extend G R a b q x y r) : S x y r := by
  induction v with
  | old h => exact sub _ _ _ h
  | ask g => exact l.act u g
  | chain _ _ i j => exact l.trans i j
  | beside _ w i => exact l.frame i w

theorem Value.extend (h : Value G R f) (v : f b - f a ≤ q) :
    Value G (Extend G R a b q) f := by
  refine ⟨h.zero,h.plus,h.inv,?_⟩
  intro x y c t
  induction t with
  | old z => exact h.pay z
  | ask g => simpa only [h.inv] using v
  | chain _ _ h1 h2 => linarith
  | beside _ _ h1 => rw [h.plus,h.plus]; linarith

end Prices
