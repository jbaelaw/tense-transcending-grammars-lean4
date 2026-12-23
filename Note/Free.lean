import InvariantPrices.Exchange
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Linarith

open Prices
namespace Note.Free
noncomputable section
variable {A : Type*} [AddCommMonoid A]

inductive Generated (P : Rel A) : Rel A
  | step {x y c} : P x y c → Generated P x y c
  | erase (a) : Generated P a 0 0
  | frame {x y c} : Generated P x y c → (z : A) → Generated P (x+z) (y+z) c
  | trans {x y z c d} : Generated P x y c → Generated P y z d → Generated P x z (c+d)

variable {P : Rel A}
theorem Generated.add {a b c d : A} {e f : ℝ}
    (p : Generated P a b e) (q : Generated P c d f) : Generated P (a+c) (b+d) (e+f) :=
  .trans (.frame p c) (by rw [add_comm b c,add_comm b d]; exact .frame q b)

theorem Generated.pay (v : A → ℝ) (h0 : v 0 = 0) (add : ∀ a b, v (a+b) = v a + v b)
    (lower : ∀ a, 0 ≤ v a) (ok : ∀ {a b c}, P a b c → v b - v a ≤ c)
    {a b c} (p : Generated P a b c) : v b - v a ≤ c := by
  induction p with
  | step h => exact ok h
  | erase x => simpa [h0] using lower x
  | frame _ z ih => rw [add,add];linarith
  | trans _ _ h k => linarith

variable {G : Type*} [Group G] [DistribMulAction G A]
theorem Generated.rules (build : ∀ a, ∃ c, Generated P 0 a c)
    (act : ∀ {a b c}, P a b c → ∀ g : G, P (g • a) (g • b) c) :
    Rules G (Generated P) where
  trans := .trans
  frame := .frame
  erase := .erase
  build := build
  act := by
    intro a b c h g
    induction h with
    | step h => exact .step (act h g)
    | erase x => rw [smul_zero]; exact .erase _
    | frame _ z ih => rw [smul_add,smul_add];exact .frame ih _
    | trans _ _ h k => exact .trans h k

variable {X : Type*}
abbrev Bag (X : Type*) := Multiset X
def gen (i : X) : Bag X := {i}
def total (w : X → ℝ) (a : Bag X) := (a.map w).sum

@[simp] theorem total_gen (w : X → ℝ) (x : X) : total w (gen x) = w x := by simp [total,gen]
@[simp] theorem total_zero (w : X → ℝ) : total w 0 = 0 := by simp [total]
@[simp] theorem total_add (w : X → ℝ) (a b : Bag X) :
    total w (a+b) = total w a + total w b := by simp [total]

theorem total_nonneg {w : X → ℝ} (z : ∀ x, 0 ≤ w x) (a : Bag X) : 0 ≤ total w a := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    change 0 ≤ total w (gen x + a)
    rw [total_add,total_gen];exact add_nonneg (z _) ih

theorem total_unique {v : Bag X → ℝ} (h0 : v 0 = 0)
    (add : ∀ a b, v (a+b) = v a + v b) :
    v = total (fun i => v (gen i)) := by
  funext a
  induction a using Multiset.induction_on with
  | empty => simp [h0]
  | cons x a ih =>
    change v (gen x+a) = total _ (gen x+a)
    rw [add,ih,total_add,total_gen]

theorem bag_build {P : Rel (Bag X)} (make : ∀ i, P 0 (gen i) 1)
    (a : Bag X) : ∃ c, Generated P 0 a c := by
  induction a using Multiset.induction_on with
  | empty => exact ⟨0,.erase 0⟩
  | cons x a ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨1+c,by simpa [gen] using (Generated.step (make x)).add h⟩
end
end Note.Free
