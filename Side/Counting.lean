import Side.Splice
import Side.Panels
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
open EtaVoyage.Observation
open scoped Classical
noncomputable section
namespace Side

/-- The number of disjoint diagonal entries distinguishable at all
    the cuts is polynomial for fixed program and fixed interval budget. -/
theorem counting {L : Signature} (P : Program L) (k : ℕ) :
    ∃ b : ℕ, ∀ {m : ℕ} {X : Type} [Fintype X] (u : X → Input L m),
      (∀ x, P.output (u x) = true) →
      (∀ x, ∃ D : Cut k m, D.Local (P.leastFixedPoint (u x)) ∧
        D.mix (u x) (u x) = u x ∧
        ∀ y, P.output (D.mix (u y) (u x)) = true → y = x) →
      Fintype.card X ≤ b * (m+1)^k := by
  obtain ⟨b,h⟩ := Cut.diagonal P k
  refine ⟨b * Fintype.card Zone ^ k,?_⟩
  intro m X _ u ok narrow
  choose D localT same distinguish using narrow
  choose tag transfer using fun d : Cut k m => h d u
  let code (x : X) := (tag (D x) x, (D x).code)
  have inj : Function.Injective code := by
    intro x y eq
    have a : D x = D y := Cut.code_inj (congrArg Prod.snd eq)
    have e : tag (D x) x = tag (D y) y := congrArg Prod.fst eq
    rw [a] at e
    exact distinguish y x (transfer _ x y e (same y) (ok y) (localT y))
  have bound := Fintype.card_le_of_injective code inj
  simpa [Fintype.card_option,mul_assoc] using bound

/-- Explicit arithmetic behind the length separation. -/
theorem square_small (j : ℕ) : (j+4)*(j+4) ≤ 2^(j+4) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+4=j+4+1 by omega,pow_succ]
    have w : 2*(j+4)+1 ≤ (j+4)*(j+4) := by
      have h := Nat.mul_le_mul_right (j+4) (show 3 ≤ j+4 by omega)
      omega
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem outgrow (a k : ℕ) : ∃ t : ℕ, 0 < t ∧ a * t^k < 2^t := by
  let u := a+k+4
  have hu : u*u ≤ 2^u := square_small (a+k)
  have h : a+u*k < 2^u := by
    have z : k+1 ≤ u := by unfold u;omega
    have b := Nat.mul_le_mul_left u z
    rw [Nat.mul_add,Nat.mul_one] at b
    have : a < u := by unfold u;omega
    omega
  refine ⟨2^u,by exact Nat.pow_pos (by decide),?_⟩
  rw [← pow_mul]
  calc
    _ ≤ (2:ℕ)^a * 2^(u*k) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=a)).le
    _ = 2^(a+u*k) := (pow_add ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) h
end Side
