module
public import Note.Threshold
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Order.Monotone

@[expose] public section
noncomputable section
open Set Real
namespace Note.Tail
def c : ℝ := 12/25
def g : ℝ := 25/12

theorem good_start {p : ℝ → ℝ} (dec : Antitone p) (B : ℝ) :
    ∃ z > B, ∀ n : ℕ, ContinuousAt p (z*g^n) := by
  let bad (n : ℕ) := {z | ¬ContinuousAt p (z*g^n)}
  have small : (⋃ n, bad n).Countable := by
    apply Set.countable_iUnion
    intro n
    exact dec.countable_not_continuousAt.preimage
      (mul_left_injective₀ (by unfold g;positivity : g^n ≠ 0))
  obtain ⟨z,a,h⟩ := (small.dense_compl ℝ).exists_mem_open (U:=Set.Ioi B) isOpen_Ioi nonempty_Ioi
  refine ⟨z,h,fun n => ?_⟩
  by_contra w
  exact a (Set.mem_iUnion.mpr ⟨n,w⟩)

theorem choose_level {p : ℝ → ℝ} (dec : Antitone p)
    (pos : ∀ a > 0, 0 < p a) (tail : ∀ a > 0, p a ≤ exp (1-a^2/24)) (B : ℝ) :
    ∃ a > B, 0 < a ∧ ContinuousAt p a ∧ ContinuousAt p (a/c) ∧
      108 ≤ -log (p a) ∧ p (a/c) ≤ p a ^ ((21:ℝ)/5) := by
  obtain ⟨z,h,ok⟩ := good_start dec (max B 60)
  obtain ⟨bz,zp⟩ := max_lt_iff.mp h
  let a (n : ℕ) := z*g^n
  have g1 : 1 < g := by norm_num [g]
  have lo (n) : z ≤ a n := le_mul_of_one_le_right (by linarith) (one_le_pow₀ g1.le)
  have ap (n) : 0 < a n := by linarith [lo n]
  have bound (n) : (a n)^2 /24 - 1 ≤ -log (p (a n)) := by
    have t := log_le_log (pos _ (ap n)) (tail _ (ap n));rw [log_exp] at t;linarith
  have next (n) : a n / c = a (n+1) := by unfold a c g;rw [pow_succ];ring
  by_contra! bad
  have recurrence (n) : -log (p (a (n+1))) ≤ 21/5 * (-log (p (a n))) := by
    have ell : 108 ≤ -log (p (a n)) := by nlinarith [lo n,bound n]
    have v := bad (a n) (bz.trans_le (lo n)) (ap n) (ok n) (by rw [next];exact ok _) ell
    rw [next] at v
    have w := log_le_log (by have := pos _ (ap n);positivity) v.le
    rw [log_rpow (pos _ (ap n))] at w;linarith
  have ub (n : ℕ) : -log (p (a n)) ≤ (21/5)^n * (-log (p (a 0))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact (recurrence n).trans (by rw [pow_succ',mul_assoc];gcongr)
  obtain ⟨n,k⟩ := pow_unbounded_of_one_lt (-log (p (a 0)))
    (show 1 < g^2/(21/5) by norm_num [g])
  rw [div_pow,lt_div_iff₀ (by positivity),mul_comm] at k
  have high := lt_of_le_of_lt (ub n) k
  have h2 := bound n
  rw [show a n ^ 2 = z^2 * (g^2)^n by unfold a;rw [mul_pow,←pow_mul,Nat.mul_comm,pow_mul]] at h2
  have w : 1 ≤ (g^2)^n := one_le_pow₀ (one_le_pow₀ g1.le)
  nlinarith [mul_le_mul_of_nonneg_right (show 100 ≤ z^2 by nlinarith) (by linarith : 0 ≤ (g^2)^n)]

end Note.Tail
