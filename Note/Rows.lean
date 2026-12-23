module
public import Note.Threshold
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
open Real
namespace Note.Threshold

def N (r : ℝ) := ⌈1/r⌉₊
def col (r : ℝ) := log ((N r:ℝ)+1) - (1-r)*log (N r)
def C (t : ℝ) := exp (t/α*log (L t))

theorem round_cost {r b : ℝ} (p : 0 < r) (hi : r ≤ b) :
    col r ≤ fee r b := by
  have h : 1/r ≤ (N r:ℝ) := Nat.le_ceil _
  have n := (one_div_pos.mpr p).trans_le h
  have l : 1/(N r:ℝ) ≤ r := by
    rw [div_le_iff₀ n,mul_comm]; exact (div_le_iff₀ p).mp h
  have u : log (N r) ≤ b-log r := by
    have a : (N r:ℝ)*r ≤ 1+r := by
      have j := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ 1/r by positivity)).le p.le
      rw [add_mul,div_mul_cancel₀ _ p.ne',one_mul] at j
      exact j
    have k := log_le_sub_one_of_pos (mul_pos n p)
    rw [log_mul n.ne' p.ne'] at k
    linarith
  have k := log_le_sub_one_of_pos (show 0 < ((N r:ℝ)+1)/(N r:ℝ) by positivity)
  rw [log_div (by positivity) n.ne',add_div,div_self n.ne'] at k
  unfold col fee
  linarith [mul_le_mul_of_nonneg_left u p.le]

theorem original_cost {r : ℝ} (p : 0 < r) (hi : r ≤ 1/10) : col r ≤ err r := by
  rw [err,log_div (by norm_num) p.ne']
  have k := round_cost p (show r ≤ log 2 by linarith [log_two_gt_d9])
  unfold fee at k;linarith

theorem scaleBounds {t : ℝ} (tp : 0 < t) (sm : t ≤ 1/1000000) :
    1 ≤ C t ∧ C t < 2 ∧ α*log (C t) = t*log (L t) := by
  have a := floor_spec tp sm
  have l := log_nonneg a.1
  have lp : 0 < (L t:ℝ) := by linarith [a.1]
  have u : t*log (L t) ≤ 1/50 := by
    by_cases b : log (L t) ≤ 100
    · nlinarith
    · have k := sum_le_exp_of_nonneg l 3
      rw [exp_log lp] at k
      norm_num [Finset.sum_range_succ,Nat.factorial] at k
      have c := a.2.1
      unfold α at c
      nlinarith [mul_le_mul_of_nonneg_left (show 10*log (L t) ≤ (L t:ℝ) by nlinarith) tp.le]
  unfold C α
  refine ⟨one_le_exp_iff.mpr (by positivity),?_,by rw [log_exp];ring⟩
  rw [← lt_log_iff_exp_lt (by norm_num)]
  linarith [log_two_gt_d9]

theorem tangent_log {x w : ℝ} (p : 0 < x) (q : 0 < w) :
    w*(log x-log w) ≤ x-w := by
  have a := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at a
  have b := mul_le_mul_of_nonneg_left a q.le
  rwa [show w*(x/w-1)=x-w by rw [mul_sub,mul_div_cancel₀ _ q.ne',mul_one]] at b

theorem average {a b x y w : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (xp : 0 < x) (yp : 0 < y) (wp : 0 < w) (h : a*x + b*y ≤ (a+b)*w) :
    a*log x + b*log y ≤ (a+b)*log w := by
  apply le_of_mul_le_mul_left _ wp
  linarith [mul_le_mul_of_nonneg_left (tangent_log xp wp) ap,
    mul_le_mul_of_nonneg_left (tangent_log yp wp) bp]

def rowA (t x y : ℝ) :=
  α*log (max 1 (C t*x+y/2)) + γ t*log (1+x+y) + t*log (1+x/(L t)+y)
def rowB (t x y : ℝ) :=
  α*log (1+y) + γ t*log (1+x+y) + t*log (1+(L t:ℝ)*x+y)

theorem boundA {t x y : ℝ} (tp : 0 < t) (sm : t ≤ 1/1000000) (xp : 0 ≤ x) (yp : 0 ≤ y) :
    rowA t x y ≤ log (1+x+y) := by
  obtain ⟨l,a,_⟩ := floor_spec tp sm
  obtain ⟨c,_,cl⟩ := scaleBounds tp sm
  have cp : 0 < C t := by linarith
  have lp : 0 < (L t:ℝ) := by linarith
  unfold rowA γ
  rcases le_total (C t*x+y/2) 1 with z|z
  · rw [max_eq_left z,log_one]
    have k : 1+x/L t+y ≤ 1+x+y := by linarith [div_le_self xp l]
    have v := log_le_log (by positivity) k
    unfold α;linarith [mul_le_mul_of_nonneg_left v tp.le,log_nonneg (by linarith : 1 ≤ 1+x+y)]
  · rw [max_eq_right z]
    have pos : 0 < C t*x+y/2 := by linarith
    have cost : α*((C t*x+y/2)/C t) + t*((1+x/(L t)+y)*L t) ≤ (α+t)*(1+x+y) := by
      rw [add_div,mul_div_cancel_left₀ _ cp.ne',add_mul,add_mul,div_mul_cancel₀ _ lp.ne']
      have u := div_le_self (show 0 ≤ y/2 by positivity) c
      have b := mul_le_mul_of_nonneg_right a yp
      unfold α at *
      linarith [mul_nonneg tp.le yp]
    have m := average (by unfold α;norm_num) tp.le (div_pos pos cp)
      (mul_pos (by positivity) lp) (by positivity) cost
    rw [log_div pos.ne' cp.ne',log_mul (by positivity) lp.ne'] at m
    linarith

theorem boundB {t x y : ℝ} (tp : 0 < t) (sm : t ≤ 1/1000000) (xp : 0 ≤ x) (yp : 0 ≤ y) :
    rowB t x y ≤ log (1+x+y) := by
  have a := (floor_spec tp sm).2.1
  have cost : α*(1+y)+t*(1+(L t:ℝ)*x+y) ≤ (α+t)*(1+x+y) := by
    have b := mul_le_mul_of_nonneg_right a xp
    unfold α at *
    linarith [mul_nonneg tp.le xp]
  have m := average (by unfold α;norm_num) tp.le (by positivity) (by positivity) (by positivity) cost
  unfold rowB γ
  linarith

theorem sharpened_108 {r s : ℝ} (rp : 0 < r) (sp : 0 < s) (h : 108 ≤ -log r)
    (ratio : s ≤ r ^ ((21:ℝ)/5)) (hd : dim r s (t0 r) < 1) :
    0 < 2*t0 r*r*log (L (t0 r)) - 2*(γ (t0 r)*col s + t0 r*col r) -
    ent (dim r s (t0 r)) := by
  have a : 100 ≤ exp (-log r) := by linarith [add_one_le_exp (-log r)]
  rw [exp_neg,exp_log rp] at a
  have b := mul_le_mul_of_nonneg_right a rp.le
  rw [inv_mul_cancel₀ rp.ne'] at b
  have r1 : r ≤ 0.1 := by linarith
  have s1 := ratio.trans (Real.rpow_le_self_of_le_one rp.le (by linarith) (by norm_num))
  obtain ⟨p,q⟩ := small rp h
  have x := coefficient (b:=0.1) rp sp h ratio hd (.inr le_rfl)
  unfold combined at x
  have y := mul_le_mul_of_nonneg_left (round_cost rp r1) p.le
  have z := mul_le_mul_of_nonneg_left (original_cost sp (by linarith))
    (show 0 ≤ γ (t0 r) by unfold γ α;linarith)
  linarith only [x,y,z]

end Note.Threshold
