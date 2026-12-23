module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Real
namespace Note.Threshold

def α : ℝ := 1/20
def γ (t : ℝ) := 1-α-t
def ρ (t : ℝ) := t/(α+t)
def L (t : ℝ) : ℕ := ⌊1/(2*ρ t)⌋₊
def t0 (r : ℝ) := r ^ ((31:ℝ)/10)
def err (r : ℝ) := r * (1+log (2/r))
def ent (d : ℝ) := -d*log d - (1-d)*log (1-d)
def E (r s t : ℝ) := γ t * err s + t * err r
def dim (r s t : ℝ) := γ t*s+t*r

theorem e108 : 47000 < exp (108/10) := by
  have a : (2.718:ℝ)^10 ≤ exp 1 ^ 10 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have b := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.8 by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  rw [show (108:ℝ)/10 = 10*1+0.8 by norm_num,exp_add,
    show (10:ℝ)*1 = (↑(10:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul a (show (2.2:ℝ) ≤ exp 0.8 by linarith)
    (by norm_num) (by positivity))

theorem e369 : 40.001 < exp 3.690 := by
  have b := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.224 by norm_num) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  have a : 5 * log 2 + 0.224 ≤ 3.690 := by linarith [log_two_lt_d9]
  refine lt_of_lt_of_le ?_ (exp_le_exp.mpr a)
  rw [exp_add,show (5:ℝ)*log 2 = ↑(5:ℕ)*log 2 by norm_num,Real.exp_nat_mul,exp_log (by norm_num)]
  linarith

theorem tangent {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    x*(1-log x) ≤ y - x*log y := by
  have h := log_le_sub_one_of_pos (div_pos q p)
  rw [log_div q.ne' p.ne'] at h
  have w := mul_le_mul_of_nonneg_left h p.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ p.ne'] at w
  linarith

theorem entropy {x y : ℝ} (h : 0 < x) (k : x < 1) (p : 0 < y) :
    ent x ≤ y - x*log y := by
  have z := tangent (sub_pos.mpr k) zero_lt_one
  rw [log_one] at z
  unfold ent;linarith [tangent h p]

theorem err_bound {x y : ℝ} (p : 0 < x) (le : x ≤ y) (q : y ≤ 1) :
    err x ≤ y*(1+log 2-log y) := by
  have a := p.trans_le le
  have b := mul_le_mul_of_nonneg_right le (sub_nonneg.mpr
    (log_le_log a (by linarith : y ≤ 2)))
  rw [err,log_div (by norm_num) p.ne']
  linarith [tangent p a]

theorem small {r : ℝ} (p : 0 < r) (h : 108 ≤ -log r) :
    0 < t0 r ∧ t0 r ≤ 1/1000000 := by
  have a := e108.trans_le (exp_le_exp.mpr (show 108/10 ≤ -log r/10 by linarith))
  have b : (1000000:ℝ) ≤ exp (-(log r * (31/10))) := by
    calc
      _ ≤ (47000:ℝ)^2 := by norm_num
      _ ≤ exp (-log r/10)^2 := pow_le_pow_left₀ (by norm_num) a.le _
      _ = exp ((↑(2:ℕ):ℝ)*(-log r/10)) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by norm_num;linarith)
  rw [exp_neg] at b
  rw [t0,Real.rpow_def_of_pos p]
  constructor
  · positivity
  · rw [le_div_iff₀ (by norm_num),mul_comm]
    have c := mul_le_mul_of_nonneg_right b (exp_pos (log r * (31/10))).le
    rwa [inv_mul_cancel₀ (exp_pos _).ne'] at c

theorem floor_spec {t : ℝ} (p : 0 < t) (k : t ≤ 1/1000000) :
    1 ≤ (L t : ℝ) ∧ t * L t ≤ (α+t)/2 ∧ -log t - 3.690 ≤ log (L t) := by
  have a : 1/(2*ρ t) = (α+t)/(2*t) := by unfold ρ α;field_simp
  have low := Nat.lt_floor_add_one (1/(2*ρ t))
  have hi := Nat.floor_le (show 0 ≤ 1/(2*ρ t) by unfold ρ α;positivity)
  change (L t:ℝ) ≤ _ at hi
  change _ < (L t:ℝ)+1 at low
  rw [a,div_lt_iff₀ (by positivity)] at low
  rw [a,le_div_iff₀ (by positivity)] at hi
  unfold α at *
  have b : 1 ≤ (L t:ℝ) := by nlinarith
  refine ⟨b,by linarith,?_⟩
  rw [←exp_le_exp,exp_sub,exp_neg,exp_log (by linarith : 0 < (L t:ℝ)),
      exp_log p,inv_eq_one_div,div_right_comm,div_le_iff₀ p]
  exact le_trans (one_div_le_one_div_of_le (by norm_num) e369.le)
    (by rw [div_le_iff₀ (by norm_num)];linarith)

def fee (r b : ℝ) := r*(1+b-log r)
def combined (r s t b : ℝ) := γ t * err s + t * fee r b

theorem coefficient {r s b : ℝ} (rp : 0 < r) (sp : 0 < s) (h : 108 ≤ -log r)
    (ratio : s ≤ r ^ ((21:ℝ)/5)) (hd : dim r s (t0 r) < 1)
    (regime : (118 ≤ -log r ∧ b ≤ 0.6932) ∨ b ≤ 0.1) :
    0 < 2*t0 r*r*log (L (t0 r)) - 2*combined r s (t0 r) b - ent (dim r s (t0 r)) := by
  let t := t0 r
  let u := r ^ ((21:ℝ)/5)
  let x := -log r
  obtain ⟨tp,smallt⟩ := small rp h
  have gp : 0 ≤ γ t := by unfold γ α t;linarith
  have gu : γ t ≤ 1 := by unfold γ α t;linarith
  have ux : log u = -4.2*x := by unfold u x;rw [Real.log_rpow rp];ring
  have tx : log t = -3.1*x := by unfold t t0 x;rw [Real.log_rpow rp];ring
  have up : 0 < u := sp.trans_le ratio
  have u1 : u ≤ 1 := (log_nonpos_iff up.le).mp (by rw [ux];change 108 ≤ x at h;linarith)
  have xr : log r = -x := by simp [x]
  have z : log (t*r) = -4.1*x := by rw [log_mul tp.ne' rp.ne',tx,xr];ring
  have cu : 47000*u ≤ t*r := by
    have b := e108.trans_le (exp_le_exp.mpr (show 108/10 ≤ x/10 by unfold x;linarith))
    apply le_trans (mul_le_mul_of_nonneg_right b.le up.le)
    apply le_of_eq
    apply (Real.log_injOn_pos (show 0 < exp (x/10) * u by positivity) (show 0 < t*r from mul_pos tp rp))
    rw [log_mul (by positivity) up.ne',log_exp,ux,z];ring
  have hx : 108 ≤ x := h
  have bs := err_bound sp ratio u1
  rw [ux] at bs
  have e : γ t*err s ≤ u*(1+log 2+4.2*x) := by
    apply le_trans (mul_le_mul_of_nonneg_right gu (by
      rw [err,log_div (by norm_num) sp.ne']
      exact mul_nonneg sp.le (by linarith [log_le_log sp (show s ≤ 2 by linarith)])))
    linarith
  have dt : 0 < dim r s t := add_pos_of_nonneg_of_pos (mul_nonneg gp sp.le) (mul_pos tp rp)
  have d := entropy dt hd (show 0 < t*r from mul_pos tp rp)
  rw [z] at d
  have byu : dim r s t ≤ u+t*r := by
    unfold dim;gcongr;exact (mul_le_of_le_one_left sp.le gu).trans ratio
  have k := (floor_spec tp smallt).2.2
  change -log t - _ ≤ log (L t) at k
  rw [tx] at k
  have er : fee r b = r*(1+b+x) := by rw [fee,xr];ring
  change 0 < 2*t*r*log (L t) - 2*combined r s t b - ent (dim r s t)
  rw [combined,er]
  have p : 0 < t*r := mul_pos tp rp
  have a1 := mul_le_mul_of_nonneg_left k p.le
  have a2 := mul_le_mul_of_nonneg_left byu (show 0 ≤ x by linarith)
  have a3 := mul_le_mul_of_nonneg_right (show log 2 ≤ 0.6932 by linarith [log_two_lt_d9]) up.le
  have a5 := mul_le_mul_of_nonneg_right cu (show 0 ≤ x by linarith)
  have a6 := mul_le_mul_of_nonneg_right hx p.le
  norm_num at a1 a2 a3 d e
  have δ : 0 < (x/10-1038/100-2*b)*(t*r) - (33864/10000+(25/2)*x)*u := by
    rcases regime with ⟨xl,bh⟩|bh
    · have ax := mul_le_mul_of_nonneg_right (show 118 ≤ x from xl) p.le
      have ab := mul_le_mul_of_nonneg_right (show b ≤ 1733/2500 by linarith) p.le
      linarith only [cu,p,a5,ax,ab]
    · have ab := mul_le_mul_of_nonneg_right (show b ≤ 1/10 by linarith) p.le
      linarith only [cu,p,a5,a6,ab]
  apply lt_of_lt_of_le δ
  linear_combination 2*a1 + (41/10)*a2 + 2*a3 + d + 2*e

theorem original_118 {r s : ℝ} (rp : 0 < r) (sp : 0 < s) (h : 118 ≤ -log r)
    (ratio : s ≤ r ^ ((21:ℝ)/5)) (hd : dim r s (t0 r) < 1) :
    0 < 2*t0 r*r*log (L (t0 r)) - 2*E r s (t0 r) - ent (dim r s (t0 r)) := by
  have a := coefficient (b:=log 2) rp sp (by linarith) ratio hd
    (.inl ⟨h,by linarith [log_two_lt_d9]⟩)
  rw [E,show err r = fee r (log 2) by rw [err,fee,log_div (by norm_num) rp.ne'];ring]
  exact a

end Note.Threshold
