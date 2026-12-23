import Note.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real
namespace Note.Threshold

def rawLower (r s : ℝ) :=
  2*t0 r*r*log (L (t0 r)) - 2*E r s (t0 r) - ent (dim r s (t0 r))

/- Quantitative, uniform version of the original little-o assertion.
The O(1) constant is deliberately loose. This lemma does not assert that
the sign changes at 108. -/
set_option maxHeartbeats 1400000 in
theorem uniform_remainder {r s : ℝ} (rp : 0 < r) (sp : 0 < s) (h : 108 ≤ -log r)
    (ratio : s ≤ r ^ ((21:ℝ)/5)) :
    |rawLower r s - (1/10)* (t0 r * r) * (-log r)| ≤ 160 * (t0 r * r) := by
  let x := -log r
  let t := t0 r
  let u := r ^ ((21:ℝ)/5)
  let w := t * r
  let d := dim r s t
  have hx : 108 ≤ x := h
  have xp : 0 < x := by linarith
  obtain ⟨tp,ts⟩ := small rp h
  have wp : 0 < w := mul_pos tp rp
  have gp : 0 ≤ γ t := by unfold γ α t;linarith
  have gu : γ t ≤ 1 := by unfold γ α t;linarith
  have ux : log u = -4.2*x := by unfold u x;rw [Real.log_rpow rp];ring
  have tx : log t = -3.1*x := by unfold t t0 x;rw [Real.log_rpow rp];ring
  have up : 0 < u := sp.trans_le ratio
  have u1 : u ≤ 1 := (log_nonpos_iff up.le).mp (by rw [ux];linarith)
  have xr : log r = -x := by simp [x]
  have wx : log w = -4.1*x := by unfold w;rw [log_mul tp.ne' rp.ne',tx,xr];ring
  have times : exp (x/10)*u = w := by
    apply Real.log_injOn_pos (show 0 < exp (x/10)*u by positivity) wp
    change log (exp (x/10)*u) = log w
    rw [log_mul (exp_pos _).ne' up.ne',log_exp,ux,wx];ring
  have uxw : u*x ≤ 10*w := by
    have hb := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/10)) up.le
    rw [times] at hb
    linarith
  have uw : u ≤ w := by nlinarith only [hx,up,uxw,wp]
  have s1 : s ≤ 1 := ratio.trans u1
  have e0 : 0 ≤ err s := mul_nonneg sp.le (by
    have v := log_nonneg (show 1 ≤ 2/s by rw [le_div_iff₀ sp];linarith)
    linarith)
  have smallE : γ t * err s ≤ 44*w := by
    have b := err_bound sp ratio u1
    rw [ux] at b
    have g : γ t * err s ≤ err s := mul_le_of_le_one_left e0 gu
    linarith only [g,b,uw,uxw,mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) up.le]
  have es : E r s t = γ t * err s + w*(1+log 2 + x) := by
    unfold E w
    rw [show err r = r*(1+log 2+x) by unfold err;rw [log_div (by norm_num) rp.ne',xr];ring];ring
  have lowerE : w*x ≤ E r s t := by
    rw [es]
    linarith only [mul_nonneg gp e0, wp, mul_nonneg wp.le (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  have upperE : E r s t ≤ w*x + 46*w := by
    rw [es]
    linarith only [smallE,mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) wp.le]
  have dw : w ≤ d := le_add_of_nonneg_left (mul_nonneg gp sp.le)
  have du : d ≤ w+u := by
    unfold d dim w
    linarith only [(mul_le_of_le_one_left sp.le gu).trans ratio]
  have dp := wp.trans_le dw
  have d2 : d ≤ 2*w := by linarith
  have dl : log d ≤ 1 - 4.1*x := by
    have a := log_le_log dp d2
    rw [log_mul (by norm_num) wp.ne',wx] at a
    linarith [log_two_lt_d9]
  have d1 : d < 1 := (log_neg_iff dp).mp (by linarith)
  have en1 : ent d ≤ 4.1*w*x + 42*w := by
    have e := entropy dp d1 wp
    rw [wx] at e
    linarith only [e,mul_le_mul_of_nonneg_right du xp.le,uxw]
  have en0 : 4.1*w*x - w ≤ ent d := by
    have y := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr d1.le)
      (log_nonpos (sub_nonneg.mpr d1.le) (by linarith : 1-d ≤ 1))
    have k := mul_le_mul_of_nonneg_left dl dp.le
    have q := mul_le_mul_of_nonneg_right dw (show 0 ≤ 4.1*x-1 by linarith)
    unfold ent
    linarith only [y,k,q]
  obtain ⟨lp,b,z⟩ := floor_spec tp ts
  have top : log (L t) ≤ 3.1*x := by
    have c : t*(L t:ℝ) ≤ 1 := b.trans (by unfold α;linarith)
    have a := log_nonpos (mul_pos tp (by linarith : 0 < (L t:ℝ))).le c
    rw [log_mul tp.ne' (by linarith : (L t:ℝ) ≠ 0),tx] at a
    linarith
  change -log t - 3.690 ≤ log (L t) at z
  rw [tx] at z
  change |2*t*r*log (L t)-2*E r s t-ent d - 1/10*w*x| ≤ 160*w
  rw [show 2*t*r = 2*w by unfold w;ring]
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left z wp.le, upperE,en1,wp]
  · linarith only [mul_le_mul_of_nonneg_left top wp.le, lowerE,en0,wp]

theorem leading_coefficient {ε : ℝ} (p : 0 < ε) :
    ∃ B : ℝ, ∀ r s : ℝ, 0 < r → 0 < s → s ≤ r ^ ((21:ℝ)/5) → B < -log r →
      |rawLower r s / (t0 r*r*(-log r)) - 1/10| < ε := by
  refine ⟨max 108 (160/ε),?_⟩
  intro r s rp sp ratio cut
  have h := (max_lt_iff.mp cut).1
  have g := (div_lt_iff₀ p).mp (max_lt_iff.mp cut).2
  have wx := mul_pos (small rp h.le).1 rp
  have mx := mul_pos wx (show 0 < -log r by linarith)
  rw [div_sub' mx.ne', abs_div, abs_of_pos mx, div_lt_iff₀ mx]
  have e := uniform_remainder rp sp h.le ratio
  rw [show t0 r*r*(-log r)*(1/10) = 1/10*(t0 r*r)*(-log r) by ring]
  exact e.trans_lt (by linarith only [mul_lt_mul_of_pos_left g wx])
end Note.Threshold
end
