module
public import Note.Threshold

@[expose] public section
noncomputable section
open Real
namespace Note.Threshold

theorem degree108 {r : ℝ} (p : 0 < r) (hr : -log r = 108) :
    0 < r ∧ r ≤ 1/100 ∧ 0 < r ^ ((21:ℝ)/5) ∧ r ^ ((21:ℝ)/5) ≤ r := by
  have a : 100 ≤ exp (-log r) := by rw [hr];linarith [add_one_le_exp 108]
  rw [exp_neg,exp_log p] at a
  have b := mul_le_mul_of_nonneg_right a p.le
  rw [inv_mul_cancel₀ p.ne'] at b
  have l : r ≤ 1/100 := by linarith
  exact ⟨p,l,by positivity,Real.rpow_le_self_of_le_one p.le (by linarith) (by norm_num)⟩

theorem upper_L {t : ℝ} (tp : 0 < t) (sm : t ≤ 1/1000000) :
    log (L t) ≤ -log t - 3.6 := by
  have a := floor_spec tp sm
  have h : 0 < (L t:ℝ) := by linarith [a.1]
  have l : 3.6 ≤ log 39 := by
    have k := log_le_sub_one_of_pos (show 0 < (32:ℝ)/39 by norm_num)
    rw [log_div (by norm_num) (by norm_num),show (32:ℝ) = 2^5 by norm_num,log_pow] at k
    norm_num at k
    linarith [log_two_gt_d9]
  have z : t * L t ≤ 1/39 := by have b := a.2.1;unfold α at b;linarith
  have e := log_le_log (mul_pos tp h) z
  rw [log_mul tp.ne' h.ne',log_div (by norm_num) (by norm_num),log_one] at e
  linarith

theorem ent_lower {d a : ℝ} (p : 0 < a) (le : a ≤ d) (h : d ≤ 1/10) :
    a*(0.9-log a) ≤ ent d := by
  have z := p.trans_le le
  have logd : log d ≤ -1 := by
    rw [log_le_iff_le_exp z,exp_neg]
    exact h.trans (by rw [←one_div];exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_three]))
  have l := log_le_sub_one_of_pos (div_pos z p)
  rw [log_div z.ne' p.ne'] at l
  have w := mul_le_mul_of_nonneg_left l p.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ p.ne'] at w
  have e := log_le_sub_one_of_pos (show 0 < 1-d by linarith)
  unfold ent
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ 1-d by linarith),
    mul_le_mul_of_nonneg_left logd (sub_nonneg.mpr le),
    mul_le_mul_of_nonneg_right (show 0.9 ≤ 1-d by linarith) z.le]

theorem negative_108 {r s : ℝ} (rp : 0 < r) (hr : -log r = 108)
    (sp : 0 < s) (rs : s ≤ r ^ ((21:ℝ)/5)) :
    2*t0 r*r*log (L (t0 r)) - 2*E r s (t0 r) - ent (dim r s (t0 r)) < 0 := by
  obtain ⟨_,r1,_,s1⟩ := degree108 rp hr
  obtain ⟨tp,ts⟩ := small rp hr.ge
  have gp : 0 ≤ γ (t0 r) := by unfold γ α;linarith
  have gu : γ (t0 r) ≤ 1 := by unfold γ α;linarith
  have a : t0 r*r ≤ dim r s (t0 r) := le_add_of_nonneg_left (mul_nonneg gp sp.le)
  have d : dim r s (t0 r) ≤ 1/10 := by
    unfold dim
    linarith [mul_le_of_le_one_left sp.le gu,mul_le_of_le_one_left rp.le (show t0 r ≤ 1 by linarith)]
  have h := ent_lower (mul_pos tp rp) a d
  have t : log (t0 r) = -(31/10)*108 := by
    rw [t0,log_rpow rp];linarith
  rw [log_mul tp.ne' rp.ne',t] at h
  have z := upper_L tp ts
  rw [t] at z
  have g : 0 ≤ γ (t0 r) * err s := by
    apply mul_nonneg gp
    rw [err,log_div (by norm_num) sp.ne']
    exact mul_nonneg sp.le (by linarith [log_le_log sp (show s ≤ 2 by linarith)])
  rw [E,show err r = r*(1+(log 2-log r)) by rw [err,log_div (by norm_num) rp.ne']]
  have k := mul_pos tp rp
  have c := mul_le_mul_of_nonneg_left z k.le
  have b := mul_le_mul_of_nonneg_right (show (69:ℝ)/100 ≤ log 2 by linarith [log_two_gt_d9]) k.le
  norm_num at h c
  linarith only [h,c,b,k,g,congrArg (fun y => y * (t0 r*r)) hr]

theorem witness_108 :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ -log r = 108 ∧ s = r ^ ((21:ℝ)/5) ∧
      2*t0 r*r*log (L (t0 r)) - 2*E r s (t0 r) - ent (dim r s (t0 r)) < 0 := by
  have h : -log (exp (-108)) = 108 := by rw [log_exp];ring
  exact ⟨_,_,exp_pos _,by positivity,h,rfl,negative_108 (exp_pos _) h (by positivity) le_rfl⟩

end Note.Threshold
