module
public import Note.Threshold
@[expose] public section
noncomputable section
open Real
namespace Note.RankNumbers

theorem exp_two : (2.71828:ℝ)^2 ≤ exp 2 := by
  rw [show (2:ℝ)= ↑(2:ℕ)*1 by norm_num,exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _

theorem upper (n : ℕ) {x : ℝ} (a : 0 ≤ x) (m : ℕ) {b : ℝ} (p : 0 < b)
    (h : (2.718282:ℝ)^n < b * (∑ i ∈ Finset.range m,x^i / i.factorial)) :
    exp ((n:ℝ)-x) < b := by
  rw [exp_sub,div_lt_iff₀ (exp_pos _),←mul_one (n:ℝ),exp_nat_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _)
    (h.trans_le (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg a m) p.le))

theorem a : (7.44:ℝ) < exp (2.0074) := by
  rw [show (2.0074:ℝ)=2+0.0074 by norm_num,exp_add]
  have w := mul_le_mul exp_two (add_one_le_exp 0.0074) (by norm_num) (exp_pos _).le
  exact (show (7.44:ℝ) < 2.71828 ^ 2 * (0.0074+1) by norm_num).trans_le w

theorem b : exp 1.4444 < 4.24 := by
  rw [show (1.4444:ℝ)=(↑(2:ℕ):ℝ)-0.5556 by norm_num]
  exact upper _ (by norm_num) 8 (by norm_num) (by norm_num [Finset.sum_range_succ,Nat.factorial])

theorem c : exp 6.7796 < 880 := by
  rw [show (6.7796:ℝ)=(↑(7:ℕ):ℝ)-0.2204 by norm_num]
  exact upper _ (by norm_num) 6 (by norm_num) (by norm_num [Finset.sum_range_succ,Nat.factorial])

theorem e : exp (-6.25) < 0.002 := by
  rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _),show (6.25:ℝ)=(↑(6:ℕ):ℝ)*1+0.25 by norm_num,
    exp_add,exp_nat_mul]
  have w := mul_le_mul
    (pow_le_pow_left₀ (show (0:ℝ) ≤ 2.71828 by norm_num)
      (show (2.71828:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 6)
    (add_one_le_exp 0.25) (by norm_num) (by positivity)
  linarith

theorem bound :
    (0.94:ℝ) / (5/4) * ((exp 2.0074 - exp 1.4444)^2 / exp 6.7796 - exp (-6.25)) >
      0.00724 := by
  have p : (3.2:ℝ) < exp 2.0074-exp 1.4444 := by linarith [a,b]
  have k : (3.2:ℝ)^2/880 ≤ (exp 2.0074-exp 1.4444)^2 / exp 6.7796 := by
    rw [le_div_iff₀ (exp_pos _)]
    exact le_trans (by linarith [c]) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.2) p.le 2)
  linarith [e]

theorem linearized : (0.00724:ℝ)*(5/4) ≤
    0.94*(2*(1/275)*(exp 2.0074-exp 1.4444)-(1/275)^2*exp 6.7796-exp (-6.25)) := by
  linarith [a,b,c,e]

end Note.RankNumbers
end
end
