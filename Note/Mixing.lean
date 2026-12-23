module
public import Note.Rows
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace Note.Threshold
def Amax (r s t : ℝ) := (1-dim r s t)*log 2 - t*r*log (L t) + γ t*col s + t*col r
def Bmax (r s t : ℝ) := dim r s t * log (L t) - t*r*log (L t) + γ t*col s + t*col r

variable {I : Type} [Fintype I]
def cap (x y : I → ℝ) := ∑ i, log (1+x i+y i)

def componentA (r s t n k : ℝ) (x y : I → ℝ) (d₀ d₁ d₂ : ℝ) :=
  d₀ ≤ n*log (2/C t)+k*log 2+∑ i, log (max 1 (C t*x i+y i/2)) ∧
  d₁ ≤ n*((1-s)*log 2+col s)+k*log 2+cap x y ∧
  d₂ ≤ n*((1-r)*log (2*L t)+col r)+k*log 2+∑ i, log (1+x i/L t+y i)

def componentB (r s t n k : ℝ) (x y : I → ℝ) (d₀ d₁ d₂ : ℝ) :=
  d₀ ≤ k*log 2+∑ i, log (1+y i) ∧
  d₁ ≤ n*(s*log (L t)+col s)+k*log 2+cap x y ∧
  d₂ ≤ n*col r+k*log 2+∑ i, log (1+(L t:ℝ)*x i+y i)

variable {r s t n k d₀ d₁ d₂ : ℝ} {x y : I → ℝ}

theorem joinA (tp : 0 < t) (sm : t ≤ 1/1000000) (xp : ∀ i, 0 ≤ x i) (yp : ∀ i, 0 ≤ y i)
    (h : componentA r s t n k x y d₀ d₁ d₂) :
    α*d₀+γ t*d₁+t*d₂ ≤ n*Amax r s t+k*log 2+cap x y := by
  obtain ⟨p,q,z⟩ := h
  have u : 0 < C t := by unfold C;positivity
  have l : 0 < (L t:ℝ) := by linarith [(floor_spec tp sm).1]
  rw [log_div (by norm_num) u.ne'] at p
  rw [log_mul (by norm_num) l.ne'] at z
  have a := mul_le_mul_of_nonneg_left p (show 0 ≤ α by unfold α;norm_num)
  have b := mul_le_mul_of_nonneg_left q (show 0 ≤ γ t by unfold γ α;linarith)
  have c := mul_le_mul_of_nonneg_left z tp.le
  have h : ∑ i,rowA t (x i) (y i) ≤ cap x y :=
    sum_le_sum fun i _ => boundA tp sm (xp i) (yp i)
  simp only [rowA,sum_add_distrib,←mul_sum] at h
  have e := congrArg (fun z => n*z) (scaleBounds tp sm).2.2
  unfold Amax dim cap γ at *
  linarith only [a,b,c,h,e]

theorem joinB (tp : 0 < t) (sm : t ≤ 1/1000000) (xp : ∀ i, 0 ≤ x i) (yp : ∀ i, 0 ≤ y i)
    (h : componentB r s t n k x y d₀ d₁ d₂) :
    α*d₀+γ t*d₁+t*d₂ ≤ n*Bmax r s t+k*log 2+cap x y := by
  obtain ⟨p,q,z⟩ := h
  have a := mul_le_mul_of_nonneg_left p (show 0 ≤ α by unfold α;norm_num)
  have b := mul_le_mul_of_nonneg_left q (show 0 ≤ γ t by unfold γ α;linarith)
  have c := mul_le_mul_of_nonneg_left z tp.le
  have h : ∑ i,rowB t (x i) (y i) ≤ cap x y :=
    sum_le_sum fun i _ => boundB tp sm (xp i) (yp i)
  simp only [rowB,sum_add_distrib,←mul_sum] at h
  unfold Bmax dim cap γ at *
  linarith only [a,b,c,h]

def sequence (d : ℝ) (j : ℕ) : ℕ := ⌊d*j⌋₊+1

theorem frequency {d : ℝ} (p : 0 ≤ d) :
    Tendsto (fun j : ℕ => (sequence d j : ℝ)/j) atTop (𝓝 d) := by
  have w : Tendsto (fun j : ℕ => d+1/(j:ℝ)) atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds (x:=d)).add
      (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
  · filter_upwards [eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ (by positivity)]
    unfold sequence;push_cast
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    unfold sequence;push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem lower_limit {d m v : ℝ} (p : 0 < d) (q : d < 1) (l : 0 < v)
    (test : ∀ x y : ℕ, 0 < x → 0 < y →
      (1-d)*log (2*x) + d*log (v*y) - log (1+x+y) ≤ m) :
    (1-d)*log 2 + d*log v - ent d ≤ m := by
  let x := sequence (1-d)
  let y := sequence d
  let u (k : ℕ) := (x k : ℝ)/k
  let w (k : ℕ) := (y k : ℝ)/k
  let den (k : ℕ) := (1:ℝ)/k+u k+w k
  have a : Tendsto u atTop (𝓝 (1-d)) := frequency (sub_nonneg.mpr q.le)
  have b : Tendsto w atTop (𝓝 d) := frequency p.le
  have c : Tendsto den atTop (𝓝 1) := by
    have h := ((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).add a).add b
    simpa only [zero_add,sub_add_cancel] using h
  have left := (((a.const_mul 2).div c one_ne_zero).log (by positivity)).const_mul (1-d)
  have right := (((b.const_mul v).div c one_ne_zero).log (by positivity)).const_mul d
  have z := left.add right
  rw [div_one,div_one,log_mul (by norm_num) (sub_pos.mpr q).ne',log_mul l.ne' p.ne'] at z
  rw [show (1-d)*log 2 + d*log v - ent d =
    (1-d)*(log 2+log (1-d))+d*(log v+log d) by unfold ent;ring]
  apply le_of_tendsto z
  filter_upwards [eventually_gt_atTop 0] with k kp
  have xp : 0 < x k := Nat.succ_pos _
  have yp : 0 < y k := Nat.succ_pos _
  have ep : (0:ℝ) < 1+x k+y k := by positivity
  have ck : den k = (1+(x k:ℝ)+y k)/k := by simp [den,u,w,add_div]
  have eq (a : ℝ) (n : ℕ) : a*((n:ℝ)/k)/den k = a*n/(1+(x k:ℝ)+y k) := by
    rw [ck];field_simp
  simp only [u,w,Pi.div_apply]
  rw [eq,eq,log_div (by positivity) ep.ne',log_div (by positivity) ep.ne']
  linarith [test (x k) (y k) xp yp]

end Note.Threshold
