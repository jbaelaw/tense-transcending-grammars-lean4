module
public import Note.Mixing

@[expose] public section
noncomputable section
namespace Note.Threshold
open Real
variable {ι : Type} [Fintype ι]

/-- Weighted estimate (O1) for a block of n equal-dimension steps and k auxiliary
steps. On the latter the three parameters are 1, so their total price is k log 2.
The substitution for a graph has row mass at most m x on the first block. -/
structure Parameters where
  a : ℕ
  b : ℕ
  D : ℕ

def weighted (u m n k : ℝ) (x y : ι → ℝ) (δ : ℝ) (P : Parameters) : Prop :=
  let ⟨a,b,D⟩ := P
  0 < a → 0 < b → 0 < D → min a b = 1 →
    δ ≤ n*(log (a+(b:ℝ)) - u*log a - (1-u)*log b + u*log D)
      + k*log 2 + ∑ i,log (1 + m*x i/D + y i)

def estimatesA (u v : Parameters) (z : ℝ) (r s _t n k : ℝ) (x y : ι → ℝ) (δ₀ δc δ₁ : ℝ) :=
  (1 ≤ z → z ≤ 2 →
    δ₀ ≤ n*log (2/z)+k*log 2+∑ i, log (max 1 (z*x i+y i/2))) ∧
  weighted (1-s) 2 n k x y δc u ∧ weighted (1-r) 2 n k x y δ₁ v

def estimatesB (u v : Parameters) (r s t n k : ℝ) (x y : ι → ℝ) (δ₀ δc δ₁ : ℝ) :=
  δ₀ ≤ k*log 2+∑ i, log (max 1 (1+y i)) ∧
  weighted s (L t) n k x y δc u ∧ weighted r (L t) n k x y δ₁ v

theorem Npos {r : ℝ} (rp : 0 < r) : 0 < N r := Nat.ceil_pos.mpr (by positivity)
variable {r s t n k δ₀ δc δ₁ : ℝ} {x y : ι → ℝ}

theorem specializeA (rp : 0 < r) (sp : 0 < s) (tp : 0 < t) (sm : t ≤ 1/1000000)
    (h : estimatesA ⟨N s,1,2⟩ ⟨N r,1,2*L t⟩ (C t) r s t n k x y δ₀ δc δ₁) :
    componentA r s t n k x y δ₀ δc δ₁ := by
  obtain ⟨p,q,u⟩ := h
  obtain ⟨a,b,_⟩ := scaleBounds tp sm
  have lp : 0 < L t := Nat.cast_pos.mp (zero_lt_one.trans_le (floor_spec tp sm).1)
  refine ⟨p a b.le,?_,?_⟩
  · have d := q (Npos sp) (by decide) (by decide) (min_eq_right (Npos sp))
    push_cast at d
    rw [log_one,mul_zero,sub_zero] at d
    have e (i) : 2*x i/2 = x i := by ring
    simpa only [e,cap,col,add_comm] using d
  · have d := u (Npos rp) (by decide) (by omega) (min_eq_right (Npos rp))
    push_cast at d
    rw [log_one,mul_zero,sub_zero] at d
    have e (i) : 2*x i/(2*L t) = x i/L t := mul_div_mul_left _ _ (by norm_num)
    simpa only [e,col,add_comm] using d

theorem specializeB (rp : 0 < r) (sp : 0 < s) (tp : 0 < t) (sm : t ≤ 1/1000000)
    (yp : ∀ i,0 ≤ y i) (h : estimatesB ⟨1,N s,L t⟩ ⟨1,N r,1⟩ r s t n k x y δ₀ δc δ₁) :
    componentB r s t n k x y δ₀ δc δ₁ := by
  obtain ⟨p,q,u⟩ := h
  have lp : 0 < L t := Nat.cast_pos.mp (zero_lt_one.trans_le (floor_spec tp sm).1)
  refine ⟨by simpa only [max_eq_right (le_add_of_nonneg_right (yp _))] using p,?_,?_⟩
  · have d := q (by decide) (Npos sp) lp (min_eq_left (Npos sp))
    push_cast at d
    rw [log_one,mul_zero,sub_zero] at d
    have e (i) : (L t:ℝ)*x i/L t = x i := mul_div_cancel_left₀ _ (by positivity)
    simpa only [e,cap,col,add_comm] using d
  · have d := u (by decide) (Npos rp) (by decide) (min_eq_left (Npos rp))
    push_cast at d
    rw [log_one,mul_zero,sub_zero,add_zero] at d
    simpa only [div_one,col,add_comm] using d
end Note.Threshold
