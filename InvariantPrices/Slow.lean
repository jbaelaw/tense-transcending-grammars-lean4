module

public import InvariantPrices.Profiles
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
/-! Both directions of approximation can be as slow as prescribed.
The numerical inputs are sequences of nonnegative reals; there is no
effectivity assumption. -/
noncomputable section
namespace Prices.Profiles
open scoped Classical

def Vanishes (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k, f n < ε

def major (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n+1 => max (f (n+1)) (((n:ℝ)*major f n) / (n+1:ℕ))

theorem le_major (f : ℕ → ℝ) (n : ℕ) : f n ≤ major f n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [major];exact le_max_left _ _

theorem major_pos {f : ℕ → ℝ} (p : ∀ n, 0 ≤ f n) (n : ℕ) : 0 ≤ major f n :=
  (p n).trans (le_major f n)

theorem major_dec {f : ℕ → ℝ} (p : ∀ n, 0 ≤ f n) (h : Antitone f) :
    Antitone (major f) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [major]
  apply max_le ((h (Nat.le_succ n)).trans (le_major f n))
  have d : (0:ℝ) < (n+1:ℕ) := by positivity
  apply (div_le_iff₀ d).mpr
  push_cast
  nlinarith [major_pos p n]

theorem major_inc (f : ℕ → ℝ) : Monotone (fun n : ℕ => (n:ℝ) * major f n) := by
  apply monotone_nat_of_le_succ
  intro n
  change (n:ℝ)*major f n ≤ ((n+1:ℕ):ℝ)*major f (n+1)
  rw [mul_comm ((n+1:ℕ):ℝ),← div_le_iff₀ (by positivity : (0:ℝ) < (n+1:ℕ)),major]
  exact le_max_right _ _

def smooth (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (h : Antitone f) : Shape :=
  ⟨major f,major_pos p,major_dec p h,major_inc f⟩

theorem major_vanish {f : ℕ → ℝ} (p : ∀ n, 0 ≤ f n) (lim : Vanishes f) :
    Vanishes (major f) := by
  intro ε ep
  obtain ⟨k,small⟩ := lim (ε/2) (by linarith)
  let c := (k:ℝ) * major f k
  have cp : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (major_pos p _)
  have bound (n : ℕ) (le : k ≤ n) : (n:ℝ)*major f n ≤ c+(n:ℝ)*(ε/2) := by
    induction le with
    | refl =>
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    | @step n le ih =>
      have d : (0:ℝ) < (n+1:ℕ) := by positivity
      rw [major]
      rcases le_total (f (n+1)) ((n:ℝ)*major f n / (n+1:ℕ)) with lo|hi
      · rw [max_eq_right lo,mul_div_cancel₀ _ d.ne']
        push_cast
        linarith
      · rw [max_eq_left hi]
        exact le_add_of_nonneg_of_le cp (mul_le_mul_of_nonneg_left
          (small (n+1) (Nat.le_succ_of_le le)).le d.le)
  obtain ⟨m,hm⟩ := exists_nat_gt (c/(ε/2))
  refine ⟨max k m,?_⟩
  intro n hn
  obtain ⟨k1,m1⟩ := max_le_iff.mp hn
  have lo := (div_lt_iff₀ (show 0 < ε / 2 by linarith)).mp
    (hm.trans_le (Nat.cast_le.mpr m1))
  have strict : (n:ℝ)*major f n < (n:ℝ)*ε := by linarith [bound n k1]
  exact lt_of_mul_lt_mul_left strict (Nat.cast_nonneg _)

variable {G : Type*} [Group G]

theorem zeroOptimum [Infinite G] (lf : LF G) (u v : Shape)
    (up : Vanishes u.w) (vp : Vanishes v.w) :
    ceiling G (system G u v) 0 (atom G) = 0 := by
  have l := rules u v G
  have c : Safe (system G u v) := safe u v G
  obtain ⟨f,hf⟩ := (price_theorem lf l).mp c
  apply le_antisymm
  · by_contra! h
    let d := ceiling G (system G u v) 0 (atom G)
    have dp : 0 < d := h
    obtain ⟨i,h1⟩ := up (d/2) (by linarith)
    obtain ⟨j,h2⟩ := vp (d/2) (by linarith)
    obtain ⟨t,ht⟩ := Infinite.exists_subset_card_eq G i
    obtain ⟨s,bs,sub⟩ := lf t
    have a := h1 s.card (ht.symm.le.trans (Finset.card_le_card sub))
    have b := h2 (j+1) (Nat.le_succ j)
    have w := below_any_rate lf l c 0 (atom G) bs (Nat.succ_pos j)
    rw [prescribed u v s bs j.succ (Nat.succ_pos j)] at w
    change d ≤ _ at w
    linarith
  · have w := hf.bound l 0 (atom G)
    rw [hf.zero,sub_zero] at w
    exact (hf.nonneg l _).trans w

/-- A single consistent system and a single object work simultaneously
for all finite subgroups and all repetition counts. -/
theorem slow (G : Type*) [Group G] [Infinite G] (lf : LF G) (α β : ℕ → ℝ)
    (pa : ∀ i, 0 ≤ α i) (pb : ∀ i, 0 ≤ β i) (da : Antitone α) (db : Antitone β)
    (ha : Vanishes α) (hb : Vanishes β) :
    ∃ R : Rel (Obj G), Rules G R ∧ Safe R ∧ ceiling G R 0 (atom G) = 0 ∧
      ∀ s : Finset G, Block s → ∀ n : ℕ, 0 < n →
        α s.card + β n ≤ rate R 0 (atom G) s n := by
  let u := smooth α pa da
  let v := smooth β pb db
  refine ⟨system G u v, rules u v G, safe u v G,
    zeroOptimum lf u v (major_vanish pa ha) (major_vanish pb hb),?_⟩
  intro s bs n hn
  rw [prescribed u v s bs n hn]
  exact add_le_add (le_major α _) (le_major β _)

end Prices.Profiles
