module

public import InvariantPrices.Completion

@[expose] public section

/-! The optimum is attained by a single valuation for a specified pair.
No attainment is assumed on the conversion side. -/
noncomputable section
namespace Prices
open scoped Classical
variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable {R : Rel A} {a b : A} {f : A → ℝ}

def cost (R : Rel A) (a b : A) := sInf {c : ℝ | R a b c}

theorem Rules.reachable (l : Rules G R) (a b : A) : ∃ c, R a b c := by
  obtain ⟨c,t⟩ := l.build b
  exact ⟨_,l.trans (l.erase a) t⟩

theorem Value.le_cost (h : Value G R f) (l : Rules G R) (a b : A) :
    f b - f a ≤ cost R a b :=
  le_csInf (show {c : ℝ | R a b c}.Nonempty from l.reachable a b) (fun _ w => h.pay w)

theorem Rules.cost_le (l : Rules G R) (good : Safe R) {p : ℝ} (v : R a b p) :
    cost R a b ≤ p :=
  csInf_le (show BddBelow {c : ℝ | R a b c} from ⟨raw R b - raw R a,fun _ w => l.diff good w⟩) v

theorem Value.scale (h : Value G R f) (a : A) (n : ℕ) :
    f (n • a) = n*f a := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    rw [succ_nsmul,h.plus,ih,Nat.cast_succ]
    ring

theorem Value.sum (h : Value G R f) (s : Finset G) (a : A) :
    f (orb s a) = s.card*f a := by
  induction s using Finset.induction_on with
  | empty => simp [orb,h.zero]
  | @insert g s hg ih =>
    rw [show orb (insert g s) a = g • a + orb s a by simp [orb,hg],h.plus,h.inv,ih,
        Finset.card_insert_of_notMem hg,Nat.cast_succ]
    ring

def rate (R : Rel A) (a b : A) (s : Finset G) (n : ℕ) : ℝ :=
  cost R (n • orb s a) (n • orb s b) / ((n:ℝ) * s.card)

def rates (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A) (a b : A) : Set ℝ :=
  {r | ∃ s : Finset G, Block s ∧ ∃ n : ℕ, 0 < n ∧ r = rate R a b s n}

def ceiling (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A) (a b : A) :=
  sInf (rates G R a b)

theorem rates_nonempty (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A) (a b : A) :
    (rates G R a b).Nonempty := by
  have one : Block ({1} : Finset G) := by constructor <;> simp
  exact ⟨_,{1},one,1,Nat.zero_lt_one,rfl⟩

theorem Value.rateBound (h : Value G R f) (l : Rules G R) (a b : A)
    {s : Finset G} (bs : Block s) {n : ℕ} (hn : 0 < n) : f b - f a ≤ rate R a b s n := by
  have v := h.le_cost l (n • orb s a) (n • orb s b)
  rw [h.scale,h.scale,h.sum,h.sum] at v
  apply (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) bs.positive)).mpr
  exact le_trans (le_of_eq (by ring)) v

theorem Value.bound (h : Value G R f) (l : Rules G R) (a b : A) :
    f b - f a ≤ ceiling G R a b := by
  apply le_csInf (rates_nonempty G R a b)
  rintro _ ⟨s,bs,n,hn,rfl⟩
  exact h.rateBound l a b bs hn

/-- A failed lower test has a strict finite certificate, even when
the infimum over costs has no minimizing derivation. -/
theorem certificate (lf : LF G) (l : Rules G R) (good : Safe R) (a b : A) (q : ℝ) :
    ¬Safe (Extend G R b a (-q)) ↔
      ∃ s : Finset G, Block s ∧ ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ,
        R (n • orb s a) (n • orb s b) c ∧ c < (n*(s.card:ℝ))*q := by
  constructor
  · intro bad
    obtain ⟨t,n,hn,k⟩ := obstruction lf l good bad
    obtain ⟨s,bs,inc⟩ := lf t
    obtain ⟨c,v,p⟩ := k s bs inc
    exact ⟨s,bs,n,hn,c,v,by linarith⟩
  · rintro ⟨s,bs,n,hn,c,v,p⟩ safe
    obtain ⟨f,h,lo⟩ := (extend_iff lf l b a (-q)).mp safe
    have z := h.pay v
    rw [h.scale,h.scale,h.sum,h.sum] at z
    have bnd := mul_le_mul_of_nonneg_left (show q ≤ f b - f a by linarith)
      (mul_pos (Nat.cast_pos.mpr hn) bs.positive).le
    nlinarith

theorem below_any_rate (lf : LF G) (l : Rules G R) (good : Safe R)
    (a b : A) {s : Finset G} (bs : Block s) {n : ℕ} (hn : 0 < n) :
    ceiling G R a b ≤ rate R a b s n := by
  obtain ⟨f,h⟩ := (price_theorem lf l).mp good
  have lower : BddBelow (rates G R a b) := by
    refine ⟨f b - f a,?_⟩
    rintro _ ⟨t,bt,k,hk,rfl⟩
    exact h.rateBound l _ _ bt hk
  exact csInf_le lower ⟨s,bs,n,hn,rfl⟩

/-- The exact two-object duality, with an attaining invariant valuation. -/
theorem maximum_difference (lf : LF G) (l : Rules G R) (good : Safe R) (a b : A) :
    IsGreatest {z : ℝ | ∃ f : A → ℝ, Value G R f ∧ z = f b - f a} (ceiling G R a b) := by
  constructor
  · have ex : Safe (Extend G R b a (-(ceiling G R a b))) := by
      by_contra bad
      obtain ⟨s,bs,n,hn,c,v,hc⟩ := (certificate lf l good a b _).mp bad
      have bound := below_any_rate lf l good a b bs hn
      have lower := (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) bs.positive)).mp bound
      have upper := l.cost_le good v
      rw [mul_comm] at lower
      exact (not_lt_of_ge (lower.trans upper)) hc
    obtain ⟨f,h,lo⟩ := (extend_iff lf l b a _).mp ex
    exact ⟨f,h,le_antisymm (by linarith) (h.bound l a b)⟩
  · rintro _ ⟨f,h,rfl⟩
    exact h.bound l a b

/-- Original one-object formula, with the cost of forming an object from zero. -/
theorem maximum_height (lf : LF G) (l : Rules G R) (good : Safe R) (a : A) :
    IsGreatest {z : ℝ | ∃ f : A → ℝ, Value G R f ∧ z = f a}
      (sInf {r : ℝ | ∃ s : Finset G, Block s ∧ ∃ n : ℕ, 0 < n ∧
         r = raw R (n • orb s a) / ((n:ℝ) * s.card)}) := by
  have m := maximum_difference lf l good 0 a
  have e : {z : ℝ | ∃ f : A → ℝ, Value G R f ∧ z = f a - f 0} =
           {z : ℝ | ∃ f : A → ℝ, Value G R f ∧ z = f a} := by
    ext x
    constructor <;> rintro ⟨f,h,rfl⟩ <;> exact ⟨f,h,by simp [h.zero]⟩
  rw [e] at m
  have z (s : Finset G) : orb s (0:A) = 0 := by simp [orb]
  simpa only [ceiling,rates,rate,z,smul_zero,cost,raw] using m

end Prices
