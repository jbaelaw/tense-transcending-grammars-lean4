module

public import InvariantPrices.Duality
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-! Prescribed normalized costs along the two independent directions. -/
noncomputable section
namespace Prices.Profiles
open scoped Classical

structure Shape where
  w : ℕ → ℝ
  pos : ∀ n, 0 ≤ w n
  dec : Antitone w
  inc : Monotone (fun n : ℕ => (n : ℝ)*w n)

def score (u v : Shape) (s k : ℕ) : ℝ := u.w s * k + k*v.w k

variable (u v : Shape)

theorem nz (s k : ℕ) : 0 ≤ score u v s k :=
  add_nonneg (mul_nonneg (u.pos _) (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (v.pos _))

theorem mono (s : ℕ) {m n : ℕ} (e : m ≤ n) : score u v s m ≤ score u v s n :=
  add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (u.pos s)) (v.inc e)

theorem subadd (s m n : ℕ) : score u v s (m+n) ≤ score u v s m + score u v s n := by
  have p := mul_le_mul_of_nonneg_left (v.dec (Nat.le_add_right m n)) (Nat.cast_nonneg (α:=ℝ) m)
  have q := mul_le_mul_of_nonneg_left (v.dec (Nat.le_add_left n m)) (Nat.cast_nonneg (α:=ℝ) n)
  unfold score
  rw [Nat.cast_add]
  linarith

variable {G : Type*} [Group G]

abbrev Obj (G : Type*) := G →₀ ℕ

def twist (g : G) : Obj G ≃+ Obj G := Finsupp.domCongr (Equiv.mulLeft g)

theorem twist_at (g : G) (x : Obj G) (i : G) : (twist g x) i = x (g⁻¹*i) := by
  change (Finsupp.equivMapDomain (Equiv.mulLeft g) x) i = _
  simp [Finsupp.equivMapDomain_apply]

scoped instance shift : DistribMulAction G (Obj G) where
  smul g x := twist g x
  one_smul a := by
    change twist 1 a = a
    ext x
    simp [twist_at]
  mul_smul g h a := by
    change twist (g*h) a = twist g (twist h a)
    ext x
    simp only [twist_at,mul_inv_rev,mul_assoc]
  smul_zero g := map_zero (twist g)
  smul_add g x y := map_add (twist g) x y

theorem shift_at (g : G) (x : Obj G) (i : G) : (g • x) i = x (g⁻¹*i) :=
  twist_at g x i


def test (x y : Obj G) (s : Finset G) : ℝ :=
  ∑ i ∈ s, score u v s.card (y i - x i)

def system (G : Type*) [Group G] (u v : Shape) : Rel (Obj G) :=
  fun x y c => ∀ s, test u v x y s ≤ c

omit [Group G] in
theorem initial (a : Obj G) (s : Finset G) :
    test u v 0 a s ≤ ∑ i ∈ a.support, score u v 0 (a i) := by
  have step (i : G) : score u v s.card (a i) ≤ score u v 0 (a i) :=
    add_le_add (mul_le_mul_of_nonneg_right (u.dec (Nat.zero_le _)) (Nat.cast_nonneg _)) le_rfl
  simp only [test,Finsupp.zero_apply,Nat.sub_zero]
  apply le_trans (Finset.sum_le_sum (s:=s) (fun i _ => step i))
  have eq : ∑ i ∈ s ∩ a.support, score u v 0 (a i) = ∑ i ∈ s, score u v 0 (a i) := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hn
    have z : a i = 0 := by
      by_contra neq
      exact hn (Finset.mem_inter.mpr ⟨hi,Finsupp.mem_support_iff.mpr neq⟩)
    simp [z,score]
  rw [←eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => nz _ _ _ _)

theorem rules (G : Type*) [Group G] : Rules G (system G u v) := by
  constructor
  · intro a b d c e h k s
    refine le_trans ?_ (add_le_add (h s) (k s))
    unfold test
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (mono u v s.card
      (show d i - a i ≤ (b i-a i)+(d i-b i) by omega)).trans (subadd u v _ _ _)
  · intro a b c h x s
    simpa only [test,Finsupp.add_apply,Nat.add_sub_add_right] using h s
  · intro a b c h g s
    have e := h (s.map (Equiv.mulLeft g⁻¹).toEmbedding)
    unfold test at e ⊢
    rw [Finset.sum_map,Finset.card_map] at e
    simp only [shift_at]
    exact e
  · exact fun a => ⟨_,initial u v a⟩
  · intro a s
    simp [test,score]

theorem safe (G : Type*) [Group G] : Safe (system G u v) := by
  intro c h
  simpa [test] using h ∅

def atom (G : Type*) [Group G] : Obj G := Finsupp.single 1 1

theorem count (s : Finset G) (n : ℕ) (i : G) :
    (n • orb s (atom G)) i = if i ∈ s then n else 0 := by
  have entry (g : G) : (g • atom G) i = if i = g then 1 else 0 := by
    rw [shift_at]
    have e : (1:G) = g⁻¹*i ↔ i = g := by rw [eq_comm,inv_mul_eq_one,eq_comm]
    simp only [atom,Finsupp.single_apply, e]
  have base : (orb s (atom G)) i = if i ∈ s then 1 else 0 := by
    unfold orb
    rw [Finset.sum_apply']
    simp_rw [entry]
    simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,Finsupp.add_apply,ih,base]
    split <;> simp

theorem eval (s t : Finset G) (n : ℕ) :
    test u v 0 (n • orb s (atom G)) t =
      ((t ∩ s).card:ℝ) * score u v t.card n := by
  simp only [test,Finsupp.zero_apply,Nat.sub_zero,count]
  have z : score u v t.card 0 = 0 := by simp [score]
  simp only [apply_ite (score u v t.card),z,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [show t.filter (fun i => i ∈ s) = t ∩ s by ext; simp]

theorem optimal (s : Finset G) (n : ℕ) :
    cost (system G u v) 0 (n • orb s (atom G)) = (s.card:ℝ) * score u v s.card n := by
  apply le_antisymm
  · apply (rules u v G).cost_le (safe u v G)
    intro t
    rw [eval]
    let r := (t ∩ s).card
    have rt : r ≤ t.card := Finset.card_le_card Finset.inter_subset_left
    have rs : r ≤ s.card := Finset.card_le_card Finset.inter_subset_right
    have first := (mul_le_mul_of_nonneg_left (u.dec rt) (Nat.cast_nonneg (α:=ℝ) r)).trans
      (u.inc rs)
    have h := mul_le_mul_of_nonneg_right first (Nat.cast_nonneg (α:=ℝ) n)
    have k := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rs)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (v.pos n))
    change (r:ℝ) * score u v t.card n ≤ _
    unfold score
    linarith
  · apply le_csInf (show {p : ℝ | system G u v 0 (n • orb s (atom G)) p}.Nonempty
      from (rules u v G).reachable _ _)
    intro c h
    have e := h s
    rwa [eval,Finset.inter_self] at e

/-- Sharpness in both parameters, for every group and all finite subgroups. -/
theorem prescribed (s : Finset G) (bs : Block s) (n : ℕ) (hn : 0 < n) :
    rate (system G u v) 0 (atom G) s n = u.w s.card + v.w n := by
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  unfold rate
  rw [show orb s (0:Obj G) = 0 by simp [orb],smul_zero,optimal]
  apply (div_eq_iff (mul_pos pos bs.positive).ne').mpr
  unfold score
  ring
end Prices.Profiles
