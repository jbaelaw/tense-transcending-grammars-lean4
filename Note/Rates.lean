import InvariantPrices.Slow
import Note.Free

open Prices Prices.Exchange Prices.Profiles
open scoped Prices.Exchange Prices.Profiles Classical
namespace Note.Rates
noncomputable section

def surcharge (a b : ℕ) (c : ℝ) :=
  (b ≤ a ∧ 0 ≤ c) ∨ (a < b ∧ (b:ℝ)-a+1 < c)

theorem rules : Rules Single surcharge where
  trans := by
    intro a b d c e x y
    by_cases k : d ≤ a
    · left
      refine ⟨k,?_⟩
      rcases x with ⟨_,h⟩|⟨i,h⟩ <;> rcases y with ⟨_,l⟩|⟨j,l⟩ <;>
        first | linarith | linarith [Nat.cast_lt (α:=ℝ) |>.mpr i] |
          linarith [Nat.cast_lt (α:=ℝ) |>.mpr j] 
    · right;refine ⟨by omega,?_⟩
      rcases x with ⟨i,h⟩|⟨i,h⟩ <;> rcases y with ⟨j,l⟩|⟨j,l⟩
      · omega
      · linarith [show (b:ℝ) ≤ a by exact_mod_cast i]
      · linarith [show (d:ℝ) ≤ b by exact_mod_cast j]
      · linarith
  frame := by
    rintro a b c (⟨i,h⟩|⟨i,h⟩) d
    · exact .inl ⟨by omega,h⟩
    · exact .inr ⟨by omega,by push_cast;linarith⟩
  act h _ := h
  build a := by
    by_cases k : a=0
    · exact ⟨0,.inl ⟨by omega,le_rfl⟩⟩
    · exact ⟨a+2,.inr ⟨by omega,by push_cast;linarith⟩⟩
  erase a := .inl ⟨Nat.zero_le _,le_rfl⟩

theorem safe : Safe surcharge := by
  rintro c (⟨_,h⟩|⟨e,_⟩)
  · exact h
  · omega

theorem cost_unattained (n : ℕ) (p : 0 < n) :
    cost surcharge 0 n = (n:ℝ)+1 ∧ ¬surcharge 0 n (cost surcharge 0 n) := by
  suffices e : cost surcharge 0 n = (n:ℝ)+1 by simp [e,surcharge,p.ne']
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    exact rules.cost_le safe (.inr ⟨p,by simpa using hr⟩)
  · apply le_csInf (show {c | surcharge 0 n c}.Nonempty from rules.reachable _ _)
    intro c h
    rcases h with ⟨a,_⟩|⟨_,a⟩
    · omega
    · simpa using a.le

theorem approx (r : ℝ) (h : 1 < r) : ∃ n : ℕ, 0 < n ∧ cost surcharge 0 n / n < r := by
  obtain ⟨n,p⟩ := exists_nat_gt (1 / (r-1))
  have z : (0:ℝ) < n := lt_trans (by positivity) p
  have a := Nat.cast_pos.mp z
  refine ⟨n,a,?_⟩
  rw [(cost_unattained n a).1,div_lt_iff₀ z]
  linarith [(div_lt_iff₀ (by linarith : 0 < r-1)).mp p]

theorem unattained :
    IsGLB {v : ℝ | ∃ n : ℕ, 0 < n ∧ cost surcharge 0 n / n = v} 1 ∧
    ∀ n : ℕ, 0 < n → 1 < cost surcharge 0 n / n := by
  have lt (n : ℕ) (h : 0 < n) : 1 < cost surcharge 0 n / n := by
    rw [(cost_unattained n h).1,lt_div_iff₀ (by positivity)];linarith
  refine ⟨⟨?_,?_⟩,lt⟩
  · rintro _ ⟨n,h,rfl⟩;exact (lt n h).le
  · intro x hx;by_contra! bad
    obtain ⟨n,h,k⟩ := approx x bad
    exact k.not_ge (hx ⟨n,h,rfl⟩)

theorem heights (f : ℕ → ℝ) : Value Single surcharge f ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ n : ℕ, f n = t*n := by
  constructor
  · intro v
    have e (n : ℕ) : f n = f 1 * n := by simpa [mul_comm] using v.scale 1 n
    refine ⟨_,v.nonneg rules 1,?_,e⟩
    by_contra! bad
    obtain ⟨n,p,k⟩ := approx _ bad
    have a := v.le_cost rules 0 n
    rw [v.zero,e n,sub_zero] at a
    exact ((div_lt_iff₀ (by positivity)).mp k).not_ge a
  · rintro ⟨t,p,h,e⟩
    refine ⟨by simp [e],fun a b => by simp [e,mul_add],fun _ _ => rfl,?_⟩
    rintro a b c (⟨k,l⟩|⟨k,l⟩) <;> rw [e,e,←mul_sub]
    · exact (mul_nonpos_of_nonneg_of_nonpos p (sub_nonpos.mpr (by exact_mod_cast k))).trans l
    · have d : (0:ℝ) ≤ b-a := sub_nonneg.mpr (by exact_mod_cast k.le)
      exact (mul_le_of_le_one_left d h).trans (by linarith)

def trunc (L n : ℕ) : ℝ := if n=0 then 1 else min 1 ((L:ℝ)/n)

theorem trunc_pos (L n) : 0 ≤ trunc L n := by unfold trunc;split <;> positivity

theorem trunc_eq (L n) (p : n ≤ L) : trunc L n = 1 := by
  unfold trunc
  split
  · rfl
  · exact min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast p))

theorem scaled (L n : ℕ) : (n:ℝ)*trunc L n = min (n:ℝ) L := by
  by_cases z : n=0
  · simp [z]
  rw [trunc,ite_eq_right z,mul_min_of_nonneg _ _ (by positivity),mul_one,
    mul_div_cancel₀ _ (by positivity)]

def profile (L : ℕ) : Shape where
  w := trunc L
  pos := trunc_pos _
  dec := by
    intro n m h
    by_cases z : n=0
    · rw [z,trunc_eq L 0 (Nat.zero_le _)]
      unfold trunc;split;exact le_rfl;exact min_le_left _ _
    · rw [trunc,trunc,ite_eq_right z,ite_eq_right (show m≠0 by omega)]
      exact min_le_min_left 1 (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast h))
  inc := by
    intro n m h
    simp only [scaled]
    exact min_le_min_right _ (by exact_mod_cast h)

theorem vanishes (L) : Vanishes (profile L).w := by
  intro ε p
  obtain ⟨m,k⟩ := exists_nat_gt ((L:ℝ)/ε)
  refine ⟨m+1,fun n h => ?_⟩
  change trunc L n < ε
  rw [trunc,ite_eq_right (show n≠0 by omega)]
  apply lt_of_le_of_lt (min_le_right _ _)
  rw [div_lt_iff₀ (show (0:ℝ) < n from Nat.cast_pos.mpr (by omega))]
  have b : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  linarith [(div_lt_iff₀ p).mp (k.trans_le b)]

theorem double_threshold {G : Type*} [Group G] [Infinite G] (lf : LF G)
    {L M : ℕ} (lp : 1 ≤ L) (mp : 1 ≤ M) :
    let R := system G (profile L) (profile M)
    cost R 0 (atom G) = 2 ∧ ceiling G R 0 (atom G) = 0 ∧
    ∀ s : Finset G, Block s → ∀ n : ℕ, 0 < n → rate R 0 (atom G) s n < 1 →
      L < s.card ∧ M < n := by
  dsimp only
  refine ⟨?_,zeroOptimum lf _ _ (vanishes _) (vanishes _),?_⟩
  · have one : Block ({1} : Finset G) := by constructor <;> simp
    have e := prescribed (profile L) (profile M) _ one 1 (by decide)
    have o : orb ({1} : Finset G) (atom G) = atom G := by rw [orb,Finset.sum_singleton,one_smul]
    rw [rate,o,show orb ({1} : Finset G) (0 : Obj G) = 0 by simp [orb],smul_zero,one_nsmul,Finset.card_singleton] at e
    norm_num [profile,trunc_eq L 1 lp,trunc_eq M 1 mp] at e
    exact e
  · intro s b n p h
    rw [prescribed _ _ s b n p] at h
    change trunc L s.card + trunc M n < 1 at h
    constructor
    · by_contra! a;rw [trunc_eq _ _ a] at h;linarith [trunc_pos M n]
    · by_contra! a;rw [trunc_eq _ _ a] at h;linarith [trunc_pos L s.card]
end
end Note.Rates
