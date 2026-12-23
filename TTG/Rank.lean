import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-! The full row has infinitely many columns. Its successive differences pick
out one threshold, including in positive characteristic. -/
noncomputable section
open scoped Classical
open Module Submodule
namespace TTG.Staircase

variable (K : Type*) [Field K]

def row (j : ℕ) : ℕ → K := fun b => if j ≤ b then 1 else 0

theorem independent : LinearIndependent K (row K) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  have eval (n) : ∑ j ∈ s, g j * row K j n = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun h n
  cases i with
  | zero =>
    have e := eval 0
    rw [Finset.sum_eq_single_of_mem 0 hi] at e
    · simpa [row] using e
    · intro j _ ne; simp [row,ne]
  | succ i =>
    have e := congrArg₂ (· - ·) (eval (i+1)) (eval i)
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem (i+1) hi] at e
    · simpa [row] using e
    · intro j _ ne
      have k : j ≤ i+1 ↔ j ≤ i := by omega
      simp [row,k]

variable (m : ℕ → ℕ)

def thresholds (N : ℕ) := (Finset.range (N+1)).image m
def rank (N : ℕ) : ℕ :=
  finrank K (span K (Set.range fun i : Fin (N+1) => row K (m i.val)))

theorem dimensions (N : ℕ) : rank K m N = (thresholds m N).card := by
  let b : thresholds m N → ℕ → K := fun i => row K i.val
  have e : Set.range (fun i : Fin (N+1) => row K (m i.val)) = Set.range b := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨⟨m i.val,Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨j,h⟩,rfl⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ⟨⟨i,Finset.mem_range.mp hi⟩,rfl⟩
  have free : LinearIndependent K b := (independent K).comp _ Subtype.val_injective
  rw [rank,e,finrank_span_eq_card free,Fintype.card_coe]

def jump (n : ℕ) : ℕ := if m n < m (n+1) then 1 else 0

theorem next_card (mono : Monotone m) (n : ℕ) :
    (thresholds m (n+1)).card = (thresholds m n).card + jump m n := by
  have e : thresholds m (n+1) = insert (m (n+1)) (thresholds m n) := by
    unfold thresholds
    rw [Finset.range_add_one,Finset.image_insert]
  rw [e,jump]
  split
  next lt =>
    apply Finset.card_insert_of_notMem
    intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    exact (ne_of_lt ((mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans_lt lt)) eq
  next le =>
    have eq := le_antisymm (mono (Nat.le_succ n)) (not_lt.mp le)
    rw [Finset.insert_eq_of_mem (show m (n+1) ∈ thresholds m n from
      Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _),eq⟩),Nat.add_zero]

theorem rank_formula (mono : Monotone m) (N : ℕ) :
    rank K m N = 1 + ∑ n ∈ Finset.range N, jump m n := by
  rw [dimensions]
  induction N with
  | zero => simp [thresholds]
  | succ n ih =>
    rw [next_card m mono,ih,Finset.sum_range_succ,add_assoc]

theorem bounded_rank (mono : Monotone m) :
    (∃ r, ∀ N, rank K m N ≤ r) ↔ ∃ b, ∀ N, m N ≤ b := by
  simp only [dimensions]
  constructor
  · rintro ⟨r,h⟩
    let F := (Finset.range (r+1)).filter (fun j => ∃ n, (thresholds m n).card = j)
    have mem (n) : (thresholds m n).card ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h n)),n,rfl⟩
    obtain ⟨j,hj,mx⟩ := F.exists_max_image id ⟨_,mem 0⟩
    obtain ⟨n,rfl⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨m n,fun k => ?_⟩
    by_contra! lt
    have kn : n < k := lt_of_not_ge fun e => (not_le_of_gt lt) (mono e)
    have sub : thresholds m n ⊂ thresholds m k := by
      refine ⟨Finset.image_subset_image (Finset.range_mono (by omega)),fun rev => ?_⟩
      have bad := rev (show m k ∈ thresholds m k from
        Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩)
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp bad
      exact ((mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans_lt lt).ne e
    exact (not_le_of_gt (Finset.card_lt_card sub)) (mx _ (mem k))
  · rintro ⟨r,h⟩
    refine ⟨r+1, fun n => ?_⟩
    have sub : thresholds m n ⊆ Finset.range (r+1) := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h j))
    simpa using Finset.card_le_card sub

end TTG.Staircase
