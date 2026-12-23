import TTG.Obstructions
import TTG.Enumeration

/-! The realization gap. Supremum and infimum of 0–1 families are
existential and universal quantification in the complete lattice Prop. -/
noncomputable section
open scoped Classical
open Finset
namespace TTG

theorem has_listing : Nonempty Listing := by
  obtain ⟨⟨F,h⟩,⟨G,g⟩⟩ := enumerations
  exact ⟨⟨F,G,h,g⟩⟩

namespace Listing
variable (L : Listing)

theorem first_minimum (n : ℕ) :
    1 ≤ L.minimum n ∧ L.accepts n (L.minimum n - 1) := by
  obtain ⟨j,hj,p⟩ := L.feasible n
  have k : L.minimum n ≤ j+1 := (L.cut _ _).mp ⟨j,by omega,p⟩
  exact ⟨by omega,by rw [show L.minimum n-1 = j by omega]; exact p⟩

theorem converges (p : Problem) :
    ∃ N, ∀ n ≥ N, ∀ u, Front.reads (L.grammars (L.minimum n - 1)) ⟨p.n,p.F,u⟩ =
      Query.yes ⟨p.n,p.F,u⟩ := by
  obtain ⟨i,rfl⟩ := L.coversF p
  exact ⟨i+1,fun n hn => (passes_iff _ _).mp ((L.first_minimum n).2 i hn)⟩

theorem replacement_sum :
    P = NP ↔ ∃ r : ℕ, ∀ N, ∑ i ∈ range N, L.replace i ≤ r := by
  rw [L.finite_rank ℚ]
  simp only [L.rank_theorem]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,fun n => le_trans (Nat.le_add_left _ _) (h n)⟩
  · rintro ⟨r,h⟩
    exact ⟨1+r,fun n => Nat.add_le_add_left (h n) _⟩

theorem final_jump (n : ℕ) (K : Type*) [Field K] :
    L.rank K (n+1) - L.rank K n = L.replace n := by
  rw [L.rank_theorem,L.rank_theorem,Finset.sum_range_succ]; omega

theorem recurring : P ≠ NP ↔ ∀ N, ∃ n ≥ N, L.replace n = 1 := by
  rw [ne_eq, Front.fixed,L.stable]
  constructor
  · intro h N
    by_contra! no
    apply h
    refine ⟨N,?_⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have step := no k hk
      rw [L.replacement,Staircase.jump] at step
      split at step
      · contradiction
      next le => exact (le_antisymm (not_lt.mp le) (L.mono (Nat.le_succ _))).trans ih
  · rintro h ⟨N,stable⟩
    obtain ⟨k,ge,a⟩ := h N
    simp [L.replacement,Staircase.jump,stable _ ge,stable (k+1) (by omega)] at a

def indicator (p : Prop) : ℕ := if p then 1 else 0
def gap : ℕ :=
  indicator (∀ n, ∃ b, 1 ≤ b ∧ L.cumulative n b) -
  indicator (∃ b, 1 ≤ b ∧ ∀ n, L.cumulative n b)

theorem value : L.gap = indicator (P ≠ NP) := by
  have rows : ∀ n, ∃ b, 1 ≤ b ∧ L.cumulative n b :=
    fun n => ⟨_,(L.first_minimum n).1,L.feasible n⟩
  have columns : (∃ b, 1 ≤ b ∧ ∀ n, L.cumulative n b) ↔ P = NP := by
    rw [Front.fixed,L.bounded]
    simp only [L.cut]
    exact ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩,fun ⟨b,h⟩ => ⟨b,(L.first_minimum 0).1.trans (h 0),h⟩⟩
  unfold gap
  rw [columns]
  by_cases h : P = NP <;> simp [indicator,rows,h]

theorem gap_iff : L.gap = 0 ↔ P = NP := by
  rw [L.value]; simp [indicator]

theorem expressions (K : Type*) [Field K] :
    L.gap = indicator (∀ N, ∃ n ≥ N, L.replace n = 1) ∧
    L.gap = indicator (¬ ∃ b, ∀ n, L.minimum n ≤ b) ∧
    L.gap = indicator (¬ ∃ r, ∀ N, L.rank K N ≤ r) ∧
    L.gap = indicator (∀ b : ℕ, 1 ≤ b → ∃ B : Finset Problem, 1 ≤ B.card ∧ B.card ≤ b ∧
      Nontrivial (Top.Relative ℤ (L.pool b) B)) := by
  rw [←L.recurring,←L.bounded,←Front.fixed,←L.finite_rank K,←L.uniform_obstruction,L.value]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Listing
end TTG
