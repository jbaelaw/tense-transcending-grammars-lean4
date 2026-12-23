import TTG.Patch
import TTG.Rank

/-! Rows and columns are numbered starting with zero. The bound b means the
first b grammars, so the minimum is always at least one. -/
open scoped Classical
noncomputable section
namespace TTG

structure Listing where
  circuits : ℕ → Problem
  grammars : ℕ → Grammar
  coversF : Function.Surjective circuits
  coversG : Function.Surjective grammars

namespace Listing
variable (L : Listing)

def accepts (n j : ℕ) := ∀ i < n, L.circuits i ∈ passSet (L.grammars j)
def cumulative (n b : ℕ) := ∃ j < b, L.accepts n j

theorem finite (n : ℕ) : ∃ b, L.cumulative n b := by
  obtain ⟨h,fit⟩ := enlarge reject ((Finset.range n).image L.circuits)
  obtain ⟨j,rfl⟩ := L.coversG h
  exact ⟨j+1,j,Nat.lt_succ_self _,fun i lt =>
    fit (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr lt,rfl⟩))⟩

def minimum (n : ℕ) := Nat.find (L.finite n)

theorem feasible (n : ℕ) : L.cumulative n (L.minimum n) := Nat.find_spec (L.finite n)

theorem cut (n b : ℕ) : L.cumulative n b ↔ L.minimum n ≤ b := by
  constructor
  · exact Nat.find_min' (L.finite n)
  · intro e
    obtain ⟨j,hj,pass⟩ := L.feasible n
    exact ⟨j,hj.trans_le e,pass⟩

theorem mono : Monotone L.minimum := by
  intro n k h
  obtain ⟨j,hj,p⟩ := L.feasible k
  exact (L.cut _ _).mp ⟨j,hj,fun i hi => p i (hi.trans_le h)⟩

theorem bounded : Front.Fixed ↔ ∃ b, ∀ n, L.minimum n ≤ b := by
  rw [universal]
  constructor
  · rintro ⟨g,ok⟩
    obtain ⟨j,rfl⟩ := L.coversG g
    exact ⟨j+1,fun n => (L.cut _ _).mp ⟨j,Nat.lt_succ_self _,fun i _ => ok _⟩⟩
  · rintro ⟨b,h⟩
    by_contra! bad
    have fail (j : Fin b) : ∃ i, L.circuits i ∉ passSet (L.grammars j) := by
      obtain ⟨p,hp⟩ := bad (L.grammars j)
      obtain ⟨i,rfl⟩ := L.coversF p
      exact ⟨i,hp⟩
    choose f hf using fail
    let k := Finset.univ.sup f
    obtain ⟨j,hj,pass⟩ := (L.cut _ _).mpr (h (k+1))
    let s : Fin b := ⟨j,hj⟩
    exact hf s (pass (f s) (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ s))))

def replace (n : ℕ) : ℕ := if L.cumulative (n+1) (L.minimum n) then 0 else 1

theorem replacement (n : ℕ) : L.replace n = Staircase.jump L.minimum n := by
  simp only [replace,Staircase.jump,cut,←not_le]
  split <;> simp_all

theorem stable : Front.Fixed ↔ ∃ n, ∀ k ≥ n, L.minimum k = L.minimum n := by
  rw [L.bounded]
  constructor
  · rintro ⟨b,bound⟩
    let s := (Finset.range (b+1)).filter (fun j => ∃ k, L.minimum k = j)
    have mem (k) : L.minimum k ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound k)),k,rfl⟩
    obtain ⟨j,hj,hi⟩ := s.exists_max_image id ⟨_,mem 0⟩
    obtain ⟨k,rfl⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨k,fun t ht => le_antisymm (hi _ (mem t)) (L.mono ht)⟩
  · rintro ⟨k,h⟩
    exact ⟨L.minimum k,fun n => (le_total n k).elim (fun e => L.mono e)
      (fun e => (h n e).le)⟩

variable (K : Type*) [Field K]

def matrix (n b : ℕ) : K := if L.cumulative n b then 1 else 0
def rank (N : ℕ) := Module.finrank K
  (Submodule.span K (Set.range (fun i : Fin (N+1) => L.matrix K i.val)))

theorem rank_eq (N : ℕ) : L.rank K N = Staircase.rank K L.minimum N := by
  have e : L.matrix K = fun n => Staircase.row K (L.minimum n) := by
    funext n b
    simp [matrix, Staircase.row,cut]
  rw [rank,e]
  rfl

theorem rank_theorem (N : ℕ) : L.rank K N = 1 + ∑ n ∈ Finset.range N, L.replace n := by
  simp only [rank_eq, replacement, Staircase.rank_formula K L.minimum L.mono]

theorem finite_rank : P = NP ↔ ∃ r, ∀ N, L.rank K N ≤ r := by
  simp only [rank_eq]
  exact Front.fixed.trans (L.bounded.trans
    (Staircase.bounded_rank K L.minimum L.mono).symm)

end Listing
end TTG
