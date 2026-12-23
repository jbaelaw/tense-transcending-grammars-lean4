import Mathlib.Data.Fintype.BigOperators

/-! Rigidity of a common quarter-turn on oriented Boolean cube edges.
    Only endpoint data are assumed. No machine, circuit or uniformity claim. -/
set_option autoImplicit false
namespace TTG.SideReview.Cube
open Finset
abbrev Vertex (n : ℕ) := Fin n → Bool
abbrev Row := Bool × Bool
variable {n : ℕ}
def up (x : Vertex n) (i : Fin n) : Vertex n := Function.update x i true
def turn (p : Row) : Row := (!p.1, Bool.xor p.1 p.2)
def phase (k : Fin 4) (p : Row) : Row :=
  match k with
  | 0 => p
  | 1 => turn p
  | 2 => turn (turn p)
  | 3 => turn (turn (turn p))
def count (F : Vertex n → Bool) : ℕ := ∑ x : Vertex n, (F x).toNat

/-- The same k applies to every oriented edge. The source endpoint has bit i = 0. -/
def Aligned (k : Fin 4) (F G : Vertex n → Bool) : Prop :=
  ∀ x i, x i = false → (F x, F (up x i)) = phase k (G x, G (up x i))

theorem zero {F G : Vertex n → Bool} (hn : 0 < n) (h : Aligned 0 F G) : F = G := by
  funext x
  let i : Fin n := ⟨0,hn⟩
  cases hx : x i with
  | false => exact congrArg Prod.fst (h x i hx)
  | true =>
    let y := Function.update x i false
    have hy : y i = false := by simp [y]
    have e : up y i = x := by simp [up,y,← hx]
    have t : F (up y i) = G (up y i) := congrArg Prod.snd (h y i hy)
    rwa [e] at t

theorem half {F G : Vertex n → Bool} (hn : 2 ≤ n) (h : Aligned 2 F G) : False := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : j ≠ i := by intro e; have := congrArg Fin.val e; simp [i,j] at this
  let x : Vertex n := fun _ => false
  have hi := h x i rfl
  have hj := h (up x i) j (by simp [up,x,ne])
  have snd : ∀ p : Row, (phase 2 p).2 = !p.2 := by decide
  have fst : ∀ p : Row, (phase 2 p).1 = p.1 := by decide
  have a := (congrArg Prod.snd hi).trans (snd _)
  have b := (congrArg Prod.fst hj).trans (fst _)
  have c : G (up x i) = !G (up x i) := b.symm.trans a
  cases e : G (up x i) <;> simp [e] at c

theorem quarter {F G : Vertex n → Bool} (hn : 2 ≤ n) (h : Aligned 1 F G)
    (same : count F = count G) : False := by
  let z : Vertex n := fun _ => true
  let S := (univ : Finset (Vertex n)).erase z
  have hole : ∀ x ∈ S, ∃ i, x i = false := by
    intro x hx
    by_contra no
    apply (mem_erase.mp hx).1
    funext i
    cases e : x i with
    | true => rfl
    | false => exact (no ⟨i,e⟩).elim
  have inv : ∀ x ∈ S, F x = !G x := by
    intro x hx
    obtain ⟨i,t⟩ := hole x hx
    exact congrArg Prod.fst (h x i t)
  have size : S.card + 1 = 2^n := by
    have e := card_erase_add_one (mem_univ z)
    rw [card_univ, Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at e
    exact e
  have apart (P : Vertex n → Bool) :
      (∑ x ∈ S, (P x).toNat) + (P z).toNat = count P :=
    sum_erase_add _ (fun x => (P x).toNat) (mem_univ z)
  have sums : (∑ x ∈ S, (F x).toNat) + (∑ x ∈ S, (G x).toNat) = S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (1 : ℕ) := by
        refine sum_congr rfl (fun x hx => ?_)
        rw [inv x hx]
        cases G x <;> rfl
      _ = S.card := by simp
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  have big : S.card + 1 = 4 * 2^m := by
    rw [size,hm,pow_add]
    rfl
  have large : 0 < 2^m := Nat.pow_pos (by decide)
  have p := apart F
  have q := apart G
  have topInv : F z = !G z := by
    cases e : F z <;> cases d : G z <;> simp [e,d] at p q ⊢ <;> omega
  have allInv (x : Vertex n) : F x = !G x := by
    by_cases hx : x = z
    · exact hx.symm ▸ topInv
    · exact inv x (mem_erase.mpr ⟨hx,mem_univ _⟩)
  have fixed : ∀ x ∈ S, G x = true := by
    intro x hx
    obtain ⟨i,t⟩ := hole x hx
    have a : F (up x i) = Bool.xor (G x) (G (up x i)) := congrArg Prod.snd (h x i t)
    rw [allInv] at a
    cases d : G x <;> cases e : G (up x i) <;> simp [d,e] at a ⊢
  have ones : (∑ x ∈ S, (G x).toNat) = S.card := by
    calc
      _ = ∑ _x ∈ S, (1 : ℕ) := by
        refine sum_congr rfl (fun x hx => ?_)
        rw [fixed x hx]
        rfl
      _ = S.card := by simp
  have cap : (F z).toNat ≤ 1 := by cases F z <;> decide
  omega

/-- Counts force the phase and truth table, even if no shared success is assumed. -/
theorem count_rigidity {F G : Vertex n → Bool} (hn : 2 ≤ n) (k : Fin 4)
    (h : Aligned k F G) (same : count F = count G) : k = 0 ∧ F = G := by
  have ks : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases ks k with rfl | rfl | rfl | rfl
  · exact ⟨rfl,zero (by omega) h⟩
  · exact (quarter hn h same).elim
  · exact (half hn h).elim
  · have back : Aligned 1 G F := by
      intro x i hx
      have e : ∀ p : Row, phase 1 (phase 3 p) = p := by decide
      rw [h x i hx,e]
    exact (quarter hn back same.symm).elim

end TTG.SideReview.Cube

#print axioms TTG.SideReview.Cube.zero
#print axioms TTG.SideReview.Cube.half
#print axioms TTG.SideReview.Cube.quarter
#print axioms TTG.SideReview.Cube.count_rigidity
