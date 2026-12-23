import Side.Cut
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false
open EtaVoyage.Observation Finset
open scoped Classical
noncomputable section
namespace Side
variable {k m : ℕ} {L : Signature}

def edge (t : Records L m) (i j : Fin m) :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
  ∃ z ∈ t, ∃ a b, z.2 a = i ∧ z.2 b = j

/-- Vertex elimination form of treewidth. At each pivot the boundary of
    its component among vertices eliminated so far has at most k vertices.
    A larger closed prefix piece with the same bound is equally valid. -/
def Width (t : Records L m) (k : ℕ) : Prop :=
  ∃ f : Fin m → ℕ, Function.Injective f ∧ ∀ v,
    ∃ A S : Finset (Fin m), v ∈ A ∧ (∀ i ∈ A, f i ≤ f v) ∧
      (∀ i ∈ S, f v < f i) ∧ S.card ≤ k ∧
      ∀ i ∈ A, ∀ j, edge t i j → j ∈ A ∨ j ∈ S

def colors (A S : Finset (Fin m)) (i : Fin m) :=
  if i ∈ S then Zone.wall else if i ∈ A then Zone.left else Zone.right

def uniformOn (z : Fin m → Zone) (a b : Fin m) : Prop :=
  ∀ x y : Fin m, a ≤ x → y ≤ b → x.val+1 = y.val → z x = z y

theorem chain {z : Fin m → Zone} {a b : Fin m} (ab : a ≤ b)
    (h : uniformOn z a b) : z a = z b := by
  induction gap : (b.val - a.val) generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    rw [this]
  | succ n ih =>
    let j : Fin m := ⟨b.val-1,by omega⟩
    have le : a ≤ j := by change a.val ≤ b.val-1;omega
    have ub : j ≤ b := by change b.val-1 ≤ b.val;omega
    exact (ih le (fun x y u v => h x y u (v.trans ub)) (by dsimp [j];omega)).trans
      (h j b le le_rfl (by dsimp [j];omega))

theorem constant_between {t : Records L m} {S A : Finset (Fin m)}
    (step : ∀ i ∈ A, ∀ j, edge t i j → j ∈ A ∨ j ∈ S)
    {i j : Fin m} (ij : i ≤ j) (free : ∀ r, i ≤ r → r ≤ j → r ∉ S) :
    colors A S i = colors A S j := by
  apply chain ij
  intro x y a b e
  have xy : x ≤ y := by omega
  have nx := free x a (xy.trans b)
  have ny := free y (a.trans xy) b
  have ok : x ∈ A ↔ y ∈ A := ⟨fun p => (step x p y (.inl e)).resolve_right ny,
    fun p => (step y p x (.inr (.inl e))).resolve_right nx⟩
  simp [colors,nx,ny,ok]

def levels (S : Finset (Fin m)) (small : S.card ≤ k) (x : Fin m) : Fin (2*k+1) :=
  ⟨(S.filter (· < x)).card + (S.filter (· ≤ x)).card,by
    have a := (card_filter_le S (· < x)).trans small
    have b := (card_filter_le S (· ≤ x)).trans small
    omega⟩

theorem levels_mono (S : Finset (Fin m)) (small : S.card ≤ k) :
    Monotone (levels S small) := by
  intro i j h
  have sub : S.filter (· < i) ⊆ S.filter (· < j) := fun _ a =>
    mem_filter.mpr ⟨(mem_filter.mp a).1,lt_of_lt_of_le (mem_filter.mp a).2 h⟩
  have sub' : S.filter (· ≤ i) ⊆ S.filter (· ≤ j) := fun _ a =>
    mem_filter.mpr ⟨(mem_filter.mp a).1,le_trans (mem_filter.mp a).2 h⟩
  exact Nat.add_le_add (card_le_card sub) (card_le_card sub')

theorem levels_free {S : Finset (Fin m)} {small : S.card ≤ k} {i j : Fin m}
    (ij : i < j) (same : levels S small i = levels S small j) :
    ∀ r, i ≤ r → r ≤ j → r ∉ S := by
  have sub : S.filter (· < i) ⊆ S.filter (· < j) := fun x h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,lt_trans (mem_filter.mp h).2 ij⟩
  have sub' : S.filter (· ≤ i) ⊆ S.filter (· ≤ j) := fun x h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,le_trans (mem_filter.mp h).2 ij.le⟩
  have a := card_le_card sub
  have b := card_le_card sub'
  have e := congrArg Fin.val same
  simp only [levels] at e
  have l := eq_of_subset_of_card_le sub (by omega)
  have p := eq_of_subset_of_card_le sub' (by omega)
  intro r x y h
  by_cases ri : r = i
  · subst r
    have w : i ∈ S.filter (· < j) := mem_filter.mpr ⟨h,ij⟩
    rw [← l] at w
    exact lt_irrefl _ (mem_filter.mp w).2
  · have w : r ∈ S.filter (· ≤ j) := mem_filter.mpr ⟨h,y⟩
    rw [← p] at w
    exact ri (le_antisymm (mem_filter.mp w).2 x)

theorem makeCut {t : Records L m} {S A : Finset (Fin m)}
    (small : S.card ≤ k) (step : ∀ i ∈ A, ∀ j, edge t i j → j ∈ A ∨ j ∈ S) :
    ∃ D : Cut (2*k+1) m, D.Local t ∧ ∀ i, D.kind (D.tone i) = colors A S i := by
  let w := levels S small
  have eq : ∀ i j, w i = w j → colors A S i = colors A S j := by
    intro i j e
    rcases lt_trichotomy i j with h|rfl|h
    · exact constant_between step h.le (levels_free h e)
    · rfl
    · exact (constant_between step h.le (levels_free h e.symm)).symm
  let kind := fun a => if h : ∃ i, w i = a then colors A S h.choose else Zone.left
  have correct (i) : kind (w i) = colors A S i := by
    have h : ∃ j, w j = w i := ⟨i,rfl⟩
    rw [show kind (w i) = _ from dite_eq_left h]
    exact eq _ _ h.choose_spec
  have single : ∀ i j, w i = w j → kind (w i) = .wall → i = j := by
    intro i j e h
    rw [correct] at h
    have mem : i ∈ S := by by_contra a; simp [colors,a] at h; split at h <;> contradiction
    rcases lt_trichotomy i j with l|l|l
    · exact (levels_free l e i le_rfl l.le mem).elim
    · exact l
    · exact (levels_free l e.symm i l.le le_rfl mem).elim
  let D : Cut (2*k+1) m := ⟨w,levels_mono S small,kind,single⟩
  refine ⟨D,?_,correct⟩
  intro z hz
  by_cases l : D.Lft z.2
  · exact Or.inl l
  · unfold Cut.Lft at l
    push Not at l
    obtain ⟨j,hj⟩ := l
    right
    intro i hi
    change kind (w _) = _ at hj hi
    rw [correct] at hj hi
    have a : z.2 i ∈ A := by by_contra h; simp [colors,h] at hi; split at hi <;> contradiction
    rcases step _ a _ (.inr (.inr ⟨z,hz,i,j,rfl,rfl⟩)) with b|b
    · simp [colors,b] at hj; split at hj <;> contradiction
    · simp [colors,b] at hj

namespace Cut
def last (D : Cut k m) (a : Fin k) : Option (Fin m) :=
  let S := Finset.univ.filter (fun i => D.tone i = a)
  if h : S.Nonempty then some (S.max' h) else none

def code (D : Cut k m) := (D.kind,D.last)

theorem identifies {D E : Cut k m} (h : D.last = E.last) (x : Fin m) :
    E.tone x ≤ D.tone x := by
  let S := Finset.univ.filter (fun i => D.tone i = D.tone x)
  have ne : S.Nonempty := ⟨x, by simp [S]⟩
  have f : E.last (D.tone x) = some (S.max' ne) := by
    rw [← h]
    exact dite_eq_left ne
  let T := Finset.univ.filter (fun i => E.tone i = D.tone x)
  change (if ht : T.Nonempty then some (T.max' ht) else none) = _ at f
  split at f
  next ht =>
    have z := (mem_filter.mp (max'_mem _ ht)).2
    rw [Option.some.inj f] at z
    exact (E.mono (le_max' _ _ (show x ∈ S by simp [S]))).trans_eq z
  next => contradiction

theorem code_inj : Function.Injective (@code k m) := by
  intro D E h
  have e : D.last = E.last := congrArg Prod.snd h
  have a : D.tone = E.tone := funext fun x => le_antisymm (identifies e.symm x) (identifies e x)
  have b : D.kind = E.kind := congrArg Prod.fst h
  cases D; cases E; congr

end Cut
end Side
