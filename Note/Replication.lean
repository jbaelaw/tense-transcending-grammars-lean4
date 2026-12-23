import Note.Foundations
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

noncomputable section
open scoped Classical
open EtaVoyage EtaVoyage.Tense
namespace Note.Replication
open TTG.Boolean
variable {n : ℕ} (u : Tense n)
abbrev Mask := ↥(u.holes.powerset)
abbrev Fiber := {w : Assignment n // Extends u w}

def partialAt (w : Assignment n) (s : Mask u) : Tense n :=
  fun i => if i ∈ s.val then none else some (w i)

def flip (w : Assignment n) (s : Mask u) : Assignment n :=
  fun i => if i ∈ s.val then !(w i) else w i

def diff (w z : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => z i ≠ w i)

theorem outside (s : Mask u) {i : Fin n} {b} (h : u i = some b) : i ∉ s.val := by
  intro e
  have p := Finset.mem_powerset.mp s.property e
  simp [holes,h] at p

theorem interval {w : Assignment n} (fit : Extends u w) (v : Tense n) :
    (Below u v ∧ Extends v w) ↔ ∃ s : Mask u, partialAt u w s = v := by
  constructor
  · rintro ⟨le,ext⟩
    have sub : v.holes ⊆ u.holes := by
      intro i h
      have hi := (Finset.mem_filter.mp h).2
      cases e : u i with
      | none => simp [holes,e]
      | some b => have := le i _ e; simp [hi] at this
    refine ⟨⟨_,Finset.mem_powerset.mpr sub⟩,?_⟩
    funext i
    cases e : v i with
    | none => simp [partialAt,holes,e]
    | some b => simp [partialAt,holes,e,ext i _ e]
  · rintro ⟨s,rfl⟩
    constructor
    · exact fun i b e => by simp [partialAt,outside u s e,fit i b e]
    · intro i b e; unfold partialAt at e;split at e
      · contradiction
      · exact Option.some.inj e

variable (E : Tense n → Assignment n) (law : ∀ v, Extends v (E v))
def point (s : Mask u) := E (partialAt u (E u) s)

include law in
theorem same (s : Mask u) (i : Fin n) (h : i ∉ s.val) : point u E s i = E u i :=
  law _ _ _ (by simp [partialAt,h])

def invert (law : ∀ v, Extends v (E v)) (s : Mask u) : Fiber u :=
  ⟨flip u (point u E s) s,fun i b h => by
    have e := outside u s h
    simp [flip,e,same u E law s i e,law u i b h]⟩

def diffMask (law : ∀ v, Extends v (E v)) (w : Fiber u) : Mask u :=
  ⟨diff (E u) w.val,Finset.mem_powerset.mpr (by
    intro i h
    have ne := (Finset.mem_filter.mp h).2
    cases e : u i with
    | none => simp [holes,e]
    | some b => exact (ne ((w.property i b e).trans (law _ _ _ e).symm)).elim)⟩

def inverse (law : ∀ v, Extends v (E v)) (s : Mask u) : Fiber u :=
  ⟨flip u (E u) s,fun i b h => by simp [flip,outside u s h,law u i b h]⟩

theorem right (s : Mask u) : diffMask u E law (inverse u E law s) = s := by
  ext i
  by_cases h : i ∈ s.val <;> cases e : E u i <;>
    simp [diffMask,inverse,flip,diff,h]

theorem left (z : Fiber u) : inverse u E law (diffMask u E law z) = z := by
  apply Subtype.ext
  funext i
  cases a : E u i <;> cases b : z.val i <;> simp [inverse,flip,diffMask,diff,a,b]

theorem fixed_of_surjective (f : Mask u → Mask u)
    (onto : Function.Surjective f) (le : ∀ s, (f s).val ⊆ s.val) (s : Mask u) : f s = s := by
  have inj := Finite.injective_iff_surjective.mpr onto
  induction k : s.val.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_contra e
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨le s,fun h => e (Subtype.ext h)⟩)
    exact e (inj (ih _ (lt.trans_eq k) (f s) rfl))

theorem replication_bijection :
    ((∀ s : Mask u, point u E s = E u) ↔ Function.Bijective (invert u E law)) ∧
    (Function.Surjective (invert u E law) ↔ ∀ s : Mask u, point u E s = E u) := by
  have forward (h : ∀ s, point u E s = E u) : Function.Bijective (invert u E law) := by
    have e : invert u E law = inverse u E law := by
      funext s
      exact Subtype.ext (congrArg (fun w => flip u w s) (h s))
    rw [e]
    exact ⟨Function.LeftInverse.injective (right u E law),Function.RightInverse.surjective (left u E law)⟩
  have back (h : Function.Surjective (invert u E law)) : ∀ s, point u E s = E u := by
    let f := diffMask u E law ∘ invert u E law
    have onto : Function.Surjective f := (Function.RightInverse.surjective (right u E law)).comp h
    have le (s) : (f s).val ⊆ s.val := by
      intro i e
      by_contra a
      exact (Finset.mem_filter.mp e).2 (by simp [invert,flip,a,same u E law _ _ a])
    intro s
    funext i
    by_cases hi : i ∈ s.val
    · have mem : i ∈ (f s).val := by rw [fixed_of_surjective u f onto le];exact hi
      have ne : flip u (point u E s) s i ≠ E u i := (Finset.mem_filter.mp mem).2
      simp only [flip,ite_eq_left hi] at ne
      revert ne;cases point u E s i <;> cases E u i <;> decide
    · exact same _ _ law _ _ hi
  exact ⟨⟨forward,fun h => back h.2⟩,⟨back,fun h => (forward h).2⟩⟩
end Note.Replication
