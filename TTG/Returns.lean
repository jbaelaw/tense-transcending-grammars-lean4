import TTG.Nine
import Mathlib.Data.Finset.Max

/-! §7. A relation initially has no chosen coordinate order or preferred bit. -/
noncomputable section
open scoped Classical
open EtaVoyage EtaVoyage.Tense
namespace TTG.Boolean
variable {n : ℕ}

def Saves (E : Tense n → Assignment n) : Prop :=
  (∀ u, Extends u (E u)) ∧ (∀ w, E (complete w) = w) ∧
  ∀ u v, Below u v → Extends v (E u) → E v = E u

def Solves (F : Formula n) (E : Tense n → Assignment n) :=
  ∀ u, Truth F u = true → F (E u) = true

structure Axioms (r : Tense n → Tense n → Prop) : Prop where
  equiv : Equivalence r
  separate : ∀ a b, r (complete a) (complete b) → a = b
  extend : ∀ u i, u i = none → ∃ b, r u (Tense.refine u i b)

def Star (F : Formula n) (r : Tense n → Tense n → Prop) :=
  ∀ u v, Below u v → u ≠ v → ∀ a b,
    r u (complete a) → r v (complete b) → F b = true → F a = true

namespace Axioms
variable {r : Tense n → Tense n → Prop} (R : Axioms r)
include R

theorem endpoint (u : Tense n) : ∃ a, r u (complete a) ∧ Extends u a := by
  induction k : (holes u).card using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases h : Open u
    · obtain ⟨b,e⟩ := R.extend u _ (vacant u h)
      obtain ⟨a,s,x⟩ := ih _ ((fewer u h b).trans_eq k) _ rfl
      exact ⟨a,R.equiv.trans e s,((extends_refine_iff (vacant u h)).mp x).1⟩
    · obtain ⟨w,rfl⟩ := exists_complete_of_holes_empty (Finset.not_nonempty_iff_eq_empty.mp h)
      exact ⟨w,R.equiv.refl _,(extends_complete_iff _ _).mpr rfl⟩

def E (u : Tense n) := (R.endpoint u).choose
theorem reaches (u : Tense n) : r u (complete (R.E u)) := (R.endpoint u).choose_spec.1
theorem extendsE (u : Tense n) : Extends u (R.E u) := (R.endpoint u).choose_spec.2

theorem unique {u : Tense n} {a : Assignment n} (e : r u (complete a)) : R.E u = a :=
  R.separate _ _ (R.equiv.trans (R.equiv.symm (R.reaches u)) e)

theorem iff_eq (u v : Tense n) : r u v ↔ R.E u = R.E v := by
  constructor
  · exact fun h => R.unique (R.equiv.trans h (R.reaches v))
  · intro e
    have h := R.reaches u
    rw [e] at h
    exact R.equiv.trans h (R.equiv.symm (R.reaches v))

theorem direction (u : Tense n) (i : Fin n) (h : u i = none) (b : Bool) :
    r u (Tense.refine u i b) ↔ R.E u i = b := by
  have bit (c) (e : r u (Tense.refine u i c)) : R.E u i = c := by
    rw [(R.iff_eq _ _).mp e]
    exact ((extends_refine_iff h).mp (R.extendsE _)).2
  refine ⟨bit b,fun e => ?_⟩
  obtain ⟨c,t⟩ := R.extend u i h
  rw [e.symm.trans (bit c t)]
  exact t

theorem saves : Saves R.E := by
  refine ⟨R.extendsE,fun w => R.unique (R.equiv.refl _),?_⟩
  intro u v le ext
  induction k : (holes u).card using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases e : u=v
    · rw [e]
    obtain ⟨i,ne⟩ := Function.ne_iff.mp e
    have hi : u i = none := by
      cases h : u i with
      | none => rfl
      | some b => exact False.elim (ne (h.trans (le i b h).symm))
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (show v i ≠ none from
      fun g => ne (hi.trans g.symm))
    have dir := (R.direction u i hi b).mpr (ext i b hb)
    have same := (R.iff_eq _ _).mp dir
    have next : Below (Tense.refine u i b) v := by
      intro j c p
      by_cases z : j=i
      · subst j; simp [Tense.refine] at p; exact hb.trans (congrArg some p)
      · exact le j c (by simpa [Tense.refine,z] using p)
    have lt : (holes (Tense.refine u i b)).card < (holes u).card := by
      rw [holes_refine]
      exact Finset.card_erase_lt_of_mem (by simp [holes,hi])
    exact (ih _ (lt.trans_eq k) _ next (same ▸ ext) rfl).trans same.symm

theorem solves (F : Formula n) (law : Star F r) : Solves F R.E := by
  intro u ok
  obtain ⟨w,win,ext⟩ := (viable_iff _ _).mp ((viableBool_eq_true _ _).mp ok)
  by_cases e : u = complete w
  · rw [e,R.saves.2.1]; exact win
  have below : Below u (complete w) := fun i b h => congrArg some (ext i b h)
  exact law u _ below e _ w (R.reaches u) (R.equiv.refl _) win

end Axioms

def related (E : Tense n → Assignment n) (u v : Tense n) := E u = E v

theorem relation_of_selector {F : Formula n} {E : Tense n → Assignment n}
    (s : Saves E) (sol : Solves F E) : Axioms (related E) ∧ Star F (related E) := by
  constructor
  · refine ⟨⟨fun _ => rfl,fun e => Eq.symm e,fun e g => Eq.trans e g⟩,?_,?_⟩
    · intro a b h
      simpa [related,s.2.1] using h
    · intro u i h
      exact ⟨E u i,(s.2.2 u _ (pin_below h _) ((extends_refine_iff h).mpr ⟨s.1 u,rfl⟩)).symm⟩
  · intro u v le _ a b ha hb ok
    have eq : E u = a := by simpa [related,s.2.1] using ha
    have e : E v = b := by simpa [related,s.2.1] using hb
    rw [←eq]
    apply sol
    rw [Truth, viableBool_eq_true,viable_iff]
    exact ⟨b,ok,fun i c h => by rw [←e]; exact s.1 v _ _ (le i c h)⟩

theorem selector_truth {F : Formula n} {E : Tense n → Assignment n}
    (s : Saves E) (sol : Solves F E) (u : Tense n) : F (E u) = Truth F u := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_,sol u⟩
  rw [Truth,viableBool_eq_true,viable_iff]
  exact ⟨_,h,s.1 u⟩

theorem finish_extends (d : Rule n) (u : Tense n) : Extends u (finish d u) := by
  induction k : (holes u).card using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rw [finish]
    split
    next h =>
      exact ((extends_refine_iff (vacant u h)).mp
        (ih _ ((fewer u h _).trans_eq k) _ rfl)).1
    next => exact fun i b h => by simp [fill,h]

def Jump (F : Formula n) (d : Rule n) (u : Tense n) :=
  returned F d u = false ∧ ∃ h : Open u, returned F d (child u h (!(d u))) = true

theorem no_jump_iff (F : Formula n) (d : Rule n) :
    (∀ u, ¬ Jump F d u) ↔ Weak F d := by
  rw [weak_iff]
  constructor
  · intro h
    funext u
    induction k : (holes u).card using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      by_cases a : Open u
      · have e (b) := ih _ ((fewer u a b).trans_eq k) _ rfl
        have v := ret_step F d a
        have other : returned F d u = false → returned F d (child u a (!(d u))) ≠ true :=
          fun no yes => h u ⟨no,a,yes⟩
        rw [split_truth F u a,←e false,←e true]
        revert v other
        cases d u <;> simp only [Bool.not_false,Bool.not_true] <;> cases returned F d u <;>
          cases returned F d (child u a false) <;> cases returned F d (child u a true) <;> decide
      · rw [ret_end F _ a,full F a]
  · rintro eq u ⟨no,h,yes⟩
    rw [eq,split_truth F u h] at no
    rw [eq] at yes
    cases e : d u <;> rw [e] at yes <;> simp at yes <;> simp [yes] at no

end TTG.Boolean

namespace TTG.Front
open Boolean

theorem no_discrepancy :
    P = NP ↔ ∃ g : Grammar, ∀ n (F : Circuit n) u,
       ¬ Jump F.eval (sectionAt (reads g) F) u := by
  constructor
  · intro eq
    obtain ⟨g,act⟩ := actions eq
    exact ⟨g,fun n F => (no_jump_iff _ _).mpr (selects act n F)⟩
  · rintro ⟨g,ok⟩
    exact weak_iff.mpr ⟨_,g.fast.precomp encode (fun _ => rfl),fun n F =>
      (no_jump_iff _ _).mp (ok n F)⟩

end TTG.Front
