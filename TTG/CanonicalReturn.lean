import TTG.Returns
import Mathlib.Order.PiLex

noncomputable section
open scoped Classical
open EtaVoyage EtaVoyage.Tense
namespace TTG.Boolean
variable {n : ℕ} (F : Formula n)

def Wins (u : Tense n) (w : Assignment n) := F w = true ∧ Extends u w

theorem exists_first {u : Tense n} (ok : viable F u) :
    ∃ a, Wins F u a ∧ ∀ w, Wins F u w → toLex a ≤ toLex w := by
  obtain ⟨w,h⟩ := (viable_iff F u).mp ok
  let C := Finset.univ.filter (Wins F u)
  have mem (b) : b ∈ C ↔ Wins F u b := by simp [C]
  obtain ⟨a,ha,least⟩ := C.exists_min_image toLex ⟨w,(mem w).mpr h⟩
  exact ⟨a,(mem a).mp ha,fun b t => least b ((mem b).mpr t)⟩

def canonical (u : Tense n) : Assignment n :=
  if ok : viable F u then (exists_first F ok).choose else fun i => (u i).getD true

theorem canonical_min {u : Tense n} (ok : viable F u) :
    Wins F u (canonical F u) ∧ ∀ w, Wins F u w → toLex (canonical F u) ≤ toLex w := by
  rw [canonical,dite_eq_left ok]
  exact (exists_first F ok).choose_spec

theorem canonical_ext (u : Tense n) : Extends u (canonical F u) := by
  by_cases h : viable F u
  · exact (canonical_min F h).1.2
  · intro i b e; simp [canonical,h,e]

theorem canonical_solves : Solves F (canonical F) :=
  fun _ yes => (canonical_min F ((viableBool_eq_true _ _).mp yes)).1.1

theorem canonical_saves : Saves (canonical F) := by
  refine ⟨canonical_ext F,fun w => (extends_complete_iff _ _).mp (canonical_ext F _),?_⟩
  intro u v le fits
  have lift : ∀ w, Wins F v w → Wins F u w :=
    fun _ h => ⟨h.1,fun i b e => h.2 _ _ (le i b e)⟩
  by_cases h : viable F u
  · have sol : Wins F v (canonical F u) := ⟨(canonical_min F h).1.1,fits⟩
    have ok : viable F v := ⟨_,sol⟩
    exact toLex.injective (le_antisymm ((canonical_min F ok).2 _ sol)
      ((canonical_min F h).2 _ (lift _ (canonical_min F ok).1)))
  · have no : ¬ viable F v := fun ⟨w,s⟩ => h ⟨w,lift w s⟩
    funext i
    cases e : v i with
    | none =>
      have p : u i = none := by
        cases hu : u i with
        | none => rfl
        | some a => exact False.elim (by simpa [e] using le i _ hu)
      simp [canonical,no,h,e,p]
    | some a => exact (canonical_ext F v i a e).trans (fits i a e).symm

theorem canonical_eq {u : Tense n} {w : Assignment n} (ok : Wins F u w)
    (pref : ∀ z, Wins F u z → ∀ i : Fin n, (∀ j < i, z j=w j) → w i=true → z i=true) :
    canonical F u = w := by
  obtain ⟨win,small⟩ := canonical_min F (show viable F u from ⟨_,ok⟩)
  apply toLex.injective
  rcases (small w ok).eq_or_lt with e|lt
  · exact e
  · obtain ⟨i,h,k⟩ := lt
    have e : canonical F u i = false ∧ w i = true := by
      exact Bool.lt_iff.mp k
    exact (Bool.false_ne_true (e.1.symm.trans (pref _ win i h e.2))).elim

/-- A single-coordinate test of the relation at the empty state reads the bit. -/
theorem equivalent_child {E : Tense n → Assignment n} (s : Saves E)
    (u : Tense n) (i : Fin n) (h : u i = none) (b : Bool) :
    related E u (Tense.refine u i b) ↔ E u i = b := by
  constructor
  · intro e
    change E u = _ at e
    rw [e]
    exact ((extends_refine_iff h).mp (s.1 _)).2
  · intro e
    exact (s.2.2 u _ (pin_below h b) ((extends_refine_iff h).mpr ⟨s.1 _,e⟩)).symm

end TTG.Boolean
