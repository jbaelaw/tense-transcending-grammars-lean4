import EtaVoyage.Tense
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max

/-! §§2, 6 and 7. All partial assignments, including holes in arbitrary positions. -/
open EtaVoyage EtaVoyage.Tense
namespace TTG.Boolean
variable {n : ℕ}
abbrev Rule (n : ℕ) := Tense n → Bool
abbrev Truth (F : Formula n) := viableBool F

def Below (u v : Tense n) := ∀ i b, u i = some b → v i = some b

theorem Below.refl (u : Tense n) : Below u u := fun _ _ => id
theorem Below.trans {u v w : Tense n} (a : Below u v) (b : Below v w) : Below u w :=
  fun i c e => b i c (a i c e)

theorem pin_below {u : Tense n} {i : Fin n} (e : u i = none) (b : Bool) :
    Below u (Tense.refine u i b) := by
  intro j c h
  have ne : j ≠ i := by rintro rfl; simp [e] at h
  simp [Tense.refine,ne,h]

abbrev Open (u : Tense n) := (holes u).Nonempty
abbrev first (u : Tense n) (h : Open u) := (holes u).min' h
abbrev child (u : Tense n) (h : Open u) (b : Bool) := Tense.refine u (first u h) b

theorem vacant (u : Tense n) (h : Open u) : u (first u h) = none :=
  (Finset.mem_filter.mp (Finset.min'_mem _ h)).2

theorem fewer (u : Tense n) (h : Open u) (b : Bool) :
    (holes (child u h b)).card < (holes u).card := by
  rw [child,holes_refine]
  exact Finset.card_erase_lt_of_mem (Finset.min'_mem _ h)

theorem split_truth (F : Formula n) (u : Tense n) (h : Open u) :
    Truth F u = (Truth F (child u h false) || Truth F (child u h true)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Truth,viableBool_eq_true,Bool.or_eq_true]
  exact viable_split F (vacant u h)

def fill (u : Tense n) : Assignment n := fun i => (u i).getD false

theorem full (F : Formula n) {u : Tense n} (h : ¬ Open u) : Truth F u = F (fill u) := by
  obtain ⟨w,rfl⟩ := exists_complete_of_holes_empty (Finset.not_nonempty_iff_eq_empty.mp h)
  exact Bool.eq_iff_iff.mpr ((viableBool_eq_true _ _).trans (viable_endpoint _ _))

def finish (d : Rule n) (u : Tense n) : Assignment n :=
  if h : Open u then finish d (child u h (d u)) else fill u
termination_by (holes u).card
decreasing_by exact fewer _ _ _

def act (r : Rule n) (u : Tense n) : Bool :=
  if h : Open u then !(r (child u h false)) else false

def update (F : Formula n) (r : Rule n) (u : Tense n) : Bool :=
  if h : Open u then r (child u h (act r u)) else F (fill u)

def returned (F : Formula n) (d : Rule n) (u : Tense n) : Bool := F (finish d u)

theorem ret_step (F : Formula n) (d : Rule n) {u : Tense n} (h : Open u) :
    returned F d u = returned F d (child u h (d u)) := by
  unfold returned
  rw [finish,dite_eq_left h]

theorem ret_end (F : Formula n) (d : Rule n) {u : Tense n} (h : ¬ Open u) :
    returned F d u = F (fill u) := by
  unfold returned
  rw [finish,dite_eq_right h]

theorem join (F : Formula n) (r : Rule n) {u : Tense n} (h : Open u) :
    update F r u = (r (child u h false) || r (child u h true)) := by
  simp only [update,act,dite_eq_left h]
  cases e : r (child u h false) <;> simp [e]

theorem truth_fixed (F : Formula n) : Truth F = update F (Truth F) := by
  funext u
  by_cases h : Open u
  · rw [join _ _ h,←split_truth]
  · simpa only [update,dite_eq_right h] using full F h

def OnCone (u : Tense n) (f g : Rule n) := ∀ v, Below u v → f v = g v

theorem step_iff_truth (F : Formula n) (r : Rule n) (u : Tense n) :
    OnCone u r (update F r) ↔ OnCone u r (Truth F) := by
  constructor
  · intro hs v le
    induction k : (holes v).card using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      rw [hs v le]
      by_cases h : Open v
      · rw [join F r h,split_truth F v h]
        have both (b : Bool) := ih _ ((fewer v h b).trans_eq k) _
          (le.trans (pin_below (vacant v h) b)) rfl
        rw [both false,both true]
      · rw [full F h,update,dite_eq_right h]
  · intro ht v le
    rw [ht v le,congrFun (truth_fixed F) v]
    by_cases h : Open v
    · rw [join _ _ h,join _ r h,ht _ (le.trans (pin_below (vacant v h) false)),
        ht _ (le.trans (pin_below (vacant v h) true))]
    · simp only [update,dite_eq_right h]

theorem step_iff_return (F : Formula n) (r : Rule n) (u : Tense n) :
    OnCone u r (update F r) ↔ OnCone u r (returned F (act r)) := by
  constructor
  · intro hs v le
    induction k : (holes v).card using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      rw [hs v le,update]
      split
      next h =>
        rw [ret_step F _ h]
        exact ih _ ((fewer v h _).trans_eq k) _
          (le.trans (pin_below (vacant v h) _)) rfl
      next h => exact (ret_end F _ h).symm
  · intro hr v le
    rw [hr v le,update]
    split
    next h => rw [ret_step F _ h,←hr _ (le.trans (pin_below (vacant v h) _))]
    next h => exact ret_end F _ h

theorem global_iff (f g : Rule n) : OnCone Tense.empty f g ↔ f = g :=
  ⟨fun a => funext fun v => a v (by simp [Below,Tense.empty]),fun e _ _ => congrFun e _⟩

theorem semantic_unique (F : Formula n) (r : Rule n) :
    (r = update F r ↔ r = Truth F) ∧
    (r = returned F (act r) ↔ r = Truth F) := by
  simp only [←global_iff,←step_iff_truth,←step_iff_return,and_self]

def Error (u : Tense n) (f g : Rule n) := ∃ v, Below u v ∧ f v ≠ g v

theorem error_cones (F : Formula n) (r : Rule n) (u : Tense n) :
    (Error u r (update F r) ↔ Error u r (returned F (act r))) ∧
    (Error u r (update F r) ↔ Error u r (Truth F)) := by
  have e (g) : Error u r g ↔ ¬ OnCone u r g := by simp [Error,OnCone]
  simp only [e,step_iff_return,←step_iff_truth, and_self]

def Weak (F : Formula n) (d : Rule n) :=
  ∀ u (h : Open u), Truth F u = true → Truth F (child u h (d u)) = true

theorem weak_iff (F : Formula n) (d : Rule n) :
    Weak F d ↔ returned F d = Truth F := by
  constructor
  · intro weak
    funext u
    induction k : (holes u).card using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      by_cases h : Open u
      · rw [ret_step _ d h,ih _ ((fewer u h _).trans_eq k) _ rfl]
        apply Bool.eq_iff_iff.mpr
        refine ⟨fun yes => ?_,weak u h⟩
        rw [split_truth _ _ h,Bool.or_eq_true]
        cases e : d u <;> rw [e] at yes
        · exact .inl yes
        · exact .inr yes
      · rw [ret_end _ _ h,full F h]
  · intro eq u h
    rw [←eq,ret_step _ _ h]
    exact id

def ActionLaw (F : Formula n) (d : Rule n) :=
  ∀ u (h : Open u), d u = !(returned F d (child u h false))

theorem action_iff (F : Formula n) (d : Rule n) :
    ActionLaw F d ↔ ∀ u, Open u → d u = act (Truth F) u := by
  constructor
  · intro law
    have eq : returned F d = Truth F := by
      apply (semantic_unique F _).1.mp
      funext u
      rw [update]
      split
      next h =>
        rw [ret_step _ _ h,act,dite_eq_left h,law u h]
      next h => exact ret_end _ _ h
    intro u h
    rw [act,dite_eq_left h,law u h,eq]
  · intro eq
    have weak : Weak F d := by
      intro u h yes
      rw [eq u h]
      have := congrFun (truth_fixed F) u
      rw [update,dite_eq_left h] at this
      exact this.symm.trans yes
    intro u h
    rw [eq u h,act,dite_eq_left h,(weak_iff F d).mp weak]

/-- The two-bit residual input ranges over the entire ternary cube. -/
def decode (y : Assignment (n+n)) : Tense n :=
  fun i => if y (Fin.castAdd n i) then some (y (Fin.natAdd n i)) else none

theorem onto : Function.Surjective (decode (n:=n)) := by
  intro u
  refine ⟨Fin.append (fun i => (u i).isSome) (fill u),?_⟩
  funext i
  simp only [decode, Fin.append_left, Fin.append_right,fill]
  cases u i <;> rfl

def residual (F : Formula n) (r : Rule n) : Formula (n+n) :=
  fun y => xor (r (decode y)) (update F r (decode y))

theorem residual_iff (F : Formula n) (r : Rule n) :
    Truth (residual F r) Tense.empty = false ↔ r = Truth F := by
  have e (u : Tense n) : xor (r u) (update F r u) = false ↔ r u = update F r u := by
    cases r u <;> cases update F r u <;> decide
  rw [←(semantic_unique F r).1,←Bool.not_eq_true,Truth,viableBool_eq_true,viable_empty]
  simp only [not_exists,Bool.not_eq_true,residual,e]
  exact ⟨fun h => funext fun u => by obtain ⟨y,rfl⟩ := onto u; exact h y,
    fun h y => congrFun h _⟩

end TTG.Boolean
