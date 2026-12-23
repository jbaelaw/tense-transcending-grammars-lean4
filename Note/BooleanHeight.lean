import Note.Free
import Note.Foundations
open Prices Prices.Exchange EtaVoyage EtaVoyage.Tense TTG.Boolean
open scoped Prices.Exchange Classical
namespace Note.BooleanHeight
open Note.Free
noncomputable section
variable {n : ℕ} (F : Formula n)

def realBit (b : Bool) : ℝ := if b then 1 else 0
def σ (F : Formula n) (u : Tense n) := realBit (Truth F u)
def E (F : Formula n) := finish (act (Truth F))

structure Height (F : Formula n) (h : Tense n → ℝ) : Prop where
  range : ∀ u, 0 ≤ h u ∧ h u ≤ 1
  endpoint : ∀ w, h (complete w) = realBit (F w)
  mono : ∀ u i, u i = none → ∀ b, h (Tense.refine u i b) ≤ h u

theorem self_return (u : Tense n) : F (E F u) = Truth F u :=
  congrFun (((semantic_unique F (Truth F)).2.mpr rfl).symm) u

theorem endpoint (w : Assignment n) : E F (complete w) = w := by
  unfold E
  rw [finish,dite_eq_right (show ¬Open (complete w) by simp [Open,holes,complete])]
  rfl

theorem recurrence (u : Tense n) (h : Open u) :
    E F u = E F (child u h (!(F (E F (child u h false))))) := by
  rw [self_return F]
  unfold E
  rw [finish,dite_eq_left h]
  simp only [act,dite_eq_left h]

theorem least : IsLeast {h | Height F h} (σ F) := by
  constructor
  · constructor
    · intro u;unfold σ realBit;split <;> simp
    · intro w;unfold σ;rw [← self_return,endpoint]
    · intro u i e b
      unfold σ
      rw [Foundations.truth_at F u i e]
      cases b <;> cases Truth F (Tense.refine u i false) <;>
        cases Truth F (Tense.refine u i true) <;> simp [realBit]
  · intro h hh u
    change Height F h at hh
    induction k : u.holes.card using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      by_cases o : Open u
      · have step (b) : σ F (child u o b) ≤ h u :=
          (ih _ ((fewer u o b).trans_eq k) _ rfl).trans (hh.mono _ _ (vacant u o) _)
        have a := step false
        have z := step true
        unfold σ at *
        rw [split_truth F u o]
        cases t : Truth F (child u o false) <;> simp [t] at a ⊢ <;> assumption
      · obtain ⟨w,rfl⟩ := exists_complete_of_holes_empty (Finset.not_nonempty_iff_eq_empty.mp o)
        unfold σ
        rw [← self_return,endpoint,hh.endpoint]

theorem bool_min_height (u : Tense n) :
    IsLeast {y | ∃ h, Height F h ∧ h u = y} (realBit (F (E F u))) := by
  rw [self_return F]
  refine ⟨⟨σ F,(least F).1,rfl⟩,?_⟩
  rintro _ ⟨h,hh,rfl⟩
  exact (least F).2 hh u

inductive Move (F : Formula n) : Rel (Bag (Tense n))
  | upper (u) : Move F 0 (gen u) 1
  | lower (u) : Move F (gen u) 0 0
  | child (u i) (e : u i = none) (b) : Move F (gen u) (gen (Tense.refine u i b)) 0
  | inEnd (w) : Move F 0 (gen (complete w)) (realBit (F w))
  | outEnd (w) : Move F (gen (complete w)) 0 (-realBit (F w))

abbrev R := Generated (Move F)
theorem rules : Rules Single (R F) :=
  Generated.rules (bag_build (Move.upper (F:=F))) (fun p _ => p)

theorem lift {h} (v : Height F h) : Value Single (R F) (Free.total h) := by
  refine ⟨total_zero _,total_add _,fun _ _ => rfl,Generated.pay _ (total_zero _)
    (total_add _) (total_nonneg fun x => (v.range x).1) ?_⟩
  intro a b c p
  cases p with
  | upper u => simpa using (v.range u).2
  | lower u => simpa using (v.range u).1
  | child u i e b => simpa using v.mono _ _ e b
  | inEnd w | outEnd w => simp [v.endpoint]

theorem restrict {f} (v : Value Single (R F) f) : Height F (f ∘ gen) := by
  constructor
  · intro u
    exact ⟨v.nonneg (rules F) _,by simpa [v.zero] using v.pay (.step (.upper u))⟩
  · intro w
    have a := v.pay (.step (.inEnd w))
    have b := v.pay (.step (.outEnd w))
    rw [v.zero] at a b
    simp only [Function.comp_apply];linarith
  · intro u i e b
    simpa using v.pay (.step (.child u i e b))

def restriction : {f // Value Single (R F) f} ≃ {h // Height F h} where
  toFun f := ⟨f.val ∘ gen,restrict F f.property⟩
  invFun h := ⟨Free.total h.val,lift F h.property⟩
  left_inv f := Subtype.ext (total_unique f.property.zero f.property.plus).symm
  right_inv _h := Subtype.ext (funext fun _ => total_gen _ _)

theorem polarity (u : Tense n) :
    Truth F u = true ↔ ∃ c < (0 : ℝ), Extend Single (R F) 0 (gen u) 0 0 0 c := by
  have k : Truth F u = true ↔ ¬Safe (Extend Single (R F) 0 (gen u) 0) := by
    rw [extend_iff trivialLF (rules F)]
    constructor
    · rintro e ⟨f,v,b⟩
      have h := (least F).2 (restrict F v) u
      simp [v.zero] at b
      simp [σ,realBit,e] at h
      linarith
    · intro h
      by_contra x
      exact h ⟨_,lift F (least F).1,by simp [σ,realBit,x]⟩
  rw [k,Safe];push Not
  exact exists_congr fun _ => and_comm

theorem reverse_test (u : Tense n) : Safe (Extend Single (R F) (gen u) 0 0) :=
  (extend_iff trivialLF (rules F) _ _ _).mpr ⟨_,lift F (least F).1,by
    simpa using ((least F).1.range u).1⟩

def large (u : Tense n) : ℝ := if Open u then 1 else realBit (F (fill u))
theorem large_admissible : Height F (large F) := by
  have ran (u) : 0 ≤ large F u ∧ large F u ≤ 1 := by
    unfold large realBit;split_ifs <;> simp
  refine ⟨ran,?_,?_⟩
  · intro w
    rw [large,ite_eq_right (show ¬Open (complete w) by simp [Open,holes,complete])]
    rfl
  · intro u i e b
    conv_rhs => rw [large,ite_eq_left (show Open u from ⟨i,by simp [holes,e]⟩)]
    exact (ran _).2

end
end Note.BooleanHeight
