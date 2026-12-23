import Side.Wires
import TTG.CanonicalReturn
import Mathlib.Logic.Equiv.Fin.Basic

/-! The inputs have one leading marker and p rows of t bits each.
    The output is true exactly when the marker agrees with row equality. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Note EtaVoyage TTG.Boolean
namespace Side.Experiment
variable {p t : ℕ}

abbrev Data (p t : ℕ) := Fin (p*t) → Bool
abbrev Label (t : ℕ) := Fin t → Bool
abbrev index (i : Fin p) (j : Fin t) := finProdFinEquiv (i,j)

def Identical (a : Data p t) := ∀ i i' : Fin p, ∀ j : Fin t, a (index i j) = a (index i' j)
def repeatRow (p : ℕ) (x : Label t) : Data p t := fun j => x (finProdFinEquiv.symm j).2
@[simp] theorem cell (x : Label t) (i : Fin p) (j : Fin t) :
    repeatRow p x (index i j) = x j := by simp [repeatRow,index]

theorem agree (p) (x : Label t) : Identical (repeatRow p x) := by
  intro i i' j
  simp

def assignment (a : Data p t) (b : Bool) : Assignment (p*t+1) := Fin.cases b a
def partialRow (a : Data p t) : Tense (p*t+1) := Fin.cases none (fun i => some (a i))
def pinned (a : Data p t) := Tense.complete (assignment a true)

def check (first : Fin p) (l : List (Fin p × Fin t)) : Term (p*t+1) :=
  l.foldr (fun x z => .both (Term.same (.var (index x.1 x.2).succ)
    (.var (index first x.2).succ)) z) .yes

theorem check_cost (first : Fin p) (l : List (Fin p × Fin t)) :
    (check first l).cost = 8*l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold check at *
    simp only [List.foldr_cons,List.length_cons,Term.cost,Term.same,Nat.mul_add] at *
    omega

theorem check_sem (first : Fin p) (l : List (Fin p × Fin t)) (a : Data p t) (b : Bool) :
    (check first l).sem (assignment a b) = true ↔
      ∀ x ∈ l, a (index x.1 x.2) = a (index first x.2) := by
  induction l with
  | nil => simp [check,Term.sem]
  | cons x l ih =>
    change (Term.sem _ (Term.both (Term.same (.var (index x.1 x.2).succ)
      (.var (index first x.2).succ)) (check first l)) = true) ↔ _
    rw [Term.sem,Bool.and_eq_true,Term.same_ok,ih]
    simp [Term.sem,assignment]

def test (first : Fin p) (t : ℕ) : Term (p*t+1) :=
  Term.same (.var 0) (check first (Finset.univ : Finset (Fin p × Fin t)).toList)

theorem test_cost (first : Fin p) (t : ℕ) : (test first t).cost = 16*(p*t)+9 := by
  simp only [test,Term.same,Term.cost,check_cost,Finset.length_toList,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin]
  omega

theorem test_ok (first : Fin p) (a : Data p t) (b : Bool) :
    (test first t).sem (assignment a b) = true ↔ (b = true ↔ Identical a) := by
  rw [test,Term.same_ok]
  change b = _ ↔ _
  rw [Bool.eq_iff_iff,check_sem]
  simp only [Finset.mem_toList,Finset.mem_univ,true_implies]
  have h : (∀ x : Fin p × Fin t, a (index x.1 x.2) = a (index first x.2)) ↔ Identical a :=
    ⟨fun q i i' j => (q (i,j)).trans (q (i',j)).symm,fun q x => q x.1 first x.2⟩
  rw [h]

structure Device (p t : ℕ) where
  s : Board (p*t+1)
  o : ℕ
  size : s.size = 16*(p*t)+9
  valid : (s.net o).Valid
  spec : ∀ (a : Data p t) b, (s.net o).value (assignment a b) = true ↔ (b = true ↔ Identical a)

theorem exists_device (p t : ℕ) (hp : 0 < p) : Nonempty (Device p t) := by
  let i : Fin p := ⟨0,hp⟩
  obtain ⟨s,o,a,v,h⟩ := Board.realize (test i t)
  exact ⟨s,o,a.trans (test_cost i t),v,fun x b => by rw [h]; exact test_ok i x b⟩

abbrev Device.C (d : Device p t) := d.s.net d.o
def sol {n : ℕ} (F : Formula n) (u : Tense n) := {w | Wins F u w}

theorem binding (d : Device p t) (a : Data p t) :
    (sol d.C.value (partialRow a) = sol d.C.value (pinned a) ↔ Identical a) ∧
      (Truth d.C.value (pinned a) = true ↔ Identical a) := by
  have endVal : d.C.value (assignment a true) = true ↔ Identical a := by
    simpa using d.spec a true
  have extendsPart (b : Bool) : Tense.Extends (partialRow a) (assignment a b) := by
    intro i u h
    cases i using Fin.cases
    · simp [partialRow] at h
    · simpa [assignment] using (show a _ = u from by simpa [partialRow] using h)
  refine ⟨?_,(viableBool_eq_true _ _).trans ((viable_endpoint _ _).trans endVal)⟩
  constructor
  · intro eq
    by_contra bad
    have yes : assignment a false ∈ sol d.C.value (partialRow a) :=
      ⟨(d.spec a false).mpr (by simp [bad]),extendsPart false⟩
    rw [eq] at yes
    have ew := (Tense.extends_complete_iff _ _).mp yes.2
    have h := congrFun ew 0
    simp [assignment] at h
  · intro ok
    apply Set.ext
    intro (w : Assignment (p*t+1))
    change Wins _ _ w ↔ Wins _ _ w
    constructor
    · rintro ⟨hw,ha⟩
      have e : w = assignment a (w 0) := by
        funext i
        cases i using Fin.cases
        · rfl
        · exact ha _ _ rfl
      have wa : d.C.value (assignment a (w 0)) = true := congrArg d.C.value e.symm |>.trans hw
      have u : w 0 = true := ((d.spec a _).mp wa).mpr ok
      refine ⟨hw,(Tense.extends_complete_iff _ _).mpr ?_⟩
      rw [u] at e
      exact e
    · rintro ⟨hw,ha⟩
      exact ⟨hw,((Tense.extends_complete_iff _ _).mp ha).symm ▸ extendsPart true⟩

end Side.Experiment
