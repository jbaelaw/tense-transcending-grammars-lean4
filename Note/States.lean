import Note.Examples
import TTG.Semantics
open EtaVoyage EtaVoyage.Tense TTG.Boolean
noncomputable section
namespace Note.StateSpace
structure Flat where
  value : Option Bool
  deriving DecidableEq
instance : PartialOrder Flat where
  le x y := x.value = none ∨ x.value = y.value
  le_refl x := .inr rfl
  le_trans x y z a b := by
    rcases a with a|a
    · exact .inl a
    rcases b with b|b
    · exact .inl (a.trans b)
    exact .inr (a.trans b)
  le_antisymm x y a b := by
    cases x; cases y;congr 1
    rcases a with a|a <;> rcases b with b|b <;> first | exact a | exact b.symm | exact a.trans b.symm

theorem bottom_and_branches :
    (⟨none⟩ : Flat) ≤ ⟨some false⟩ ∧ (⟨none⟩ : Flat) ≤ ⟨some true⟩ ∧
    ¬ (⟨some false⟩ : Flat) ≤ ⟨some true⟩ ∧ ¬ (⟨some true⟩ : Flat) ≤ ⟨some false⟩ :=
  ⟨.inl rfl, .inl rfl, fun h => by rcases h with h|h <;> contradiction,
    fun h => by rcases h with h|h <;> contradiction⟩

structure State (I : Type*) where
  val : I → Option Bool
variable {I : Type*}

def embed (s : State I) : I → Flat := fun i => ⟨s.val i⟩
instance : PartialOrder (State I) :=
  PartialOrder.lift embed (by
    rintro ⟨a⟩ ⟨b⟩ h; congr 1
    exact funext (fun i => congrArg Flat.value (congrFun h i)))

def flatProduct (I : Type*) : State I ≃o (I → Flat) where
  toFun := embed
  invFun f := ⟨fun i => (f i).value⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem extension (u v : State I) :
    u ≤ v ↔ ∀ i, u.val i ≠ none → u.val i = v.val i := by
  change (∀ i, u.val i = none ∨ u.val i = v.val i) ↔ _
  simp [or_iff_not_imp_left]

theorem below {n} (u v : Tense n) : Below u v ↔ (⟨u⟩ : State (Fin n)) ≤ ⟨v⟩ := by
  rw [extension]
  constructor
  · intro h i e
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp e
    exact hb.trans (h i b hb).symm
  · intro h i b hb
    exact (h i (by simp [hb])).symm.trans hb

theorem incomparable :
    Foundations.pinX.holes.card = (holes ![none, some true]).card ∧
    ¬Below Foundations.pinX ![none, some true] ∧
    ¬Below ![none, some true] Foundations.pinX := by
  refine ⟨?_,fun h => ?_,fun h => ?_⟩
  · decide +kernel
  · have : (none : Option Bool) = some false := h 0 false rfl
    contradiction
  · have : (none : Option Bool) = some true := h 1 true rfl
    contradiction
end Note.StateSpace

namespace Note.PointError
def F (w : Assignment 2) := !w 0 && w 1
def empty : Tense 2 := fun _ => none
def line : Tense 2 := fun i => if i=0 then some false else none
def altered (v : Tense 2) : Bool :=
  (v 0).getD false == false && (v 1 == some true)
theorem truth (u : Tense 2) :
    Truth F u = true ↔ u 0 ≠ some true ∧ u 1 ≠ some false := by
  rw [Truth,viableBool_eq_true,viable_iff]
  constructor
  · rintro ⟨w,s,h⟩
    constructor
    · intro e; simp [F,h 0 true e] at s
    · intro e; simp [F,h 1 false e] at s
  · rintro ⟨x,y⟩
    refine ⟨![false,true], rfl, ?_⟩
    intro i b e
    fin_cases i
    · cases b
      · rfl
      · exact (x e).elim
    · cases b
      · exact (y e).elim
      · rfl
theorem changed (u : Tense 2) :
    (altered u ≠ Truth F u ↔ u = empty ∨ u = line) ∧
    ((u = empty ∨ u = line) → altered u = false ∧ Truth F u = true) := by
  have k : (u = empty ∨ u = line) ↔ u 0 ≠ some true ∧ u 1 = none := by
    constructor
    · rintro (rfl|rfl) <;> simp [empty,line]
    · rintro ⟨x,y⟩
      cases e : u 0 with
      | none => left;funext i;fin_cases i;exact e;exact y
      | some b =>
        cases b
        · right;funext i;fin_cases i;exact e;exact y
        · exact (x e).elim
  have q : Truth F u = decide (u 0 ≠ some true ∧ u 1 ≠ some false) :=
    Bool.eq_iff_iff.mpr (by simp [truth])
  rw [k,q,altered]
  cases u 0 with
  | none => cases u 1 with
    | none => decide
    | some b => cases b <;> decide
  | some b =>
    cases u 1 with
    | none => cases b <;> decide
    | some c => cases b <;> cases c <;> decide

theorem counterexample :
    finish (act altered) empty = ![true,true] ∧
    altered empty = update F altered empty ∧
    altered empty = returned F (act altered) empty ∧
    altered empty ≠ Truth F empty ∧
    Below empty line ∧ altered line ≠ update F altered line := by
  have h : Open empty := ⟨0,by simp [holes,empty]⟩
  have f : first empty h = 0 := le_bot_iff.mp (Finset.min'_le _ 0 (by simp [holes,empty]))
  have c (b) : child empty h b = (fun i => if i=0 then some b else none) := by
    rw [child,f];rfl
  have d : act altered empty = true := by rw [act,dite_eq_left h,c];rfl
  let v (b : Bool) : Tense 2 := fun i => if i=0 then some b else none
  have o (b) : Open (v b) := ⟨1,by simp [holes,v]⟩
  have j (b) : first (v b) (o b) = 1 := by
    have q := vacant _ (o b)
    generalize first (v b) (o b) = i at q ⊢
    fin_cases i <;> simp_all [v]
  have a (b) : act altered (v b) = true := by
    rw [act,dite_eq_left (o b),child,j];cases b <;> rfl
  have res : finish (act altered) empty = ![true,true] := by
    rw [finish,dite_eq_left h,d,c]
    change finish (act altered) (v true) = _
    rw [finish,dite_eq_left (o true),a,child,j,finish]
    have endp : ¬Open (Tense.refine (v true) 1 true) := by
      rintro ⟨i,k⟩;fin_cases i <;> simp_all [holes,v,Tense.refine]
    rw [dite_eq_right endp];funext i;fin_cases i <;> rfl
  refine ⟨res,?_,?_,(changed empty).1.mpr (.inl rfl),?_,?_⟩
  · rw [update,dite_eq_left h,d,c];rfl
  · rw [returned,res];rfl
  · simp [Below,empty]
  · change altered (v false) ≠ update F altered (v false)
    rw [update,dite_eq_left (o false),a,child,j];exact Bool.false_ne_true
end Note.PointError
end
