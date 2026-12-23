import WordRule.Local
import NPComplete.CookLevin.Classes

/-!
Endpoint semantics for arbitrary verifiers and finite binary words.
The same reader is used for the prediction, the actual next state,
and the result of following that state. No normal form is fixed.
-/
namespace WordRule

open TensePolicy
open NPComplete.CookLevin (InP InNP pairBits TM0ComputableInPolyTime)

abbrev Word := List Bool
abbrev Verifier := Word → Word → Bool
abbrev Reader := Word → Word → Bool
abbrev Bound := Polynomial ℕ

def clock (p : Bound) (x : Word) := p.eval x.length

def valid (p : Bound) (x u : Word) : Prop := u.length ≤ clock p x

def accepts (p : Bound) (V : Verifier) (x : Word) : Prop :=
  ∃ w : Word, w.length ≤ clock p x ∧ V x w = true

def possible (p : Bound) (V : Verifier) (x u : Word) : Prop :=
  ∃ w : Word, (u ++ w).length ≤ clock p x ∧ V x (u ++ w) = true

def put (u : Word) (b : Bool) : Word := u ++ [b]

def active (p : Bound) (V : Verifier) (x u : Word) : Prop :=
  V x u = false ∧ u.length < clock p x

def process (p : Bound) (V : Verifier) (x : Word) : World where
  State := Word
  next u v := active p V x u ∧ ∃ b, v=put u b
  goal u := valid p x u ∧ V x u = true
  terminal := by
    intro u v step done
    exact Bool.false_ne_true (step.1.1.symm.trans done.2)

def selected (r : Reader) (x u : Word) := !(r x (put u false))

def policy (p : Bound) (V : Verifier) (r : Reader) (x : Word) (u : Word) : Word :=
  if V x u || decide (clock p x ≤ u.length) then u else put u (selected r x u)

theorem at_open (p : Bound) (V : Verifier) (r : Reader) (x u : Word)
    (openNow : active p V x u) :
    policy p V r x u = put u (selected r x u) := by
  simp [policy,openNow.1,Nat.not_le_of_lt openNow.2]

theorem legal (p : Bound) (V : Verifier) (r : Reader) (x : Word) :
    (process p V x).Legal (policy p V r x) := by
  intro u
  change Word at u
  by_cases go : active p V x u
  · exact .inl ⟨go,_,at_open _ _ _ _ _ go⟩
  right
  refine ⟨?_,fun _ edge => go edge.1⟩
  change policy p V r x u = u
  unfold active at go
  cases h : V x u with
  | true => simp [policy,h]
  | false =>
    have endpt : clock p x ≤ u.length := Nat.le_of_not_lt (fun a => go ⟨h,a⟩)
    simp [policy,h,endpt]

theorem permitted (p : Bound) (V : Verifier) (x u : Word)
    (go : active p V x u) (b : Bool) : valid p x (put u b) := by
  simpa [valid,put] using (show u.length+1 ≤ clock p x from go.2)

theorem path_iff (p : Bound) (V : Verifier) (x u : Word) :
    (process p V x).Possible u ↔ possible p V x u := by
  constructor
  · intro path
    induction path with
    | here win => exact ⟨[],by simpa only [valid,List.append_nil] using win.1,
        by simpa only [List.append_nil] using win.2⟩
    | @via a b edge _ ih =>
      obtain ⟨_,bit,rfl⟩ := edge
      obtain ⟨w,hw,ok⟩ := ih
      exact ⟨bit::w,by simpa [put] using hw,by simpa [put] using ok⟩
  rintro ⟨w,hw,ok⟩
  induction w generalizing u with
  | nil => exact .here ⟨by simpa [valid] using hw,by simpa using ok⟩
  | cons b w ih =>
    have lt : u.length < clock p x := by simp at hw; omega
    cases h : V x u with
    | true => exact .here ⟨lt.le,h⟩
    | false =>
      refine .via (y:=put u b) ⟨⟨h,lt⟩,b,rfl⟩ (ih _ ?_ ?_)
      · simpa [put] using hw
      · simpa [put] using ok

/-- The endpoint and one actual next state. The other child is consulted
    only by the same policy before it writes this next state. -/
def SelfLaw (p : Bound) (V : Verifier) (r : Reader) : Prop :=
  ∀ x u, valid p x u →
    r x u = (if V x u || decide (clock p x ≤ u.length) then V x u
             else r x (put u (selected r x u)))

def ReportsOwnPath (p : Bound) (V : Verifier) (r : Reader) : Prop :=
  ∀ x u, valid p x u → (r x u = true ↔ (process p V x).Wins (policy p V r x) u)

theorem reports_iff (p : Bound) (V : Verifier) (r : Reader) :
    SelfLaw p V r ↔ ReportsOwnPath p V r := by
  constructor
  · intro law x u ok
    induction h : clock p x - u.length using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      have here := law x u ok
      by_cases go : active p V x u
      · have live := permitted p V x u go (selected r x u)
        have smaller : clock p x - (put u (selected r x u)).length < n := by
          have := go.2
          simp [put]; omega
        have along := World.next_value (legal p V r x)
          (show (process p V x).next u (put u false) from ⟨go,false,rfl⟩)
        have same : policy p V r x u = put u (selected r x u) := at_open _ _ _ _ _ go
        rw [along,same]
        simp only [go.1,decide_eq_false (Nat.not_le_of_lt go.2)] at here
        rw [here]
        exact ih _ smaller _ live rfl
      · have stop : (V x u || decide (clock p x ≤ u.length)) = true := by
          unfold active at go
          cases a : V x u <;> simp [a] at go ⊢
          exact go
        simp only [stop,↓reduceIte] at here
        rw [here]
        constructor
        · exact fun yes => .here ⟨ok,yes⟩
        intro win
        cases win with
        | here terminal => exact terminal.2
        | via edge _ => exact (go edge.1.1).elim
  · intro report x u ok
    apply Bool.eq_iff_iff.mpr
    rw [report x u ok]
    split
    next stop =>
      have no : ¬active p V x u := by
        rintro ⟨h,lt⟩
        simp [h,Nat.not_le_of_lt lt] at stop
      constructor
      · intro h
        cases h with
        | here done => exact done.2
        | via edge _ => exact (no edge.1.1).elim
      exact fun h => .here ⟨ok,h⟩
    next no =>
      have go : active p V x u := by simpa [active] using no
      rw [report _ _ (permitted p V x u go _)]
      have along := World.next_value (legal p V r x)
        (show (process p V x).next u (put u false) from ⟨go,false,rfl⟩)
      rw [at_open _ _ _ _ _ go] at along
      exact along

theorem observes (p : Bound) (V : Verifier) (r : Reader)
    (h : ReportsOwnPath p V r) (x : Word) :
    (process p V x).Observes (policy p V r x) := by
  rintro u _ ⟨go,b,rfl⟩ success
  have write := at_open p V r x u go
  rw [write]
  have trueBit := (h x _ (permitted p V x u go b)).mpr success
  apply (h x _ (permitted p V x u go _)).mp
  cases b <;> simp [selected] at trueBit ⊢
  · simp [trueBit]
  · cases t : r x (put u false) <;> simp [t,trueBit]

def Exact (p : Bound) (V : Verifier) (r : Reader) : Prop :=
  ∀ x u, valid p x u → (r x u=true ↔ possible p V x u)

theorem exact_of_law (p : Bound) (V : Verifier) (r : Reader) (law : SelfLaw p V r) :
    Exact p V r := by
  intro x u ok
  have report := (reports_iff p V r).mp law
  exact (report _ _ ok).trans
    (((World.observes_iff_exact (legal p V r x)).mp (observes p V r report x) u).trans
      (path_iff _ _ _ _))

theorem root (p : Bound) (V : Verifier) (r : Reader) (h : SelfLaw p V r) (x : Word) :
    r x [] = true ↔ accepts p V x := by
  simpa [possible,accepts] using (exact_of_law p V r h x [] (Nat.zero_le _))

end WordRule

namespace WordRule

theorem open_join (p : Bound) (V : Verifier) (x u : Word) (go : active p V x u) :
    possible p V x u ↔ ∃ b, possible p V x (put u b) := by
  rw [← path_iff]
  constructor
  · intro h
    cases h with
    | here done => exact (Bool.false_ne_true (go.1.symm.trans done.2)).elim
    | via e rest =>
      obtain ⟨_,b,rfl⟩ := e
      exact ⟨b,(path_iff _ _ _ _).mp rest⟩
  rintro ⟨b,h⟩
  exact .via (y:=put u b) ⟨go,b,rfl⟩ ((path_iff _ _ _ _).mpr h)

theorem law_of_exact (p : Bound) (V : Verifier) (r : Reader) (h : Exact p V r) :
    SelfLaw p V r := by
  intro x u ok
  apply Bool.eq_iff_iff.mpr
  rw [h _ _ ok]
  split
  next stop =>
    rw [← path_iff]
    constructor
    · intro path
      cases path with
      | here win => exact win.2
      | via e _ => simp [e.1.1,Nat.not_le_of_lt e.1.2] at stop
    exact fun yes => .here ⟨ok,yes⟩
  next no =>
    have go : active p V x u := by simpa [active] using no
    rw [open_join _ _ _ _ go]
    have agree (b : Bool) := h x _ (permitted p V x u go b)
    rw [Bool.exists_bool,← agree false,← agree true]
    unfold selected
    cases e : r x (put u false) <;> simp [e]

theorem fixed_iff (p : Bound) (V : Verifier) (r : Reader) :
    SelfLaw p V r ↔ Exact p V r :=
  ⟨exact_of_law p V r,law_of_exact p V r⟩

end WordRule
