import Std

/-!
One rule, all presents. The graph need not be a tree. A state records
everything relevant to its future, so two histories ending at the same
state use the same outgoing transition. Only finite arrival counts.
-/
namespace TensePolicy

structure World where
  State : Type
  next : State → State → Prop
  goal : State → Prop
  terminal : ∀ {x y}, next x y → ¬ goal x

inductive Reaches {A : Type} (R : A → A → Prop) (goal : A → Prop) : A → Prop
  | here {x} : goal x → Reaches R goal x
  | via {x y} : R x y → Reaches R goal y → Reaches R goal x

namespace World
variable {G : World}

abbrev Policy (G : World) := G.State → G.State

/-- The value at a terminal is immaterial to a run. Fix it to the
    terminal itself so the policy is an ordinary total function. -/
def Legal (G : World) (p : G.Policy) : Prop :=
  ∀ x, G.next x (p x) ∨ (p x = x ∧ ∀ y, ¬ G.next x y)

def Goes (G : World) (p : G.Policy) (x y : G.State) : Prop :=
  G.next x y ∧ p x = y

def Possible (G : World) : G.State → Prop := Reaches G.next G.goal

def Wins (G : World) (p : G.Policy) : G.State → Prop := Reaches (G.Goes p) G.goal

def LeadsTo (G : World) (p : G.Policy) (s : G.State) : G.State → Prop :=
  Reaches (G.Goes p) (fun x => x = s)

def Exact (G : World) (p : G.Policy) : Prop :=
  ∀ x, G.Wins p x ↔ G.Possible x

/-- The same policy reads each candidate by the outcome of its own
    continuation. If one continuation wins, its chosen continuation wins. -/
def Observes (G : World) (p : G.Policy) : Prop :=
  ∀ x y, G.next x y → G.Wins p y → G.Wins p (p x)

def Boundary (G : World) (p : G.Policy) : Prop :=
  ∃ x y, G.next x y ∧ ¬ G.Wins p x ∧ G.Wins p y

def Improves (G : World) (p q : G.Policy) : Prop :=
  (∀ x, G.Wins p x → G.Wins q x) ∧ ∃ x, ¬ G.Wins p x ∧ G.Wins q x

open Classical in
noncomputable def redirect (G : World) (p : G.Policy) (s t x : G.State) : G.State :=
  if x = s then t else p x

def LocalMax (G : World) (p : G.Policy) : Prop :=
  ∀ x y, G.next x y → ¬ G.Improves p (G.redirect p x y)

def Maximal (G : World) (p : G.Policy) : Prop :=
  ∀ q, G.Legal q → ¬ G.Improves p q

def Greatest (G : World) (p : G.Policy) : Prop :=
  ∀ q, G.Legal q → ∀ x, G.Wins q x → G.Wins p x

variable {p : G.Policy} {s t x : G.State}

theorem sound (h : G.Wins p x) : G.Possible x := by
  induction h with
  | here good => exact .here good
  | via edge _ ih => exact .via edge.1 ih

theorem chosen (legal : G.Legal p) (e : G.next s t) : G.next s (p s) :=
  (legal s).resolve_right (fun h => h.2 t e)

theorem next_value (legal : G.Legal p) (e : G.next s t) :
    G.Wins p s ↔ G.Wins p (p s) := by
  constructor
  · intro h
    cases h with
    | here good => exact (G.terminal e good).elim
    | via a rest => rw [a.2]; exact rest
  · exact fun h => .via ⟨chosen legal e,rfl⟩ h

/-- No search over earlier guesses is required in this implication.
    Induct on a single successful continuation from the missed state. -/
theorem missed_iff_boundary :
    (∃ x, G.Possible x ∧ ¬ G.Wins p x) ↔ G.Boundary p := by
  constructor
  · rintro ⟨z,path,miss⟩
    induction path with
    | here good => exact (miss (.here good)).elim
    | @via a b e _ ih =>
      by_cases found : G.Wins p b
      · exact ⟨a,b,e,miss,found⟩
      · exact ih found
  · rintro ⟨a,b,e,miss,found⟩
    exact ⟨a,.via e (sound found),miss⟩

theorem exact_iff_no_boundary : G.Exact p ↔ ¬ G.Boundary p := by
  constructor
  · rintro full ⟨a,b,e,no,yes⟩
    exact no ((full a).mpr (.via e (sound yes)))
  · intro empty a
    exact ⟨sound,fun path => Classical.byContradiction fun lost =>
      empty (missed_iff_boundary.mp ⟨a,path,lost⟩)⟩

theorem observes_iff_exact (legal : G.Legal p) : G.Observes p ↔ G.Exact p := by
  constructor
  · intro read a
    refine ⟨sound,?_⟩
    intro path
    induction path with
    | here good => exact .here good
    | via e _ ih => exact (next_value legal e).mpr (read _ _ e ih)
  · intro full a b e yes
    exact (next_value legal e).mp ((full a).mpr (.via e (sound yes)))

theorem legal_redirect (legal : G.Legal p) (e : G.next s t) :
    G.Legal (G.redirect p s t) := by
  intro a
  by_cases atS : a=s
  · subst a
    exact .inl (by simpa [redirect] using e)
  simpa [redirect,atS] using legal a

/-- An old successful path cannot visit a losing present. -/
theorem retained (miss : ¬ G.Wins p s) (win : G.Wins p x) :
    G.Wins (G.redirect p s t) x := by
  induction win with
  | here good => exact .here good
  | @via a b edge rest ih =>
    have diff : a ≠ s := fun eq => miss (eq ▸ Reaches.via edge rest)
    exact .via ⟨edge.1,by simpa [redirect,diff] using edge.2⟩ ih

/-- Exact change of the winning set. The additional states are precisely
    the old predecessors of s, including s itself. -/
theorem redirect_identity (e : G.next s t) (miss : ¬ G.Wins p s)
    (win : G.Wins p t) (a : G.State) :
    G.Wins (G.redirect p s t) a ↔ G.Wins p a ∨ G.LeadsTo p s a := by
  have gain : G.Wins (G.redirect p s t) s :=
    .via ⟨e,by simp [redirect]⟩ (retained miss win)
  constructor
  · intro h
    induction h with
    | here good => exact .inl (.here good)
    | @via v w edge _ ih =>
      by_cases same : v=s
      · exact .inr (.here same)
      have old : G.Goes p v w := ⟨edge.1,by simpa [redirect,same] using edge.2⟩
      exact ih.imp (Reaches.via old) (Reaches.via old)
  · rintro (old|before)
    · exact retained miss old
    induction before with
    | here eq => exact eq.symm ▸ gain
    | @via v w edge _ ih =>
      by_cases same : v=s
      · exact same.symm ▸ gain
      exact .via ⟨edge.1,by simpa [redirect,same] using edge.2⟩ ih

theorem old_excluded (miss : ¬ G.Wins p s) (before : G.LeadsTo p s x) :
    ¬ G.Wins p x := by
  induction before with
  | here eq => exact eq.symm ▸ miss
  | via edge _ ih =>
    intro h
    cases h with
    | here good => exact G.terminal edge.1 good
    | via picked tail => exact ih ((picked.2.symm.trans edge.2) ▸ tail)

theorem single_gain (e : G.next s t) (miss : ¬ G.Wins p s)
    (win : G.Wins p t) : G.Improves p (G.redirect p s t) :=
  ⟨fun _ h => retained miss h, s,miss,(redirect_identity e miss win s).mpr
    (.inr (.here rfl))⟩

theorem local_to_exact (max : G.LocalMax p) : G.Exact p := by
  apply exact_iff_no_boundary.mpr
  rintro ⟨a,b,e,no,yes⟩
  exact max a b e (single_gain e no yes)

theorem exact_to_greatest (full : G.Exact p) : G.Greatest p :=
  fun _ _ x h => (full x).mpr (sound h)

theorem greatest_to_maximal (best : G.Greatest p) : G.Maximal p := by
  rintro q ok ⟨_,x,lost,win⟩
  exact lost (best q ok x win)

theorem maximal_to_local (legal : G.Legal p) (max : G.Maximal p) : G.LocalMax p :=
  fun _ _ e => max _ (legal_redirect legal e)

/-- For one fixed rule, not a separately chosen rule at each state. -/
theorem equivalences (legal : G.Legal p) :
    (G.Observes p ↔ G.Exact p) ∧
    (G.LocalMax p ↔ G.Exact p) ∧
    (G.Maximal p ↔ G.Exact p) ∧
    (G.Greatest p ↔ G.Exact p) := by
  have a : G.Exact p → G.Greatest p := exact_to_greatest
  have b : G.Greatest p → G.Maximal p := greatest_to_maximal
  have c : G.Maximal p → G.LocalMax p := maximal_to_local legal
  exact ⟨observes_iff_exact legal, ⟨local_to_exact,c ∘ b ∘ a⟩,
    ⟨local_to_exact ∘ c,b ∘ a⟩,⟨local_to_exact ∘ c ∘ b,a⟩⟩

end World
end TensePolicy
