import WordRule.Flip
import WordRule.PrefixMachine
import WordRule.Adapter

/-!
The bridge from internal predictions to the two classes of languages
of bitstrings. No clause normal form or completeness reduction occurs.
-/
namespace WordRule

open NPComplete.CookLevin (InP InNP)

def PClass := {L : Word → Prop | InP id L}
def NPClass := {L : Word → Prop | InNP id L}

/-- Every verifier has one reader for all inputs and all legal prefixes.
    The reader correctly reports the path chosen by its own predictions.
    This condition mentions neither the desired language nor possibility. -/
def Honest : Prop :=
  ∀ (p : Bound) (V : Verifier), Efficient V →
    ∃ r, Uniform r ∧ ReportsOwnPath p V r

theorem observation_of_equality (eq : PClass=NPClass) : SelfObservation := by
  intro p V fast
  have member : language p V ∈ NPClass := Coding.questions_inNP p V fast
  rw [← eq] at member
  obtain ⟨f,machine,agrees⟩ := (show InP id (language p V) from member)
  let r : Reader := fun x u => f (code x u)
  refine ⟨r,⟨f,machine,fun _ _ => rfl⟩,law_of_exact p V r ?_⟩
  intro x u ok
  exact (agrees (code x u)).trans (is_question p V x u ok)

theorem class_iff :
    {L : List Bool → Prop | InP id L} = {L : List Bool → Prop | InNP id L}
      ↔ SelfObservation :=
  ⟨observation_of_equality,equality_of_observation⟩

theorem honest_iff : SelfObservation ↔ Honest := by
  constructor
  · intro build p V eff
    obtain ⟨r,fast,law⟩ := build p V eff
    exact ⟨r,fast,(reports_iff _ _ _).mp law⟩
  · intro build p V eff
    obtain ⟨r,fast,actual⟩ := build p V eff
    exact ⟨r,fast,(reports_iff _ _ _).mpr actual⟩

theorem main :
    {L : List Bool → Prop | InP id L} = {L : List Bool → Prop | InNP id L}
      ↔ ∀ (p : Bound) (V : Verifier), Efficient V →
        ∃ r, Uniform r ∧ ReportsOwnPath p V r :=
  class_iff.trans honest_iff

theorem unique_on_presents (p : Bound) (V : Verifier) (r s : Reader)
    (a : ReportsOwnPath p V r) (b : ReportsOwnPath p V s)
    (x u : Word) (ok : valid p x u) : r x u=s x u := by
  have correct (f : Reader) (h : ReportsOwnPath p V f) :=
    exact_of_law p V f ((reports_iff p V f).mpr h) x u ok
  exact Bool.eq_iff_iff.mpr ((correct r a).trans (correct s b).symm)

/-- The negation is local too. An alleged reader disagrees with one
    application of its own transition at a single valid state. -/
def update (p : Bound) (V : Verifier) (r : Reader) (x u : Word) : Bool :=
  if V x u || decide (clock p x ≤ u.length) then V x u
  else r x (put u (selected r x u))

theorem inequality_iff :
    PClass ≠ NPClass ↔
      ∃ p V, Efficient V ∧ ∀ r, Uniform r →
        ∃ x u, valid p x u ∧ r x u ≠ update p V r x u := by
  classical
  change (¬ PClass=NPClass) ↔ _
  have eq : PClass=NPClass ↔ SelfObservation := class_iff
  rw [eq]
  unfold SelfObservation SelfLaw update
  push Not
  rfl

end WordRule
