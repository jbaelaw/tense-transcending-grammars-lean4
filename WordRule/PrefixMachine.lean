import WordRule.Questions
import WordRule.Unpair

/-! Inserting the empty present is just writing false before a word. -/
namespace WordRule

open NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (stepsTo_cons stepsTo_zero)
open Turing
open scoped Polynomial

inductive Prepend where
  | start | write | done
  deriving DecidableEq
instance : Inhabited Prepend := ⟨.start⟩

def prependMachine : TM0.Machine (Option Bool) Prepend
  | .start,_ => some (.write,.move .left)
  | .write,_ => some (.done,.write (some false))
  | .done,_ => none

private theorem prepend_tape (x : Word) :
    Tape.write (some false) ((Tape.mk₁ (tapeSymbols x)).move .left) =
    Tape.mk₁ (tapeSymbols (code x [])) := by
  simp [code,tapeSymbols,Tape.mk₁,Tape.mk₂,Tape.move_left_mk',Tape.write_mk',
    ListBlank.cons_mk,default]

noncomputable def prepend : TM0ComputableInPolyTime (id : Word → Word) id
    (fun x => code x []) where
  Λ := Prepend
  M := prependMachine
  S := {.start,.write,.done}
  supports := by
    refine ⟨by simp [default],?_⟩
    intro _ _ qNext _ _ _
    cases qNext <;> simp
  time := 2
  outputsFun x := by
    refine ⟨.done,2,by simp,?_,?_⟩
    · have first : TM0.step prependMachine (TM0.init (tapeSymbols x)) =
          some ⟨.write,(Tape.mk₁ (tapeSymbols x)).move .left⟩ := by
        simp [TM0.step,TM0.init,prependMachine,default]
      have last : TM0.step prependMachine ⟨.write,(Tape.mk₁ (tapeSymbols x)).move .left⟩ =
          some ⟨.done,Tape.mk₁ (tapeSymbols (code x []))⟩ := by
        simp [TM0.step,prependMachine,prepend_tape]
      exact stepsTo_cons _ first (stepsTo_cons _ last (stepsTo_zero _ _))
    · rfl

theorem root_inP (p : Bound) (V : Verifier) (r : Reader)
    (fast : Uniform r) (law : SelfLaw p V r) : InP id (accepts p V) := by
  obtain ⟨f,⟨m⟩,reads⟩ := fast
  refine ⟨_,⟨prepend.comp m⟩,?_⟩
  intro x
  change f (code x []) = true ↔ _
  rw [reads,root p V r law]

theorem class_inclusion (realized : SelfObservation) (L : Word → Prop)
    (certified : InNP id L) : InP id L := by
  obtain ⟨p,V,spec,machine⟩ := certified
  obtain ⟨r,fast,law⟩ := realized p V machine
  have same : L = accepts p V := funext fun x => propext (spec x)
  rw [same]
  exact root_inP _ _ _ fast law

theorem equality_of_observation (realized : SelfObservation) :
    {L : Word → Prop | InP id L} = {L : Word → Prop | InNP id L} := by
  ext L
  exact ⟨inNP_of_inP,class_inclusion realized L⟩

end WordRule
