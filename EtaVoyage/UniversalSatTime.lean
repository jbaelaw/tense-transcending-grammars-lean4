import EtaVoyage.UniversalSatCode
import Mathlib.Computability.TuringMachine.Computable

/-! The all-free query of one verified reader yields a polynomial-time
SAT machine on the original binary input. The class corollary takes
the standard reduction and machine composition lemmas explicitly. -/
namespace EtaVoyage.UniversalSatTime

open UniversalSatKernel

abbrev Bits := List Bool
abbrev Language := Bits → Prop

/-- Malformed words are outside this SAT language. -/
def encodedSat (x : Bits) : Prop :=
  ∃ F, UniversalSatCode.decode x = some F ∧ satisfiable F

theorem encodedSat_encode (F : Instance) :
    encodedSat (UniversalSatCode.encode F) ↔ satisfiable F := by
  simp [encodedSat, UniversalSatCode.decode_encode]

/-- Execute the all-free query on the original word and reject a malformed word. -/
def run (reader : Reader) (x : Bits) : Bool :=
  match UniversalSatCode.decode x with
  | none => false
  | some F => decideSat reader F

theorem run_correct {reader : Reader} (laws : Laws reader) (x : Bits) :
    run reader x = true ↔ encodedSat x := by
  cases parsed : UniversalSatCode.decode x with
  | none => simp [run, encodedSat, parsed]
  | some F =>
    simpa [run, encodedSat, parsed] using decideSat_correct_of_laws laws F

/-- An actual bundled TM2 with a polynomial bound in the original bit length. -/
def PolyDecision (d : Bits → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool d)

def InP (L : Language) : Prop :=
  ∃ d, PolyDecision d ∧ ∀ x, d x = true ↔ L x

theorem satInP_of_universal_reader {reader : Reader}
    (laws : Laws reader) (machine : PolyDecision (run reader)) :
    InP encodedSat :=
  ⟨run reader, machine, run_correct laws⟩

def PolyMap (f : Bits → Bits) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id id f)

def Reduces (A B : Language) : Prop :=
  ∃ f, PolyMap f ∧ ∀ x, A x ↔ B (f x)

/-- The composition principle needed for the standard class corollary. -/
def DecisionComposition : Prop :=
  ∀ (f : Bits → Bits) (d : Bits → Bool),
    PolyMap f → PolyDecision d → PolyDecision (d ∘ f)

theorem inP_of_reduces {A B : Language} (compose : DecisionComposition)
    (red : Reduces A B) (decides : InP B) : InP A := by
  obtain ⟨f, hf, correctF⟩ := red
  obtain ⟨d, hd, correctD⟩ := decides
  exact ⟨d ∘ f, compose f d hf hd, fun x => (correctD (f x)).trans (correctF x).symm⟩

/-- Apply the Cook–Levin completeness theorem and polynomial-time
composition as explicit hypotheses of the class-level corollary. -/
theorem p_eq_np_of_universal_reader (NP : Set Language)
    (pSubsetNP : ∀ L, InP L → L ∈ NP)
    (cookLevin : ∀ L ∈ NP, Reduces L encodedSat)
    (compose : DecisionComposition) {reader : Reader}
    (laws : Laws reader) (machine : PolyDecision (run reader)) :
    {L | InP L} = NP := by
  ext L
  change InP L ↔ L ∈ NP
  exact ⟨pSubsetNP L, fun h =>
    inP_of_reduces compose (cookLevin L h) (satInP_of_universal_reader laws machine)⟩

end EtaVoyage.UniversalSatTime
