import UniversalSatNote.Machine.Rounds
import UniversalSatNote.Machine.TrimFrame
import NPComplete.CookLevin.Entry
import NPComplete.RAMToTM.Generic.Api.ResourceBounds

/-! Use the verified BoundedWhile-to-TM0 compiler on the concrete observer. -/
namespace UniversalSatNote.Machine

open EtaVoyage.UniversalSatObservation (wordInput wordSignature)
open NPComplete.BoundedWhile (Program eval_seq)
open NPComplete.RAMToTM
open NPComplete.CookLevin
open Turing

variable {r : ℕ} {arity : Fin r → ℕ}

private theorem realize_observer (p : Program) (bound : ℕ → ℕ) (q : Polynomial ℕ)
    (f : List Bool → Bool) (hbound : ∀ n, bound n ≤ q.eval n) (scanFree : ScanFree p)
    (bounded : ∀ x, ProgramBoundedIn (bound x.length) (bitInputStore x) p)
    (correct : ∀ x, p.eval (bitInputStore x) 0 = boolNat (f x)) :
    Nonempty (TM0ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool f) := by
  let d := BoundedWhileDecider.ofProgramBoundedIn (fun x : List Bool => x) p 0
    bound q hbound scanFree bounded
  refine TM0ComputableInPolyTime.nonempty_of_boundedWhileDecider d ?_
  intro x
  rw [correct x, boolNat_eq_one]

/-- The raw observer, with its input bits and sentinels interpreted as in the note,
is computed by a fixed TM0 machine in time polynomial in the bit length. -/
theorem observer_tm0 (P : InputProgram arity) :
    Nonempty (TM0ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun x => P.output (wordInput x))) := by
  exact realize_observer (observationMachine P) (storageLimit (wordSignature arity) (heapRole P))
    (storagePolynomial (wordSignature arity) (heapRole P)) _
    (fun n => (storagePolynomial_eval _ _ n).ge)
    (observationMachine_scanFree P) (fun x => (observationMachine_spec P x).2)
    (fun x => (observationMachine_spec P x).1)

def framedObserver (P : InputProgram arity) : Program := .seq stripLast (observationMachine P)

private noncomputable def framedBound (P : InputProgram arity) : Polynomial ℕ :=
  storagePolynomial (wordSignature arity) (heapRole P) + Polynomial.X + 1

private theorem framedObserver_bounded (P : InputProgram arity) (x : List Bool) :
    ProgramBoundedIn ((framedBound P).eval x.length) (bitInputStore x) (framedObserver P) := by
  let y := x.take (x.length - 1)
  have sy : y.length ≤ x.length := List.length_take_le' _ _
  have mono := eval_mono_nat (storagePolynomial (wordSignature arity) (heapRole P)) sy
  simp only [storagePolynomial_eval] at mono
  have bound : (framedBound P).eval x.length =
      storageLimit (wordSignature arity) (heapRole P) x.length + x.length + 1 := by
    simp only [framedBound, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      storagePolynomial_eval]
  have guard : x.length + 1 ≤ (framedBound P).eval x.length := by omega
  have hraw : storageLimit (wordSignature arity) (heapRole P) y.length ≤
      (framedBound P).eval x.length := by omega
  refine ⟨stripLast_bound x guard, ?_⟩
  rw [stripLast_eval]
  exact programBoundedIn_mono _ hraw (observationMachine_spec P y).2

/-- The producer adds one transport bit. This machine strips it before running
the same observer on the original binary word. -/
theorem framed_observer_tm0 (P : InputProgram arity) :
    Nonempty (TM0ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun x => P.output (wordInput (x.take (x.length - 1))))) := by
  refine realize_observer (framedObserver P) (fun n => (framedBound P).eval n) (framedBound P) _
    (fun _ => le_rfl) ⟨stripLast_scanFree, observationMachine_scanFree P⟩
    (framedObserver_bounded P) ?_
  intro x
  rw [framedObserver, eval_seq, stripLast_eval, (observationMachine_spec P _).1]

end UniversalSatNote.Machine
