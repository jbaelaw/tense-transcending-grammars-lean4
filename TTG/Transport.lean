import TTG.Capture

/-! Concrete one-tape transducers for the self-delimiting header and output complement. -/
open Turing NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_cons stepsTo_zero)
noncomputable section
namespace TTG.Transport
inductive State where
  | mark | next | payload | advance | last | done
  deriving DecidableEq
instance : Inhabited State := ⟨.mark⟩

def strip : TM0.Machine (Option Bool) State
  | .mark, some true => some (.next, .write none)
  | .mark, _ => some (.last, .write none)
  | .next, _ => some (.payload, .move .right)
  | .payload, _ => some (.advance,.write none)
  | .advance, _ => some (.mark,.move .right)
  | .last, _ => some (.done,.move .right)
  | .done, _ => none

abbrev tape (x : Bits) := Tape.mk₁ (tapeSymbols x)

theorem erase (b : Bool) (x : Bits) :
    ((tape (b :: x)).write none).move .right = tape x := by
  have e : ListBlank.mk [(none : Option Bool)] = ListBlank.mk [] := by
    apply Quotient.sound'
    exact Or.inr ⟨1,by simp [default]⟩
  simp [tape,tapeSymbols,Tape.mk₁,Tape.mk₂,Tape.write_mk',Tape.move_right_mk',ListBlank.cons_mk,e]

theorem strip_run (h x : Bits) :
    StepsTo (TM0.step strip) ⟨.mark,tape (pairBits h x)⟩ ⟨.done,tape x⟩ (4*h.length+2) := by
  induction h with
  | nil =>
    have a : TM0.step strip ⟨.mark,tape (false :: x)⟩ =
        some ⟨.last,(tape (false :: x)).write none⟩ := rfl
    have b : TM0.step strip ⟨.last,(tape (false :: x)).write none⟩ =
        some ⟨.done,tape x⟩ := by simp [TM0.step,strip,erase]
    exact stepsTo_cons _ a (stepsTo_cons _ b (stepsTo_zero _ _))
  | cons b h ih =>
    let w := pairBits h x
    have a1 : TM0.step strip ⟨.mark,tape (true :: b :: w)⟩ =
        some ⟨.next,(tape (true :: b :: w)).write none⟩ := rfl
    have a2 : TM0.step strip ⟨.next,(tape (true :: b :: w)).write none⟩ =
        some ⟨.payload,tape (b :: w)⟩ := by simp [TM0.step,strip,erase]
    have a3 : TM0.step strip ⟨.payload,tape (b :: w)⟩ =
        some ⟨.advance,(tape (b :: w)).write none⟩ := rfl
    have a4 : TM0.step strip ⟨.advance,(tape (b :: w)).write none⟩ =
        some ⟨.mark,tape w⟩ := by simp [TM0.step,strip,erase]
    rw [show 4*(b::h).length+2 = 4*h.length+2+1+1+1+1 by simp; omega]
    exact stepsTo_cons _ a1 (stepsTo_cons _ a2 (stepsTo_cons _ a3 (stepsTo_cons _ a4 ih)))

def skip {α β : Type} (head : α → Bits) (enc : β → Bits) (f : α → β) :
    TM0ComputableInPolyTime (fun a => pairBits (head a) (enc (f a))) enc f where
  Λ := State
  M := strip
  S := {.mark,.next,.payload,.advance,.last,.done}
  supports := by
    refine ⟨by simp [default],?_⟩
    intro _ _ q _ _ _
    cases q <;> simp
  time := 2 * Polynomial.X
  outputsFun a := by
    refine ⟨.done,_,?_,strip_run (head a) (enc (f a)),rfl⟩
    simp [pairBits_length]
    omega

def flip : TM0.Machine (Option Bool) Bool
  | false,c => some (true,.write (c.map (!·)))
  | true,_ => none

def invert : TM0ComputableInPolyTime Computability.encodeBool Computability.encodeBool (!·) where
  Λ := Bool
  M := flip
  S := Finset.univ
  supports := by simp [TM0.Supports]
  time := 1
  outputsFun y := by
    refine ⟨true,1,by simp,?_,rfl⟩
    have h : TM0.step flip (TM0.init (tapeSymbols (Computability.encodeBool y))) =
        some ⟨true,Tape.mk₁ (tapeSymbols (Computability.encodeBool (!y)))⟩ := rfl
    exact stepsTo_cons _ h (stepsTo_zero _ _)

theorem neg {α : Type} {enc : α → Bits} {f : α → Bool} (p : Poly enc f) :
    Poly enc (fun a => !(f a)) := by
  obtain ⟨m⟩ := p
  exact ⟨m.comp invert⟩

end TTG.Transport
