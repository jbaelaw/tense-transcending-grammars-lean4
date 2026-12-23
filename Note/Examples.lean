import Note.Foundations
open EtaVoyage EtaVoyage.Tense TTG.Boolean
namespace Note.Foundations
noncomputable section

def pinX : Tense 2 := Tense.refine Tense.empty 0 false
def pinY : Tense 2 := Tense.refine Tense.empty 1 false

theorem xor_returns :
    next (Truth parity) Tense.empty 0 = pinX ∧
    next (Truth parity) Tense.empty 1 = pinY ∧
    run (Truth parity) Tense.empty [0,1] = ![false,true] ∧
    run (Truth parity) Tense.empty [1,0] = ![true,false] ∧
    (∀ w, Extends pinX w → Extends pinY w → w = ![false,false] ∧ parity w = false) := by
  have x : next (Truth parity) Tense.empty 0 = pinX := by
    rw [next,show Truth parity (Tense.refine Tense.empty 0 false) = true from (xor_table _).mpr (.inr (.inl rfl))]
    rfl
  have y : next (Truth parity) Tense.empty 1 = pinY := by
    rw [next,show Truth parity (Tense.refine Tense.empty 1 false) = true from (xor_table _).mpr (.inl rfl)]
    rfl
  have a : Truth parity (Tense.refine pinX 1 false) = false :=
    Bool.eq_false_iff.mpr (by rw [ne_eq,xor_table];decide)
  have b : Truth parity (Tense.refine pinY 0 false) = false :=
    Bool.eq_false_iff.mpr (by rw [ne_eq,xor_table];decide)
  refine ⟨x,y,?_,?_,?_⟩
  · rw [run,x,run,next,a,run];funext i;fin_cases i <;> rfl
  · rw [run,y,run,next,b,run];funext i;fin_cases i <;> rfl
  · intro w l r
    have z : w = ![false,false] := by
      funext i;fin_cases i
      · exact l 0 false rfl
      · exact r 1 false rfl
    exact ⟨z,by rw [z];rfl⟩

def triple (w : Assignment 3) :=
  (!w 0 && !w 1 && !w 2) || (!w 0 && w 1 && w 2) || (w 0 && !w 1 && w 2)

theorem single_state :
    (∀ π, greedy triple Tense.empty π = ![false,false,false]) ∧
    triple ![false,true,true] = true ∧ triple ![true,false,true] = true ∧
    triple (fun i => ![false,true,true] i && ![true,false,true] i) = false := by
  refine ⟨?_,rfl,rfl,rfl⟩
  have a : Wins triple Tense.empty ![false,false,false] := ⟨rfl,by simp [Extends,Tense.empty]⟩
  intro π
  have m : greedy triple Tense.empty π ∈ Set.range (greedy triple Tense.empty) := ⟨_,rfl⟩
  rw [reachable _ _ ⟨_,a⟩] at m
  exact (m.2 _ a (by intro i;fin_cases i <;> exact bot_le)).symm

end
end Note.Foundations
