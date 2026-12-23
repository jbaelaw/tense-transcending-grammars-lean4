import TTG.Logic
import Mathlib.Tactic.Positivity

noncomputable section
open scoped Classical
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG.FO
variable {V : Type} {r : ℕ} {a : Fin r → ℕ} {b : Bool} {d : ℕ}

def offset (s : Bool) (k : ℕ) : ℤ := if s then -(k : ℤ) else k

theorem offset_zero (s : Bool) (k : ℕ) : offset s k = 0 ↔ k = 0 := by
  cases s <;> simp [offset]

theorem offset_abs (s : Bool) (k : ℕ) : (offset s k).natAbs = k := by
  cases s <;> simp [offset]

theorem offset_cover (i : ℤ) : ∃ s, offset s i.natAbs = i := by
  cases i with
  | ofNat k => exact ⟨false,rfl⟩
  | negSucc k => exact ⟨true,rfl⟩

/-- The tape is indexed relative to the head. Index zero has both signs. -/
def initial (x : Word) (s : Bool) (k : ℕ) : Option Bool :=
  if s = true ∧ k ≠ 0 then none else x[k]?

namespace Def

theorem oneBit (i : V) (u : Bool) :
    Def b (a:=a) (V:=V) (fun x _ v =>
      (((v i).val != 0) && x[(v i).val-1]?.getD false) = u) := by
  intro n ι
  cases u with
  | false => exact ⟨.notInput (0 : Fin 3) (fun _ => ι i),fun _ _ _ => Iff.rfl⟩
  | true => exact ⟨.input (0 : Fin 3) (fun _ => ι i),fun _ _ _ => Iff.rfl⟩

theorem digitInput (i : V) (c : Option Bool) :
    Def b (a:=a) (V:=V) (fun x _ v => x[(v i).val]? = c) := by
  have next : Def b (a:=a) (V:=V) (fun x _ v =>
      ∃ z : Vec 1 (Pos x), (v i).val + 1 = (z 0).val ∧
        ((z 0).val = x.length + 1 ∧ c = none ∨ (z 0).val ≠ x.length + 1 ∧
          ∃ u : Bool, c = some u ∧ (((z 0).val != 0) && x[(z 0).val-1]?.getD false) = u)) := by
    apply exVec
    apply and (digitSucc (Sum.inr i) (Sum.inl (0 : Fin 1)))
    apply or (and (digitLast (Sum.inl (0 : Fin 1))) (const _))
    apply and (digitNotLast (Sum.inl (0 : Fin 1)))
    apply someFinite
    intro u
    exact and (const _) (oneBit (Sum.inl (0 : Fin 1)) u)
  apply (or (and (digitLast i) (const (c = none))) next).iff
  intro x S v
  constructor
  · rintro (⟨e,rfl⟩|⟨z,h,⟨e,rfl⟩|⟨ne,u,rfl,hu⟩⟩)
    · exact List.getElem?_eq_none (by omega)
    · exact List.getElem?_eq_none (by omega)
    · have lt : (v i).val < x.length := by have := (z 0).isLt; omega
      rw [←h,Nat.add_sub_cancel, List.getElem?_eq_getElem lt] at hu
      simpa [List.getElem?_eq_getElem lt] using hu
  · intro e
    by_cases top : (v i).val = x.length+1
    · exact .inl ⟨top,e.symm.trans (List.getElem?_eq_none (by omega))⟩
    have bound := (v i).isLt
    refine .inr ⟨fun _ => ⟨(v i).val+1,by omega⟩,rfl,?_⟩
    by_cases lt : (v i).val < x.length
    · rw [List.getElem?_eq_getElem lt] at e
      exact .inr ⟨by simp; omega,_,e.symm,by simp [List.getElem?_eq_getElem lt]⟩
    · exact .inl ⟨by simp; omega,e.symm.trans (List.getElem?_eq_none (by omega))⟩

theorem inputNum (i : Vec (d+1) V) (c : Option Bool) :
    Def b (a:=a) (V:=V) (fun x _ v => x[num (v ∘ i)]? = c) := by
  apply (or (and (zeroNum (i ∘ Fin.succ)) (digitInput (i 0) c))
    (and (nonzeroNum (i ∘ Fin.succ)) (const (c = none)))).iff
  intro x S v
  rw [num_step]
  by_cases e : num (v ∘ i ∘ Fin.succ) = 0
  · simp [Function.comp_assoc,e]
  · have h : x.length ≤ (v (i 0)).val + (x.length+2)*num (v ∘ i ∘ Fin.succ) := by
      have := Nat.mul_le_mul_left (x.length+2) (show 1 ≤ num (v ∘ i ∘ Fin.succ) by omega)
      omega
    simp only [Function.comp_assoc, Function.comp_apply, e, ne_eq, false_and, not_false_eq_true,
      true_and,false_or,List.getElem?_eq_none h,eq_comm]

theorem initialNum (i : Vec (d+1) V) (s : Bool) (c : Option Bool) :
    Def b (a:=a) (V:=V) (fun x _ v => initial x s (num (v ∘ i)) = c) := by
  cases s with
  | false => simpa [initial] using (inputNum (a:=a) (b:=b) i c)
  | true =>
    apply (or (and (zeroNum i) (inputNum i c)) (and (nonzeroNum i) (const (none = c)))).iff
    intro x S v
    by_cases h : num (v ∘ i) = 0 <;> simp [initial,h]

/-- Shifting the head requires only equality and the two successor relations. -/
theorem shift (i j : Vec d V) (s t : Bool) (l : ℤ) (bound : -1 ≤ l ∧ l ≤ 1) :
    Def b (a:=a) (V:=V)
      (fun _ _ v => offset s (num (v ∘ i)) = offset t (num (v ∘ j)) + l) := by
  let Z (z : Vec d V) := zeroNum (a:=a) (b:=b) z
  have one (z : Vec d V) : Def b (a:=a) (V:=V) (fun _ _ v => num (v ∘ z) = 1) := by
    have pos : Def b (a:=a) (V:=V) (fun x _ v => ∃ w : Vec d (Pos x),
        num w = 0 ∧ num w + 1 = num (v ∘ z)) := by
      apply exVec
      exact and (zeroNum Sum.inl) (succNum Sum.inl (Sum.inr ∘ z))
    apply pos.iff
    · intro x S v
      obtain ⟨w,hw⟩ := num_onto (d:=d) (m:=x.length+2) (k:=0) (by positivity)
      exact ⟨by rintro ⟨u,h,g⟩; omega,fun e => ⟨w,hw,by omega⟩⟩
  have e : l = -1 ∨ l = 0 ∨ l = 1 := by omega
  rcases e with rfl|rfl|rfl <;> cases s <;> cases t <;> simp only [offset,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    first
    | solve | apply (const (V:=V) (a:=a) (b:=b) False).iff; intro x S v; exact iff_of_false id (by omega)
    | solve | apply (eqNum (a:=a) (b:=b) i j).iff; intro x S v; constructor <;> intro he <;> omega
    | solve | apply (succNum (a:=a) (b:=b) i j).iff; intro x S v; constructor <;> intro he <;> omega
    | solve | apply (succNum (a:=a) (b:=b) j i).iff; intro x S v; constructor <;> intro he <;> omega
    | solve | apply (and (Z i) (Z j)).iff; intro x S v; constructor <;> intro he <;> omega
    | apply (or (and (Z i) (one j)) (and (one i) (Z j))).iff; intro x S v; omega

end Def
end TTG.FO
