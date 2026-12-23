import TTG.Simulation
import NPComplete.CookLevin.Classes
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A layered circuit for a polynomial-time verifier. Every row of the
circuit has a fixed finite set of wire names. A term in a row may read only
the previous row. This is a DAG, with arbitrary fan-out and fan-in at most two.
The first row is wired from the instance and the free certificate. -/
noncomputable section
open scoped Classical
open Turing NPComplete.CookLevin
namespace TTG.Unroll
open FO

inductive Term (A : Type) where
  | bit (c : Bool)
  | wire (j : A)
  | neg (t : Term A)
  | both (s t : Term A)
  | either (s t : Term A)

namespace Term
variable {A : Type}
def eval (w : A → Bool) : Term A → Bool
  | .bit c => c
  | .wire j => w j
  | .neg t => !(eval w t)
  | .both s t => eval w s && eval w t
  | .either s t => eval w s || eval w t

def cost : Term A → ℕ
  | .bit _ | .wire _ => 1
  | .neg t => cost t + 1
  | .both s t | .either s t => cost s + cost t + 1

def any {I : Type} (l : List I) (f : I → Term A) : Term A :=
  l.foldr (fun i t => .either (f i) t) (.bit false)

theorem any_eval {I : Type} (l : List I) (f : I → Term A) (w : A → Bool) :
    (any l f).eval w = true ↔ ∃ i ∈ l, (f i).eval w = true := by
  induction l with
  | nil => simp [any,eval]
  | cons i l ih =>
    change (eval w (f i) || eval w (any l f)) = true ↔ _
    simp [ih]

theorem any_cost {I : Type} (l : List I) (f : I → Term A) (c : ℕ)
    (h : ∀ i, (f i).cost ≤ c) : (any l f).cost ≤ l.length*(c+1)+1 := by
  induction l with
  | nil => simp [any,cost]
  | cons i l ih =>
    change (f i).cost + (any l f).cost + 1 ≤ _
    rw [List.length_cons,Nat.succ_mul]
    have := h i
    omega
end Term

structure Layers (n : ℕ) (A : Type) where
  first : A → Term (Fin n)
  step : A → Term A
  depth : ℕ
  output : Term A

namespace Layers
variable {n : ℕ} {A : Type} (C : Layers n A)

def row (w : Fin n → Bool) : ℕ → A → Bool
  | 0 => fun a => (C.first a).eval w
  | k+1 => fun a => (C.step a).eval (row w k)

def value (w : Fin n → Bool) := C.output.eval (C.row w C.depth)
def size [Fintype A] : ℕ :=
  (∑ a, (C.first a).cost) + C.depth * (∑ a, (C.step a).cost) + C.output.cost

end Layers

variable (m : TM)
abbrev Names (T : ℕ) := Label (State m) × Fin (T+1)
abbrev Cases := State m × Cell × Cell

def lookup (n i : ℕ) (a : Cell) : Term (Fin n) :=
  if h : i < n then
    match a with
    | none => .bit false
    | some true => .wire ⟨i,h⟩
    | some false => .neg (.wire ⟨i,h⟩)
  else .bit (decide (a=none))

theorem lookup_eval (n i : ℕ) (a : Cell) (w : Fin n → Bool) :
    (lookup n i a).eval w = true ↔ (List.ofFn w)[i]? = a := by
  by_cases h : i < n
  · cases a with
    | none => simp [lookup,h,Term.eval]
    | some b => cases b <;> simp [lookup,h,Term.eval]
  · rw [List.getElem?_eq_none (by simp;omega)]
    simp [lookup,h,Term.eval,eq_comm]

def initialCell (pref : Word) (n : ℕ) (s : Bool) (i : ℕ) (a : Cell) : Term (Fin n) :=
  if s = true ∧ i ≠ 0 then .bit (decide (none = a))
  else if i < pref.length then .bit (decide (pref[i]? = a))
  else lookup n (i-pref.length) a

theorem initialCell_eval (pref : Word) (n : ℕ) (s : Bool) (i : ℕ) (a : Cell)
    (w : Fin n → Bool) :
    (initialCell pref n s i a).eval w = true ↔ initial (pref++List.ofFn w) s i = a := by
  unfold initialCell initial
  split_ifs with h g
  · simp [Term.eval]
  · simp [Term.eval,List.getElem?_append_left g]
  · rw [lookup_eval,List.getElem?_append_right (not_lt.mp g)]

variable {T n : ℕ}

def enter (x : Word) (n : ℕ) (u : Names m T) : Term (Fin n) :=
  .both (.bit (decide (u.1.1 = (machine m).start)))
    (initialCell (pairBits x []) n u.1.2.2 u.2.val u.1.2.1)

def headWire (q : State m) (a : Cell) : Names m T := ((q,a,false),0)

def prev (u : Names m T) (e : Cases m) : ℤ :=
  offset u.1.2.2 u.2.val + (machine m).move e.1 e.2.1

def transition (u : Names m T) (e : Cases m) : Term (Names m T) :=
  let p := prev m u e
  if h : p.natAbs < T+1 then
    let c := if u.2.val = 0 then (machine m).write e.1 e.2.1 e.2.2 else e.2.2
    let ok := (machine m).next e.1 e.2.1 = u.1.1 ∧ c = u.1.2.1
    .both (.bit (decide ok)) (.both (.wire (headWire m e.1 e.2.1))
      (.wire ((e.1,e.2.2,decide (p < 0)),⟨p.natAbs,h⟩)))
  else .bit false

def program (x : Word) (n T : ℕ) : Layers n (Names m T) where
  first := enter m x n
  step u := .any (Finset.univ : Finset (Cases m)).toList (transition m u)
  depth := T
  output := .any m.S.attach.toList (fun q => .wire (headWire m q (some true)))

theorem offset_sign (p : ℤ) : offset (decide (p<0)) p.natAbs = p := by
  unfold offset
  simp only [decide_eq_true_eq]
  split <;> omega

def exactAt (x : Word) (t : ℕ) (u : Names m T) : Prop :=
  state m x t = u.1.1 ∧ sym m x t (offset u.1.2.2 u.2.val) = u.1.2.1

theorem row_ok (x : Word) (w : Fin n → Bool) (t : ℕ) (u : Names m T)
    (lim : t + u.2.val ≤ T) :
    (program m x n T).row w t u = true ↔ exactAt m (pairBits x (List.ofFn w)) t u := by
  let y := pairBits x (List.ofFn w)
  induction t generalizing u with
  | zero =>
    change (enter m x n u).eval w = true ↔ _
    rw [enter,Term.eval,Bool.and_eq_true,Term.eval,decide_eq_true_eq,
      initialCell_eval,exactAt,start_cell]
    have eq : pairBits x [] ++ List.ofFn w = pairBits x (List.ofFn w) := by
      simp [pairBits]
    rw [eq,eq_comm (a:=u.1.1)]
    rfl
  | succ t ih =>
    let R := (program m x n T).row w t
    have source (e : Cases m) :
        (prev m u e).natAbs ≤ u.2.val + 1 := by
      have a := (machine m).short e.1 e.2.1
      have b := Int.natAbs_add_le (offset u.1.2.2 u.2.val) ((machine m).move e.1 e.2.1)
      rw [offset_abs] at b
      unfold prev
      omega
    have tr (e : Cases m) : (transition m u e).eval R = true ↔
        ((machine m).next e.1 e.2.1 = u.1.1 ∧
         (if u.2.val=0 then (machine m).write e.1 e.2.1 e.2.2 else e.2.2) = u.1.2.1) ∧
          ((state m y t=e.1 ∧ sym m y t 0=e.2.1) ∧
          (state m y t=e.1 ∧ sym m y t (prev m u e)=e.2.2)) := by
      have le := source e
      have ht : (prev m u e).natAbs < T+1 := by omega
      let i : Names m T :=
        ((e.1,e.2.2,decide (prev m u e<0)),⟨(prev m u e).natAbs,ht⟩)
      have a : R (headWire m e.1 e.2.1) = true ↔
          state m y t=e.1 ∧ sym m y t 0=e.2.1 :=
        ih _ (show t + 0 ≤ T by omega)
      have b : R i = true ↔ state m y t=e.1 ∧ sym m y t (prev m u e)=e.2.2 := by
        refine (ih i (show t+(prev m u e).natAbs ≤ T by omega)).trans ?_
        simp only [exactAt,i,offset_sign,y]
      simp only [transition,dite_eq_left ht,Term.eval,Bool.and_eq_true,decide_eq_true_eq]
      exact and_congr_right fun _ => and_congr a b
    change (Term.any (Finset.univ : Finset (Cases m)).toList (transition m u)).eval R = true ↔
      exactAt m y (t+1) u
    rw [Term.any_eval,exactAt,←next_state,next_cell]
    simp only [Finset.mem_toList,Finset.mem_univ,true_and,tr,offset_zero]
    constructor
    · rintro ⟨⟨q,a,c⟩,⟨s,p⟩,⟨eq,h⟩,_,v⟩
      change state m y t = q at eq
      change sym m y t 0 = a at h
      subst q a
      rw [←v] at p
      exact ⟨s,p⟩
    · rintro ⟨s,p⟩
      exact ⟨(state m y t,sym m y t 0,sym m y t (offset u.1.2.2 u.2.val +
        (machine m).move (state m y t) (sym m y t 0))),⟨s,p⟩,⟨rfl,rfl⟩,rfl,rfl⟩

theorem faithful {x : Word} {w : Fin n → Bool} {b : Bool}
    (run : MachineOutputsInTime m.M (tapeSymbols (pairBits x (List.ofFn w)))
      (tapeSymbols (Computability.encodeBool b)) T) :
    (program m x n T).value w = b := by
  obtain ⟨out,_⟩ := runCfg_of_machineOutputsInTime run
  have e : sym m (pairBits x (List.ofFn w)) T 0 = some b := by
    unfold sym config; rw [out]; rfl
  apply Bool.eq_iff_iff.mpr
  change (Term.any m.S.attach.toList (fun q => Term.wire (headWire m q (some true)))).eval
    ((program m x n T).row w T) = true ↔ _
  rw [Term.any_eval]
  constructor
  · rintro ⟨q,_,h⟩
    have k := ((row_ok m x w T (headWire m q (some true)) (by simp [headWire])).mp h).2
    change sym m _ T 0 = some true at k
    exact Option.some.inj (e.symm.trans k)
  · rintro rfl
    let q := state m (pairBits x (List.ofFn w)) T
    exact ⟨q,by simp,(row_ok m x w T (headWire m q (some true)) (by simp [headWire])).mpr ⟨rfl,e⟩⟩

end TTG.Unroll
