module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Computability.Halting

/-! The certificate predicate need not be decidable.
  The representation of a varying filtration level is specified explicitly:
  a primitive recursive bit stream, interpreted as a single dyadic pulse.
  The prefix lemma gives its uniform modulus, independently of the machine. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Nat.Partrec (Code)
namespace Side.Decision

def level (u : ℕ → Bool) : ℝ :=
  if h : ∃ i, u i = true then (2^Nat.find h : ℝ)⁻¹ else 0

theorem level_nonneg (u : ℕ → Bool) : 0 ≤ level u := by
  unfold level
  split <;> positivity

theorem level_zero (u : ℕ → Bool) : level u = 0 ↔ ¬∃ i, u i = true := by
  unfold level
  split
  next h => exact iff_of_false (by positivity) (fun k => k h)
  next h => exact iff_of_true rfl h

theorem late {u : ℕ → Bool} {N : ℕ} (p : ∀ i < N, u i = false) :
    level u ≤ (2^N : ℝ)⁻¹ := by
  unfold level
  split
  next h =>
    have k : N ≤ Nat.find h := by
      by_contra! small
      exact Bool.false_ne_true ((p _ small).symm.trans (Nat.find_spec h))
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) k)
  next => positivity

/-- Reading just N bits determines the position to absolute error 2⁻ᴺ. -/
theorem modulus (u v : ℕ → Bool) (N : ℕ) (e : ∀ i < N, u i = v i) :
    |level u - level v| ≤ (2^N : ℝ)⁻¹ := by
  by_cases h : ∃ i, i < N ∧ u i = true
  · obtain ⟨i,p,a⟩ := h
    have b : ∃ i, u i = true := ⟨i,a⟩
    have c : ∃ i, v i = true := ⟨i,(e i p).symm.trans a⟩
    have h₁ := Nat.lt_of_le_of_lt (Nat.find_min' b a) p
    have h₂ := Nat.lt_of_le_of_lt (Nat.find_min' c ((e i p).symm.trans a)) p
    have f : Nat.find b = Nat.find c := le_antisymm
      (Nat.find_min' b ((e _ h₂).trans (Nat.find_spec c)))
      (Nat.find_min' c ((e _ h₁).symm.trans (Nat.find_spec b)))
    rw [level,level,dite_eq_left b,dite_eq_left c,f,sub_self,abs_zero]
    positivity
  · have hu : ∀ i < N, u i = false := fun i hi =>
      Bool.eq_false_iff.mpr (fun d => h ⟨i,hi,d⟩)
    have hv : ∀ i < N, v i = false := fun i hi => (e _ hi).symm.trans (hu i hi)
    rw [abs_le]
    constructor <;> linarith [late hu,late hv,level_nonneg u,level_nonneg v]

def digit (c : Code) (n : ℕ) : Bool := (Code.evaln n c 0).isSome

theorem primitive : Primrec fun x : Code × ℕ => digit x.1 x.2 :=
  Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

theorem threshold (c : Code) : level (digit c) = 0 ↔ ¬ (c.eval 0).Dom := by
  rw [level_zero, Part.dom_iff_mem]
  apply not_congr
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨a,v⟩ := Option.isSome_iff_exists.mp h
    exact ⟨a,Code.evaln_sound v⟩
  · rintro ⟨a,h⟩
    obtain ⟨i,t⟩ := Code.evaln_complete.mp h
    exact ⟨i,Option.isSome_iff_exists.mpr ⟨a,t⟩⟩

end Side.Decision
end
end
