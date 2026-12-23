import WordRule.Meaning

/-! A single raw word encodes the input and the present prefix. -/
namespace WordRule

open NPComplete.CookLevin (pairBits eval_mono_nat InP InNP TM0ComputableInPolyTime)

def code (x u : Word) : Word := List.replicate u.length true ++ false :: (u ++ x)

def front : Word → ℕ
  | true::w => front w + 1
  | _ => 0

theorem front_le (z : Word) : front z ≤ z.length := by
  induction z with
  | nil => exact le_rfl
  | cons a z ih => cases a <;> simp [front,ih]

theorem header (z : Word) {i : ℕ} (h : i < z.length) :
    i ≤ front z → (z[i] = true ↔ i < front z) := by
  induction z generalizing i with
  | nil => simp at h
  | cons a z ih =>
    cases a with
    | false =>
      intro le
      have eq : i=0 := Nat.eq_zero_of_le_zero le
      subst i; simp [front]
    | true =>
      cases i with
      | zero => simp [front]
      | succ i =>
        simp only [front,List.getElem_cons_succ,Nat.succ_le_succ_iff,Nat.succ_lt_succ_iff]
        exact ih (Nat.lt_of_succ_lt_succ h)

theorem front_marker (t : Word) (k : ℕ) :
    front (List.replicate k true ++ false::t) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,front,ih]

def tail (z : Word) := z.drop (front z+1)
def past (z : Word) := (tail z).take (front z)
def input (z : Word) := (tail z).drop (front z)
def first (p : Bound) (z : Word) := (past z).take (clock p (input z))
def rest (p : Bound) (z w : Word) := w.take (clock p (input z) - (past z).length)
def newWord (p : Bound) (z w : Word) := first p z ++ rest p z w
def flatten (p : Bound) (q : Word × Word) : Word × Word :=
  (input q.1,newWord p q.1 q.2)
def test (p : Bound) (V : Verifier) (z w : Word) : Bool :=
  V (input z) (newWord p z w)

@[simp] theorem front_code (x u : Word) : front (code x u) = u.length :=
  front_marker _ _

@[simp] theorem tail_code (x u : Word) : tail (code x u) = u++x := by
  rw [tail,front_code,code]
  let pre := List.replicate u.length true ++ [false]
  have e : (pre ++ (u++x)).drop pre.length = u++x := List.drop_left
  simpa [pre] using e

@[simp] theorem past_code (x u : Word) : past (code x u) = u := by
  rw [past,front_code,tail_code,List.take_left]

@[simp] theorem input_code (x u : Word) : input (code x u) = x := by
  rw [input,front_code,tail_code,List.drop_left]

@[simp] theorem ask_code (p : Bound) (x u w : Word) (h : valid p x u) :
    newWord p (code x u) w = u ++ w.take (clock p x - u.length) := by
  simp [newWord,first,rest,List.take_of_length_le (show u.length ≤ clock p x from h)]

def language (p : Bound) (V : Verifier) (z : Word) :=
  ∃ w : Word, w.length ≤ clock p z ∧ test p V z w = true

theorem is_question (p : Bound) (V : Verifier) (x u : Word) (ok : valid p x u) :
    language p V (code x u) ↔ possible p V x u := by
  have hlen : x.length ≤ (code x u).length := by simp [code];omega
  have room : clock p x ≤ clock p (code x u) := eval_mono_nat p hlen
  have lu : u.length ≤ clock p x := ok
  constructor
  · rintro ⟨w,_,hit⟩
    rw [test,input_code,ask_code _ _ _ _ ok] at hit
    refine ⟨_,?_,hit⟩
    rw [List.length_append,List.length_take]
    omega
  rintro ⟨w,hw,yes⟩
  rw [List.length_append] at hw
  refine ⟨w,by omega,?_⟩
  rw [test,input_code,ask_code _ _ _ _ ok,List.take_of_length_le (by omega)]
  exact yes

def paired (xw : Word × Word) := pairBits xw.1 xw.2
def Efficient (V : Verifier) :=
  Nonempty (TM0ComputableInPolyTime paired Computability.encodeBool
    (fun xw => V xw.1 xw.2))

/-- A single Boolean machine reads all presents of a verifier.
    Answers on malformed input and overlong prefixes are immaterial. -/
def Uniform (r : Reader) : Prop :=
  ∃ f : Word → Bool, Nonempty (TM0ComputableInPolyTime id Computability.encodeBool f) ∧
    ∀ x u, f (code x u) = r x u

def SelfObservation : Prop :=
  ∀ (p : Bound) (V : Verifier), Efficient V →
    ∃ r, Uniform r ∧ SelfLaw p V r

end WordRule
