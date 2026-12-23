import EtaVoyage.UniversalSatKernel
import Mathlib.Computability.Encoding

/-! A concrete binary input for the universal SAT verifier. A list uses
one continuation bit per item and a terminating bit. Natural numbers
use the standard binary digits in the same self-delimiting list format.
-/
namespace EtaVoyage.UniversalSatCode

open UniversalSatKernel (Instance)

def encodeList {α : Type} (item : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (item x ++ encodeList item xs)

private def scanList {α : Type} (item : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest => some ([], rest)
  | k + 1, true :: rest => do
    let (x, suffix) ← item rest
    let (xs, tail) ← scanList item k suffix
    pure (x :: xs, tail)

private theorem scanList_encode {α : Type}
    (e : α → List Bool) (d : List Bool → Option (α × List Bool))
    (item : ∀ x tail, d (e x ++ tail) = some (x, tail))
    (xs : List α) (tail : List Bool) (k : ℕ) (enough : xs.length < k) :
    scanList d k (encodeList e xs ++ tail) = some (xs, tail) := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => simp at enough
    | succ k => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      have room : xs.length < k := by
        simpa only [List.length_cons, Nat.succ_lt_succ_iff] using enough
      simp [encodeList, scanList, List.append_assoc, item, ih k room]

private theorem encodeList_room {α : Type} (e : α → List Bool) (xs : List α) :
    xs.length < (encodeList e xs).length := by
  induction xs with
  | nil => simp [encodeList]
  | cons x xs ih =>
    simp only [encodeList, List.length_cons, List.length_append]
    omega

private theorem encodeList_length {α : Type} (e : α → List Bool) (xs : List α) :
    (encodeList e xs).length = 1 + (xs.map fun x => 1 + (e x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encodeList, List.length_cons, List.length_append, List.map_cons,
      List.sum_cons, ih]
    omega

private def readList {α : Type} (d : List Bool → Option (α × List Bool))
    (bits : List Bool) : Option (List α × List Bool) :=
  scanList d bits.length bits

private theorem readList_encode {α : Type}
    (e : α → List Bool) (d : List Bool → Option (α × List Bool))
    (item : ∀ x tail, d (e x ++ tail) = some (x, tail))
    (xs : List α) (tail : List Bool) :
    readList d (encodeList e xs ++ tail) = some (xs, tail) := by
  unfold readList
  apply scanList_encode e d item
  rw [List.length_append]
  exact (encodeList_room e xs).trans_le (Nat.le_add_right _ _)

private def readBit : List Bool → Option (Bool × List Bool)
  | [] => none
  | b :: bits => some (b, bits)

def encodeNumber (n : ℕ) : List Bool :=
  encodeList List.singleton (Computability.encodeNat n)

private def readNumber (bits : List Bool) : Option (ℕ × List Bool) := do
  let (value, tail) ← readList readBit bits
  pure (Computability.decodeNat value, tail)

private theorem readNumber_encode (n : ℕ) (tail : List Bool) :
    readNumber (encodeNumber n ++ tail) = some (n, tail) := by
  unfold readNumber encodeNumber
  rw [readList_encode List.singleton readBit (fun _ _ => rfl)]
  simp

def encodeLiteral {n : ℕ} (l : CNF.Literal n) : List Bool :=
  l.2 :: encodeNumber l.1.val

private def readLiteral (n : ℕ) : List Bool → Option (CNF.Literal n × List Bool)
  | [] => none
  | sign :: bits => do
    let (i, tail) ← readNumber bits
    if h : i < n then some ((⟨i, h⟩, sign), tail) else none

private theorem readLiteral_encode {n : ℕ} (l : CNF.Literal n) (tail : List Bool) :
    readLiteral n (encodeLiteral l ++ tail) = some (l, tail) := by
  rcases l with ⟨⟨i, h⟩, sign⟩
  simp [encodeLiteral, readLiteral, readNumber_encode, h]

def encodeClause {n : ℕ} (c : CNF.Clause n) : List Bool :=
  encodeList encodeLiteral c

private def readClause (n : ℕ) : List Bool → Option (CNF.Clause n × List Bool) :=
  readList (readLiteral n)

private theorem readClause_encode {n : ℕ} (c : CNF.Clause n) (tail : List Bool) :
    readClause n (encodeClause c ++ tail) = some (c, tail) :=
  readList_encode encodeLiteral (readLiteral n) readLiteral_encode c tail

/-- Encode the original number of variables followed by the original clauses. -/
def encode (x : Instance) : List Bool :=
  encodeNumber x.1 ++ encodeList encodeClause x.2

private theorem encodeNumber_length (n : ℕ) :
    (encodeNumber n).length = 2 * (Computability.encodeNat n).length + 1 := by
  unfold encodeNumber
  generalize Computability.encodeNat n = bits
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    change (encodeList List.singleton bits).length + 2 = 2 * (bits.length + 1) + 1
    rw [ih]
    omega

theorem encode_length (x : Instance) :
    (encode x).length = 2 * (Computability.encodeNat x.1).length + 2 +
      (x.2.map fun c =>
        2 + (c.map fun l => 2 * (Computability.encodeNat l.1.val).length + 3).sum).sum := by
  have entry (c : CNF.Clause x.1) :
      1 + (encodeClause c).length =
        2 + (c.map fun l => 2 * (Computability.encodeNat l.1.val).length + 3).sum := by
    have literal (l : CNF.Literal x.1) :
        1 + (encodeLiteral l).length = 2 * (Computability.encodeNat l.1.val).length + 3 := by
      simp only [encodeLiteral, List.length_cons, encodeNumber_length]
      omega
    rw [encodeClause, encodeList_length]
    simp_rw [literal]
    omega
  simp_rw [encode, List.length_append, encodeNumber_length, encodeList_length, entry]
  omega

private def parse (bits : List Bool) : Option Instance := do
  let (arity, rest) ← readNumber bits
  let (clauses, tail) ← readList (readClause arity) rest
  if tail = [] then some ⟨arity, clauses⟩ else none

private theorem parse_encode (x : Instance) : parse (encode x) = some x := by
  rcases x with ⟨arity, clauses⟩
  unfold parse encode
  rw [readNumber_encode]
  change ((readList (readClause arity) (encodeList encodeClause clauses)).bind
    fun result => if result.2 = [] then some (⟨arity, result.1⟩ : Instance) else none) =
      some (⟨arity, clauses⟩ : Instance)
  have complete := readList_encode encodeClause (readClause arity) readClause_encode clauses []
  simp only [List.append_nil] at complete
  simp [complete]

/-- Parse a complete binary input and accept its canonical spelling. -/
def decode (bits : List Bool) : Option Instance := do
  let x ← parse bits
  if encode x = bits then some x else none

@[simp] theorem decode_encode (x : Instance) : decode (encode x) = some x := by
  simp [decode, parse_encode]

theorem decode_eq_some_iff (bits : List Bool) (x : Instance) :
    decode bits = some x ↔ encode x = bits := by
  constructor
  · intro h
    unfold decode at h
    obtain ⟨y, _, accepted⟩ := Option.bind_eq_some_iff.mp h
    by_cases canonical : encode y = bits
    · have same : y = x := by simpa [canonical] using accepted
      simpa [same] using canonical
    · simp [canonical] at accepted
  · intro h
    rw [← h, decode_encode]

def encoding : Computability.Encoding Instance Bool :=
  ⟨encode, decode, decode_encode⟩

end EtaVoyage.UniversalSatCode
