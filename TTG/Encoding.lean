import TTG.Circuit
import NPComplete.CookLevin.ToThreeCNF.Encode
import NPComplete.CookLevin.Classes
import Mathlib.Data.Nat.Bits

/-! A concrete prefix-free circuit encoding. The framed header contains the
circuit and the two-bit partial assignment. A redundant gate-by-gate clause
list makes the machine-level verification reusable. Root queries in the
clause-list input format have a compact representation with an empty header. -/
open EtaVoyage (Tense)
open NPComplete.CookLevin NPComplete.BitEncoding
open NPComplete.SAT (encodeLiteral_append_inj)
namespace TTG
open scoped Classical
namespace Wire
def bin (i : ℕ) := encodeNat i.bits.length ++ i.bits

theorem split {i j : ℕ} {v w : List Bool} (h : bin i ++ v = bin j ++ w) :
    i = j ∧ v = w := by
  simp only [bin,List.append_assoc] at h
  obtain ⟨len,eq⟩ := encodeNat_append_inj h
  have e : i.bits = j.bits := by
    simpa [len] using congrArg (List.take j.bits.length) eq
  have un (k : ℕ) : k.bits.foldr Nat.bit 0 = k := by
    induction k using Nat.binaryRec' with
    | zero => rfl
    | bit b n h ih => rw [Nat.bits_append_bit n b h,List.foldr_cons,ih]
  exact ⟨by rw [←un i,←un j,e],List.append_cancel_left (e ▸ eq)⟩

theorem cnf_split {φ ψ : CNF} {v w : List Bool} (h : encodeCNF φ ++ v = encodeCNF ψ ++ w) :
    φ = ψ ∧ v = w := by
  have tr : ∀ {a b : Clause} {p q : List Bool},
      encodeClause a ++ p = encodeClause b ++ q → a=b ∧ p=q := by
    rintro ⟨a⟩ ⟨b⟩ p q e
    obtain ⟨rfl,rfl⟩ := encodeList_append_inj encodeLiteral_append_inj
      (l1:=a) (l2:=b) (xs:=p) (ys:=q) e
    exact ⟨rfl,rfl⟩
  cases φ
  cases ψ
  obtain ⟨e,g⟩ := encodeList_append_inj tr h
  exact ⟨congrArg CNF.mk e,g⟩

variable {n : ℕ}

def gate : Gate n → List Bool
  | .const c => [false,false,c]
  | .neg i => [false,true] ++ bin i
  | .conj i j => [true,false] ++ bin i ++ bin j
  | .disj i j => [true,true] ++ bin i ++ bin j

theorem gate_split {g k : Gate n} {v w : List Bool} (e : gate g ++ v = gate k ++ w) :
    g=k ∧ v=w := by
  cases g <;> cases k <;> simp [gate] at e ⊢
  · exact e
  · exact ⟨Fin.ext (split e).1,(split e).2⟩
  all_goals
    obtain ⟨a,r⟩ := split e
    obtain ⟨b,c⟩ := split r
    exact ⟨⟨Fin.ext a,Fin.ext b⟩,c⟩

def circuit : {n : ℕ} → Circuit n → List Bool
  | _, .out i => false :: false :: bin i
  | _, .gate g c => true :: (gate g ++ circuit c)
  | _, .clauses φ _ => false :: true :: encodeCNF φ

theorem circuit_split {F G : Circuit n} {v w : List Bool}
    (e : circuit F ++ v = circuit G ++ w) : F = G ∧ v = w := by
  induction F generalizing v w with
  | out i =>
    cases G <;> simp [circuit] at e ⊢
    exact ⟨Fin.ext (split e).1,(split e).2⟩
  | gate g c ih =>
    cases G <;> simp [circuit] at e ⊢
    obtain ⟨p,r⟩ := gate_split e
    obtain ⟨q,h⟩ := ih r
    exact ⟨⟨p,q⟩,h⟩
  | clauses φ _ =>
    cases G <;> simp [circuit] at e ⊢
    exact cnf_split e

def pair : Option Bool → List Bool
  | none => [false,false]
  | some b => [true,b]

def trits (u : Tense n) := (List.ofFn u).flatMap pair

theorem trits_inj {u v : Tense n} (e : trits u = trits v) : u = v := by
  have h : ∀ l k : List (Option Bool), l.flatMap pair = k.flatMap pair → l=k := by
    intro l
    induction l with
    | nil =>
      rintro (_|⟨a,k⟩)
      · simp
      · cases a <;> simp [pair]
    | cons a l ih =>
      rintro (_|⟨b,k⟩)
      · cases a <;> simp [pair]
      cases a <;> cases b <;> simp [pair] <;> aesop
  exact List.ofFn_injective (h _ _ e)

end Wire

structure Query where
  n : ℕ
  F : Circuit n
  u : Tense n

namespace Query
open Wire

def root (φ : CNF) : Query := ⟨_,Circuit.fromCNF φ,Tense.empty⟩
def body (q : Query) := q.F.query q.u
def yes (q : Query) := Boolean.Truth q.F.eval q.u

noncomputable def header (q : Query) : List Bool :=
  if q = root q.body then [] else true :: (bin q.n ++ circuit q.F ++ trits q.u)

noncomputable def encode (q : Query) := pairBits q.header (encodeCNF q.body)

theorem code_root (φ : CNF) : (root φ).encode = false :: encodeCNF φ := by
  have e : (root φ).body = φ := Circuit.fromCNF_query φ
  simp [encode,header,e,pairBits]

theorem prefix_free {q r : Query} {x y : List Bool}
    (h : q.encode ++ x = r.encode ++ y) : q = r ∧ x = y := by
  have e : pairBits q.header (encodeCNF q.body ++ x) =
      pairBits r.header (encodeCNF r.body ++ y) := by
    simpa [encode,pairBits,List.append_assoc] using h
  obtain ⟨hd,tl⟩ := pairBits_inj e
  obtain ⟨bodyEq,xy⟩ := Wire.cnf_split tl
  refine ⟨?_,xy⟩
  unfold header at hd
  split at hd <;> split at hd
  · rename_i a b
    exact a.trans ((congrArg root bodyEq).trans b.symm)
  · contradiction
  · contradiction
  · cases q with
    | mk n F u =>
      cases r with
      | mk m G v =>
        simp only [List.cons.injEq,true_and,List.append_assoc] at hd
        obtain ⟨eq,hc⟩ := Wire.split hd
        subst m
        obtain ⟨e1,e2⟩ := Wire.circuit_split hc
        exact congrArg₂ (Query.mk n) e1 (Wire.trits_inj e2)

theorem encode_injective : Function.Injective encode :=
  fun _ _ e => (prefix_free (x:=[]) (y:=[]) (by simpa using e)).1

theorem sat (q : Query) : SAT q.body ↔ q.yes = true := q.F.query_iff q.u

end Query
end TTG
