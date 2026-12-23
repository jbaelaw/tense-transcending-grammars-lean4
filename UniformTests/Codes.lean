module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.PartrecBasis
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace TraceFO
open Primrec

abbrev Word := List Bool
abbrev Row := ℕ × List ℕ
abbrev Tok := ℕ × ℕ × List ℕ
abbrev NF := List (List Tok)
abbrev Spec := List ℕ × List NF × NF

def decodeNF (c : ℕ) : NF := (Encodable.decode (α := NF) c).getD []
@[simp] theorem decodeNF_encode (f : NF) : decodeNF (Encodable.encode f) = f := by
  simp [decodeNF]

def choices {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => xs.flatMap fun x => (choices xs n).map (x :: ·)

theorem choices_mem {α : Type} (xs : List α) (l : List α) (n : ℕ) :
    l ∈ choices xs n ↔ l.length = n ∧ ∀ a ∈ l, a ∈ xs := by
  induction n generalizing l with
  | zero => cases l <;> simp [choices]
  | succ n ih =>
    cases l with
    | nil => simp [choices]
    | cons a l =>
      simp [choices,ih]
      tauto

def upto {α : Type} (xs : List α) (n : ℕ) :=
  (List.range (n+1)).flatMap (choices xs)

theorem upto_mem {α : Type} (xs : List α) (l : List α) (n : ℕ) :
    l ∈ upto xs n ↔ l.length ≤ n ∧ ∀ a ∈ l, a ∈ xs := by
  simp [upto,choices_mem, Nat.lt_succ_iff]

def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::l => subs l ++ (subs l).map (a :: ·)

theorem filter_subs {α : Type} (p : α → Bool) (l : List α) :
    l.filter p ∈ subs l := by
  induction l with
  | nil => simp [subs]
  | cons a l ih =>
    cases h : p a
    · simp [subs,h,ih]
    · rw [subs,List.filter_cons_of_pos h]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def dnf (l : List Tok) : List NF := subs (subs l)

def atoms (b : ℕ) : List Tok :=
  (List.range 8).flatMap fun t => (List.range (b+1)).flatMap fun i =>
    (upto (List.range (b+1)) b).map (fun l => (t,i,l))

theorem atoms_mem {b t i : ℕ} {l : List ℕ} (ht : t < 8)
    (hi : i ≤ b) (hl : l.length ≤ b) (h : ∀ a ∈ l, a ≤ b) :
    (t,i,l) ∈ atoms b := by
  exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨l,(upto_mem _ _ _).mpr ⟨hl,fun a ha => List.mem_range.mpr (by have := h a ha; omega)⟩,rfl⟩⟩⟩

def bindTok (t : ℕ) (f : NF) : Tok := (t, Encodable.encode f, [])

def alphabet (b : ℕ) : ℕ → List Tok
  | 0 => atoms b
  | q+1 => atoms b ++ (dnf (alphabet b q)).map (bindTok 8) ++
      (dnf (alphabet b q)).map (bindTok 9)

def codes (k : ℕ) : List Spec :=
  let forms := dnf (alphabet (2*k+3) k)
  (upto (List.range (k+1)) k).flatMap fun a =>
    (choices forms a.length).flatMap fun rules =>
      forms.map fun r => (a,rules,r)

section PR
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem prChoices : Primrec₂ (@choices α) := by
  refine (Primrec.nat_rec (g := fun xs p => xs.flatMap (fun x => p.2.map (x :: ·)))
    (const ([[]] : List (List α))) (to₂ (list_flatMap fst
    (to₂ (list_map (snd.comp (snd.comp fst)) (to₂ (list_cons.comp (snd.comp fst) snd))))))).of_eq ?_
  intro xs n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ choices, ih]

theorem prUpto : Primrec₂ (@upto α) :=
  list_flatMap (list_range.comp (succ.comp snd)) (prChoices.comp (fst.comp fst) snd)

theorem prSubs : Primrec (@subs α) := by
  refine (list_rec (h := fun _ p => p.2.2 ++ p.2.2.map (p.1 :: ·)) (.id (α:= List α)) (const ([[]] : List (List α))) (to₂ (list_append.comp (snd.comp (snd.comp snd))
    (list_map (snd.comp (snd.comp snd)) (to₂ (list_cons.comp (fst.comp (snd.comp fst)) snd)))))).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [id_eq, subs] at *
    rw [ih]

theorem prDNF : Primrec dnf := prSubs.comp prSubs

theorem prAtoms : Primrec atoms :=
  list_flatMap (const (List.range 8)) (list_flatMap (list_range.comp (succ.comp fst))
    (list_map (prUpto.comp (list_range.comp (succ.comp (fst.comp fst))) (fst.comp fst))
      (((snd.comp fst).comp fst).pair ((snd.comp fst).pair snd))))

theorem prBind (i : ℕ) : Primrec (bindTok i) := (const i).pair (Primrec.encode.pair (const []))

theorem prAlphabet : Primrec₂ alphabet := by
  refine (Primrec.nat_rec (g := fun b (p : ℕ × List Tok) => atoms b ++ (dnf p.2).map (bindTok 8) ++ (dnf p.2).map (bindTok 9)) prAtoms (to₂ (list_append.comp
    (list_append.comp (prAtoms.comp fst)
      (list_map (prDNF.comp (snd.comp snd)) (to₂ ((prBind 8).comp snd))))
    (list_map (prDNF.comp (snd.comp snd)) (to₂ ((prBind 9).comp snd)))))).of_eq ?_
  intro b n
  induction n with
  | zero => rfl
  | succ n ih => simp only [alphabet,ih]

theorem prCodes : Primrec codes := by
  have p : Primrec (fun k => dnf (alphabet (2*k+3) k)) :=
    prDNF.comp (prAlphabet.comp (nat_add.comp (nat_mul.comp (const 2) .id) (const 3)) .id)
  exact list_flatMap (prUpto.comp (list_range.comp (succ.comp .id)) .id)
    (list_flatMap (prChoices.comp (p.comp fst) (list_length.comp snd))
      (list_map (p.comp (fst.comp fst))
        ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))))

end PR
end TraceFO
