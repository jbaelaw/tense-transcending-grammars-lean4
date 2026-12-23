import Note.Format

noncomputable section
open scoped Classical
open EtaVoyage (Tense Assignment)
namespace Note
open TTG.Boolean
variable {n : ℕ}

def query (c : Net) (u : Tense c.n) := (Request.mk c u).code
def reads (r : Word → Bool) (c : Net) (u : Tense c.n) := r (query c u)
def gap (n : ℕ) (x : Word) :=
  last n (fun k => ∀ j < k, atB x (2*j) = true)

theorem first_gap (u : Tense n) (h : Open u) :
    gap n (state u) = (first u h).val := by
  refine last_spec (first u h).isLt.le ?_ ?_
  · intro j lt
    let i : Fin n := ⟨j,lt.trans (first u h).isLt⟩
    rw [flag u i]
    cases e : u i with
    | none =>
      have l : first u h ≤ i := Finset.min'_le _ _ (by simp [Tense.holes,e])
      exact ((not_le_of_gt lt) l).elim
    | some _ => rfl
  · intro j _ p
    by_contra! lt
    have e := p _ lt
    rw [flag,vacant u h] at e
    contradiction

theorem last_gap (u : Tense n) (h : ¬ Open u) : gap n (state u) = n := by
  refine last_spec le_rfl ?_ (fun _ l _ => l)
  intro j lt
  rw [flag u ⟨j,lt⟩]
  cases e : u ⟨j,lt⟩ with
  | none => exact (h ⟨⟨j,lt⟩,by simp [Tense.holes,e]⟩).elim
  | some _ => rfl

def pin (n : ℕ) (x : Word) (j : ℕ) (b : Bool) :=
  word (2*n) (fun t => if t/2 = j then (if t%2=0 then true else b) else atB x t)

theorem prepend (u : Tense n) (i : Fin n) (b : Bool) :
    pin n (state u) i.val b = state (Tense.refine u i b) := by
  apply word_ext (by simp [pin])
  intro t lt
  simp only [pin,word_len] at lt
  unfold pin
  rw [word_at lt]
  have le : t/2 < n := by omega
  unfold state
  rw [word_at lt,word_at lt]
  simp only [cell,dite_eq_left le,Tense.refine,Fin.ext_iff]
  split <;> simp [bits, *]

def zeroChild (c : Net) (x : Word) :=
  pack c (pin c.n x (gap c.n x) false)

def action (r : Word → Bool) (x : Word) :=
  if Valid x then
    let c := Net.parse x
    let u := state (parse x).u
    if gap c.n u < c.n then !r (zeroChild c u) else false
  else false

theorem action_eq (r : Word → Bool) (c : Net) (ok : c.Valid) (u : Tense c.n) :
    action r (query c u) = act (reads r c) u := by
  have e : Net.parse (query c u) = c := congrArg Request.c (parse_exact ok u)
  rw [action,query,ite_eq_left (valid_code ok u),parse_exact ok u]
  unfold query at e
  simp only [e]
  by_cases h : Open u
  · rw [first_gap u h,ite_eq_left (first u h).isLt,zeroChild,first_gap u h,prepend,act,dite_eq_left h]
    rfl
  · simp [last_gap u h,act,h]

theorem state_blank (n : ℕ) :
    state (Tense.empty : Tense n) = List.replicate (2*n) false := by
  apply word_ext (by simp)
  intro j lt
  rw [state_size] at lt
  unfold state
  rw [word_at lt]
  simp [bits,cell,Tense.empty,atB,lt]

theorem state_fill (u : Tense n) :
    word n (fun j => atB (state u) (2*j+1)) = List.ofFn (fill u) := by
  apply word_ext (by simp)
  intro i h
  rw [word_len] at h
  rw [word_at h,value_bit u ⟨i,h⟩]
  simp [fill,atB,h]

variable {A : World} {x : A.I → Word} {n' j : A.I → ℕ}
theorem W.gap (h : W A x) (a : Calc A n') :
    Calc A (fun i => gap (n' i) (x i)) := by
  unfold Note.gap
  apply a.search
  intro D m k c _
  apply Test.ball c
  intro E l j cj _
  exact (h.at' (m.comp l) _ ((Calc.const 2).mul cj)).test

theorem W.pin (h : W A x) (a : Calc A n') (k : Calc A j) {b : A.I → Bool} (u : Bit A b) :
    W A (fun i => pin (n' i) (x i) (j i) (b i)) := by
  unfold Note.pin
  apply W.form ((Calc.const 2).mul a)
  intro D m l c _
  exact Bit.ite ((c.div (.const 2)).eq (k.pull m))
    (Bit.ite ((c.mod (.const 2)).eq (.const 0)) (.const true) (u.pull m)) (h.at' m l c)

theorem W.fill (h : W A x) (a : Calc A n') :
    W A (fun i => word (n' i) (fun j => atB (x i) (2*j+1))) := by
  apply W.form a
  intro D m l c _
  exact h.at' m _ (((Calc.const 2).mul c).add (.const 1))

end Note
