import Note.Serialize

/-! Canonical two-bit partial assignments, with zero totalization. -/
noncomputable section
open scoped Classical
open EtaVoyage (Tense Assignment)
namespace Note
variable {n : ℕ}

def cell (u : Tense n) (j : ℕ) : Option Bool := if h : j<n then u ⟨j,h⟩ else none
def bits (m v : Bool) (j : ℕ) : Bool := if j % 2 = 0 then m else m && v
def state (u : Tense n) := word (2*n) fun j =>
  bits (cell u (j/2)).isSome ((cell u (j/2)).getD false) j
def trits (n : ℕ) (x : Word) : Tense n := fun i =>
  if atB x (2*i.val) then some (atB x (2*i.val+1)) else none

@[simp] theorem state_size (u : Tense n) : (state u).length = 2*n := word_len _ _
theorem flag (u : Tense n) (i : Fin n) : atB (state u) (2*i.val) = (u i).isSome := by
  unfold state
  rw [word_at (by omega)]
  simp [bits,cell,i.isLt]

theorem value_bit (u : Tense n) (i : Fin n) :
    atB (state u) (2*i.val+1) = (u i).getD false := by
  unfold state
  rw [word_at (by omega)]
  have q : (2*i.val+1)/2 = i.val := by omega
  have r : (2*i.val+1)%2 = 1 := by omega
  simp only [bits,cell,q,r,i.isLt,dite_true]
  cases u i <;> rfl

theorem three_codes (u : Tense n) (i : Fin n) :
    (atB (state u) (2*i.val),atB (state u) (2*i.val+1)) =
      match u i with
      | none => (false,false)
      | some b => (true,b) := by
  rw [flag,value_bit];cases u i <;> rfl

theorem trits_state (u : Tense n) (t : Word) : trits n (state u ++ t) = u := by
  funext i
  have h (j) (e : j < 2*n) : atB (state u ++ t) j = atB (state u) j := by
    simp only [atB,List.getElem?_append_left (show j < (state u).length by simpa using e)]
  simp only [trits,h (2*i.val) (by omega),h (2*i.val+1) (by omega),flag,value_bit]
  cases u i <;> rfl

theorem canon (n : ℕ) (x : Word) :
    state (trits n x) = word (2*n) (fun j => bits (atB x (2*(j/2))) (atB x (2*(j/2)+1)) j) := by
  apply word_ext (by simp)
  intro j h
  rw [state_size] at h
  unfold state
  rw [word_at h,word_at h]
  simp only [cell,dite_eq_left (show j/2 < n by omega),trits]
  cases atB x (2*(j/2)) <;> simp [bits]

structure Request where
  c : Net
  u : Tense c.n

def pack (c : Net) (x : Word) := c.code ++ (x ++ [true])
def Request.code (q : Request) := pack q.c (state q.u)
def trailer (x : Word) := x.drop (Net.parse x).code.length
def parse (x : Word) : Request :=
  ⟨Net.parse x,trits (Net.parse x).n (trailer x)⟩
def Valid (x : Word) := (Net.parse x).Valid ∧ (parse x).code = x
def RawNet (x : Word) := (Net.parse x).Valid ∧ (Net.parse x).code = x

theorem raw_code {c : Net} (h : c.Valid) : Net.parse c.code = c := by
  simpa using Net.parse_code h []

theorem parse_code {c : Net} (h : c.Valid) (u : Tense c.n) (t : Word) :
    parse ((Request.mk c u).code ++ t) = ⟨c,u⟩ := by
  rw [Request.code,pack,List.append_assoc,List.append_assoc]
  unfold parse trailer
  simp only [Net.parse_code h,List.drop_left]
  rw [Net.parse_code h,trits_state]

theorem parse_exact {c : Net} (h : c.Valid) (u : Tense c.n) :
    parse (Request.mk c u).code = ⟨c,u⟩ := by simpa using parse_code h u []

theorem valid_code {c : Net} (h : c.Valid) (u : Tense c.n) :
    Valid (Request.mk c u).code := by
  refine ⟨?_,by rw [parse_exact h]⟩
  change (parse _).c.Valid
  rw [parse_exact h]
  exact h

theorem prefix_free {p q : Request} (a : p.c.Valid) (b : q.c.Valid) {s t : Word}
    (e : p.code ++ s = q.code ++ t) : p=q ∧ s=t := by
  rcases p with ⟨c,u⟩
  rcases q with ⟨d,v⟩
  have eq := (parse_code a u s).symm.trans ((congrArg parse e).trans (parse_code b v t))
  cases eq
  exact ⟨rfl,List.append_cancel_left e⟩

theorem valid_iff (x : Word) : Valid x ↔ ∃ q : Request, q.c.Valid ∧ q.code=x := by
  refine ⟨fun h => ⟨parse x,h.1,h.2⟩,?_⟩
  rintro ⟨⟨c,u⟩,h,rfl⟩
  exact valid_code h u

def task (q : Request) := TTG.Boolean.Truth q.c.value q.u
def total (x : Word) : Bool := if Valid x then task (parse x) else false

theorem reject_error {x : Word} (h : ¬ ∃ q : Request, q.c.Valid ∧ q.code=x) : total x = false := by
  rw [total,ite_eq_right (mt (valid_iff _).mp h)]

theorem total_exact {c : Net} (h : c.Valid) (u : Tense c.n) :
    total (Request.mk c u).code = TTG.Boolean.Truth c.value u := by
  rw [total,ite_eq_left (valid_code h u),parse_exact h]
  rfl

variable {A : World} {n' : A.I → ℕ} {x : A.I → Word} {c : A.I → Net}

theorem computable_bits {f g : A.I → Bool} (v : Bit A f) (u : Bit A g) (k : Calc A n') :
    Bit A (fun i => bits (f i) (g i) (n' i)) :=
  Bit.ite ((k.mod (.const 2)).eq (.const 0)) v (v.and u)

theorem W.canon (u : W A x) (h : Calc A n') :
    W A (fun i => state (trits (n' i) (x i))) := by
  simp only [Note.canon]
  apply W.form ((Calc.const 2).mul h)
  intro D m j cj _
  have k := (Calc.const 2).mul (cj.div (.const 2))
  exact computable_bits (u.at' m _ k) (u.at' m _ (k.add (.const 1))) cj

theorem N.pack (h : N A c) (u : W A x) : W A (fun i => pack (c i) (x i)) :=
  h.code.cat (u.cat (W.single (.const true)))

theorem W.tail (h : W A x) : W A (fun i => trailer (x i)) := h.drop h.parse.code.len

theorem W.valid (h : W A x) : Test A (fun i => Valid (x i)) :=
  h.parse.valid.and ((h.parse.pack (h.tail.canon h.parse.n)).eq h)

theorem W.net (h : W A x) : Test A (fun i => RawNet (x i)) :=
  h.parse.valid.and (h.parse.code.eq h)

theorem malformed_filter :
    TTG.Poly id (fun x => decide (Valid x)) :=
  ((raw (id : Word → Word)).valid.bit).tm

end Note
