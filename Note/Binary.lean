import Note.Net

/-! Section 6. A definite choice of the framing left open by the note.
Counts are self-delimiting. Every wire index is little-endian binary with
the same zero padding. Decoding is total even on a truncated word. -/
noncomputable section
open scoped Classical
namespace Note

def unary (n : ℕ) : Word := List.replicate n false ++ [true]
def leading (x : Word) : ℕ := last x.length fun k => ∀ i < k, atB x i = false
def rest (x : Word) := x.drop (leading x+1)

theorem last_spec {P : ℕ → Prop} {a b} (le : a ≤ b) (h : P a)
    (top : ∀ i ≤ b, P i → i ≤ a) : last b P = a :=
  Nat.le_antisymm (top _ (Nat.findGreatest_le _) (Nat.findGreatest_spec le h)) (Nat.le_findGreatest le h)

@[simp] theorem unary_len (n : ℕ) : (unary n).length = n+1 := by simp [unary]
@[simp] theorem leading_unary (n : ℕ) (x : Word) : leading (unary n ++ x) = n := by
  apply last_spec (by simp;omega)
  · intro i h
    simp [atB,unary,List.getElem?_append_left,h]
  · intro j _ e
    by_contra! bad
    have f := e n bad
    simp [atB,unary] at f

@[simp] theorem rest_unary (n : ℕ) (x : Word) : rest (unary n ++ x) = x := by
  rw [rest,leading_unary,←unary_len n,List.drop_left]

def encodeFields (w count : ℕ) (f : ℕ → ℕ) :=
  word (w * count) fun i => (f (i/w)).testBit (i%w)

def field (x : Word) (w j : ℕ) :=
  last w fun a => ∀ t < w, a.testBit t = atB x (w*j+t)

theorem field_enc {w count j : ℕ} (f : ℕ → ℕ) (p : 0 < w) (h : j<count)
    (small : f j ≤ w) (tail : Word) :
    field (encodeFields w count f ++ tail) w j = f j := by
  have fetch (i : ℕ) (hi : i<w) :
      atB (encodeFields w count f ++ tail) (w*j+i) = (f j).testBit i := by
    have lim : w*j+i < w*count := by
      have e := Nat.mul_le_mul_left w h
      rw [Nat.mul_succ] at e
      omega
    have l : w*j+i < (encodeFields w count f).length := by simpa [encodeFields] using lim
    have off : (w*j+i)/w=j := by rw [Nat.add_comm,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt hi,zero_add]
    have pos : (w*j+i)%w=i := by rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi]
    unfold atB
    rw [List.getElem?_append_left l]
    exact (word_at (f:=fun t => (f (t/w)).testBit (t%w)) lim).trans (by rw [off,pos])
  apply last_spec small
  · exact fun i hi => (fetch i hi).symm
  · intro k bound eq
    apply le_of_eq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases a : i<w
    · exact (eq i a).trans (fetch i a)
    · have hi := Nat.lt_two_pow_self (n:=i)
      rw [Nat.testBit_lt_two_pow (x:=k) (by omega),Nat.testBit_lt_two_pow (x:=f j) (by omega)]

namespace Net

def width (n m : ℕ) := n+m+5

def fieldAt (c : Net) (j : ℕ) :=
  if j = 3*c.size then c.out else
  let g := c.atG (j/3)
  if j%3 = 0 then g.op else if j%3 = 1 then g.a else g.b

def code (c : Net) : Word := unary c.n ++ (unary c.size ++
  (encodeFields (width c.n c.size) (3*c.size+1) c.fieldAt ++ [true]))

def parse (x : Word) : Net :=
  let n := leading x
  let m := leading (rest x)
  let f := field (rest (rest x)) (width n m)
  ⟨n,m,(fun i => ⟨f (3*i.val), f (3*i.val+1), f (3*i.val+2)⟩),f (3*m)⟩

theorem code_end (c : Net) : ∃ x, c.code = x ++ [true] :=
  ⟨unary c.n ++ unary c.size ++ encodeFields (width c.n c.size) (3*c.size+1) c.fieldAt,
    by simp [code,List.append_assoc]⟩
theorem code_size (c : Net) : 2 ≤ c.code.length ∧ c.n ≤ c.code.length := by
  simp only [code,List.length_append,unary_len];omega

theorem field_small {c : Net} (v : c.Valid) (j : ℕ) (hj : j < 3*c.size+1) :
    c.fieldAt j ≤ width c.n c.size := by
  unfold fieldAt width
  split
  · have := v.1;omega
  next h =>
    have a := v.2 (j/3) (by omega)
    unfold Gate.valid at a
    dsimp only
    split_ifs at a ⊢ <;> omega

theorem parse_code {c : Net} (v : c.Valid) (tail : Word) : parse (c.code ++ tail) = c := by
  have aux (j) (h : j<3*c.size+1) := field_enc c.fieldAt
    (w:=width c.n c.size) (count:=3*c.size+1) (by unfold width;omega) h (field_small v _ h)
    (true::tail)
  have head : (c.code ++ tail) = unary c.n ++ (unary c.size ++
      (encodeFields (width c.n c.size) (3*c.size+1) c.fieldAt ++ true::tail)) := by
    rw [code,List.append_assoc,List.append_assoc,List.append_assoc];rfl
  rw [head]
  apply Net.ext
  · simp only [parse,leading_unary,rest_unary]
  · simp only [parse,leading_unary,rest_unary]
  · intro j hj
    rw [at_lt _ hj]
    simp only [parse,leading_unary,rest_unary] at hj ⊢
    rw [aux (3*j) (by omega),aux (3*j+1) (by omega),aux (3*j+2) (by omega)]
    have eq (k) (h : k<3) : 3*j+k ≠ 3*c.size ∧ (3*j+k)/3 = j ∧ (3*j+k)%3=k := by omega
    obtain ⟨a,b,d⟩ := eq 0 (by decide)
    obtain ⟨e,f,g⟩ := eq 1 (by decide)
    obtain ⟨p,q,r⟩ := eq 2 (by decide)
    simp only [Nat.add_zero] at a b d
    simp [fieldAt,a,b,d,e,f,g,p,q,r]
  · simp only [parse,leading_unary,rest_unary]
    rw [aux _ (by omega)]
    simp [fieldAt]

theorem split {c d : Net} (u : c.Valid) (v : d.Valid) {x y}
    (e : c.code ++ x = d.code ++ y) : c=d ∧ x=y := by
  have a : c=d := by simpa only [parse_code u,parse_code v] using congrArg parse e
  subst d
  exact ⟨rfl,List.append_cancel_left e⟩

end Net
end Note
