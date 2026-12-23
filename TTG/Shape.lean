import TTG.Address
import NPComplete.CookLevin.Classes
import Mathlib.Tactic.Linarith

/-! Finite word expressions for the successive inputs of a single machine.
No bit of a future answer is read. A missing proof of a bit is never
interpreted as a proof that its value is false. -/
namespace TTG.FO
open NPComplete.CookLevin

inductive Shape where
  | raw
  | plane (mask : Bool)
  | past
  | ones
  | bit (b : Bool)
  | cat (s t : Shape)
  | twice (s : Shape)

namespace Shape

def stretch (v : Word) := v.flatMap fun b => [true,b]

def eval (x w : Word) : Shape → Word
  | .raw => x
  | .plane m => List.ofFn fun i : Fin x.length => (w[i.val]?).elim false (fun b => m || b)
  | .past => w
  | .ones => List.replicate w.length true
  | .bit b => [b]
  | .cat s t => eval x w s ++ eval x w t
  | .twice s => stretch (eval x w s)

def pair (s t : Shape) := cat (cat (.twice s) (.bit false)) t

theorem eval_pair (x w : Word) (s t : Shape) :
    eval x w (pair s t) = pairBits (eval x w s) (eval x w t) := rfl

theorem length_stretch (v : Word) : (stretch v).length = v.length+v.length := by
  induction v with
  | nil => rfl
  | cons a w ih =>
    change (true :: a :: stretch w).length = _
    simp only [List.length_cons]; omega

def factor : Shape → ℕ
  | .raw | .plane _ | .past | .ones | .bit _ => 1
  | .cat s t => s.factor + t.factor
  | .twice s => s.factor + s.factor

theorem length_bound (x w : Word) (h : w.length ≤ x.length) (s : Shape) :
    (eval x w s).length ≤ s.factor * (x.length+2) := by
  induction s with
  | raw | bit | plane => simp [eval,factor]
  | past | ones => simp [eval,factor]; omega
  | cat s t hs ht => simp only [eval,List.length_append,factor,add_mul]; omega
  | twice s hs => simp only [eval,length_stretch,factor,add_mul]; omega

def Outputs (B : ℕ) (P : ℕ → Prop) := ∃ i < B, P i

structure Store where
  B : ℕ
  sum : ℕ → ℕ → ℕ → Prop
  past : ℕ → Bool → Prop

namespace Store

variable (D : Store)
def lt (i j : ℕ) := Outputs D.B fun k => Outputs D.B fun t => k+1 = t ∧ D.sum i t j
def le (i j : ℕ) := Outputs D.B fun k => D.sum i k j

structure Sound (w : Word) : Prop where
  add : ∀ i j k, D.sum i j k → i+j=k
  bit : ∀ i b, i < w.length → D.past i b → w[i]? = some b

structure Complete (w : Word) : Prop where
  add : ∀ i j, i+j < D.B → D.sum i j (i+j)
  bit : ∀ i b, w[i]? = some b → D.past i b

variable {D} {w : Word} {i j : ℕ}

theorem Sound.lt (s : D.Sound w) (e : D.lt i j) : i < j := by
  obtain ⟨k,_,t,_,p,a⟩ := e
  have := s.add _ _ _ a
  omega
theorem Sound.le (s : D.Sound w) (e : D.le i j) : i ≤ j := by
  obtain ⟨k,_,a⟩ := e
  have := s.add _ _ _ a
  omega
theorem Complete.lt (c : D.Complete w) (lt : i < j) (bound : j < D.B) : D.lt i j := by
  refine ⟨j-i-1,by omega,j-i,by omega,by omega,?_⟩
  simpa [Nat.add_sub_of_le lt.le] using c.add i (j-i) (by omega)
theorem Complete.le (c : D.Complete w) (le : i ≤ j) (bound : j < D.B) : D.le i j := by
  refine ⟨j-i,by omega,?_⟩
  simpa [Nat.add_sub_of_le le] using c.add i (j-i) (by omega)
end Store

variable (D : Store) (x : Word) (k : ℕ)

def length : Shape → ℕ → Prop
  | .raw, n | .plane _, n => x.length = n
  | .past, n | .ones, n => k = n
  | .bit _, n => n = 1
  | .cat s t, n => Outputs D.B fun i => Outputs D.B fun j =>
      length s i ∧ length t j ∧ D.sum i j n
  | .twice s, n => Outputs D.B fun i => length s i ∧ D.sum i i n

def cell : Shape → ℕ → Option Bool → Prop
  | .raw, i, a => x[i]? = a
  | .plane m, i, a =>
      (x[i]? = none ∧ a = none) ∨
      ((∃ b, x[i]? = some b) ∧ ((D.lt i k ∧ ∃ b, a = some (m || b) ∧ D.past i b) ∨
        (D.le k i ∧ a = some false)))
  | .past, i, a => (D.lt i k ∧ ∃ b, a = some b ∧ D.past i b) ∨ (D.le k i ∧ a = none)
  | .ones, i, a => (D.lt i k ∧ a = some true) ∨ (D.le k i ∧ a = none)
  | .bit b, i, a => (i = 0 ∧ a = some b) ∨ (i ≠ 0 ∧ a = none)
  | .cat s t, i, a => (a ≠ none ∧ cell s i a) ∨
      (Outputs D.B fun m => Outputs D.B fun j => length D x k s m ∧ D.sum m j i ∧ cell t j a)
  | .twice s, i, a => Outputs D.B fun j => Outputs D.B fun u =>
      D.sum j j u ∧ ((u=i ∧ ∃ b, cell s j b ∧ b.map (fun _ => true) = a) ∨
        (u+1=i ∧ cell s j a))

variable {D x k} {w : Word}

theorem len_sound (s : D.Sound w) (f : Shape) {i : ℕ} (e : f.length D x w.length i) :
    (eval x w f).length = i := by
  induction f generalizing i with
  | raw | past | ones | bit | plane => simp_all [length,eval]
  | cat p q hp hq =>
    rw [length] at e
    obtain ⟨m,_,n,_,h,g,u⟩ := e
    rw [eval,List.length_append,hp h,hq g,s.add _ _ _ u]
  | twice p hp =>
    rw [length] at e
    obtain ⟨m,_,h,u⟩ := e
    rw [eval,length_stretch,hp h,s.add _ _ _ u]

theorem len_complete (c : D.Complete w) (f : Shape) (b : (eval x w f).length < D.B) :
    f.length D x w.length (eval x w f).length := by
  induction f with
  | raw | past | ones | bit | plane => simp [length,eval]
  | cat p q hp hq =>
    rw [eval,List.length_append] at b ⊢
    rw [length]
    exact ⟨_,by omega,_,by omega,hp (by omega),hq (by omega),c.add _ _ b⟩
  | twice p hp =>
    rw [eval,length_stretch] at b ⊢
    rw [length]
    exact ⟨_,by omega,hp (by omega),c.add _ _ b⟩

theorem lookup (v : Word) (j : ℕ) :
    (stretch v)[j+j]? = v[j]?.map (fun _ => true) ∧
    (stretch v)[j+j+1]? = v[j]? := by
  induction v generalizing j with
  | nil => simp [stretch]
  | cons b v ih =>
    change (true::b::stretch v)[j+j]? = _ ∧ (true::b::stretch v)[j+j+1]? = _
    cases j with
    | zero => simp
    | succ j =>
      rw [show j.succ+j.succ = j+j+1+1 by omega]
      simpa only [List.getElem?_cons_succ] using ih j

theorem cell_sound (s : D.Sound w) (f : Shape) {i : ℕ} {a : Option Bool}
    (e : f.cell D x w.length i a) : (eval x w f)[i]? = a := by
  induction f generalizing i a with
  | raw => exact e
  | plane m =>
    rw [cell] at e
    rw [eval]
    rcases e with ⟨endx,rfl⟩|⟨⟨b,hb⟩,vals⟩
    · exact List.getElem?_eq_none (by simpa using List.getElem?_eq_none_iff.mp endx)
    have lt := (List.getElem?_eq_some_iff.mp hb).choose
    rw [List.getElem?_eq_getElem (by simp [lt]),List.getElem_ofFn]
    rcases vals with ⟨h,c,rfl,hc⟩|⟨h,rfl⟩
    · simp [s.bit _ _ (s.lt h) hc]
    · simp [List.getElem?_eq_none (s.le h)]
  | past =>
    rw [cell] at e
    rcases e with ⟨lt,b,rfl,mem⟩|⟨le,rfl⟩
    · exact s.bit i b (s.lt lt) mem
    · exact List.getElem?_eq_none (s.le le)
  | ones =>
    rw [cell] at e
    rcases e with ⟨lt,rfl⟩|⟨le,rfl⟩
    · simp [eval,s.lt lt]
    · exact List.getElem?_eq_none (by simpa [eval] using s.le le)
  | bit b =>
    rw [cell] at e
    rcases e with ⟨rfl,rfl⟩|⟨ne,rfl⟩
    · rfl
    · exact List.getElem?_eq_none (by simp [eval]; omega)
  | cat p q hp hq =>
    rw [cell] at e
    rw [eval]
    rcases e with ⟨ne,g⟩|⟨m,_,j,_,len,add,h⟩
    · have lt : i < (eval x w p).length := by
        by_contra! le
        exact ne ((hp g).symm.trans (List.getElem?_eq_none le))
      rw [List.getElem?_append_left lt,hp g]
    · have u := len_sound s p len
      have v := s.add _ _ _ add
      rw [List.getElem?_append_right (by omega),show i - (eval x w p).length = j by omega,hq h]
  | twice p hp =>
    rw [cell] at e
    obtain ⟨j,_,u,_,add,z⟩ := e
    have g := s.add _ _ _ add
    subst u
    rw [eval]
    rcases z with ⟨rfl,b,h,rfl⟩|⟨rfl,h⟩
    · rw [(lookup _ _).1,hp h]
    · rw [(lookup _ _).2,hp h]

theorem cell_complete (c : D.Complete w) (hw : w.length < D.B) (f : Shape)
    (b : (eval x w f).length < D.B) {i : ℕ} (hi : i < D.B) :
    f.cell D x w.length i ((eval x w f)[i]?) := by
  induction f generalizing i with
  | raw => exact rfl
  | plane m =>
    rw [cell,eval]
    rcases lt_or_ge i x.length with lt|le
    · rw [List.getElem?_eq_getElem (l:=List.ofFn (fun j : Fin x.length => (w[j.val]?).elim false (fun b => m || b))) (i:=i) (by simp [lt]),List.getElem_ofFn]
      refine .inr ⟨⟨_,List.getElem?_eq_getElem lt⟩,?_⟩
      rcases lt_or_ge i w.length with h|h
      · exact .inl ⟨c.lt h hw,_,by simp [h],c.bit _ _ (List.getElem?_eq_getElem h)⟩
      · exact .inr ⟨c.le h hi,by simp [List.getElem?_eq_none h]⟩
    · exact .inl ⟨List.getElem?_eq_none le,List.getElem?_eq_none (by simpa using le)⟩
  | past =>
    rw [cell,eval]
    rcases lt_or_ge i w.length with h|h
    · have e := List.getElem?_eq_getElem h
      exact .inl ⟨c.lt h hw,_,e,c.bit i _ e⟩
    · exact .inr ⟨c.le h hi,List.getElem?_eq_none h⟩
  | ones =>
    rw [cell,eval]
    rcases lt_or_ge i w.length with h|h
    · exact .inl ⟨c.lt h hw,by simp [h]⟩
    · exact .inr ⟨c.le h hi,List.getElem?_eq_none (by simpa using h)⟩
  | bit v =>
    rw [cell,eval]
    by_cases h : i=0
    · exact .inl ⟨h,by simp [h]⟩
    · exact .inr ⟨h,List.getElem?_eq_none (by simp; omega)⟩
  | cat p q hp hq =>
    rw [eval,List.length_append] at b
    rw [cell,eval]
    rcases lt_or_ge i (eval x w p).length with h|h
    · rw [List.getElem?_append_left h]
      exact .inl ⟨by simp [h],hp (by omega) hi⟩
    · rw [List.getElem?_append_right h]
      obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le h
      subst i
      rw [Nat.add_sub_cancel_left]
      exact .inr ⟨_,by omega,j,by omega,len_complete c p (by omega),c.add _ _ hi,
        hq (by omega) (by omega)⟩
  | twice p hp =>
    rw [eval,length_stretch] at b
    rw [eval,cell]
    let j := i / 2
    have eq : j+j=i ∨ j+j+1=i := by unfold j; omega
    have bj : j+j < D.B := by omega
    refine ⟨j,by omega,j+j,bj,c.add _ _ bj,?_⟩
    rcases eq with e|e
    · rw [←e,(lookup _ _).1]
      exact Or.inl ⟨rfl,_,hp (by omega) (by omega),rfl⟩
    · rw [←e,(lookup _ _).2]
      exact Or.inr ⟨rfl,hp (by omega) (by omega)⟩

end Shape
end TTG.FO
