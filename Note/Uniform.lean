import Note.Correct
import Note.Format
import Note.GenCost

/-! From evaluation on words to a producer whose machine output is a
self-delimiting list of binary gates. -/
noncomputable section
open scoped Classical
open TTG.FO NPComplete.CookLevin Polynomial
namespace Note

theorem W.call {A : World} {f : Word → Bool} {x : A.I → Word}
    (v : W A x) (h : TTG.Poly id f) : Bit A (fun i => f (x i)) := by
  obtain ⟨m⟩ := h
  let M := m.toTM0ComputableAux
  have fast := (Gen.fast M v (.const 0) (Calc.poly m.time v.len)).net
  apply (fast.eval W.nil).congr
  intro i
  exact Gen.result M (x i) [] _ (by rw [List.append_nil]; exact m.outputsFun (x i))

theorem W.grammar {A : World} {x : A.I → Word} (v : W A x) (g : TTG.Grammar) :
    Bit A (fun i => g.run (x i)) := v.call g.fast

def fstBits (x : Word) := x.flatMap fun b => [true,b]

theorem pair_len (x : Word) : (fstBits x).length = 2*x.length := by
  simp [fstBits,List.length_flatMap];omega

theorem pair_get (x : Word) (j : ℕ) (h : j<x.length) :
    atB (fstBits x) (2*j) = true ∧ atB (fstBits x) (2*j+1) = atB x j := by
  induction x generalizing j with
  | nil => simp at h
  | cons b x ih =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at h
      rw [Nat.mul_succ]
      simpa only [atB,fstBits,List.flatMap_cons,List.cons_append,List.nil_append,
         List.getElem?_cons_succ] using ih j h

theorem W.pair {A : World} {x y : A.I → Word} (u : W A x) (v : W A y) :
    W A (fun i => pairBits (x i) (y i)) := by
  have a : W A (fun i => fstBits (x i)) := by
    apply W.make (((Calc.const 2).mul u.len).congr (fun _ => (pair_len _).symm))
    intro D m j c hj
    apply (Bit.ite ((c.mod (.const 2)).eq (.const 0)) (Bit.const true)
      (u.at' m _ (c.div (.const 2)))).congr
    intro i
    have e := hj i
    rw [pair_len] at e
    have p := pair_get (x (m i)) (j i / 2) (by omega)
    split
    next k => exact p.1.symm.trans (congrArg _ (show 2*(j i/2)=j i by omega))
    next k => exact p.2.symm.trans (congrArg _ (show 2*(j i/2)+1=j i by omega))
  exact (a.cat (W.single (.const false))).cat v

def pairSize (x : Word) := last x.length (fun k => ∀ j<k, atB x (2*j) = true)
def firstWord (x : Word) := word (pairSize x) (fun j => atB x (2*j+1))
def secondWord (x : Word) := x.drop (2*pairSize x+1)

theorem pair_undo (x y : Word) : firstWord (pairBits x y) = x ∧ secondWord (pairBits x y) = y := by
  have a (j) (lt : j<x.length) :
      atB (pairBits x y) (2*j)=true ∧ atB (pairBits x y) (2*j+1)=atB x j := by
    have get (k) (h : k < (fstBits x).length) : atB (pairBits x y) k = atB (fstBits x) k := by
      change atB (fstBits x ++ [false] ++ y) k = _
      simp only [atB,List.append_assoc,List.getElem?_append_left h]
    rw [get _ (by rw [pair_len];omega),get _ (by rw [pair_len];omega)]
    exact pair_get x _ lt
  have len : pairSize (pairBits x y) = x.length := by
    refine last_spec (by rw [pairBits_length];omega) (fun j h => (a _ h).1) ?_
    intro i _ all
    by_contra! lt
    have e := all x.length lt
    change atB (fstBits x ++ [false] ++ y) (2*x.length) = true at e
    rw [← pair_len x] at e
    simp [atB,List.append_assoc] at e
  rw [firstWord,secondWord,len]
  constructor
  · apply word_ext (by simp)
    intro i hi
    rw [word_len] at hi
    rw [word_at hi,(a i hi).2]
  · change (fstBits x ++ [false] ++ y).drop _ = _
    rw [show 2*x.length+1 = (fstBits x ++ [false]).length by simp [pair_len],List.drop_left]

variable {A : World} {x : A.I → Word}
theorem W.pairSize (h : W A x) : Calc A (fun i => Note.pairSize (x i)) := by
  unfold Note.pairSize
  apply h.len.search
  intro D m j c _
  apply Test.ball c
  intro E p k ck _
  exact (h.at' (m.comp p) _ ((Calc.const 2).mul ck)).test

theorem W.first (h : W A x) : W A (fun i => firstWord (x i)) := by
  unfold firstWord
  apply W.form h.pairSize
  intro D m j c _
  exact h.at' m _ (((Calc.const 2).mul c).add (.const 1))

theorem W.second (h : W A x) : W A (fun i => secondWord (x i)) :=
  h.drop (((Calc.const 2).mul h.pairSize).add (.const 1))

def Computes (e : Word → ℕ) := Calc (input (id : Word → Word)) e

def Printed (c : Word → Net) :=
  Nonempty (TM0ComputableInPolyTime (id : Word → Word) Net.code c)

theorem print_unroll {V : WordRule.Verifier} {length : Word → ℕ} (v : WordRule.Efficient V)
    (p : Computes length) :
    ∃ C : Word → Net, Printed C ∧ N (input (id : Word → Word)) C ∧
      ∀ x, (C x).Valid ∧ (C x).n = length x ∧
        ∀ w : Word, w.length = length x → (C x).eval w = V x w := by
  obtain ⟨m⟩ := v
  let M := m.toTM0ComputableAux
  let pre (x : Word) := pairBits x []
  let T (x : Word) := m.time.eval ((pre x).length + length x)
  let C := fun x => Gen.generate M (pre x) (length x) (T x)
  have hp : W (input (id : Word → Word)) pre := (raw id).pair W.nil
  have n : N (input (id : Word → Word)) C :=
    (Gen.fast M hp p (Calc.poly m.time (hp.len.add p))).net
  refine ⟨C,n.computer,n,fun x => ⟨Gen.generated_valid _ _ _ _,rfl,?_⟩⟩
  intro w hw
  change (Gen.generate M (pre x) (length x) (T x)).eval w = _
  rw [←hw]
  apply Gen.result
  have e : pre x ++ w = pairBits x w := by simp [pre,pairBits]
  rw [e]
  have h : T x = m.time.eval (pairBits x w).length := by
    rw [←e,List.length_append,hw]
  rw [h]
  exact m.outputsFun (x,w)

/-- Research note, lemma circuit-unroll, including the polynomial time of
printing the gate list for x alone. -/
theorem circuit_unroll (V : WordRule.Verifier) (p : Polynomial ℕ) (h : WordRule.Efficient V) :
    ∃ C : Word → Net, Nonempty (TM0ComputableInPolyTime id Net.code C) ∧
      ∀ x, (C x).Valid ∧ (C x).n = p.eval x.length ∧
        ∀ w : Word, w.length = p.eval x.length → (C x).eval w = V x w := by
  obtain ⟨c,t,_,s⟩ := print_unroll (length:=fun x => p.eval x.length) h
    (Calc.poly p (Calc.size (input id)))
  exact ⟨c,t,s⟩

end Note
