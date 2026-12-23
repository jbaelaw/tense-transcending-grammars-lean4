import Note.Words
import TTG.Semantics

/-! The syntax of the manuscript. A gate at offset i produces wire n+i.
Instructions 0 through 4 mean zero, one, negation, conjunction and disjunction.
Unused fields must be zero. There is no embedded truth table or second query. -/
noncomputable section
open scoped Classical
namespace Note

structure Gate where
  op : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

def Gate.valid (g : Gate) (k : ℕ) :=
  g.op < 5 ∧ (if g.op < 2 then g.a = 0 else g.a < k) ∧
    (if g.op < 3 then g.b = 0 else g.b < k)

def Gate.run (g : Gate) (x y : Bool) : Bool :=
  if g.op = 0 then false else if g.op = 1 then true else
  if g.op = 2 then !x else if g.op = 3 then x && y else x || y

structure Net where
  n : ℕ
  size : ℕ
  gates : Fin size → Gate
  out : ℕ

namespace Net
def atG (c : Net) (i : ℕ) := if h : i < c.size then c.gates ⟨i,h⟩ else ⟨0,0,0⟩
@[simp] theorem at_lt (c : Net) {i} (h : i < c.size) : c.atG i = c.gates ⟨i,h⟩ := by
  simp [atG,h]

def Valid (c : Net) :=
  c.out < c.n+c.size ∧ ∀ i < c.size, (c.atG i).valid (c.n+i)

def wire (c : Net) (w : ℕ → Bool) (k : ℕ) : Bool :=
  if k < c.n then w k else
    let g := c.atG (k-c.n)
    g.run (if _h : g.a < k then c.wire w g.a else false)
          (if _h : g.b < k then c.wire w g.b else false)
termination_by k

theorem gate_spec (c : Net) (w : ℕ → Bool) (j : ℕ) :
    c.wire w (c.n+j) =
    let g := c.atG j
    g.run (if g.a < c.n+j then c.wire w g.a else false)
      (if g.b < c.n+j then c.wire w g.b else false) := by
  rw [wire]
  simp only [Nat.not_lt.mpr (Nat.le_add_right _ _),ite_false,Nat.add_sub_cancel_left]
  split_ifs <;> rfl

theorem input_spec (c : Net) (w : ℕ → Bool) {i} (h : i < c.n) : c.wire w i = w i := by
  rw [wire,ite_eq_left h]

def eval (c : Net) (w : Word) := c.wire (atB w) c.out

def value (c : Net) (a : EtaVoyage.Assignment c.n) : Bool := c.eval (List.ofFn a)

theorem ext {c d : Net} (n : c.n=d.n) (m : c.size=d.size)
    (g : ∀ j < c.size, c.atG j = d.atG j) (o : c.out=d.out) : c=d := by
  cases c;cases d
  simp only at n m o
  subst_vars
  congr 1
  funext j
  simpa [j.isLt] using g j j.isLt

end Net

structure G (A : World) (z : A.I → Gate) : Prop where
  op : Calc A (fun i => (z i).op)
  a : Calc A (fun i => (z i).a)
  b : Calc A (fun i => (z i).b)

structure N (A : World) (c : A.I → Net) : Prop where
  n : Calc A (fun i => (c i).n)
  size : Calc A (fun i => (c i).size)
  gate : ∀ {D} (m : Map A D) (j : D.I → ℕ), Calc D j → (∀ i, j i < (c (m i)).size) →
    G D (fun i => (c (m i)).atG (j i))
  out : Calc A (fun i => (c i).out)

variable {A D : World} {z : A.I → Gate} {c : A.I → Net}
theorem G.pull (h : G A z) (m : Map A D) : G D (fun i => z (m i)) :=
  ⟨h.op.pull m,h.a.pull m,h.b.pull m⟩
theorem G.congr {y} (h : G A z) (e : ∀ i, z i=y i) : G A y := funext e ▸ h
theorem G.fixed (z : Gate) : G A (fun _ => z) := ⟨.const _,.const _,.const _⟩
theorem G.cases {p} (h : Test A p)
    (a : G (A.sub p) (fun i => z i.val)) (b : G (A.sub fun i => ¬p i) (fun i => z i.val)) :
    G A z := ⟨Calc.cases h a.op b.op,Calc.cases h a.a b.a,Calc.cases h a.b b.b⟩
theorem G.ite {p} [DecidablePred p] {y : A.I → Gate} (h : Test A p) (a : G A z) (b : G A y) :
    G A (fun i => if p i then z i else y i) := by
  constructor
  · exact (Calc.ite h a.op b.op).congr (by intro;split <;> rfl)
  · exact (Calc.ite h a.a b.a).congr (by intro;split <;> rfl)
  · exact (Calc.ite h a.b b.b).congr (by intro;split <;> rfl)
theorem G.valid {k} (h : G A z) (hc : Calc A k) :
    Test A (fun i => (z i).valid (k i)) :=
  (h.op.lt (.const 5)).and ((Test.ite (h.op.lt (.const 2)) (h.a.eq (.const 0)) (h.a.lt hc)).and
     (Test.ite (h.op.lt (.const 3)) (h.b.eq (.const 0)) (h.b.lt hc)))
theorem G.run {u v} (h : G A z) (a : Bit A u) (b : Bit A v) :
    Bit A (fun i => (z i).run (u i) (v i)) :=
  Bit.ite (h.op.eq (.const 0)) (.const false)
    (Bit.ite (h.op.eq (.const 1)) (.const true)
      (Bit.ite (h.op.eq (.const 2)) a.not (Bit.ite (h.op.eq (.const 3)) (a.and b) (a.or b))))

theorem N.pull (h : N A c) (m : Map A D) : N D (fun i => c (m i)) :=
  ⟨h.n.pull m,h.size.pull m,fun l => h.gate (m.comp l),h.out.pull m⟩
theorem N.valid (h : N A c) : Test A (fun i => (c i).Valid) := by
  apply (h.out.lt (h.n.add h.size)).and
  apply Test.ball h.size
  intro D m j hj l
  exact (h.gate m j hj l).valid ((h.n.pull m).add hj)

theorem N.get (h : N A c) {j} (hj : Calc A j) : G A (fun i => (c i).atG (j i)) := by
  apply G.cases (hj.lt h.size)
  · let f := restrict A (fun i => j i < (c i).size)
    exact h.gate f _ (hj.pull f) (fun i => i.property)
  · apply (G.fixed ⟨0,0,0⟩).congr
    rintro ⟨i,e⟩
    change _ = (c i).atG (j i)
    simp [Net.atG,e]

theorem N.eval (h : N A c) {w : A.I → Word} (a : W A w) :
    Bit A (fun i => (c i).eval (w i)) := by
  let v (i : A.I) (j : ℕ) := if (c i).wire (atB (w i)) j then 1 else 0
  refine Calc.table (v:=v) h.out ?_ ⟨1,by intros;unfold v;rw [Polynomial.eval_one];split <;> decide⟩
  intro D m k ck _ prev
  have l := h.n.pull m
  have r := (h.pull m).get (ck.sub l)
  have source (j) (cj : Calc D j) : Bit D (fun i =>
      if j i < k i then (c (m i)).wire (atB (w (m i))) (j i) else false) := by
    apply Bit.cases (cj.lt ck)
    · let π := restrict D (fun i => j i < k i)
      have old : Bit (D.sub (fun i => j i < k i)) (fun i =>
          (c (m i.val)).wire (atB (w (m i.val))) (j i.val)) :=
        prev π _ (cj.pull π) (fun i => i.property)
      exact old.congr (fun i => (ite_eq_left i.property).symm)
    · exact (Bit.const false).congr (fun i => (ite_eq_right i.property).symm)
  have step := r.run (source _ r.a) (source _ r.b)
  have all := Bit.ite (ck.lt l) (a.at' m _ ck) step
  apply Calc.congr all
  intro i
  unfold v
  rw [Net.wire]
  dsimp only
  split_ifs <;> simp_all only

end Note
