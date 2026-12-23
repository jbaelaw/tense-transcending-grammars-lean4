import Note.Binary
import Note.Output

noncomputable section
open scoped Classical
namespace Note

variable {A : World} {x : A.I → Word} {c : A.I → Net} {a b : A.I → ℕ}

theorem Calc.bits (u : Calc A a) (v : Calc A b) :
    Bit A (fun i => (a i).testBit (b i)) := Bit.ofTest (u.bitTest v)

theorem W.unary (h : Calc A a) : W A (fun i => Note.unary (a i)) :=
  (W.repeatBits false h).cat (W.single (.const true))

theorem W.leading (h : W A x) : Calc A (fun i => Note.leading (x i)) := by
  unfold Note.leading
  apply Calc.search h.len
  intro D m j hj _
  apply Test.ball hj
  intro E t k ck _
  exact (h.at' (m.comp t) _ ck).eq (.const false)

theorem W.rest (h : W A x) : W A (fun i => Note.rest (x i)) :=
  h.drop (h.leading.add (.const 1))

theorem W.field (h : W A x) (u : Calc A a) (v : Calc A b) :
    Calc A (fun i => Note.field (x i) (a i) (b i)) := by
  unfold Note.field
  apply Calc.search u
  intro D m j hj _
  apply Test.ball (u.pull m)
  intro E r k ck _
  exact ((hj.pull r).bits ck).eq (h.at' (m.comp r) _ (((u.mul v).pull (m.comp r)).add ck))

theorem W.parse (h : W A x) : N A (fun i => Net.parse (x i)) := by
  let w := (h.leading.add h.rest.leading).add (.const 5)
  refine ⟨h.leading,h.rest.leading,?_, h.rest.rest.field w ((Calc.const 3).mul h.rest.leading)⟩
  intro D m j cj lt
  have num := (Calc.const 3).mul cj
  have r := h.rest.rest.pull m
  have z := w.pull m
  let a := fun i => Net.parse (x (m i))
  have eq (i) : (a i).atG (j i) = (a i).gates ⟨j i,lt i⟩ := Net.at_lt _ _
  refine G.congr (z:=fun i => (a i).gates ⟨j i,lt i⟩) ?_ (fun i => (eq i).symm)
  exact ⟨r.field z num,r.field z (num.add (.const 1)),r.field z (num.add (.const 2))⟩

theorem N.code (h : N A c) : W A (fun i => (c i).code) := by
  unfold Net.code
  refine (W.unary h.n).cat ((W.unary h.size).cat (W.cat ?_ (W.single (Bit.const true))))
  have w := (h.n.add h.size).add (.const 5)
  unfold encodeFields
  apply W.form (w.mul (((Calc.const 3).mul h.size).add (.const 1)))
  intro D m k ck _
  have wf := w.pull m
  have j := ck.div wf
  have z := h.pull m
  have gate := z.get (j.div (.const 3))
  have pos := j.mod (.const 3)
  have entry := Calc.ite (j.eq ((Calc.const 3).mul z.size)) z.out
    (Calc.ite (pos.eq (.const 0)) gate.op (Calc.ite (pos.eq (.const 1)) gate.a gate.b))
  exact entry.bits (ck.mod wf)

theorem N.computer {α : Type} {e : α → Word} {f : α → Net}
    (h : N (input e) f) : Nonempty (NPComplete.CookLevin.TM0ComputableInPolyTime e Net.code f) :=
  producer h.code (fun i => (f i).code_end) (fun i => (f i).code_size.1)

end Note
