import Note.Blocks
import Note.Serialize

noncomputable section
open scoped Classical
namespace Note
variable {A D : World} {p : A.I → Plan}

structure Fast (A : World) (p : A.I → Plan) : Prop where
  inputs : Calc A (fun i => (p i).inputs)
  cols : Calc A (fun i => (p i).cols)
  steps : Calc A (fun i => (p i).steps)
  choices : Calc A (fun i => (p i).choices)
  seed : ∀ {D : World} (m : Map A D) (j : D.I → ℕ), Calc D j →
    G D (fun i => (p (m i)).seed (j i))
  terms : ∀ {D : World} (m : Map A D) (t j k : D.I → ℕ), Calc D t → Calc D j → Calc D k →
    Bit D (fun i => (p (m i)).active (t i) (j i) (k i)) ∧
    Calc D (fun i => (p (m i)).fst (t i) (j i) (k i)) ∧
    Calc D (fun i => (p (m i)).snd (t i) (j i) (k i))

namespace Fast
theorem pull (h : Fast A p) (m : Map A D) : Fast D (fun i => p (m i)) :=
  ⟨h.inputs.pull m,h.cols.pull m,h.steps.pull m,h.choices.pull m,
    fun t => h.seed (m.comp t),fun t => h.terms (m.comp t)⟩

theorem stride (h : Fast A p) : Calc A (fun i => (p i).stride) :=
  ((Calc.const 2).mul h.choices).add (.const 1)

theorem count (h : Fast A p) : Calc A (fun i => (p i).count) :=
  ((h.steps.add (.const 1)).mul h.cols).mul h.stride

variable {t j k : A.I → ℕ}
theorem idx (h : Fast A p) (a : Calc A t) (b : Calc A j) (c : Calc A k) :
    Calc A (fun i => (p i).idx (t i) (j i) (k i)) :=
  (((a.mul h.cols).add b).mul h.stride).add c

theorem ptr (h : Fast A p) (a : Calc A t) (b : Calc A j) :
    Calc A (fun i => (p i).ptr (t i) (j i)) :=
  h.inputs.add (h.idx a b ((Calc.const 2).mul h.choices))

theorem term (h : Fast A p) (a : Calc A t) (b : Calc A j) (c : Calc A k) :
    G A (fun i => (p i).term (t i) (j i) (k i)) := by
  have v := a.sub (.const 1)
  obtain ⟨ok,l,r⟩ := h.terms (Map.id _) _ _ _ v b c
  unfold Plan.term
  refine G.ite (a.eq (.const 0)) (.fixed _) (G.ite ok.test ?_ (.fixed _))
  exact ⟨.const _,h.ptr v l,h.ptr v r⟩

theorem cell (h : Fast A p) (a : Calc A t) (b : Calc A j) (c : Calc A k) :
    G A (fun i => (p i).cell (t i) (j i) (k i)) := by
  unfold Plan.cell
  refine G.ite (c.eq (.const 0))
    (G.ite (a.eq (.const 0)) (h.seed (Map.id _) j b) (.fixed _))
    (G.ite ((c.mod (.const 2)).eq (.const 1)) (h.term a b (c.div (.const 2))) ?_)
  exact ⟨.const _,h.inputs.add (h.idx a b (c.sub (.const 2))),
    h.inputs.add (h.idx a b (c.sub (.const 1)))⟩

theorem net (h : Fast A p) : N A (fun i => (p i).net) := by
  refine ⟨h.inputs,h.count,?_,h.ptr h.steps (.const 0)⟩
  intro D m j c lt
  let f := h.pull m
  have w := c.div f.stride
  have gate := f.cell (w.div f.cols) (w.mod f.cols) (c.mod f.stride)
  apply (G.ite (gate.valid (f.inputs.add c)) gate (.fixed off)).congr
  intro i
  rw [Net.at_lt _ (lt i)]
  rfl

end Fast

theorem Calc.select {k : A.I → ℕ} (c : Calc A k) {n : ℕ}
    {f : A.I → ℕ → ℕ} (len : ∀ i, k i < n) (h : ∀ j, j<n → Calc A (fun i => f i j)) :
    Calc A (fun i => f i (k i)) := by
  induction n generalizing A with
  | zero =>
    exact (Calc.const 0).congr fun i => (Nat.not_lt_zero _ (len i)).elim
  | succ n ih =>
    apply Calc.cases (c.eq (.const n))
    · exact ((h n (by omega)).pull (restrict A (fun i => k i=n))).congr
        (fun i => by change f i.val n = f i.val (k i.val);rw [i.property])
    · let m := restrict A (fun i => ¬ k i=n)
      exact ih (f:=fun i => f (m i)) (c.pull m)
        (fun i => by have a := len (m i); have b : k (m i) ≠ n := i.property;omega)
        (fun j hj => (h j (by omega)).pull m)

theorem Calc.finite {I : Type} [Fintype I] [Nonempty I] {k : A.I → ℕ} (c : Calc A k)
    {f : A.I → I → ℕ} (h : ∀ j, Calc A (fun i => f i j)) :
    Calc A (fun i => f i ((Fintype.equivFin I).symm
      ⟨k i % Fintype.card I,Nat.mod_lt _ Fintype.card_pos⟩)) := by
  let choose (j : ℕ) := (Fintype.equivFin I).symm
    ⟨j % Fintype.card I,Nat.mod_lt _ Fintype.card_pos⟩
  apply (Calc.select (f:=fun i t => f i (choose t)) (n:=Fintype.card I)
    (c.mod (.const _)) (fun _ => Nat.mod_lt _ Fintype.card_pos) (fun t _ => h _)).congr
  intro i
  simp [choose]

end Note
