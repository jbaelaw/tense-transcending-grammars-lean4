import Note.Generator
import Note.PlanCost

noncomputable section
open scoped Classical
open TTG.FO
namespace Note

variable {A : World} {I : Type} [Fintype I] [Nonempty I] {k : A.I → ℕ}
theorem G.finite (c : Calc A k) {f : A.I → I → Gate} (h : ∀ j, G A (fun i => f i j)) :
    G A (fun i => f i (Gen.unrank I (k i))) :=
  ⟨c.finite (f:=fun i j => (f i j).op) (fun j => (h j).op),
   c.finite (f:=fun i j => (f i j).a) (fun j => (h j).a),
   c.finite (f:=fun i j => (f i j).b) (fun j => (h j).b)⟩

theorem Bit.finite (c : Calc A k) {f : A.I → I → Bool} (h : ∀ j, Bit A (fun i => f i j)) :
    Bit A (fun i => f i (Gen.unrank I (k i))) :=
  c.finite (f:=fun i j => if f i j then 1 else 0) (fun j => h j)

theorem Bit.literal {v : A.I → Bool} (h : Bit A v) : G A (fun i => lit (v i)) :=
  G.ite h.test (.fixed _) (.fixed _)

namespace Gen
variable (m : TM) {x : A.I → Word} {n t T j : A.I → ℕ}

theorem init_cost (h : W A x) (count : Calc A n) (pos : Calc A j) (l : Lab m) :
    G A (fun i => start m (x i) (n i) (j i) l) := by
  unfold start
  refine G.ite (Test.const _) ?_ (.fixed off)
  refine G.ite ((Test.const _).and (pos.eq (.const 0)).neg) (.fixed _) ?_
  refine G.ite (pos.lt h.len) (Bit.literal ?_) ?_
  · have b := h.atB' pos
    cases l.2.1 with
    | none => simp;exact Bit.const _
    | some v => simpa using ((Bit.const v).eq b).bit
  · have d := pos.sub h.len
    refine G.ite (d.lt count) ?_ (.fixed _)
    cases l.2.1 with
    | none => exact .fixed _
    | some v =>
      cases v
      · exact ⟨.const _,d,.const _⟩
      · exact ⟨.const _,d,d⟩

theorem shift_cost (p : Calc A j) (l : Lab m) (e : Rule m) :
    Calc A (fun i => (shift m (j i) l e).natAbs) ∧
    Test A (fun i => shift m (j i) l e < 0) := by
  let d := (machine m).move e.1 e.2.1
  let a (i) := (if l.2.2 then 0 else j i) + d.toNat
  let b (i) := (if l.2.2 then j i else 0) + (-d).toNat
  have u : Calc A a := (Calc.ite (Test.const _) (.const 0) p).add (.const _)
  have v : Calc A b := (Calc.ite (Test.const _) p (.const 0)).add (.const _)
  have diff (i) : shift m (j i) l e = (a i:ℤ) - b i := by
    change offset l.2.2 (j i) + d = _
    unfold a b offset
    split_ifs <;> omega
  refine ⟨((u.sub v).add (v.sub u)).congr ?_,(u.lt v).iff ?_⟩
  · intro i;rw [diff];omega
  · intro i;rw [diff];omega

theorem enabled_cost (a : Calc A T) (b : Calc A t) (p : Calc A j) (l : Lab m) (e : Rule m) :
    Bit A (fun i => enabled m (T i) (t i) (j i) l e) := by
  unfold enabled
  refine Bit.ite (b.eq a) (.const _) ?_
  apply Test.bit
  refine Test.and (.const _) ?_
  apply (Test.ite (p.eq (.const 0))
    (Test.const ((machine m).write e.1 e.2.1 e.2.2 = l.2.1)) (Test.const (e.2.2=l.2.1))).iff
  intro i;split <;> rfl

theorem source_cost (a : Calc A T) (b : Calc A t) (p : Calc A j) (l : Lab m) (e : Rule m) :
    Calc A (fun i => source m (T i) (t i) (j i) l e) := by
  unfold source
  refine Calc.ite (b.eq a) (.const _) ?_
  obtain ⟨u,v⟩ := shift_cost m p l e
  apply (u.mul (.const (L m))).add
  apply (Calc.ite v (Calc.const (rank (e.1,e.2.2,true))) (Calc.const (rank (e.1,e.2.2,false)))).congr
  intro i
  by_cases h : shift m (j i) l e < 0 <;> simp [h]

theorem fast (h : W A x) (b : Calc A n) (d : Calc A T) :
    Fast A (fun i => build m (x i) (n i) (T i)) := by
  refine ⟨b,(d.add (.const 1)).mul (.const _),d.add (.const 1),.const _,?_,?_⟩
  · intro D a u pu
    exact G.finite (f:=fun i l => start m (x (a i)) (n (a i)) (dist m (u i)) l) pu
      (init_cost m (h.pull a) (b.pull a) (pu.div (.const _)))
  · intro D a t j k ct cj ck
    have size := d.pull a
    have pos : Calc D (fun i => dist m (j i)) := cj.div (.const _)
    refine ⟨?_,ck.finite (f:=fun _ e => head m e) (fun _ => .const _),?_⟩
    · exact Bit.finite (f:=fun i e => enabled m (T (a i)) (t i) (dist m (j i)) (tag m (j i)) e) ck
        (fun e => Bit.finite (f:=fun i l => enabled m (T (a i)) (t i) (dist m (j i)) l e) cj
          (fun l => enabled_cost m size ct pos l e))
    · exact Calc.finite (f:=fun i e => source m (T (a i)) (t i) (dist m (j i)) (tag m (j i)) e) ck
        (fun e => Calc.finite (f:=fun i l => source m (T (a i)) (t i) (dist m (j i)) l e) cj
          (fun l => source_cost m size ct pos l e))

end Gen
end Note
