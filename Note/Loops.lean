import Note.Build
import Mathlib.Data.Nat.Find

noncomputable section
open scoped Classical
open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin Polynomial
namespace Note

variable {A : World} {p : A.I → Prop} {f n : A.I → ℕ} {g : A.I → Bool}

theorem Calc.cases (t : Test A p)
    (yes : Calc (A.sub p) (fun i => f i.val))
    (no : Calc (A.sub fun i => ¬p i) (fun i => f i.val)) : Calc A f :=
  (branch (f:=f) (g:=f) t yes no).congr (fun _ => by simp)
theorem Bit.cases (t : Test A p)
    (yes : Bit (A.sub p) (fun i => g i.val))
    (no : Bit (A.sub fun i => ¬p i) (fun i => g i.val)) : Bit A g :=
  Calc.cases t yes no
theorem Test.cases {q : A.I → Prop} (t : Test A p)
    (yes : Test (A.sub p) (fun i => q i.val))
    (no : Test (A.sub fun i => ¬p i) (fun i => q i.val)) : Test A q :=
  Calc.cases t yes no

/-- As a Prop, an assertion can be compiled on arbitrary bounded loop indices. -/
def Each (A : World) (n : A.I → ℕ) (P : A.I → ℕ → Prop) :=
  ∀ {D : World} (m : Map A D) (k : D.I → ℕ), Calc D k → (∀ i, k i < n (m i)) →
    Test D (fun i => P (m i) (k i))

theorem Test.bex {P : A.I → ℕ → Prop} (h : Calc A n) (hk : Each A n P) :
    Test A (fun i => ∃ j < n i, P i j) := by
  let v := fun (i : A.I) (k : ℕ) => if ∃ j < k, P i j then 1 else 0
  unfold Test
  refine Calc.congr (f:=fun i => v i (n i)) ?_ (by intro i; unfold v; split_ifs <;> rfl)
  refine Calc.table h ?_ ⟨1,by intro i j _; unfold v; rw [eval_one];split <;> decide⟩
  intro D m k c lt prev
  apply Calc.cases (c.eq (.const 0))
  · apply (Calc.const 0).congr
    rintro ⟨i,e⟩
    change 0 = v (m i) (k i)
    simp [v,e]
  · let E := D.sub (fun i => ¬ k i=0)
    let π : Map D E := restrict D (fun i => ¬ k i=0)
    let j (i : E.I) := k (π i)-1
    have hj : Calc E j := (c.pull π).sub (.const 1)
    have less (i : E.I) : j i < k (π i) := Nat.sub_lt (Nat.pos_of_ne_zero i.property) (by decide)
    have h1 : Test E (fun i => ∃ t < j i, P (m (π i)) t) :=
      Calc.congr (prev π j hj less) (by intro;unfold v;split_ifs <;> rfl)
    have h2 := hk (m.comp π) j hj (fun i => by have a := lt (π i); have := less i; exact Nat.lt_of_lt_of_le this (Nat.le_of_lt_succ a))
    suffices Test E (fun i => ∃ t < k (π i), P (m (π i)) t) from
      Calc.congr this (by intro i;unfold v;by_cases e : ∃ t < k i.val, P (m i.val) t <;> simp [π,restrict,e])
    apply (h1.or h2).iff
    intro i
    change (∃ t < j i, P (m (π i)) t) ∨ P (m (π i)) (j i) ↔ _
    rw [show k (π i) = j i + 1 from (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr i.property)).symm]
    exact Nat.exists_lt_succ_right.symm

theorem Test.ball {P : A.I → ℕ → Prop} (h : Calc A n) (hk : Each A n P) :
    Test A (fun i => ∀ j < n i, P i j) := by
  have a := Test.bex (P:=fun i j => ¬ P i j) h (fun m k c l => (hk m k c l).neg)
  exact a.neg.iff (fun _ => by simp)

def last (k : ℕ) (P : ℕ → Prop) : ℕ :=
  Nat.findGreatest P k

theorem Calc.search {P : A.I → ℕ → Prop} (h : Calc A n)
    (hk : Each A (fun i => n i+1) P) :
    Calc A (fun i => last (n i) (P i)) := by
  obtain ⟨q,b⟩ := h.small
  refine Calc.table (v:=fun i k => last k (P i)) h ?_ ⟨q,fun i k l =>
    (Nat.findGreatest_le _).trans (l.trans (b i))⟩
  intro D m k c le prev
  apply Calc.cases (c.eq (.const 0))
  · apply (Calc.const 0).congr
    rintro ⟨i,e⟩
    change 0 = last (k i) (P (m i))
    simp [last,e]
  · let E := D.sub (fun i => ¬ k i=0)
    let π : Map D E := restrict D (fun i => ¬ k i=0)
    have d := c.pull π
    have u := prev π _ (d.sub (.const 1)) (fun i =>
      Nat.sub_lt (Nat.pos_of_ne_zero i.property) (by decide))
    apply (Calc.ite ((hk m k c le).pull π) d u).congr
    intro i
    change (if P (m (π i)) (k (π i)) then k (π i) else last (k (π i)-1) (P (m (π i)))) =
      last (k (π i)) (P (m (π i)))
    have e : k (π i) ≠ 0 := i.property
    generalize k (π i) = z at *
    cases z
    · contradiction
    · simp [last,Nat.findGreatest]

theorem Calc.find {P : A.I → ℕ → Prop} (h : Calc A n)
    (hk : Each A (fun i => n i+1) P) (le : ∀ i, f i ≤ n i)
    (yes : ∀ i, P i (f i)) (unique : ∀ i j, j ≤ n i → P i j → j ≤ f i) :
    Calc A f := by
  apply (h.search hk).congr
  intro i
  unfold last
  exact le_antisymm (unique i _ (Nat.findGreatest_le _)
    (Nat.findGreatest_spec (le i) (yes i))) (Nat.le_findGreatest (le i) (yes i))

theorem Calc.div {g : A.I → ℕ} (a : Calc A f) (b : Calc A g) : Calc A (fun i => f i / g i) := by
  apply Calc.find (P:=fun i k => k ≤ f i / g i) a
  · intro D m j c _
    have e := b.pull m
    have h := a.pull m
    apply (((e.eq (.const 0)).and (c.eq (.const 0))).or
      (((Calc.const 0).lt e).and ((c.mul e).le h))).iff
    intro i
    by_cases y : g (m i) = 0
    · simp [y]
    · simp [y,Nat.pos_of_ne_zero y,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero y)]
  · exact fun _ => Nat.div_le_self _ _
  · exact fun _ => le_rfl
  · exact fun _ _ _ e => e

theorem Calc.mod {g : A.I → ℕ} (a : Calc A f) (b : Calc A g) : Calc A (fun i => f i % g i) :=
  (a.sub (b.mul (a.div b))).congr (fun i => by have := Nat.mod_add_div (f i) (g i);omega)

theorem Calc.iter {v : A.I → ℕ → ℕ} (h : Calc A n)
    (zero : Calc A (fun i => v i 0)) (b : Small A f) (lim : ∀ i k, k ≤ n i → v i k ≤ f i)
    (next : ∀ {D : World} (m : Map A D) (k : D.I → ℕ), Calc D k → (∀ i, k i < n (m i)) →
        Calc D (fun i => v (m i) (k i)) → Calc D (fun i => v (m i) (k i + 1))) :
    Calc A (fun i => v i (n i)) := by
  obtain ⟨q,l⟩ := b
  refine h.table (v:=v) ?_ ⟨q,fun i k a => (lim i k a).trans (l i)⟩
  intro D m k c hk prev
  apply Calc.cases (c.eq (.const 0))
  · exact ((zero.pull m).pull (restrict D (fun i => k i = 0))).congr
      (fun i => by rw [i.property];rfl)
  · let E := D.sub (fun i => ¬ k i=0)
    let π : Map D E := restrict D (fun i => ¬ k i=0)
    let j (i : E.I) := k (π i)-1
    have hj : Calc E j := (c.pull π).sub (.const 1)
    have less (i : E.I) : j i < k (π i) := Nat.sub_lt (Nat.pos_of_ne_zero i.property) (by decide)
    have old := prev π j hj less
    have bound (i : E.I) : j i < n (m (π i)) := (less _).trans_le (Nat.le_of_lt_succ (hk _))
    apply (next (m.comp π) j hj bound old).congr
    intro i
    have eq : j i+1=k (π i) := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr i.property)
    rw [eq]; rfl

theorem Calc.bitTest (a : Calc A f) (b : Calc A n) :
    Test A (fun i => (f i).testBit (n i) = true) := by
  let v := fun (i : A.I) (k : ℕ) => f i / (2^k)
  have c := b.iter (v:=v) (by simpa [v] using a) a.small
    (fun _ _ _ => Nat.div_le_self _ _) (fun m k _ _ old => by
      apply (old.div (.const 2)).congr
      intro i
      simp only [v,Nat.div_div_eq_div_mul,pow_succ])
  apply ((c.mod (.const 2)).eq (.const 1)).iff
  intro i
  simp [v,Nat.testBit_eq_decide_div_mod_eq]

end Note
