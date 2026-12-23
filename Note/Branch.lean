import Note.Operators

noncomputable section
open scoped Classical
open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin
open Polynomial
namespace Note

variable {A D : World} {p q : A.I → Prop} {f g : A.I → ℕ}

theorem Test.pull (h : Test A p) (m : Map A D) : Test D (fun i => p (m i)) := m.lift h
theorem Bit.pull {f : A.I → Bool} (h : Bit A f) (m : Map A D) : Bit D (fun i => f (m i)) := m.lift h
theorem Calc.pull (h : Calc A f) (m : Map A D) : Calc D (fun i => f (m i)) := m.lift h
theorem Bit.ofTest {f : A.I → Bool} (h : Test A (fun i => f i = true)) : Bit A f :=
  Calc.congr h (fun i => by split_ifs <;> rfl)
theorem Bit.and {f g : A.I → Bool} (hf : Bit A f) (hg : Bit A g) :
    Bit A (fun i => f i && g i) := ofTest ((hf.test.and hg.test).iff (fun _ => by simp))
theorem Bit.or {f g : A.I → Bool} (hf : Bit A f) (hg : Bit A g) :
    Bit A (fun i => f i || g i) := ofTest ((hf.test.or hg.test).iff (fun _ => by simp))
theorem Bit.eq {f g : A.I → Bool} (hf : Bit A f) (hg : Bit A g) :
    Test A (fun i => f i = g i) := (Calc.eq hf hg).iff (fun i => by cases f i <;> cases g i <;> simp)
theorem Test.equiv (h : Test A p) (k : Test A q) : Test A (fun i => p i ↔ q i) :=
  ((h.and k).or (h.neg.and k.neg)).iff (by intro;tauto)
theorem Test.imp (h : Test A p) (k : Test A q) : Test A (fun i => p i → q i) :=
  (h.neg.or k).iff (by intro;tauto)

theorem Calc.guard (h : Test A p) (k : Calc (A.sub p) (fun i => f i.val)) :
    Calc A (fun i => if p i then f i else 0) := by
  obtain ⟨v,hv⟩ := k.small
  refine ⟨⟨v,fun i => ?_⟩,?_⟩
  · dsimp only
    by_cases a : p i
    · rw [ite_eq_left a];exact hv ⟨i,a⟩
    · rw [ite_eq_right a];exact Nat.zero_le _
  intro r hr
  obtain ⟨u,c,s,hu⟩ := Calc.emit h r hr
  obtain ⟨t,w,d,ht⟩ := k.emit r hr
  refine ⟨.seq u (.forN (get r) t),c+w+r+cost r,⟨s,d⟩,?_⟩
  intro i σ ok B b
  simp only [eval_add] at b
  have a := hu i σ ok B (by omega)
  have l := valid_after ok a.frame (hr _)
  have e : (get r).eval (u.eval σ) = if p i then 1 else 0 := by
    rw [get_eval,A.len l]; exact a.exactVal
  have lim := get_bound r (u.eval σ) (B:=B) (by rw [A.len l];omega) (by rw [A.len l];omega)
  constructor
  · refine ⟨a.safe,lim,fun j jh => ?_⟩
    rw [e] at jh
    split at jh
    next hp =>
      have st := ht ⟨i,hp⟩ _ l B (show w.eval (A.size i) ≤ B by omega)
      rw [show j=0 by omega,loopEval_zero];exact st.safe
    next => omega
  · rw [eval_seq,eval_forN,e]
    split
    next hp =>
      rw [loopEval_succ_snoc,loopEval_zero]
      exact a.frame.trans (ht ⟨i,hp⟩ _ l B (show w.eval (A.size i) ≤ B by omega)).frame le_rfl
    next => rw [loopEval_zero];exact a.frame
  · rw [eval_seq,eval_forN,e]
    split
    next hp =>
      rw [loopEval_succ_snoc,loopEval_zero]
      exact (ht ⟨i,hp⟩ _ l B (show w.eval (A.size i) ≤ B by omega)).exactVal
    next hp => rw [loopEval_zero];simpa [hp] using a.exactVal

theorem Calc.branch [DecidablePred p] (t : Test A p)
    (yes : Calc (A.sub p) (fun i => f i.val)) (no : Calc (A.sub fun i => ¬ p i) (fun i => g i.val)) :
    Calc A (fun i => if p i then f i else g i) :=
  ((guard (f:=f) t yes).add (guard (f:=g) t.neg no)).congr
    (fun i => by by_cases a : p i <;> simp [a])

theorem Calc.ite [DecidablePred p] (t : Test A p) (yes : Calc A f) (no : Calc A g) :
    Calc A (fun i => if p i then f i else g i) :=
  branch (f:=f) (g:=g) t (yes.pull (restrict A p)) (no.pull (restrict A _))

theorem Bit.ite [DecidablePred p] {f g : A.I → Bool} (t : Test A p) (yes : Bit A f) (no : Bit A g) :
    Bit A (fun i => if p i then f i else g i) :=
  Calc.congr (Calc.ite t yes no) (fun i => by by_cases a : p i <;> simp [a])

theorem Test.ite [DecidablePred p] {a b : A.I → Prop} (t : Test A p) (yes : Test A a) (no : Test A b) :
    Test A (fun i => if p i then a i else b i) :=
  Calc.congr (Calc.ite t yes no) (fun i => by by_cases v : p i <;> simp [v])

theorem Test.existsFin {I : Type} [Fintype I] {R : A.I → I → Prop}
    (h : ∀ j, Test A (fun i => R i j)) : Test A (fun i => ∃ j, R i j) := by
  suffices ∀ s : Finset I, Test A (fun i => ∃ j ∈ s, R i j) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (const (A:=A) False)
  | insert j s _ ih => exact ((h j).or ih).iff (by simp)

theorem Calc.poly (p : Bound) {g : A.I → ℕ} (k : Calc A g) :
    Calc A (fun i => p.eval (g i)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b => simpa only [eval_add] using a.add b
  | monomial i a =>
    simp only [←C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X]
    apply (Calc.const a).mul
    induction i with
    | zero => simp only [pow_zero]; exact Calc.const 1
    | succ i ih => simp only [pow_succ];exact ih.mul k
end Note
