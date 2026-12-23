import Note.Elimination
import Note.Readings
/-! §§3.2, 5.4. Sources of the new comparisons are carried in the type of a
derivation. The order and repetitions are retained, without choosing a
representative list after the derivation. -/
open Prices
noncomputable section
namespace Note.Pricing
variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]

inductive Trace (G : Type*) [Group G] [DistribMulAction G A]
    (R : Rel A) (a b : A) (q : ℝ) : A → A → ℝ → List G → Prop
  | old {x y : A} {r : ℝ} : R x y r → Trace G R a b q x y r []
  | ask (g : G) : Trace G R a b q (g • a) (g • b) q [g]
  | chain {x y z : A} {r p : ℝ} {s t : List G} : Trace G R a b q x y r s → Trace G R a b q y z p t →
      Trace G R a b q x z (r+p) (s++t)
  | beside {x y : A} {r : ℝ} {s : List G} : Trace G R a b q x y r s → (w : A) →
      Trace G R a b q (x+w) (y+w) r s

variable {R : Rel A} {a b x y : A} {q r : ℝ} {s : List G}
theorem trace_iff : Extend G R a b q x y r ↔ ∃ s, Trace G R a b q x y r s := by
  constructor
  · intro d
    induction d with
    | old h => exact ⟨_, .old h⟩
    | ask g => exact ⟨_, .ask g⟩
    | beside _ w ih => obtain ⟨_,u⟩ := ih;exact ⟨_, .beside u w⟩
    | chain _ _ ih jh =>
      obtain ⟨_,u⟩ := ih
      obtain ⟨_,v⟩ := jh
      exact ⟨_, .chain u v⟩
  · rintro ⟨s,d⟩
    induction d with
    | old h => exact .old h
    | ask g => exact .ask g
    | beside _ w ih => exact .beside ih w
    | chain _ _ ih jh => exact .chain ih jh

theorem Trace.erase (d : Trace G R a b q x y r s) (l : Rules G R) :
    R (x + batch s b) (y + batch s a) (r - s.length*q) := by
  induction d with
  | old h => simpa [batch] using h
  | ask g => simpa [batch,add_comm] using l.refl (g • a + g • b)
  | beside _ w ih => simpa [add_right_comm] using l.frame ih w
  | @chain x y z u v s t _ _ ih jh =>
    have k := l.frame jh (batch s a)
    rw [add_right_comm y] at k
    have f := l.trans (l.frame ih (batch t b)) k
    rw [List.length_append,Nat.cast_add,show u+v-((s.length:ℝ)+t.length)*q =
      (u-s.length*q)+(v-t.length*q) by ring]
    simpa only [batch,List.map_append,List.sum_append,add_assoc,add_comm,add_left_comm] using f

theorem batch_orbit (H : Finset G) (bh : Block H) (sub : ∀ g ∈ s, g ∈ H) (a : A) :
    orb H (batch s a) = s.length • orb H a := by
  induction s with
  | nil => simp [batch,orb]
  | cons g l ih =>
    have e : batch (g::l) a = g • a + batch l a := rfl
    rw [e,orb_add,bh.reindex g (sub g (by simp)),ih (fun j h => sub j (by simp [h])),
      List.length_cons, add_smul,one_smul,add_comm]

theorem Trace.eliminate (d : Trace G R a b q x y r s) (l : Rules G R)
    (H : Finset G) (bh : Block H) (sub : ∀ g ∈ s, g ∈ H) :
    R (x + batch s b) (y + batch s a) (r - s.length*q) ∧
    R (orb H x + s.length • orb H b) (orb H y + s.length • orb H a)
        (H.card * (r-s.length*q)) := by
  refine ⟨d.erase l, ?_⟩
  have e := l.sum (d.erase l) H
  rwa [orb_add,orb_add,batch_orbit H bh sub,batch_orbit H bh sub] at e
end Note.Pricing

namespace Note.Rejection
open TTG TTG.System
variable {G A X : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable {R : Rel A} {f : A → ℝ} {U : Set (Prices.Test A)}
open scoped Classical

/-- Count uses of the extra test, and charge only the other steps at their
old costs. An old test may happen to name the same two endpoints. -/
theorem countCost (v : Value G R f) (prev : Respects f U)
    (z : Prices.Test A) {x y : A} {r : ℝ} (d : Ledger G R (insert z U) x y r) :
    ∃ m : ℕ, ∃ c : ℝ, r = c + m*z.fee ∧ f y - f x ≤ c + m*(f z.dst - f z.src) := by
  induction d with
  | @old _ _ r h => exact ⟨0,r,by simp,by simpa using v.pay h⟩
  | ask w hw g =>
    rcases hw with eq|mem
    · subst w
      exact ⟨1,0,by simp,by simp [v.inv]⟩
    · exact ⟨0,w.fee,by simp,by simpa only [v.inv,Nat.cast_zero,zero_mul,add_zero] using prev w mem⟩
  | beside _ w ih =>
    obtain ⟨m,c,e,k⟩ := ih
    exact ⟨m,c,e,by simpa [v.plus] using k⟩
  | chain _ _ ih jh =>
    obtain ⟨m,c,e,k⟩ := ih
    obtain ⟨n,b,g,w⟩ := jh
    refine ⟨m+n,c+b,?_,?_⟩
    · rw [e,g,Nat.cast_add];ring
    · rw [Nat.cast_add,add_mul];linarith

theorem rejectionCertificate (v : Value G R f) (prev : Respects f U)
    (z : Prices.Test A) (fail : ¬Safe (Ledger G R (insert z U))) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : ℝ, c + m*z.fee < 0 ∧
      0 ≤ c + m*(f z.dst - f z.src) ∧ z.fee < -c/m ∧ -c/m ≤ f z.dst - f z.src := by
  unfold Safe at fail
  push Not at fail
  obtain ⟨r,d,neg⟩ := fail
  obtain ⟨m,c,e,w⟩ := countCost v prev z d
  rw [e] at neg
  rw [sub_self] at w
  have pos : 0 < m := by
    by_contra! h
    have : m=0 := Nat.eq_zero_of_le_zero h
    subst m;simp at w neg;linarith
  have pm : (0:ℝ) < m := by exact_mod_cast pos
  exact ⟨m,pos,c,neg,w, (lt_div_iff₀ pm).mpr (by linarith [mul_comm (m:ℝ) z.fee]),
     (div_le_iff₀ pm).mpr (by linarith [mul_comm (m:ℝ) (f z.dst - f z.src)])⟩

theorem rejected (M : System G X A) (π : Visit (Q X)) {h : X → ℝ} (vh : h ∈ M.H)
    (t : Q X) (ok : M.prior π t ⊆ bounds h) :
    ∀ s, π.lt s t → M.ans π s = true → (s.2:ℝ) < h s.1 := by
  let _ := π.order
  obtain ⟨f,v,rfl⟩ := vh
  intro s lt
  induction s using π.wf.induction with
  | h s ih =>
    intro no
    have agree : Respects f (before (greedy G M.R π.wf M.test) s) := by
      rintro _ ⟨j,hj,rfl⟩
      rw [greedy_eq]
      split
      next safe =>
        have good : j ∈ bounds (M.η π) := (M.decision π j).mp safe
        simpa only [test,v.zero,sub_zero,Function.comp_apply] using
          (show (f ∘ M.tag) j.1 ≤ (j.2:ℝ) from ok ⟨Visit.trans hj lt,good⟩)
      next bad =>
        have one : M.ans π j = true := ite_eq_right bad
        have lower := ih j hj (Visit.trans hj lt) one
        simp only [Prices.Test.flip,test,v.zero,zero_sub]
        exact neg_le_neg lower.le
    have bad : ¬M.J π s := by
      intro good
      have x := (M.decision π s).mp good
      exact not_lt.mpr x ((M.record π).2.1 s |>.mp no)
    obtain ⟨_,_,_,_,_,lo,hi⟩ := rejectionCertificate v agree (M.test s) bad
    simpa only [test,v.zero,sub_zero,Function.comp_apply] using lo.trans_le hi
end Note.Rejection
end
