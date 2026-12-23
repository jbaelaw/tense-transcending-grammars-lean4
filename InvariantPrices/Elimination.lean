module

public import InvariantPrices.Base

@[expose] public section

/-! Removing an orbit of new arrows from a finite derivation.
All sums below are indexed sums, so stabilizers retain their multiplicities. -/
namespace Prices
open scoped Classical
variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable {R : Rel A} {a b x y : A} {q r : ℝ}

/-- Freeze outputs of the added steps in the initial state and save their inputs
in the final state. A single finite subgroup can be used for several derivations. -/
theorem Extend.eliminate (l : Rules G R) (v : Extend G R a b q x y r) :
    ∃ (t : Finset G) (n : ℕ), ∀ s : Finset G, Block s → t ⊆ s →
      R (orb s x + n • orb s b) (orb s y + n • orb s a)
        ((s.card:ℝ) * (r - n*q)) := by
  induction v with
  | @old x y r h =>
    refine ⟨∅,0,fun s _ _ => ?_⟩
    simpa using l.sum h s
  | ask g =>
    refine ⟨{g},1,fun s bS inc => ?_⟩
    have hg := inc (Finset.mem_singleton_self g)
    simp only [bS.reindex g hg, one_nsmul, Nat.cast_one, one_mul, sub_self, mul_zero]
    rw [add_comm]
    exact l.refl _
  | @beside x y r h z ih =>
    obtain ⟨t,n,k⟩ := ih
    refine ⟨t,n,fun s bS inc => ?_⟩
    rw [orb_add,orb_add,add_right_comm (orb s x),add_right_comm (orb s y)]
    exact l.frame (k s bS inc) _
  | @chain x y z r p h k ih jh =>
    obtain ⟨u,m,w⟩ := ih
    obtain ⟨v,n,d⟩ := jh
    refine ⟨u ∪ v,m+n,fun s bS inc => ?_⟩
    obtain ⟨us,vs⟩ := Finset.union_subset_iff.mp inc
    have u₁ := l.frame (w s bS us) (n • orb s b)
    have v₁ := l.frame (d s bS vs) (m • orb s a)
    rw [add_right_comm (orb s y)] at v₁
    have both := l.trans u₁ v₁
    rw [add_right_comm (orb s z),add_assoc,add_assoc,
        ←add_nsmul,←add_nsmul] at both
    rw [show (s.card:ℝ) * (r+p - ((m+n:ℕ):ℝ)*q) =
        (s.card:ℝ) * (r-m*q) + (s.card:ℝ) * (p-n*q) by push_cast; ring]
    exact both

/-- Any inconsistent extension supplies a finite, strictly cheaper reverse
conversion. The certificate works on every larger finite subgroup. -/
theorem obstruction (lf : LF G) (l : Rules G R) (good : Safe R)
    (bad : ¬Safe (Extend G R a b q)) :
    ∃ (t : Finset G) (n : ℕ), 0 < n ∧ ∀ s : Finset G, Block s → t ⊆ s →
      ∃ c : ℝ, R (n • orb s b) (n • orb s a) c ∧ c + (n * (s.card:ℝ))*q < 0 := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨r,h,neg⟩ := bad
  obtain ⟨t,n,k⟩ := h.eliminate l
  have simpl (s : Finset G) : orb s (0:A) = 0 := by simp [orb]
  have pos : 0 < n := by
    by_contra! zero
    have z : n = 0 := Nat.eq_zero_of_le_zero zero
    obtain ⟨s,bs,inc⟩ := lf t
    have p := k s bs inc
    rw [z,zero_smul,zero_smul,simpl,zero_add,Nat.cast_zero,zero_mul,sub_zero] at p
    exact (not_lt_of_ge (good p)) (mul_neg_of_pos_of_neg bs.positive neg)
  refine ⟨t,n,pos,fun s bs inc => ?_⟩
  have p := k s bs inc
  rw [simpl,zero_add,zero_add] at p
  refine ⟨_,p,?_⟩
  nlinarith only [mul_neg_of_pos_of_neg bs.positive neg]

/-- The threshold split. The two branches can both be consistent. -/
theorem split (lf : LF G) (l : Rules G R) (good : Safe R) (a b : A) (q : ℝ) :
    Safe (Extend G R a b q) ∨ Safe (Extend G R b a (-q)) := by
  by_contra! h
  obtain ⟨s,m,pm,h₁⟩ := obstruction lf l good h.1
  obtain ⟨t,n,pn,h₂⟩ := obstruction lf l good h.2
  obtain ⟨u,bu,sub⟩ := lf (s ∪ t)
  obtain ⟨su,tu⟩ := Finset.union_subset_iff.mp sub
  obtain ⟨c,cp,cn⟩ := h₁ u bu su
  obtain ⟨d,dp,dn⟩ := h₂ u bu tu
  have p := l.copies cp n
  have w := l.copies dp m
  rw [← mul_nsmul, ← mul_nsmul] at p w
  rw [Nat.mul_comm n m] at w
  have safe := l.loop good (l.trans p w)
  have nm : (0:ℝ) < m := Nat.cast_pos.mpr pm
  have nn : (0:ℝ) < n := Nat.cast_pos.mpr pn
  nlinarith only [safe,mul_neg_of_pos_of_neg nn cn,mul_neg_of_pos_of_neg nm dn]

theorem fork (lf : LF G) (l : Rules G R) (a b : A) (q : ℝ) :
    Safe R ↔ Safe (Extend G R a b q) ∨ Safe (Extend G R b a (-q)) := by
  refine ⟨fun h => split lf l h a b q,?_⟩
  rintro (h|h) _ v <;> exact h (.old v)

/-- The zero-first decision tests the old relation enlarged by the upper cut. -/
noncomputable def chooseUpper (G : Type*) [Group G] [DistribMulAction G A]
    (R : Rel A) (a b : A) (q : ℝ) : Rel A :=
  if Safe (Extend G R a b q) then Extend G R a b q else Extend G R b a (-q)

theorem choiceLaw (lf : LF G) (l : Rules G R) (a b : A) (q : ℝ) :
    R ≤ chooseUpper G R a b q ∧ Rules G (chooseUpper G R a b q) ∧
    (Safe (chooseUpper G R a b q) ↔ Safe R) := by
  unfold chooseUpper
  split_ifs with h
  · exact ⟨Extend.contains G R _ _ _,l.extend _ _ _,⟨fun g _ u => g (.old u),fun _ => h⟩⟩
  · exact ⟨Extend.contains G R _ _ _,l.extend _ _ _,⟨fun g _ u => g (.old u),
      fun v => (split lf l v a b q).resolve_left h⟩⟩

end Prices
