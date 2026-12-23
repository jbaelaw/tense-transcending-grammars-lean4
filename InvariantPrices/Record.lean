module

public import InvariantPrices.Selection
public import InvariantPrices.Presentation
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

/-! Recover a height from the actual binary answers on representatives.
The preferred upper comparison wins every tie. The other answers form
the strict lower cut, even if the completed relation contains both arrows. -/
noncomputable section
namespace Prices
open scoped Classical
variable {G A I X : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable [LinearOrder I] [Zero X] [Add X] [MulAction G X]

/-- False is the preferred answer. The bit tests only a hypothetical extension. -/
def bit (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A)
    (wf : WellFounded ((· < ·) : I → I → Prop)) (code : I → Test A) (i : I) : Bool :=
  if Safe (Ledger G R (insert (code i) (before (greedy G R wf code) i)))
    then false else true

theorem bit_iff {R : Rel A} {f : A → ℝ} (vf : Value G R f)
    (wf : WellFounded ((· < ·) : I → I → Prop)) (code : I → Test A)
    (agrees : Respects f (Set.range (greedy G R wf code))) (i : I) :
    bit G R wf code i = true ↔ (code i).fee < f (code i).dst - f (code i).src := by
  unfold bit
  split_ifs with h
  · have hi : greedy G R wf code i = code i := by
      rw [greedy_eq]
      split
      · rfl
      · contradiction
    have hi' := agrees (code i) ⟨i,hi⟩
    exact iff_of_false id (not_lt_of_ge hi')
  · have strict : (code i).fee < f (code i).dst - f (code i).src := by
      by_contra! he
      apply h
      apply Value.safe (G:=G) (f:=f)
      apply vf.ledger
      rintro w (rfl|⟨j,_,rfl⟩)
      · exact he
      · exact agrees _ ⟨j,rfl⟩
    exact iff_of_true rfl strict

/-- At the first possible disagreement, the bit of any comparison height
cannot be smaller than the selected one. -/
theorem first_disagreement {R : Rel A} {f : A → ℝ} (vf : Value G R f)
    (wf : WellFounded ((· < ·) : I → I → Prop)) (code : I → Test A) (i : I)
    (priorBits : ∀ j, j < i →
      (bit G R wf code j = true ↔ (code j).fee < f (code j).dst - f (code j).src))
    (one : bit G R wf code i = true) :
    (code i).fee < f (code i).dst - f (code i).src := by
  by_contra! hi
  have valid : Safe (Ledger G R (insert (code i) (before (greedy G R wf code) i))) := by
    apply Value.safe (G:=G) (f:=f)
    apply vf.ledger
    rintro w (rfl|⟨j,hj,rfl⟩)
    · exact hi
    · have p := priorBits j hj
      rw [greedy_eq]
      unfold bit at p
      split_ifs at p ⊢ with h
      · exact le_of_not_gt p.mpr
      · have k := p.mp rfl
        simp only [Test.flip]
        linarith
  unfold bit at one
  split at one
  · contradiction
  · contradiction

def lowerBits (b : ℚ → Bool) : Set ℝ := {r | ∃ q : ℚ, r = q ∧ b q = true}
def upperBits (b : ℚ → Bool) : Set ℝ := {r | ∃ q : ℚ, r = q ∧ b q = false}

theorem decode (b : ℚ → Bool) (x : ℝ) (hb : ∀ q : ℚ, b q = true ↔ (q : ℝ) < x) :
    sSup (lowerBits b) = x ∧ sInf (upperBits b) = x := by
  have ub (q : ℚ) : b q = false ↔ x ≤ q := by
    rw [←not_lt,←hb]
    cases b q <;> simp
  constructor
  · have ne : (lowerBits b).Nonempty := by
      obtain ⟨q,_,hi⟩ := exists_rat_btwn (show x - 1 < x by linarith)
      exact ⟨q,q,rfl,(hb q).mpr hi⟩
    apply le_antisymm (csSup_le ne ?_)
    · by_contra! bad
      obtain ⟨q,lo,hi⟩ := exists_rat_btwn bad
      have mem : (q:ℝ) ∈ lowerBits b := ⟨q,rfl,(hb q).mpr hi⟩
      have bdd : BddAbove (lowerBits b) := by
        refine ⟨x,?_⟩
        rintro _ ⟨t,rfl,ht⟩
        exact ((hb t).mp ht).le
      exact (not_lt_of_ge (le_csSup bdd mem)) lo
    · rintro _ ⟨q,rfl,hq⟩
      exact ((hb q).mp hq).le
  · have ne : (upperBits b).Nonempty := by
      obtain ⟨q,lo,_⟩ := exists_rat_btwn (show x < x + 1 by linarith)
      exact ⟨q,q,rfl,(ub q).mpr lo.le⟩
    refine le_antisymm ?_ (le_csInf ne ?_)
    · by_contra! bad
      obtain ⟨q,lo,hi⟩ := exists_rat_btwn bad
      have mem : (q:ℝ) ∈ upperBits b := ⟨q,rfl,(ub q).mpr lo.le⟩
      have bdd : BddBelow (upperBits b) := by
        refine ⟨x,?_⟩
        rintro _ ⟨t,rfl,ht⟩
        exact (ub t).mp ht
      exact (not_lt_of_ge (csInf_le bdd mem)) hi
    · rintro _ ⟨q,rfl,hq⟩
      exact (ub q).mp hq

namespace Presented
variable {R : Rel X} (l : Presented G R)
variable (wf : WellFounded ((· < ·) : I → I → Prop)) (e : I ≃ X × ℚ)

def query (i : I) : Test l.Space := ⟨0,l.tag (e i).1,(e i).2⟩

def answers (x : X) (q : ℚ) : Bool :=
  bit G l.relation wf (l.query e) (e.symm (x,q))

def height (x : X) : ℝ := sSup (lowerBits (l.answers wf e x))

theorem recover (lf : LF G) (s : SafeAtZero R) :
    Compatible G R (l.height wf e) ∧
    (∀ x q, l.answers wf e x q = true ↔ (q:ℝ) < l.height wf e x) ∧
    ∀ x, sInf (upperBits (l.answers wf e x)) = l.height wf e x := by
  have covers (a : l.Space) (q : ℚ) : ∃ i, l.query e i = ⟨0,a,q⟩ := by
    obtain ⟨x,rfl⟩ := l.reps a
    exact ⟨e.symm (x,q),by simp [query]⟩
  let f := raw (Ledger G l.relation (Set.range (greedy G l.relation wf (l.query e))))
  obtain ⟨_,_,vf,agrees⟩ := greedy_height lf l.rules (l.quotient_safe.mpr s) wf (l.query e) covers
  have mem (x : X) (q : ℚ) : l.answers wf e x q = true ↔ (q:ℝ) < f (l.tag x) := by
    unfold answers
    rw [bit_iff vf wf _ agrees]
    simp only [query,Equiv.apply_symm_apply,vf.zero,sub_zero]
    rfl
  have both (x : X) := decode (l.answers wf e x) (f (l.tag x)) (mem x)
  have eq : l.height wf e = f ∘ l.tag := funext (fun x => (both x).1)
  rw [eq]
  exact ⟨⟨vf.zero,fun x y => vf.plus (l.tag x) (l.tag y),fun g x => vf.inv g (l.tag x),
      fun x y c p => vf.pay ((l.represented x y c).mpr p)⟩,mem,fun x => (both x).2⟩

/-- Height laws for the actual binary construction on the original presentation. -/
theorem synthesis {S Q : Type*} (lf : LF G) (s : SafeAtZero R)
    (B : ℝ) (step : S → X) (src cut : Q → X) (size loss : Q → ℝ)
    (generate : ∀ i, R 0 (step i) B)
    (impose : ∀ i, R (src i) (cut i) (size i - loss i)) :
    let f := l.height wf e
    Compatible G R f ∧ (∀ x, 0 ≤ f x) ∧ (∀ i, f (step i) ≤ B) ∧
      (∀ i, f (cut i) + loss i ≤ f (src i) + size i) ∧
      (∀ x q, l.answers wf e x q = true ↔ (q:ℝ) < f x) ∧
        ∀ x, sInf (upperBits (l.answers wf e x)) = f x := by
  have h := l.recover wf e lf s
  refine ⟨h.1,?_,?_,?_,h.2⟩
  · intro x
    have k := h.1.2.2.2 _ _ _ (l.erase x)
    linarith [h.1.1]
  · intro i
    have k := h.1.2.2.2 _ _ _ (generate i)
    linarith [h.1.1]
  · intro i
    have k := h.1.2.2.2 _ _ _ (impose i)
    linarith

include l in
/-- Well-ordering supplies an actual record without any input order. -/
theorem record_exists (lf : LF G) (s : SafeAtZero R) :
    ∃ b : X → ℚ → Bool, let f := fun x => sSup (lowerBits (b x))
                       Compatible G R f ∧
                       (∀ x q, b x q = true ↔ (q:ℝ) < f x) ∧
                       ∀ x, sInf (upperBits (b x)) = f x := by
  obtain ⟨ord,wo⟩ := exists_wellFoundedLT (X × ℚ)
  exact ⟨l.answers wo (Equiv.refl _),l.recover wo (Equiv.refl _) lf s⟩

/-- The attainable values on concrete representatives are exactly those
on their quotient. This transfers the sharp price formula without changing
the optimizing class. -/
theorem presented_maximum (lf : LF G) (s : SafeAtZero R) (a : X) :
    IsGreatest {z : ℝ | ∃ f : X → ℝ, Compatible G R f ∧ z = f a}
      (sInf {r : ℝ | ∃ t : Finset G, Block t ∧ ∃ n : ℕ, 0 < n ∧
         r = raw l.relation (n • orb t (l.tag a)) / ((n:ℝ) * t.card)}) := by
  have m := maximum_height lf l.rules (l.quotient_safe.mpr s) (l.tag a)
  constructor
  · obtain ⟨f,h,v⟩ := m.1
    exact ⟨f ∘ l.tag,⟨h.zero,fun x y => h.plus (l.tag x) (l.tag y),
      fun g x => h.inv g (l.tag x),fun x y c p => h.pay ((l.represented x y c).mpr p)⟩,v⟩
  · rintro _ ⟨f,h,rfl⟩
    have const : ∀ x y, l.setoid.r x y → f x = f y := by
      intro x y k
      change Equiv0 R x y at k
      have v := h.2.2.2 x y 0 k.1
      have u := h.2.2.2 y x 0 k.2
      linarith
    let F : l.Space → ℝ := Quotient.lift f const
    apply m.2
    refine ⟨F,⟨h.1,?_,?_,?_⟩,rfl⟩
    · intro x y
      obtain ⟨u,rfl⟩ := l.reps x
      obtain ⟨v,rfl⟩ := l.reps y
      exact h.2.1 u v
    · intro g x
      obtain ⟨u,rfl⟩ := l.reps x
      exact h.2.2.1 g u
    · intro x y c t
      obtain ⟨u,rfl⟩ := l.reps x
      obtain ⟨v,rfl⟩ := l.reps y
      exact h.2.2.2 u v c ((l.represented u v c).mp t)

end Presented
end Prices
