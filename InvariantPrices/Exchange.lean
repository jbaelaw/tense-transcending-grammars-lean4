module

public import InvariantPrices.Selection
public import Mathlib.Algebra.Group.PUnit

@[expose] public section

/-! An alternative for arbitrary group actions. Elements of the group are
not assumed to be free conversions in the original price system. -/
noncomputable section
namespace Prices
open scoped Classical

namespace Exchange
variable {A G : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable {R : Rel A} {f : A → ℝ}

abbrev Single := PUnit.{1}

scoped instance trivialAct : DistribMulAction Single A where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem trivialLF : LF Single := by
  intro s
  refine ⟨{1},?_,?_⟩
  · constructor <;> simp [Single]
  · intro x _
    exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)

theorem forget (l : Rules G R) : Rules Single R where
  trans := l.trans
  frame := l.frame
  build := l.build
  erase := l.erase
  act := fun h _ => h

def moves (G A : Type*) [Group G] [AddCommMonoid A] [DistribMulAction G A] : Set (Test A) :=
  {w | ∃ (g : G) (x : A), w = ⟨x,g • x,0⟩}

def Free (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A) :=
  Ledger Single R (moves G A)

theorem rules (l : Rules G R) : Rules Single (Free G R) := (forget l).ledger _

theorem values (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A) (f : A → ℝ) :
    Value Single (Free G R) f ↔ Value G R f := by
  constructor
  · intro h
    have le (g : G) (x : A) : f (g • x) ≤ f x := by
      have mem : (⟨x,g • x,0⟩ : Test A) ∈ moves G A := ⟨g,x,rfl⟩
      exact sub_nonpos.mp (h.pay (Ledger.atTest _ mem))
    refine ⟨h.zero,h.plus,?_,fun {_ _ _} w => h.pay (.old w)⟩
    intro g x
    exact le_antisymm (le g x) (by simpa using le g⁻¹ (g • x))
  · intro h
    have triv : Value Single R f := ⟨h.zero,h.plus,fun _ _ => rfl,h.pay⟩
    apply triv.ledger
    rintro w ⟨g,x,rfl⟩
    change f (g • x) - f x ≤ 0
    simp [h.inv]

/-- Every finite list of extra tests, including zero-cost symmetry moves,
can be compiled into a single reversed conversion. No local finiteness. -/
theorem arbitrary_test (l : Rules G R) (U : Set (Test A)) :
    (∃ f : A → ℝ, Value G R f ∧ Respects f U) ↔
      ∀ a b p c, Batch Single (moves G A ∪ U) a b p → R b a c → 0 ≤ p+c := by
  rw [← batch_test (forget l),ledger_iff trivialLF (forget l)]
  constructor
  · rintro ⟨f,h,u⟩
    refine ⟨f,⟨h.zero,h.plus,fun _ _ => rfl,h.pay⟩,?_⟩
    rintro w (⟨g,x,rfl⟩|mem)
    · change f (g • x) - f x ≤ 0
      simp [h.inv]
    · exact u w mem
  · rintro ⟨f,h,u⟩
    exact ⟨f,(values G R f).mp (h.ledger (fun w hw => u w (.inl hw))),
      fun w hw => u w (.inr hw)⟩

/-- For any group, the required extra condition for existence is exactly
safety after making separate symmetry moves free in every background. -/
theorem arbitrary_existence (l : Rules G R) :
    Safe (Free G R) ↔ ∃ f : A → ℝ, Value G R f := by
  rw [price_theorem trivialLF (rules l)]
  exact exists_congr (values G R)

/-- Exact optimization with zero-price symmetry moves, in terms of old
arrows only. A finite sum of exchanges need not itself be one translate. -/
theorem exchange_duality (l : Rules G R) (ok : Safe (Free G R)) (a b : A) :
    ∃ m : ℝ, IsGreatest {z : ℝ | ∃ f : A → ℝ, Value G R f ∧ z = f b - f a} m ∧
    ∀ q : ℝ, m < q ↔ ∃ n : ℕ, 0 < n ∧ ∃ x y : A, Batch Single (moves G A) x y 0 ∧
      ∃ c : ℝ, R (n • a + y) (n • b + x) c ∧ c < (n:ℝ)*q := by
  let m := ceiling Single (Free G R) a b
  have mx := maximum_difference trivialLF (rules l) ok a b
  have eq : {z : ℝ | ∃ f : A → ℝ, Value Single (Free G R) f ∧ z = f b - f a} =
      {z : ℝ | ∃ f : A → ℝ, Value G R f ∧ z = f b - f a} := by
    ext z
    simp only [Set.mem_ofPred_eq, values G]
  rw [eq] at mx
  refine ⟨m,mx,?_⟩
  intro q
  constructor
  · intro lt
    have bad : ¬ Safe (Extend Single (Free G R) b a (-q)) := by
      intro h
      obtain ⟨f,v,k⟩ := (extend_iff trivialLF (rules l) b a _).mp h
      have upper : f b - f a ≤ m := v.bound (rules l) a b
      linarith
    obtain ⟨s,bs,n,hn,c,t,w⟩ := (certificate trivialLF (rules l) ok a b q).mp bad
    have one : s = {1} := by
      ext z
      have e : z = 1 := Subsingleton.elim _ _
      subst z
      simp [bs.unit]
    have sum (x : A) : orb s x = x := by rw [one];simp only [orb,Finset.sum_singleton,one_smul]
    rw [sum,sum] at t
    rw [one,Finset.card_singleton,Nat.cast_one,mul_one] at w
    obtain ⟨x,y,p,hb,r⟩ := Ledger.eraseNew (forget l) t
    have zero (x y : A) (p : ℝ) (h : Batch Single (moves G A) x y p) : p = 0 := by
      induction h with
      | nil => rfl
      | single w hw g => obtain ⟨_,_,rfl⟩ := hw; rfl
      | combine _ _ i j => rw [i,j,add_zero]
    obtain rfl := zero x y p hb
    rw [sub_zero] at r
    exact ⟨n,hn,x,y,hb,c,r,w⟩
  · rintro ⟨n,hn,x,y,w,c,p,lt⟩
    obtain ⟨f,v,vm⟩ := mx.1
    have hv := (values G R f).mpr v
    have raw := hv.pay ((rules l).pair (show Free G R (n • a + y) (n • b + x) c from .old p)
      (w.toLedger (forget l)))
    rw [add_zero,hv.plus,hv.plus (n • b),hv.plus (n • a + y),hv.plus (n • a),
       hv.scale,hv.scale] at raw
    have m_eq : m = f b - f a := vm
    by_contra! neg
    have pos : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have ineq := mul_le_mul_of_nonneg_left neg pos
    rw [m_eq] at ineq
    nlinarith
end Exchange
end Prices
