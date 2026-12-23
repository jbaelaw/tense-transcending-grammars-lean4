module
public import Side.Actual
public import Note.Arithmetic

/-! Questions 2 and 3 for the actual arithmetic family, in its original presentation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Discrete Gaussian GaussianModel.Definable AdelicRecords Prices
open Note.Arithmetic
open scoped Classical
namespace Side.PriceLaw
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd
variable {K : Type} [Field K] [NumberField K] (L : LocalLogVolumeFamily K)

theorem stable : SafeAtZero (GlobalLattices.Builds L.localLattices) := fun {_} e => L.hadamardBound _ e

theorem payment (x y : L.model.Definable) (q : ℝ) :
    ¬Safe (Extend LocalPerm (P L).relation ((P L).tag y) ((P L).tag x) (-q)) ↔
    ∃ t : Finset LocalPerm, Block t ∧ ∃ c : ℝ,
      (GlobalLattices.Builds L.localLattices) (copies L x t.toList) (copies L y t.toList) c ∧
      c < t.card * q := by
  rw [Fold.one_certificate _ _ _ (Actual.absorb L.localLattices) finiteSites (P L).rules
    ((P L).quotient_safe.mpr (stable L))]
  have make (t : Finset LocalPerm) (c : ℝ) :
      (GlobalLattices.Builds L.localLattices) (copies L x t.toList) (copies L y t.toList) c ↔
        (P L).relation (orb t ((P L).tag x)) (orb t ((P L).tag y)) c := by
    rw [← (P L).represented,copies_tag,copies_tag]
    simp [orb]
  simp_rw [make]

/-- A one-orbit test defined solely by the given lattice data. -/
def Cheap (x : L.model.Definable) (q : ℝ) : Prop :=
  ∃ t : Finset LocalPerm, Block t ∧ ∃ c : ℝ,
    (GlobalLattices.Builds L.localLattices) (copies L x t.toList) zero c ∧ c < t.card * (-q)

theorem cheap_iff (x : L.model.Definable) (q : ℝ) :
    Cheap L x q ↔ q < minimum L x := by
  let R := (P L).relation
  let z := (P L).tag x
  have safe : Safe R := (P L).quotient_safe.mpr (stable L)
  have e : Cheap L x q ↔ ¬Safe (Extend LocalPerm R 0 z (-(-q))) := by
    rw [Fold.one_certificate R z 0 (Actual.absorb L.localLattices) finiteSites (P L).rules safe]
    have make (t : Finset LocalPerm) (c : ℝ) :
        (GlobalLattices.Builds L.localLattices) (copies L x t.toList) zero c ↔
          R (orb t z) (orb t 0) c := by
      rw [← (P L).represented,copies_tag,show orb t (0:(P L).Space) = 0 by simp [orb]]
      change R _ 0 c ↔ _
      simp [orb,z]
    unfold Cheap
    simp_rw [make]
  rw [e,extend_iff finiteSites (P L).rules]
  change _ ↔ q < -Prices.ceiling LocalPerm R z 0
  constructor
  · intro bad
    by_contra! le
    obtain ⟨f,v,eq⟩ := (maximum_difference finiteSites (P L).rules safe z 0).1
    exact bad ⟨f,v,by linarith⟩
  · rintro gt ⟨f,v,k⟩
    linarith [v.bound (P L).rules z 0]

theorem lower (x y : L.model.Definable) :
    minimum L x + minimum L y ≤ minimum L (x.directSum y) := by
  let p := P L
  have safe : Safe p.relation := p.quotient_safe.mpr (stable L)
  obtain ⟨f,v,e⟩ := (maximum_difference finiteSites p.rules safe (p.tag x+p.tag y) 0).1
  rw [v.plus] at e
  change -Prices.ceiling LocalPerm p.relation (p.tag x) 0 +
    -Prices.ceiling LocalPerm p.relation (p.tag y) 0 ≤
    -Prices.ceiling LocalPerm p.relation (p.tag x+p.tag y) 0
  linarith [v.bound p.rules (p.tag x) 0,v.bound p.rules (p.tag y) 0,v.zero]

/-- No minimization, valuations, transfinite visits, or repeats in the right-hand side. -/
theorem additivity (x y : L.model.Definable) :
    minimum L (x.directSum y) = minimum L x + minimum L y ↔
      ∀ q r : ℚ, Cheap L (x.directSum y) ((q:ℝ) + r) →
        Cheap L x q ∨ Cheap L y r := by
  simp only [cheap_iff]
  constructor
  · intro eq q r h
    by_contra! no
    linarith
  · intro split
    apply le_antisymm _ (lower L x y)
    by_contra! gap
    obtain ⟨q,lo,hi⟩ := exists_rat_btwn (show minimum L x <
      minimum L (x.directSum y) - minimum L y by linarith)
    obtain ⟨r,p,u⟩ := exists_rat_btwn (show minimum L y <
      minimum L (x.directSum y) - q by linarith)
    rcases split q r (by linarith) with k | k <;> linarith

theorem problem_two :
    (∀ x y : L.model.Definable, minimum L (x.directSum y) = minimum L x + minimum L y) ↔
    ∀ (x y : L.model.Definable) (q r : ℚ), Cheap L (x.directSum y) ((q:ℝ) + r) →
        Cheap L x q ∨ Cheap L y r :=
  forall_congr' fun x => forall_congr' fun y => additivity L x y

/-- All n contribute exactly the same infimum. The actual group may grow. -/
theorem problem_three (x y : L.model.Definable) :
    (∀ s : Finset LocalPerm, Block s → ∀ n : ℕ, 0 < n →
      ∃ t : Finset LocalPerm, Block t ∧ s ⊆ t ∧ t.card = n*s.card ∧
        rate (P L).relation ((P L).tag x) ((P L).tag y) t 1 =
        rate (P L).relation ((P L).tag x) ((P L).tag y) s n) ∧
    (∀ α β : ℕ → ℝ, (∀ i, 0 ≤ α i) →
      (∀ s : Finset LocalPerm, Block s → ∀ n : ℕ, 0 < n →
        Prices.ceiling LocalPerm (P L).relation ((P L).tag x) ((P L).tag y) +
          (α s.card + β n) ≤ rate (P L).relation ((P L).tag x) ((P L).tag y) s n) →
      ∀ n : ℕ, 0 < n → β n ≤ 0) :=
  ⟨Actual.transfer L.localLattices x y, Actual.no_penalty L.localLattices _ _ (stable L)⟩

end Side.PriceLaw
end
end
