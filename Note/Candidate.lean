module
public import Note.Weighted
public import Note.Transfer

@[expose] public section
noncomputable section
namespace Note.Candidate
open GaussianData Note.Graph
open Discrete

variable (J : Family) (ξ : Vector)
abbrev smallStep (a : ℝ) := prob J ξ (a/Tail.c)
abbrev weight (a : ℝ) := Threshold.t0 (prob J ξ a)
abbrev span (a : ℝ) := Threshold.L (weight J ξ a)
abbrev dimension (a : ℝ) := Threshold.dim (prob J ξ a) (smallStep J ξ a) (weight J ξ a)
abbrev left (H : Family) (a : ℝ) := atLevel H (-ξ) (-a)
abbrev right (H : Family) (a : ℝ) := atLevel H ξ a
abbrev A (H : Family) (a : ℝ) := graph H 2 (left ξ H a)
abbrev B (H : Family) (a : ℝ) := graph H (span J ξ a) (right ξ H a)

def Regular (a : ℝ) := 0 < a ∧ ContinuousAt (prob J ξ) a ∧
  ContinuousAt (prob J ξ) (a/Tail.c) ∧ 108 ≤ -Real.log (prob J ξ a) ∧
  smallStep J ξ a ≤ prob J ξ a ^ ((21:ℝ)/5)

/-- The analytic inputs used at a selected level, in terms of the congruence
counts and local lengths before passage to any minimum. Mixed includes the
formula on both the global volume and every finite place. -/
structure Inputs : Prop where
  positive : ∀ a > 0, 0 < prob J ξ a
  transfer : ∀ a, Regular J ξ a → LowerTail J (weight J ξ a)
  components : ∀ a, Regular J ξ a → ∀ H : Family, Mixed J H (weight J ξ a) →
    ∃ D : Components H, Decomposes H D (weight J ξ a) ∧
      (∀ u v z, Bound H D (priceA u v z) (prob J ξ a) (smallStep J ξ a)
        (weight J ξ a) (A ξ H a)) ∧
      (∀ u v, Bound H D (priceB u v) (prob J ξ a) (smallStep J ξ a)
        (weight J ξ a) (B J ξ H a))
  lattice : ∀ a, Regular J ξ a → ∀ H : Family, Mixed J H (weight J ξ a) →
    LatticeTable H (left ξ H a) (right ξ H a) (span J ξ a) (dimension J ξ a)

theorem builds_conditional (variance : siteVariance ξ = 12) (data : Inputs J ξ) (cutoff : ℝ) :
    ∃ a > cutoff, Regular J ξ a ∧ ∃ H : Family, Mixed J H (weight J ξ a) ∧
      Arithmetic.minimum H (A ξ H a) + Arithmetic.minimum H (B J ξ H a) <
      Arithmetic.minimum H ((A ξ H a).directSum (B J ξ H a)) := by
  obtain ⟨a,hi,ap,ca,cb,small,ratio⟩ := pick J ξ variance data.positive cutoff
  have good : Regular J ξ a := ⟨ap,ca,cb,small,ratio⟩
  have rp := data.positive a ap
  obtain ⟨tp,ts⟩ := Threshold.small rp small
  have tw : weight J ξ a ≤ 1/100 := ts.trans (by norm_num)
  let H := construct J tp.le tw (data.transfer a good)
  have e : Mixed J H (weight J ξ a) := mixture J tp.le tw (data.transfer a good)
  obtain ⟨D,m,x,y⟩ := data.components a good H e
  have sp := data.positive (a/Tail.c) (div_pos ap (by norm_num [Tail.c]))
  exact ⟨a,hi,good,H,e,nonadditivity H (data.positive a ap) sp small ratio
    (left ξ H a) (right ξ H a) (data.lattice a good H e) D m
      (chooseA rp sp tp ts x) (chooseB rp sp tp ts y)⟩

end Note.Candidate
