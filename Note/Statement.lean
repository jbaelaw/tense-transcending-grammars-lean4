module
public import Note.Conclusion

/-! The endpoint, expressed directly on real-valued compatible heights of
the actual Builds system. Its three minima are attained separately. -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House

namespace Note.Statement
open GaussianData Prices AdelicRecords GaussianModel.Definable
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd

abbrev heights (H : Family) : Set (H.model.Definable → ℝ) :=
  {h | Compatible LocalPerm (GlobalLattices.Builds H.localLattices) h}

def values (H : Family) (X : H.model.Definable) : Set ℝ :=
  (fun h => h X) '' heights H

theorem attained (H : Family) (X : H.model.Definable) :
    IsLeast (values H X) (Arithmetic.minimum H X) := by
  let P := Arithmetic.P H
  have safe : Safe P.relation := P.quotient_safe.mpr (fun {_} t => H.hadamardBound _ t)
  obtain ⟨f,v,h⟩ := (maximum_difference finiteSites P.rules safe (P.tag X) 0).1
  change IsLeast _ (-Prices.ceiling LocalPerm P.relation (P.tag X) 0)
  constructor
  · refine ⟨f ∘ P.tag,?_,?_⟩
    · exact ⟨v.zero,fun x y => v.plus (P.tag x) (P.tag y),
        fun g x => v.inv g (P.tag x),fun x y c e => v.pay ((P.represented x y c).mpr e)⟩
    · simp [h,v.zero]
  · rintro _ ⟨k,hk,rfl⟩
    change Compatible LocalPerm (GlobalLattices.Builds H.localLattices) k at hk
    have eq : ∀ x y, P.setoid.r x y → k x = k y := by
      intro x y a
      change Equiv0 (GlobalLattices.Builds H.localLattices) x y at a
      linarith [hk.2.2.2 x y 0 a.1,hk.2.2.2 y x 0 a.2]
    let w : P.Space → ℝ := Quotient.lift k eq
    have good : Value LocalPerm P.relation w := by
      refine ⟨hk.1,?_,?_,?_⟩
      · intro a b
        obtain ⟨x,rfl⟩ := P.reps a
        obtain ⟨y,rfl⟩ := P.reps b
        exact hk.2.1 x y
      · intro g a
        obtain ⟨x,rfl⟩ := P.reps a
        exact hk.2.2.1 g x
      · intro a b c u
        obtain ⟨x,rfl⟩ := P.reps a
        obtain ⟨y,rfl⟩ := P.reps b
        exact hk.2.2.2 x y c ((P.represented x y c).mp u)
    have z := good.bound P.rules (P.tag X) 0
    rw [good.zero,zero_sub] at z
    exact neg_le.mp z

theorem minimum_eq (H : Family) (X : H.model.Definable) :
    sInf (values H X) = Arithmetic.minimum H X := (attained H X).csInf_eq

theorem no_common {H : Family} {X Y : H.model.Definable}
    (gap : Arithmetic.minimum H X + Arithmetic.minimum H Y <
      Arithmetic.minimum H (X.directSum Y)) :
    ¬∃ h ∈ heights H, h X = sInf (values H X) ∧ h Y = sInf (values H Y) := by
  rintro ⟨h,v,a,b⟩
  have bound : Arithmetic.minimum H (X.directSum Y) ≤ h (X.directSum Y) :=
    (attained H _).2 ⟨h,v,rfl⟩
  have e : h (X.directSum Y) = h X + h Y := v.2.1 X Y
  rw [e,a,b,minimum_eq,minimum_eq] at bound
  exact gap.not_ge bound

/-- No input family, mixed model, component estimate or witness of nonadditivity
is assumed. The family and both subspaces are bound by existential quantifiers. -/
theorem builds :
    ∃ (H : Family) (X Y : H.model.Definable),
      (∀ W, IsLeast (values H W) (sInf (values H W))) ∧
      sInf (values H X) + sInf (values H Y) < sInf (values H (X.directSum Y)) ∧
      (¬∃ h ∈ heights H, h X = sInf (values H X) ∧ h Y = sInf (values H Y)) ∧
      ¬∃ h, IsLeast (heights H) h := by
  obtain ⟨H,X,Y,g⟩ := Conclusion.builds_nonadditive
  refine ⟨H,X,Y,fun W => ?_,?_,no_common g,?_⟩
  · rw [minimum_eq];exact attained H W
  · rw [minimum_eq,minimum_eq,minimum_eq];exact g
  · rintro ⟨h,hv,least⟩
    have eq (Z : H.model.Definable) : h Z = sInf (values H Z) := by
      have best : IsLeast (values H Z) (h Z) := by
        refine ⟨⟨h,hv,rfl⟩,?_⟩
        rintro _ ⟨u,v,rfl⟩
        exact least v Z
      exact best.csInf_eq.symm
    exact no_common g ⟨h,hv,eq X,eq Y⟩

end Note.Statement
end
end
