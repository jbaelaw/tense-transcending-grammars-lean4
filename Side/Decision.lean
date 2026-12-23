module
public import Side.Prices
public import Note.Statement
public import Side.Pulse

/-! The certificate predicate need not be decidable.
  The representation of a varying filtration level is specified explicitly:
  a primitive recursive bit stream, interpreted as a single dyadic pulse.
  The prefix lemma gives its uniform modulus, independently of the machine. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open ValuedModule RankModule Gaussian Note.GaussianData Discrete AdelicRecords
open GaussianModel.Definable Note.Statement Note.Arithmetic Side.PriceLaw
open Nat.Partrec (Code)
namespace Side.Decision
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd

variable (J : Family)

/-- A single fixed expression in the definable subspace calculus. -/
def slice (A : J.model.Definable) (x : ℝ) : J.model.Definable :=
  ⟨A.sub ⊓ ((J.model.filtration 0).step x).pow A.ι,
    A.mem.inf (.box (fun _ => .of_mem ⟨(0,x),rfl⟩))⟩

theorem keep (A : J.model.Definable) : slice J A 0 = A := by
  apply mk_congr
  rw [GaussianModel.filtration_zero,RealFiltration.step_zero,ite_eq_left le_rfl,
    Sub.top_pow,inf_top_eq]

theorem erase (A : J.model.Definable) {x : ℝ} (pos : 0 < x) :
    (slice J A x).sub = ⊥ := by
  change A.sub ⊓ ((J.model.filtration 0).step x).pow A.ι = (⊥ : J.model.M.Sub A.ι)
  rw [GaussianModel.filtration_zero,RealFiltration.step_zero,ite_eq_right pos.not_ge,
    Sub.bot_pow,inf_bot_eq]

theorem nonneg (A : J.model.Definable) : 0 ≤ minimum J A := by
  obtain ⟨h,v,e⟩ := (attained J A).1
  have p := v.2.2.2 A zero _ (discardAll _)
  have z : h zero = 0 := v.1
  change h A = _ at e
  linarith

theorem bottom (A : J.model.Definable) (h : A.sub = ⊥) : minimum J A = 0 := by
  have both : (A.directSum A).sub = ⊥ := by
    apply Sub.ext
    intro x
    change x ∈ A.sub.directSum A.sub ↔ _
    simp only [Sub.mem_directSum,h,Sub.mem_bot]
    constructor
    · rintro ⟨l,r⟩
      funext i
      cases i with
      | inl j => exact congrFun l j
      | inr j => exact congrFun r j
    · rintro rfl;exact ⟨rfl,rfl⟩
  have dup : GlobalLattices.Builds J.localLattices A (A.directSum A) 0 := by
    apply GlobalLattices.Builds.map (Sum.elim id id)
    rw [both,h,Sub.map_bot]
  obtain ⟨f,v,e⟩ := (attained J A).1
  have le := v.2.2.2 _ _ _ dup
  have eq : f (A.directSum A) = f A + f A := v.2.1 A A
  change f A = _ at e
  exact le_antisymm (by linarith) (nonneg J A)

theorem positive : ∃ (H : Family) (A : H.model.Definable), 0 < minimum H A := by
  obtain ⟨H,X,Y,_,gap,_⟩ := Note.Statement.builds
  rw [minimum_eq,minimum_eq,minimum_eq] at gap
  exact ⟨H,X.directSum Y,lt_of_le_of_lt (add_nonneg (nonneg H X) (nonneg H Y)) gap⟩

theorem answer (A : J.model.Definable) {q : ℚ} (lo : (0:ℝ) < q)
    (hi : (q:ℝ) < minimum J A) (c : Code) :
    Cheap J (slice J A (level (digit c))) q ↔ ¬(c.eval 0).Dom := by
  rw [cheap_iff,← threshold]
  rcases (level_nonneg (digit c)).eq_or_lt with h|h
  · rw [← h,keep]
    exact iff_of_true hi rfl
  · rw [bottom J _ (erase J A h)]
    exact iff_of_false (not_lt.mpr lo.le) h.ne'

/-- The fixed field is Q. The lattice family, the object being sliced,
    and the positive rational test are all fixed before the machine code. -/
theorem not_enumerable :
    ∃ (H : Family) (A : H.model.Definable) (q : ℚ), 0 < q ∧
      (∀ c : Code, Cheap H (slice H A (level (digit c))) q ↔ ¬(c.eval 0).Dom) ∧
      ¬ REPred fun c : Code => Cheap H (slice H A (level (digit c))) q := by
  obtain ⟨H,A,p⟩ := positive
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn p
  have law := answer H A lo hi
  exact ⟨H,A,q,by exact_mod_cast lo,law,fun re =>
    ComputablePred.halting_problem_not_re 0 (REPred.of_eq re law)⟩

/-- An undecidable instance with BOTH prices' discrete parameters fixed.
    It is not necessary to quantify over different subgroups to get this result. -/
theorem fixed_block :
    ∃ (H : Family) (A : H.model.Definable) (q : ℚ) (t : Finset LocalPerm),
      0 < q ∧ Prices.Block t ∧
      ¬ ComputablePred (fun c : Code => ∃ u : ℝ, GlobalLattices.Builds H.localLattices
        (copies H (slice H A (level (digit c))) t.toList) zero u ∧
        u < (t.card : ℝ) * (-(q:ℝ))) := by
  obtain ⟨H,A,p⟩ := positive
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn p
  obtain ⟨t,ht,u,paid,le⟩ := (cheap_iff H _ _).mpr hi
  refine ⟨H,A,q,t,by exact_mod_cast lo,ht,?_⟩
  intro d
  apply ComputablePred.halting_problem 0
  apply ComputablePred.of_eq d.not
  intro c
  rw [← not_iff_not]
  rw [not_not]
  constructor
  · rintro ⟨v,ok,small⟩
    exact (answer H A lo hi c).mp ⟨t,ht,v,ok,small⟩
  · intro h
    have e := (threshold c).mpr h
    rw [e,keep]
    exact ⟨u,paid,le⟩

end Side.Decision
end
end
