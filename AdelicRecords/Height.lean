module
public import AdelicRecords.Geometry

@[expose] public section

/-!
# The height read from the chosen answers

The sequence of questions, the predicate J and the bits below are specified
before the Hadamard inequality is used. The inequality proves that the
result is a height. No height is chosen from a nonempty set of solutions.
-/

open NumberField Discrete GaussianModel.Definable

noncomputable section
namespace AdelicRecords
attribute [local instance] priceZero priceAdd
variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}

/-- A type synonym avoids changing any order on a type supplied by the user. -/
def Questions (G : GaussianModel K) := G.Definable × ℚ

instance questionOrder : LinearOrder (Questions G) := by
  classical
  exact linearOrderOfSTO WellOrderingRel

omit [NumberField K] in
theorem wf (G : GaussianModel K) : WellFounded ((· < ·) : Questions G → Questions G → Prop) :=
  WellOrderingRel.isWellOrder.wf

def enumerate (G : GaussianModel K) : Questions G ≃ G.Definable × ℚ := Equiv.refl _

variable (L : GlobalLattices G)

/-- J asks whether the upper comparison can be added to the prefix without
creating a negative return. Its arguments are genuine subspaces and rationals. -/
def J (A : G.Definable) (q : ℚ) : Prop :=
  let P := presentation L
  let code := P.query (enumerate G)
  let i := (enumerate G).symm (A,q)
  let chosen := Prices.greedy LocalPerm P.relation (wf G) code
  Prices.Safe (Prices.Ledger LocalPerm P.relation (insert (code i) (Prices.before chosen i)))

/-- Zero (false) chooses the upper comparison. One chooses its reverse. -/
def answer : G.Definable → ℚ → Bool :=
  (presentation L).answers (wf G) (enumerate G)

theorem answer_eq (A : G.Definable) (q : ℚ) :
    answer L A q = true ↔ ¬ J L A q := by
  classical
  unfold answer Prices.Presented.answers Prices.bit J
  dsimp only
  split <;> simp_all

/-- The value uses only the true answers of this particular run. -/
def height (A : G.Definable) : ℝ := sSup (Prices.lowerBits (answer L A))

/-- The only arithmetic premise at this stage is the price of closed chains.
It will be discharged by the concrete log-volume family. -/
theorem read (had : ∀ r, L.Builds zero zero r → 0 ≤ r) :
    Prices.Compatible LocalPerm L.Builds (height L) ∧
    (∀ A q, answer L A q = true ↔ (q:ℝ) < height L A) ∧
    ∀ A, sInf (Prices.upperBits (answer L A)) = height L A :=
  (presentation L).recover (wf G) (enumerate G) finiteSites (fun {_} t => had _ t)

variable {L} (had : ∀ r, L.Builds zero zero r → 0 ≤ r)

include had

/-- Even at equality the answer is uniquely determined. -/
theorem test_iff (A : G.Definable) (q : ℚ) : J L A q ↔ height L A ≤ (q:ℝ) := by
  rw [← not_lt, ← (read L had).2.1, answer_eq, not_not]

theorem zero_value : height L zero = 0 := (read L had).1.1

theorem price {A B : G.Definable} {r : ℝ} (h : L.Builds A B r) :
    height L B ≤ height L A + r := by
  have p := (read L had).1.2.2.2 A B r h
  linarith

theorem nonneg (A : G.Definable) : 0 ≤ height L A := by
  have p := price had (discardAll A)
  rw [zero_value had, add_zero] at p
  exact p

theorem bounds_on_steps (U : G.steps) : height L (stepSpace U) ≤ Real.log 2 := by
  have p := price had (stepPrice L U)
  rw [zero_value had, zero_add] at p
  exact p

theorem filtration_bound (x : PartitionProfile) (t : ℝ) :
    height L (filtrationStep G x t) ≤ Real.log 2 :=
  bounds_on_steps had ⟨_,⟨(x,t),rfl⟩⟩

theorem additive (A B : G.Definable) :
    height L (A.directSum B) = height L A + height L B :=
  (read L had).1.2.1 A B

theorem permute (g : LocalPerm) (A : G.Definable) :
    height L (g • A) = height L A := (read L had).1.2.2.1 g A

theorem cut_bound (A : G.Definable) {κ : Type} [Fintype κ]
    (p : Matrix κ A.ι (𝓞 K)) s n :
    height L (A.infKer p) + L.index s n p A.sub ≤ height L A + p.hadamardSize := by
  have h := price had (GlobalLattices.Builds.infKer (B := A) p s n)
  linarith

end AdelicRecords
