module
public import New.Model.Adelic.Lattices.Hadamard
public import AdelicRecords.Height

@[expose] public section

/-!
# Existence of an adelic model by binary comparison

The lattice compatibility argument uses the normalization in the original
abc-lean Adelic/Main.lean (6b1a33c, Apache-2.0). The height field is instead
the specified supremum of the chosen lower answers. This file imports
neither of the two original existence modules.
-/

open Discrete GaussianModel.Definable
open scoped NNReal

noncomputable section
namespace AdelicRecords

variable {K : Type} [Field K] [NumberField K]

/-- Compatibility with the original height problem, now witnessed by the lower cut.
The model below uses this same function transparently, so its height equation is rfl. -/
theorem height_exists {G : GaussianModel K} (L : GlobalLattices G)
    (had : ∀ c, L.Builds zero zero c → 0 ≤ c) :
    ∃ η : G.Definable → ℝ, (∀ A B c, L.Builds A B c → η B ≤ η A + c) ∧
      (∀ A B, η (A.directSum B) = η A + η B) ∧ ∀ (g : LocalPerm) A, η (g • A) = η A :=
  ⟨height L, fun _ _ _ p => price had p, additive had, permute had⟩

/-- Build every field of the original structure from the log volumes.
There is no parameter for a height or for a separator. -/
def ofFamily (h : Gaussian.LocalLogVolumeFamily K) : AdelicModel K := by
  let G := h.model
  let c := h.normalizingFactor
  let L : GlobalLattices G := h.localLattices
  have steps (𝔭 ζ a) : (L 𝔭).lattice ((G.filtration (.ofCoeffs ζ)).step a) =
      (h.Δ 𝔭).stepLattice (Gaussian.frame 1 (c • ζ, -a)) := by
    simpa [Gaussian.frame, PartitionProfile.ofCoeffs_smul] using!
      congrArg (·.1) (h.localLattices_step 𝔭 (c • .ofCoeffs ζ, -a))
  exact {
    toGaussianModel := G
    dense := h.dense_isDefinableFrom
    dist_truncate_sq_le x := h.dist_truncate_sq_le (c • x)
    lattices := L
    lattice_step_mem_uIcc 𝔭 ξ ζ a b := by
      simp only [steps, smul_add, neg_add]
      exact (h.Δ 𝔭).stepLattice_add_mem_uIcc 1 (c • ξ, -a) (c • ζ, -b) 1
    η := height L
    η_add := additive h.hadamardBound
    η_infKer_add_le A _ _ p s n := cut_bound h.hadamardBound A p s n
    η_smul := permute h.hadamardBound }

/-- The public height in the new structure is definitionally the specified cut. -/
theorem eta_def (h : Gaussian.LocalLogVolumeFamily K) (A : h.model.Definable) :
    (ofFamily h).η A = sSup (Prices.lowerBits (answer h.localLattices A)) := rfl

/-- Extra information about this particular adelic model. These laws do not
follow merely by projecting the three height fields of an arbitrary model. -/
structure Recorded (M : AdelicModel K) : Prop where
  lower : ∀ A, M.η A = sSup (Prices.lowerBits (answer M.lattices A))
  upper : ∀ A, M.η A = sInf (Prices.upperBits (answer M.lattices A))
  bit : ∀ A (q : ℚ), answer M.lattices A q = true ↔ (q:ℝ) < M.η A
  test : ∀ A (q : ℚ), J M.lattices A q ↔ M.η A ≤ (q:ℝ)
  meets : ∀ A B c, M.lattices.Builds A B c → M.η B ≤ M.η A + c
  at_zero : M.η zero = 0
  positive : ∀ A, 0 ≤ M.η A
  step : ∀ x t, M.η (filtrationStep M.toGaussianModel x t) ≤ Real.log 2

theorem recorded (h : Gaussian.LocalLogVolumeFamily K) : Recorded (ofFamily h) where
  lower := eta_def h
  upper A := ((read h.localLattices h.hadamardBound).2.2 A).symm
  bit := (read h.localLattices h.hadamardBound).2.1
  test := test_iff h.hadamardBound
  meets _ _ _ t := price h.hadamardBound t
  at_zero := zero_value h.hadamardBound
  positive := nonneg h.hadamardBound
  step := filtration_bound h.hadamardBound

/-- The strengthened existence statement has only the number-field parameters. -/
theorem exists_recorded (K : Type) [Field K] [NumberField K] :
    ∃ M : AdelicModel K, Recorded M := by
  obtain ⟨h⟩ := Gaussian.LocalLogVolumeFamily.nonempty K
  exact ⟨ofFamily h, recorded h⟩

/-- Exact target of the original adelic existence theorem, in a fresh namespace. -/
theorem nonempty (K : Type) [Field K] [NumberField K] : Nonempty (AdelicModel K) := by
  obtain ⟨M, _⟩ := exists_recorded K
  exact ⟨M⟩

end AdelicRecords
