import TTG.SparseAudit
import TTG.ConditionB
import TTG.Pool
import TTG.VerifierCircuit
import TTG.CodeAudit
import TTG.BooleanOrders
import TTG.Simultaneous
import TTG.Gap

/-!
TTG research note, public entry point. The number-field application imports
all of Mathlib and is also built as a separate default target, TTG.Adelic.
-/
namespace TTG

/-- One view of the main complexity results with a fixed quantifier order. -/
theorem realization (L : Listing) (K : Type*) [Field K] :
    (P = NP ↔ Front.Fixed) ∧
    (P = NP ↔ Probe.BitRealized) ∧
    (P = NP ↔ Compare.UniformRelation) ∧
    (P = NP ↔ ∃ D, MaximalMember (Set.range passSet) D) ∧
    (P = NP ↔ ∃ r, ∀ N, L.rank K N ≤ r) ∧
    (P = NP ↔ L.gap = 0) :=
  ⟨Front.fixed,Probe.bit_equiv,Compare.relation_iff,Front.fixed.trans pass_maximality,
    L.finite_rank K,L.gap_iff.symm⟩

end TTG
