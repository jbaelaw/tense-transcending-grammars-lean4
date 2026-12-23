import TTG.Patch
import Mathlib.Tactic.DeriveCountable
import Mathlib.Basic.Countable.Basic

open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG

deriving instance Countable for EtaVoyage.Observation.Formula

instance : Countable Problem :=
  Function.Injective.countable (f:=fun p : Problem => (Query.mk p.n p.F EtaVoyage.Tense.empty).encode)
    (by
      rintro ⟨n,F⟩ ⟨m,G⟩ h
      cases Query.encode_injective h
      rfl)

instance grammarCountable : Countable Grammar := by
  let code : Grammar → Σ r : ℕ, Σ a : Fin r → ℕ,
      ((i : Fin r) → Formula (wordSignature a) false (a i)) × Formula (wordSignature a) true 0 :=
    fun g => ⟨g.count,g.arity,g.program.rule,g.program.readout⟩
  have inj : Function.Injective code := by
    rintro ⟨r,h,a,⟨p,q⟩⟩ ⟨s,k,b,⟨u,v⟩⟩ e
    simp only [code,Sigma.mk.injEq] at e
    obtain ⟨rfl,e⟩ := e
    cases eq_of_heq e
    rfl
  exact inj.countable

theorem enumerations : (∃ F : ℕ → Problem, Function.Surjective F) ∧
    (∃ G : ℕ → Grammar, Function.Surjective G) := by
  have : Nonempty Problem := ⟨⟨1,Circuit.out 0⟩⟩
  have : Nonempty Grammar := ⟨reject⟩
  exact ⟨exists_surjective_nat _,exists_surjective_nat _⟩
end TTG
