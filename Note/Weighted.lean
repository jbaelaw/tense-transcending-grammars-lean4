module
public import Note.Columns
public import Note.Components

@[expose] public section
noncomputable section
open Gaussian
open scoped NumberField.House
namespace Note.Graph
open Threshold
variable {H : LocalLogVolumeFamily ℚ} {D : Components H}
  {r s t : ℝ} {A : H.model.Definable}

def priceA (u v : Parameters) (z : ℝ) : Constraints :=
  fun {_} [_] => estimatesA u v z
def priceB (u v : Parameters) : Constraints :=
  fun {_} [_] => estimatesB u v

theorem chooseA (rp : 0 < r) (sp : 0 < s) (tp : 0 < t) (sm : t ≤ 1/1000000)
    (a : ∀ u v z, Bound H D (priceA u v z) r s t A) :
    Bound H D (@Threshold.componentA) r s t A := by
  intro gs p μ _ w ι _ m k d le
  apply Filter.Eventually.mono
    (a ⟨N s,1,2⟩ ⟨N r,1,2*L t⟩ (C t) gs p w m k d le)
  intro _ h
  exact specializeA rp sp tp sm h

theorem chooseB (rp : 0 < r) (sp : 0 < s) (tp : 0 < t) (sm : t ≤ 1/1000000)
    (a : ∀ u v, Bound H D (priceB u v) r s t A) :
    Bound H D (@Threshold.componentB) r s t A := by
  intro gs p μ _ w ι _ m k d le
  apply Filter.Eventually.mono (a ⟨1,N s,L t⟩ ⟨1,N r,1⟩ gs p w m k d le)
  intro _ h
  exact specializeB rp sp tp sm (fun _ => Tensor.mass_nonneg) h

end Note.Graph
