import EtaVoyage.Observation

/-! Finite row descriptions with quantification inside each input half.
    All bounds are independent of the length of the word. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Side

/-- A natural number of possible row functions. -/
def Rows {X Y : Type} (n : ℕ) (R : X → Y → Prop) : Prop :=
  ∃ c : X → Fin n, ∀ x x', c x = c x' → ∀ y, R x y ↔ R x' y

namespace Rows
variable {X Y U V : Type} {r s : ℕ} {R S : X → Y → Prop}

theorem make {C : Type} [Fintype C] (c : X → C)
    (h : ∀ x x', c x = c x' → ∀ y, R x y ↔ R x' y)
    (hc : Fintype.card C ≤ r) : Rows r R :=
  ⟨fun x => Fin.castLE hc (Fintype.equivFin C (c x)),fun x x' e =>
    h x x' ((Fintype.equivFin C).injective (Fin.ext (congrArg (fun j : Fin r => j.val) e)))⟩

theorem weaken (a : Rows r R) (h : r ≤ s) : Rows s R := by
  obtain ⟨c,p⟩ := a
  exact make c p (by simpa)

theorem cong (a : Rows r R) (h : ∀ x y, S x y ↔ R x y) : Rows r S := by
  obtain ⟨c,p⟩ := a
  exact ⟨c,fun x x' e y => (h x y).trans ((p x x' e y).trans (h x' y).symm)⟩

theorem pull (a : Rows r R) (f : U → X) (g : V → Y) :
    Rows r (fun i j => R (f i) (g j)) := by
  obtain ⟨c,p⟩ := a
  exact ⟨c ∘ f,fun _ _ e _ => p _ _ e _⟩

theorem left (p : X → Prop) : Rows 2 (fun x (_ : Y) => p x) := by
  apply make (fun x => decide (p x))
  · intro x x' h _
    simpa using congrArg (fun b : Bool => b = true) h
  · simp

theorem right (p : Y → Prop) : Rows 2 (fun (_ : X) y => p y) :=
  ⟨fun _ => 0,fun _ _ _ _ => Iff.rfl⟩

theorem unary (a : Rows r R) (F : Prop → Prop) : Rows r (fun x y => F (R x y)) := by
  obtain ⟨c,p⟩ := a
  exact ⟨c,fun x x' e y => by dsimp only; rw [p x x' e y]⟩

theorem binary (a : Rows r R) (b : Rows s S) (F : Prop → Prop → Prop) :
    Rows (r*s) (fun x y => F (R x y) (S x y)) := by
  obtain ⟨c,p⟩ := a
  obtain ⟨d,q⟩ := b
  apply make (fun x => (c x,d x))
  · intro x x' e y
    rw [p x x' (congrArg Prod.fst e) y,q x x' (congrArg Prod.snd e) y]
  · simp

theorem exL {R : (X × U) → Y → Prop} (a : Rows r R) :
    Rows (2^r) (fun x y => ∃ u, R (x,u) y) := by
  obtain ⟨c,p⟩ := a
  let f := fun x : X => fun i : Fin r => decide (∃ u : U, c (x,u) = i)
  apply make f
  · have imp {x x' : X} (e : f x = f x') (y : Y) :
        (∃ u, R (x,u) y) → ∃ u, R (x',u) y := by
      rintro ⟨u,hu⟩
      have t : (∃ v, c (x,v) = c (x,u)) ↔ (∃ v, c (x',v) = c (x,u)) := by
        simpa [f] using congrArg (fun b : Bool => b = true) (congrFun e (c (x,u)))
      obtain ⟨v,hv⟩ := t.mp ⟨u,rfl⟩
      exact ⟨v,(p _ _ hv.symm y).mp hu⟩
    exact fun _ _ e y => ⟨imp e y,imp e.symm y⟩
  · simp

theorem exR {R : X → (Y × V) → Prop} (a : Rows r R) :
    Rows r (fun x y => ∃ v, R x (y,v)) := by
  obtain ⟨c,p⟩ := a
  exact ⟨c,fun _ _ e _ => exists_congr fun _ => p _ _ e _⟩

theorem finite {I : Type} [Fintype I] (R : I → X → Y → Prop) (b : I → ℕ)
    (all : ∀ i, Rows (b i) (R i)) :
    Rows (∏ i, b i) (fun x y => ∀ i, R i x y) := by
  choose c h using all
  apply make (fun x i => c i x)
  · exact fun x x' e y => forall_congr' (fun i => h i _ _ (congrFun e i) _)
  · simp [Fintype.card_pi]

theorem union {I : Type} [Fintype I] (R : I → X → Y → Prop)
    (b : ℕ) (all : ∀ i, Rows b (R i)) :
    Rows (b ^ Fintype.card I) (fun x y => ∃ i, R i x y) := by
  choose c h using all
  apply make (fun x i => c i x)
  · exact fun x x' e y => exists_congr (fun i => h i _ _ (congrFun e i) _)
  · simp

end Rows
end Side
