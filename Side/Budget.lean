module
public import Side.Actual
@[expose] public section
set_option autoImplicit false
noncomputable section
open Discrete AdelicRecords GaussianModel.Definable Prices
namespace Side.Actual
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd
variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}
variable (L : GlobalLattices G) (x y : G.Definable)

/-- The concrete, finite list in the original presentation retains all repetitions. -/
def stack (s : Finset LocalPerm) (n : ℕ) (x : G.Definable) : G.Definable :=
  ((List.replicate n s.toList).flatten).foldr (fun g acc => (g • x).directSum acc) zero

theorem tag_list (l : List LocalPerm) :
    (P L).tag (l.foldr (fun g acc => (g • x).directSum acc) zero) =
      (l.map (fun g => g • (P L).tag x)).sum := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.foldr_cons,List.map_cons,List.sum_cons,←ih]
    rfl

theorem tag_stack (s : Finset LocalPerm) (n : ℕ) :
    (P L).tag (stack s n x) = n • orb s ((P L).tag x) := by
  unfold stack
  rw [tag_list]
  simp [List.map_flatten,List.map_replicate,List.sum_flatten,List.sum_replicate,orb]

/-- Stronger than a statement about an infimum. The exact set of fees
    is unchanged, and the original subgroup is retained inside the new one. -/
theorem normalize (s : Finset LocalPerm) (hs : Block s) (n : ℕ) (hn : 0 < n) :
    ∃ t : Finset LocalPerm, Block t ∧ s ⊆ t ∧ t.card = n*s.card ∧
      ∀ c : ℝ, L.Builds (stack s n x) (stack s n y) c ↔
        L.Builds (stack t 1 x) (stack t 1 y) c := by
  obtain ⟨t,ht,u,e,v,w⟩ := absorb L ((P L).tag x) ((P L).tag y) s hs n hn
  refine ⟨t,ht,u,e,fun c => ?_⟩
  rw [← (P L).represented,← (P L).represented (stack t 1 x) (stack t 1 y),
    tag_stack,tag_stack,tag_stack,tag_stack,one_nsmul,one_nsmul,v,w]

/-- Exact finite budget equivalence, for all cutoff values, also when B = 0. -/
theorem budget (B : ℕ) (q : ℝ) :
    (∃ s : Finset LocalPerm, Block s ∧ ∃ n : ℕ, 0 < n ∧ n*s.card ≤ B ∧
      ∃ c, L.Builds (stack s n x) (stack s n y) c ∧ c < ((n*s.card:ℕ):ℝ)*q) ↔
    ∃ t : Finset LocalPerm, Block t ∧ t.card ≤ B ∧
      ∃ c, L.Builds (stack t 1 x) (stack t 1 y) c ∧ c < t.card*q := by
  constructor
  · rintro ⟨s,hs,n,hn,le,c,paid,strict⟩
    obtain ⟨t,ht,_,e,h⟩ := normalize L x y s hs n hn
    exact ⟨t,ht,e.le.trans le,c,(h c).mp paid,by rwa [e]⟩
  · rintro ⟨t,ht,le,c,paid,strict⟩
    exact ⟨t,ht,1,Nat.zero_lt_one,by simpa using le,c,paid,by simpa using strict⟩

end Side.Actual
end
end
