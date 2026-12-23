module
public import Side.Fresh
public import Side.Fold
public import Note.Directed

@[expose] public section
set_option autoImplicit false
noncomputable section
open Discrete Prices GaussianModel.Definable AdelicRecords Filter
open scoped Classical
namespace Side.Actual
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd
variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}

abbrev P (L : GlobalLattices G) := presentation L

theorem absorb (L : GlobalLattices G) : Fold.Absorb LocalPerm (P L).Space := by
  intro x y s hs n hn
  obtain ⟨a,rfl⟩ := (P L).reps x
  obtain ⟨b,rfl⟩ := (P L).reps y
  have all : ∀ᶠ I : Finset Site in atTop, ∀ g ∈ s, g.1 ∈ localPermsOn I :=
    s.eventually_all.2 fun g _ => g.eventually_mem_localPermsOn
  obtain ⟨I,h,fa,fb⟩ := (all.and ((Fresh.fixed a).and (Fresh.fixed b))).exists
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  let i : Site := (⟨n,hn⟩,j)
  have hi : i ∉ I := fun v => hj (Finset.mem_image.mpr ⟨i,v,rfl⟩)
  have card : Fintype.card (Symbol i) = n := ZMod.card _
  have apart : ∀ g ∈ s, ∀ k ∈ s, ∀ u v, g * Fresh.shift i u = k * Fresh.shift i v → u = v := by
    intro g hg k hk u v e
    have eq := congrArg (fun p : LocalPerm => p.1 (0 : SampleSpace) i) e
    change g.1 ((Fresh.shift i u).1 0) i = k.1 ((Fresh.shift i v).1 0) i at eq
    rw [apply_eq_of_mem_localPermsOn (h g hg) _ _ hi,
      apply_eq_of_mem_localPermsOn (h k hk) _ _ hi,
      Fresh.at_self, Fresh.at_self] at eq
    exact add_right_cancel eq
  have fix {A : G.Definable} (f : ∀ b : Symbol i, Fresh.shift i b • A = A) (b : Symbol i) :
      Fresh.shift i b • (P L).tag A = (P L).tag A := congrArg (P L).tag (f b)
  have result := Fold.enlarge s hs (Fresh.shift i) (Fresh.shift_add i) (Fresh.shift_zero i)
    (Fresh.shift_neg i) (fun g hg b => Fresh.commute (h g hg) hi b) apart
    ((P L).tag a) ((P L).tag b) (fix (fa i hi)) (fix (fb i hi))
  rwa [card] at result

theorem transfer (L : GlobalLattices G) (a b : G.Definable) (s : Finset LocalPerm)
    (hs : Block s) (n : ℕ) (hn : 0 < n) :
    ∃ t : Finset LocalPerm, Block t ∧ s ⊆ t ∧ t.card = n*s.card ∧
      rate (P L).relation ((P L).tag a) ((P L).tag b) t 1 =
      rate (P L).relation ((P L).tag a) ((P L).tag b) s n :=
  Fold.exact_rate _ _ _ (absorb L) s hs n hn

/-- Every independent repetition penalty, even one that vanishes at 1
    but is positive at another repetition count, is impossible. -/
theorem no_penalty (L : GlobalLattices G) (a b : (P L).Space)
    (safe : SafeAtZero L.Builds) (α β : ℕ → ℝ) (pa : ∀ n, 0 ≤ α n)
    (hyp : ∀ s : Finset LocalPerm, Block s → ∀ n : ℕ, 0 < n →
      Prices.ceiling LocalPerm (P L).relation a b + (α s.card + β n) ≤
        rate (P L).relation a b s n) (n : ℕ) (hn : 0 < n) : β n ≤ 0 := by
  by_contra! p
  obtain ⟨t,h,k⟩ := Fold.below (P L).relation a b (absorb L) p
  have e := Note.Directed.rate_mono (P L).rules ((P L).quotient_safe.mpr safe)
    a b h h (Finset.Subset.refl t) (Nat.zero_lt_one) hn (one_dvd _)
  exact k.not_ge ((le_trans (by linarith [pa t.card]) (hyp t h n hn)).trans e)

end Side.Actual
end
end
