import Side.Budget
import Note.Trace
import Mathlib.Data.Fintype.Perm

/-! The size bound uses the number of added arrows in a negative derivation
    and the sites on which their permutations are supported. -/
open Discrete Prices Note.Pricing AdelicRecords GaussianModel.Definable
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace Side.Actual
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd

theorem support_bound (I : Finset Site) :
    ∃ s : Finset LocalPerm, Block s ∧ s.card ≤ Nat.factorial (Fintype.card (Pattern I)) ∧
      ∀ g : LocalPerm, g.1 ∈ localPermsOn I → g ∈ s := by
  let H := (localPermsOn I).subgroupOf localPerms
  have fh : Finite H := inferInstanceAs (Finite ((localPermsOn I).subgroupOf localPerms))
  have fin : (H : Set LocalPerm).Finite := Set.finite_coe_iff.mp fh
  let s := fin.toFinset
  have mem (g : LocalPerm) : g ∈ s ↔ g.1 ∈ localPermsOn I := fin.mem_toFinset
  have block : Block s := ⟨fin.mem_toFinset.mpr H.one_mem,
    fun _ h _ h' => fin.mem_toFinset.mpr (H.mul_mem (fin.mem_toFinset.mp h) (fin.mem_toFinset.mp h')),
    fun _ h => fin.mem_toFinset.mpr (H.inv_mem (fin.mem_toFinset.mp h))⟩
  refine ⟨s,block,?_,fun g => (mem g).mpr⟩
  have rep (g : ↥s) : ∃ e, extendPerm I e = g.val.1 := (mem _).mp g.property
  choose f hf using rep
  have inj : Function.Injective f := by
    intro g h e
    apply Subtype.ext
    apply Subtype.ext
    exact (hf g).symm.trans ((congrArg _ e).trans (hf h))
  simpa only [Fintype.card_coe,Fintype.card_perm] using Fintype.card_le_of_injective f inj

theorem has_support (l : List LocalPerm) :
    ∃ I : Finset Site, ∀ g ∈ l, g.1 ∈ localPermsOn I := by
  obtain ⟨I,h⟩ := (l.toFinset.eventually_all.2 (fun g _ => g.eventually_mem_localPermsOn)).exists
  exact ⟨I,fun g hg => h g (List.mem_toFinset.mpr hg)⟩

variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}
variable (L : GlobalLattices G) (x y : G.Definable)

theorem trace_bound (safe : SafeAtZero L.Builds) (q r : ℝ) (l : List LocalPerm)
    (tr : Trace LocalPerm (P L).relation ((P L).tag y) ((P L).tag x) (-q) 0 0 r l)
    (neg : r < 0) (I : Finset Site) (supported : ∀ g ∈ l, g.1 ∈ localPermsOn I) :
    ∃ t : Finset LocalPerm, Block t ∧ t.card ≤ l.length * Nat.factorial (Fintype.card (Pattern I)) ∧
      ∃ c : ℝ, L.Builds (stack t 1 x) (stack t 1 y) c ∧ c < t.card * q := by
  obtain ⟨s,hs,small,all⟩ := support_bound I
  have e := (tr.eliminate (P L).rules s hs (fun g h => all g (supported g h))).2
  have z : orb s (0 : (P L).Space) = 0 := by simp [orb]
  rw [z,zero_add,zero_add] at e
  have hn : 0 < l.length := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_smul,Nat.cast_zero,zero_mul,sub_zero] at e
    exact (mul_neg_of_pos_of_neg hs.positive neg).not_ge ((P L).quotient_safe.mpr safe e)
  apply (budget L x y _ q).mp
  refine ⟨s,hs,l.length,hn,Nat.mul_le_mul_left _ small,s.card * (r - l.length * (-q)),?_,?_⟩
  · rw [← (P L).represented,tag_stack,tag_stack]
    exact e
  · push_cast
    nlinarith only [mul_neg_of_pos_of_neg hs.positive neg]

end Side.Actual
