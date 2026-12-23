module
public import InvariantPrices.Duality
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Prices
open scoped Classical
namespace Side.Fold
variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]

/-- The repetition coordinate in the duality formula can be realized by a
    genuine finite subgroup, with the exact same two endpoints and budget. -/
def Absorb (G A : Type*) [Group G] [AddCommMonoid A] [DistribMulAction G A] :=
  ∀ (a b : A) (s : Finset G), Block s → ∀ n : ℕ, 0 < n →
    ∃ t : Finset G, Block t ∧ s ⊆ t ∧ t.card = n*s.card ∧
      orb t a = n • orb s a ∧ orb t b = n • orb s b

theorem enlarge {B : Type*} [AddCommGroup B] [Fintype B] (s : Finset G) (hs : Block s)
    (tr : B → G) (plus : ∀ u v, tr (u+v) = tr u * tr v) (z : tr 0 = 1)
    (neg : ∀ u, (tr u)⁻¹ = tr (-u))
    (comm : ∀ g ∈ s, ∀ u, tr u * g = g * tr u)
    (apart : ∀ g ∈ s, ∀ h ∈ s, ∀ u v, g * tr u = h * tr v → u = v)
    (a b : A) (fa : ∀ u, tr u • a = a) (fb : ∀ u, tr u • b = b) :
    ∃ t : Finset G, Block t ∧ s ⊆ t ∧ t.card = Fintype.card B * s.card ∧
      orb t a = Fintype.card B • orb s a ∧ orb t b = Fintype.card B • orb s b := by
  let f := fun p : B × G => p.2 * tr p.1
  let u : Finset (B × G) := univ ×ˢ s
  let t := u.image f
  have inj : Set.InjOn f (↑u : Set (B × G)) := by
    rintro ⟨x,g⟩ hg ⟨y,h⟩ hh e
    have xy := apart g (mem_product.mp hg).2 h (mem_product.mp hh).2 x y e
    subst y
    exact Prod.ext rfl (mul_right_cancel (show g * tr x = h * tr x from e))
  have mem (g : G) : g ∈ t ↔ ∃ x h, h ∈ s ∧ h * tr x = g := by
    simp [t,u,f,Finset.mem_image]
  have sub : s ⊆ t := by
    intro g hg
    exact (mem g).mpr ⟨0,g,hg,by rw [z,mul_one]⟩
  have block : Block t := by
    refine ⟨sub hs.unit,?_,?_⟩
    · intro g hg h hh
      obtain ⟨x,p,hp,rfl⟩ := (mem g).mp hg
      obtain ⟨y,q,hq,rfl⟩ := (mem h).mp hh
      refine (mem _).mpr ⟨x+y,p*q,hs.mul _ hp _ hq,?_⟩
      rw [plus,mul_assoc,mul_assoc,← mul_assoc (tr x),comm q hq x,mul_assoc]
    · intro g hg
      obtain ⟨x,p,hp,rfl⟩ := (mem g).mp hg
      exact (mem _).mpr ⟨-x,p⁻¹,hs.inv _ hp,by rw [mul_inv_rev,neg,comm _ (hs.inv _ hp)]⟩
  have sum (c : A) (fix : ∀ x, tr x • c = c) :
      orb t c = Fintype.card B • orb s c := by
    unfold orb t
    rw [sum_image inj]
    unfold u
    rw [sum_product]
    simp [f,mul_smul,fix]
  refine ⟨t,block,sub,?_,sum a fa,sum b fb⟩
  rw [show t = u.image f from rfl,card_image_of_injOn inj]
  simp [u]

variable (R : Rel A) (a b : A)
theorem exact_rate (absorb : Absorb G A) (s : Finset G) (hs : Block s)
    (n : ℕ) (hn : 0 < n) :
    ∃ t : Finset G, Block t ∧ s ⊆ t ∧ t.card = n*s.card ∧
      rate R a b t 1 = rate R a b s n := by
  obtain ⟨t,ht,hsub,card,e,f⟩ := absorb a b s hs n hn
  exact ⟨t,ht,hsub,card,by simp [rate,card,e,f,one_nsmul]⟩

theorem exact_rates (absorb : Absorb G A) :
    rates G R a b = {r | ∃ t : Finset G, Block t ∧ r = rate R a b t 1} := by
  ext r
  constructor
  · rintro ⟨s,h,n,p,rfl⟩
    obtain ⟨t,k,_,_,e⟩ := exact_rate R a b absorb s h n p
    exact ⟨t,k,e.symm⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨t,h,1,by decide,rfl⟩

theorem one_certificate (absorb : Absorb G A) (lf : LF G)
    (l : Rules G R) (safe : Safe R) (q : ℝ) :
    ¬Safe (Extend G R b a (-q)) ↔
      ∃ t : Finset G, Block t ∧ ∃ c, R (orb t a) (orb t b) c ∧ c < t.card * q := by
  rw [certificate lf l safe]
  constructor
  · rintro ⟨s,hs,n,hn,c,w,k⟩
    obtain ⟨t,ht,_,card,e,f⟩ := absorb a b s hs n hn
    exact ⟨t,ht,c,by rwa [e,f],by simpa [card] using k⟩
  · rintro ⟨s,h,c,w,v⟩
    exact ⟨s,h,1,by decide,c,by simpa [one_nsmul] using w,by simpa using v⟩

/-- A positive independent lower bound at repetition 1 is impossible. -/
theorem below (absorb : Absorb G A) {ε : ℝ} (hp : 0 < ε) :
    ∃ t : Finset G, Block t ∧ rate R a b t 1 < Prices.ceiling G R a b + ε := by
  obtain ⟨r,h,k⟩ := exists_lt_of_csInf_lt (rates_nonempty G R a b)
    (show Prices.ceiling G R a b < Prices.ceiling G R a b + ε by linarith)
  rw [exact_rates R a b absorb] at h
  obtain ⟨t,v,rfl⟩ := h
  exact ⟨t,v,k⟩

theorem independent_impossible (absorb : Absorb G A) (α β : ℕ → ℝ)
    (pa : ∀ n, 0 ≤ α n) (pb : 0 < β 1) :
    ¬ ∀ s : Finset G, Block s → ∀ n : ℕ, 0 < n →
      Prices.ceiling G R a b + (α s.card + β n) ≤ rate R a b s n := by
  intro h
  obtain ⟨t,ht,k⟩ := below R a b absorb pb
  linarith [h t ht 1 (by decide),pa t.card]

end Side.Fold
end
end
