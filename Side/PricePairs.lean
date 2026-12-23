import TTG.Adelic

/-! Addendum to TTG v5. Rational price questions at the beginning of a visit.
    Run from TTGLean-v5/Project using the companion check.sh.
    No claim about how to decide the one-question predicates. -/
set_option autoImplicit false
noncomputable section
open TTG TTG.System Prices
namespace TTG.SideReview
variable {G X A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable (M : System G X A)

/-- The first two queries are s,t. The first is accepted and the second rejected. -/
def firstWins (s t : Q X) : Prop :=
  ∃ π : Visit (Q X), (∀ w, π.lt w t ↔ w = s) ∧ M.J π s ∧ ¬ M.J π t

def swap (s t : Q X) : Prop := firstWins M s t ∧ firstWins M t s

theorem firstWins_iff (s t : Q X) :
    firstWins M s t ↔ M.emptyJ s ∧ ¬ Fits M.family {s,t} := by
  constructor
  · rintro ⟨π,ord,yes,no⟩
    have hs := (M.decision π s).mp yes
    refine ⟨(M.unconditioned s).mpr ((M.fit_all π).restrict
      (Set.singleton_subset_iff.mpr hs)), fun both => no ?_⟩
    apply (M.decision π t).mpr
    apply (M.actual_run π t).mpr
    apply both.restrict
    refine Set.insert_subset (by simp) ?_
    intro w hw
    have hw' := (ord w).mp hw.1
    simp [hw']
  · rintro ⟨hs,bad⟩
    have one := (M.unconditioned s).mp hs
    have ne : t ≠ s := by
      rintro rfl
      exact bad (by simpa using one)
    obtain ⟨π,h⟩ := Visit.prescribe {s} t ne
    have ord : ∀ w, π.lt w t ↔ w = s := h
    have ini : π.Initial {s} := by
      intro x y lt hy
      exact (ord x).mp (Visit.trans lt ((ord y).mpr hy))
    have yes := (M.actual_run π).first ini one (Set.mem_singleton s)
    refine ⟨π,ord,(M.decision π s).mpr yes,fun ok => bad ?_⟩
    exact (M.fit_all π).restrict (Set.insert_subset yes
      (Set.singleton_subset_iff.mpr ((M.decision π t).mp ok)))

theorem swap_iff (s t : Q X) :
    swap M s t ↔ M.emptyJ s ∧ M.emptyJ t ∧ ¬ Fits M.family {s,t} := by
  rw [swap,firstWins_iff,firstWins_iff,Set.pair_comm t s]
  tauto

/-- A finite joint transition certifies a strict lower bound on the minimum.
    The conclusion does not require a minimizing transition. -/
def plan (x : X) (v : ℝ) : Prop :=
  ∃ s : Finset G, Block s ∧ ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ,
    M.R (n • orb s (M.tag x)) 0 c ∧ c < (n * (s.card : ℝ)) * (-v)

theorem plan_iff (x : X) (v : ℝ) : plan M x v ↔ v < M.m x := by
  have eq : plan M x v ↔ ¬Safe (Extend G M.R 0 (M.tag x) (-(-v))) := by
    rw [certificate M.lf M.rules M.safe (M.tag x) 0 (-v)]
    simp only [plan,show ∀ s : Finset G, orb s (0:A) = 0 from
      fun s => by simp [orb],smul_zero]
  rw [eq,extend_iff M.lf M.rules]
  constructor
  · intro bad
    by_contra! le
    obtain ⟨f,h,e⟩ := M.minCore (M.tag x)
    change M.baseMin (M.tag x) ≤ v at le
    exact bad ⟨f,h,by rw [h.zero,e]; linarith⟩
  · rintro lt ⟨f,h,k⟩
    have low := M.lowerCore h (M.tag x)
    change v < M.baseMin (M.tag x) at lt
    rw [h.zero] at k
    linarith

private theorem mem_bounds_for_review (f : X → ℝ) (x : X) (q : ℚ) :
    (x,q) ∈ bounds f ↔ f x ≤ (q:ℝ) := Iff.rfl

variable [Add X]

/-- Exact margin test. Only the two individual feasibility predicates and a
    single joint transition are used. This proof supplies no upper bound on s,n. -/
theorem strict_margin (x y : X) (d : ℝ) :
    d < M.defect x y ↔
      ∃ q r : ℚ, M.emptyJ (x,q) ∧ M.emptyJ (y,r) ∧
        plan M (x+y) ((q:ℝ) + r + d) := by
  simp only [empty_iff,mem_bounds_for_review,plan_iff,defect]
  constructor
  · intro gap
    obtain ⟨q,hq,uq⟩ := exists_rat_btwn (show M.m x < M.m (x+y) - M.m y - d by linarith)
    obtain ⟨r,hr,ur⟩ := exists_rat_btwn (show M.m y < M.m (x+y) - q - d by linarith)
    exact ⟨q,r,hq.le,hr.le,by linarith⟩
  · rintro ⟨q,r,hq,hr,g⟩
    linarith

theorem common_min_iff (hom : ∀ x y, M.tag (x+y) = M.tag x + M.tag y) (x y : X) :
    M.defect x y = 0 ↔ ∃ h ∈ M.H, h x = M.m x ∧ h y = M.m y := by
  have pos := (M.defect_min hom x y).2
  unfold defect at *
  constructor
  · intro z
    obtain ⟨h,v,hxy⟩ := M.attained (x+y)
    rw [M.plus hom v] at hxy
    have hx := M.lower v x
    have hy := M.lower v y
    exact ⟨h,v,by linarith,by linarith⟩
  · rintro ⟨h,v,hx,hy⟩
    have hxy := M.lower v (x+y)
    rw [M.plus hom v] at hxy
    linarith

theorem defect_iff_swap (hom : ∀ x y, M.tag (x+y) = M.tag x + M.tag y) (x y : X) :
    0 < M.defect x y ↔ ∃ q r : ℚ, swap M (x,q) (y,r) := by
  constructor
  · intro g
    obtain ⟨q,r,hq,hr,planxy⟩ := (strict_margin M x y 0).mp g
    refine ⟨q,r,(swap_iff M _ _).mpr ⟨hq,hr,?_⟩⟩
    rintro ⟨_,⟨h,v,rfl⟩,sub⟩
    have ax : h x ≤ (q:ℝ) := @sub (x,q) (by simp)
    have ay : h y ≤ (r:ℝ) := @sub (y,r) (by simp)
    have lo := M.lower v (x+y)
    rw [M.plus hom v] at lo
    linarith [(plan_iff M _ _).mp planxy]
  · rintro ⟨q,r,flip⟩
    obtain ⟨ax,ay,bad⟩ := (swap_iff M _ _).mp flip
    by_contra! le
    obtain ⟨h,v,hx,hy⟩ := (common_min_iff M hom x y).mp
      (le_antisymm le (M.defect_min hom x y).2)
    have hq : M.m x ≤ (q:ℝ) := (M.empty_iff (x,q)).mp ax
    have hr : M.m y ≤ (r:ℝ) := (M.empty_iff (y,r)).mp ay
    exact bad ⟨_,⟨h,v,rfl⟩,Set.insert_subset (hx.le.trans hq)
      (Set.singleton_subset_iff.mpr (hy.le.trans hr))⟩

theorem additive_iff (hom : ∀ x y, M.tag (x+y) = M.tag x + M.tag y) :
    (∀ x y, M.m (x+y) = M.m x + M.m y) ↔
      ∀ x y, ¬ ∃ q r : ℚ, swap M (x,q) (y,r) := by
  simp only [← defect_iff_swap M hom,not_lt]
  constructor
  · intro h x y
    unfold defect
    linarith [h x y]
  · intro h x y
    have le := h x y
    have ge := (M.defect_min hom x y).2
    unfold defect at le ge
    linarith

end TTG.SideReview

namespace TTG.SideReview
open Discrete GaussianModel.Definable AdelicRecords TTG.Adelic
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd

/-- Specialization to the original Builds system for every fixed family. -/
theorem builds_pair_test {K : Type} [Field K] [NumberField K]
    (L : Gaussian.LocalLogVolumeFamily K) :
    (∀ x y : L.model.Definable, (prices L).m (x.directSum y) =
      (prices L).m x + (prices L).m y) ↔
      ∀ x y, ¬ ∃ q r : ℚ, swap (prices L) (x,q) (y,r) :=
  additive_iff (prices L) (fun _ _ => rfl)

end TTG.SideReview

#print axioms TTG.SideReview.firstWins_iff
#print axioms TTG.SideReview.swap_iff
#print axioms TTG.SideReview.plan_iff
#print axioms TTG.SideReview.strict_margin
#print axioms TTG.SideReview.common_min_iff
#print axioms TTG.SideReview.defect_iff_swap
#print axioms TTG.SideReview.additive_iff
#print axioms TTG.SideReview.builds_pair_test
