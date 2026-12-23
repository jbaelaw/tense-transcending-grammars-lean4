import TTG.Prices

/-! The pointwise minimum is obtained from attained price duality, with
the endpoints exchanged. Its additivity is a conclusion only under Sim. -/
noncomputable section
open scoped Classical
open Prices
namespace TTG
namespace System
variable {G X A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable (M : System G X A)

def baseMin (a : A) : ℝ := -Prices.ceiling G M.R a 0
def m := M.baseMin ∘ M.tag

theorem minCore (a : A) :
    ∃ f : A → ℝ, Value G M.R f ∧ f a = M.baseMin a := by
  obtain ⟨f,v,h⟩ := (maximum_difference M.lf M.rules M.safe a 0).1
  exact ⟨f,v,by simp [baseMin,h,v.zero]⟩

theorem lowerCore {f : A → ℝ} (v : Value G M.R f) (a : A) : M.baseMin a ≤ f a := by
  have h := v.bound M.rules a 0
  rw [v.zero] at h
  unfold baseMin
  linarith

theorem attained (x : X) : ∃ h ∈ M.H, h x = M.m x := by
  obtain ⟨f,v,e⟩ := M.minCore (M.tag x)
  exact ⟨_,⟨f,v,rfl⟩,e⟩

theorem lower {h : X → ℝ} (a : h ∈ M.H) : M.m ≤ h := by
  obtain ⟨f,v,rfl⟩ := a
  exact fun x => M.lowerCore v (M.tag x)

theorem infimum (x : X) : M.m x = sInf ((fun h => h x) '' M.H) := by
  obtain ⟨f,v,e⟩ := M.attained x
  have min : IsLeast ((fun h => h x) '' M.H) (M.m x) := by
    refine ⟨⟨f,v,e⟩,?_⟩
    rintro _ ⟨h,vh,rfl⟩
    exact M.lower vh x
  exact min.csInf_eq.symm

theorem min_output (x : X) : IsLeast (Set.range fun π => M.η π x) (M.m x) := by
  obtain ⟨h,v,e⟩ := M.attained x
  obtain ⟨π,le⟩ := M.below v
  refine ⟨⟨π,le_antisymm ((le x).trans e.le) (M.lower (M.record π).1 x)⟩,?_⟩
  rintro _ ⟨p,rfl⟩; exact M.lower (M.record p).1 x

theorem empty_iff (t : Q X) : M.emptyJ t ↔ t ∈ bounds M.m := by
  rw [M.unconditioned]
  constructor
  · rintro ⟨_,⟨h,v,rfl⟩,sub⟩
    exact (M.lower v t.1).trans (@sub t rfl)
  · intro h
    obtain ⟨g,v,e⟩ := M.attained t.1
    exact ⟨_,⟨g,v,rfl⟩,Set.singleton_subset_iff.mpr (e.le.trans h)⟩

def Agree (π : Visit (Q X)) := ∀ t, M.J π t ↔ M.emptyJ t
def Sim := ∃ h, IsLeast M.H h
def OrdIndependent := ∀ π τ, M.η π = M.η τ

theorem agreement (π : Visit (Q X)) : M.Agree π ↔ M.η π = M.m := by
  simp only [Agree,decision,empty_iff]
  constructor
  · intro h
    exact le_antisymm ((ordering _ _).mpr (fun t ht => (h t).mpr ht)) (M.lower (M.record π).1)
  · intro e; rw [e]; exact fun _ => Iff.rfl

theorem sim_min : M.Sim ↔ M.m ∈ M.H := by
  constructor
  · rintro ⟨f,v,le⟩
    have e : f = M.m := by
      refine le_antisymm (fun x => ?_) (M.lower v)
      obtain ⟨h,vh,eq⟩ := M.attained x
      exact (le vh x).trans eq.le
    exact e ▸ v
  · exact fun h => ⟨_,h,fun _ v => M.lower v⟩

theorem order_iff : M.OrdIndependent ↔ M.Sim := by
  constructor
  · intro eq
    let p : Visit (Q X) := Classical.arbitrary _
    refine ⟨M.η p,(M.record p).1,?_⟩
    intro f v
    obtain ⟨π,h⟩ := M.below v
    rw [eq p π]
    exact h
  · rintro ⟨f,v,le⟩ p q
    have eq (π) := (M.minimal π).2 f v (le (M.record π).1)
    exact (eq p).symm.trans (eq q)

variable [Add X]
def defect (a b : X) := M.m (a+b) - M.m a - M.m b

theorem plus {h : X → ℝ} (hom : ∀ a b, M.tag (a+b) = M.tag a + M.tag b) (v : h ∈ M.H)
    (a b : X) : h (a+b) = h a + h b := by
  obtain ⟨f,v,rfl⟩ := v
  simp [hom,v.plus]

theorem defect_min (hom : ∀ a b, M.tag (a+b) = M.tag a + M.tag b) (a b : X) :
    IsLeast (Set.range fun π => M.η π a - M.m a + (M.η π b - M.m b)) (M.defect a b) ∧
    0 ≤ M.defect a b := by
  obtain ⟨⟨p,h⟩,k⟩ := M.min_output (a+b)
  change M.η p (a+b) = M.m (a+b) at h
  rw [M.plus hom (M.record p).1] at h
  unfold defect
  refine ⟨⟨⟨p,by linarith⟩,?_⟩,by
    linarith [M.lower (M.record p).1 a,M.lower (M.record p).1 b]⟩
  rintro _ ⟨q,rfl⟩
  have e : M.m (a+b) ≤ M.η q (a+b) := k ⟨q,rfl⟩
  rw [M.plus hom (M.record q).1] at e
  linarith

theorem add_iff (hom : ∀ a b, M.tag (a+b) = M.tag a + M.tag b) :
    (∀ a b, M.defect a b = 0) ↔ M.m ∈ M.H := by
  constructor
  · intro h
    refine ⟨M.baseMin,⟨?_,?_,?_,?_⟩,rfl⟩
    · obtain ⟨f,v,e⟩ := M.minCore 0
      exact e.symm.trans v.zero
    · intro a b
      obtain ⟨x,rfl⟩ := M.onto a
      obtain ⟨y,rfl⟩ := M.onto b
      have d := h x y
      simp only [defect,m,Function.comp_apply,hom] at d
      linarith
    · intro g a
      obtain ⟨f,hf,e⟩ := M.minCore a
      obtain ⟨k,hk,r⟩ := M.minCore (g • a)
      exact le_antisymm ((M.lowerCore hf _).trans ((hf.inv g a).trans e).le)
        ((M.lowerCore hk _).trans ((hk.inv g a).symm.trans r).le)
    · intro a b c step
      obtain ⟨f,hf,e⟩ := M.minCore a
      linarith [M.lowerCore hf b,hf.pay step]
  · intro v a b
    rw [defect,M.plus hom v]
    ring

/-- The six statements of §5 are all equivalent to simultaneous minimality. -/
theorem sim_equiv (hom : ∀ a b, M.tag (a+b) = M.tag a + M.tag b) :
    ((∀ a b, M.defect a b = 0) ↔ M.Sim) ∧
    (M.m ∈ M.H ↔ M.Sim) ∧
    ((∃ π, M.Agree π) ↔ M.Sim) ∧
    ((∀ π, M.Agree π) ↔ M.Sim) ∧
    (M.OrdIndependent ↔ M.Sim) := by
  have one (p) (h : M.Agree p) : M.Sim :=
    M.sim_min.mpr ((M.agreement p).mp h ▸ (M.record p).1)
  have all (h : M.Sim) (p) : M.Agree p :=
    (M.agreement p).mpr ((M.minimal p).2 _ (M.sim_min.mp h) (M.lower (M.record p).1)).symm
  let p : Visit (Q X) := Classical.arbitrary _
  exact ⟨(M.add_iff hom).trans M.sim_min.symm,M.sim_min.symm,
    ⟨fun ⟨q,h⟩ => one q h,fun h => ⟨p,all h p⟩⟩,⟨fun h => one p (h p),all⟩,M.order_iff⟩

def direct {R : Rel A} (r : Rules G R) (lf : LF G) (s : Safe R) : System G A A :=
  ⟨R,r,lf,s,id,Function.surjective_id⟩

theorem direct_H {R : Rel A} (r : Rules G R) (lf : LF G) (s : Safe R) :
    (direct r lf s).H = {f | Value G R f} := by
  ext f
  exact ⟨fun ⟨g,v,e⟩ => by rw [e]; exact v,fun v => ⟨f,v,rfl⟩⟩

end System
end TTG
