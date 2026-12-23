import Note.Examples
import TTG.Simultaneous
import Note.BooleanHeight

noncomputable section
open TTG Prices
namespace Note.Readings
section
variable {G A X : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable (M : TTG.System G X A)

def single (a : X) := {c : ℝ | ∃ q : ℚ, M.emptyJ (a,q) ∧ c=q}
def joint (a b : X) := {c : ℝ | ∃ q r : ℚ,
    (∃ h ∈ M.H, h a ≤ (q:ℝ) ∧ h b ≤ (r:ℝ)) ∧ c = (q:ℝ)+(r:ℝ)}

theorem read {s : Set ℝ} {v : ℝ} (low : ∀ x ∈ s, v ≤ x)
    (approx : ∀ x > v, ∃ y ∈ s, y < x) : sInf s = v := by
  obtain ⟨x,h,_⟩ := approx (v+1) (by linarith)
  apply le_antisymm _ (le_csInf ⟨_,h⟩ (fun _ a => low _ a))
  by_contra! b
  obtain ⟨w,m,p⟩ := approx _ b
  exact p.not_ge (csInf_le ⟨v,fun _ t => low _ t⟩ m)

theorem single_price (a : X) : sInf (single M a) = M.m a := by
  apply read
  · rintro _ ⟨q,h,rfl⟩
    exact (M.empty_iff (a,q)).mp h
  · intro x h
    obtain ⟨q,p,u⟩ := exists_rat_btwn h
    refine ⟨(q:ℝ),⟨q,?_,rfl⟩,u⟩
    rw [M.empty_iff]
    exact p.le

theorem rejected (π) {h : X → ℝ} (v : h ∈ M.H) (t)
    (ok : M.prior π t ⊆ TTG.System.bounds h) :
    ∀ s, π.lt s t → M.ans π s = true → (s.2:ℝ) < h s.1 := by
  intro s lt no
  have test := ((M.record π).2.1 s).mp no
  exact M.forced π v s (fun _ k => ok ⟨Visit.trans k.1 lt,k.2⟩) (not_le.mpr test)

variable [Add X]
theorem joint_price (hom : ∀ a b, M.tag (a+b) = M.tag a + M.tag b) (a b : X) :
    sInf (joint M a b) = M.m (a+b) := by
  apply read
  · rintro _ ⟨q,r,⟨h,v,p,l⟩,rfl⟩
    have h1 := M.lower v (a+b)
    rw [M.plus hom v] at h1
    exact h1.trans (add_le_add p l)
  · intro x k
    obtain ⟨h,v,e⟩ := M.attained (a+b)
    rw [M.plus hom v] at e
    obtain ⟨q,p,l⟩ := exists_rat_btwn (show h a < x-h b by linarith)
    obtain ⟨r,s,t⟩ := exists_rat_btwn (show h b < x-q by linarith)
    exact ⟨_,⟨q,r,⟨h,v,p.le,s.le⟩,rfl⟩,by linarith⟩

theorem joint_defect (hom : ∀ a b, M.tag (a+b) = M.tag a + M.tag b) (a b : X) :
    M.defect a b = sInf (joint M a b) - sInf (single M a) - sInf (single M b) := by
  rw [joint_price M hom,single_price,single_price];rfl
end

section
open EtaVoyage EtaVoyage.Tense
def shear (v : Assignment 2) : Assignment 2 := ![v 0,Bool.xor (v 0) (v 1)]

theorem noncoordinate :
    Function.Bijective shear ∧
    ¬∃ w : Tense 2, shear '' {v | Extends Foundations.pinY v} = {v | Extends w v} := by
  have inv : Function.Involutive shear := by
    intro v;funext i;fin_cases i <;> simp [shear]
  refine ⟨inv.bijective,?_⟩
  rintro ⟨w,eq⟩
  have diag (b : Bool) : Extends w (fun _ => b) := by
    change (fun _ => b) ∈ {v | Extends w v}
    rw [←eq]
    refine ⟨![b,false],?_,?_⟩
    · intro i a h
      fin_cases i <;> simp [Foundations.pinY,Tense.refine,Tense.empty] at h
      exact h.symm
    · funext i;fin_cases i <;> simp [shear]
  have bad : ![false,true] ∈ shear '' {v | Extends Foundations.pinY v} := by
    rw [eq]
    intro i b h
    have a : false=b := diag false i b h
    have c : true=b := diag true i b h
    exact (Bool.false_ne_true (a.trans c.symm)).elim
  obtain ⟨v,h,e⟩ := bad
  have right : v 1 = false := h 1 false rfl
  have b : v 0 = false := congrFun e 0
  have d : Bool.xor (v 0) (v 1) = true := congrFun e 1
  simp [b,right] at d

theorem admissible_not_least :
    ∃ h, BooleanHeight.Height (n:=1) (fun _ => false) h ∧
      BooleanHeight.σ (n:=1) (fun _ => false) Tense.empty < h Tense.empty := by
  let F : Formula 1 := fun _ => false
  have o : TTG.Boolean.Open (Tense.empty : Tense 1) := ⟨0,by simp [holes,Tense.empty]⟩
  refine ⟨_,BooleanHeight.large_admissible F,?_⟩
  change BooleanHeight.σ F _ < _
  rw [BooleanHeight.σ,←BooleanHeight.self_return,BooleanHeight.large,ite_eq_left o]
  norm_num [BooleanHeight.realBit,F]

end
end Note.Readings
