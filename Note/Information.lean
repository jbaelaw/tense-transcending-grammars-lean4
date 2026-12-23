module
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Note.Information
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (M : X →+ Y)

abbrev E (p : Y × X) := p.1
abbrev coupled (p : Y × X) := p.1 + M p.2
abbrev residue (p : Y × X) := QuotientAddGroup.mk' M.range p.1

def J {Ω Z : Type*} (f : Ω → Z) (P : Set Ω) : Set Ω :=
  {x | ∃ y, f y = f x ∧ y ∈ P}

theorem res (a b : Y × X) : residue M a = residue M b ↔ ∃ t, M t = a.1-b.1 := by
  rw [←sub_eq_zero,residue,residue,←map_sub]
  exact QuotientAddGroup.eq_zero_iff _

theorem observations (P : Set (Y × X)) :
    J E (J (coupled M) P) = J (residue M) P ∧
    J (coupled M) (J E P) = J (residue M) P := by
  constructor <;> ext x <;> constructor
  · rintro ⟨a,e,b,f,m⟩
    refine ⟨b,(res M _ _).mpr ⟨a.2-b.2,?_⟩,m⟩
    unfold E at e;unfold coupled at f
    rw [map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,←e,←f,add_comm])
  · rintro ⟨b,e,m⟩
    obtain ⟨t,h⟩ := (res M _ _).mp e
    refine ⟨(x.1,t+b.2),rfl,b,?_,m⟩
    simp only [coupled,map_add,h,←add_assoc,add_sub_cancel]
  · rintro ⟨a,f,b,e,m⟩
    refine ⟨b,(res M _ _).mpr ⟨x.2-a.2,?_⟩,m⟩
    unfold E at e;unfold coupled at f
    rw [map_sub,e]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,←f,add_comm])
  · rintro ⟨b,e,m⟩
    obtain ⟨t,h⟩ := (res M _ _).mp e
    refine ⟨(b.1,x.2-t),?_,b,rfl,m⟩
    simp only [coupled,map_sub,h]
    abel

variable {Ω S T : Type*}
def mass (f : Ω → S) (x : Ω) : ℝ :=
  (Nat.card {z // f z = f x} : ℝ) / Nat.card Ω

/-- Expected log likelihood ratio, evaluated at the uniform sample point. -/
def MI [Fintype Ω] (f : Ω → S) (g : Ω → T) :=
  (∑ x : Ω, Real.log (mass (fun z => (f z,g z)) x / (mass f x * mass g x))) /
    (Nat.card Ω : ℝ)

def firstFiber (p : Y × X) : X ≃ {z : Y × X // E z = E p} where
  toFun x := ⟨(p.1,x),rfl⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext z.property.symm rfl)

def secondFiber (p : Y × X) : X ≃ {z // coupled M z = coupled M p} where
  toFun x := ⟨(coupled M p - M x,x),sub_add_cancel _ _⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (sub_eq_iff_eq_add.mpr z.property.symm) rfl)

def jointFiber (p : Y × X) :
    M.ker ≃ {z : Y × X // (E z,coupled M z) = (E p,coupled M p)} where
  toFun x := ⟨(p.1,x.val+p.2),by simp [E,coupled,show M x.val = 0 from x.property]⟩
  invFun z := ⟨z.val.2-p.2,by
    have h := congrArg Prod.snd z.property
    have a : z.val.1=p.1 := (Prod.mk.inj z.property).1
    change M (_-_) = 0
    change z.val.1 + M z.val.2 = p.1 + M p.2 at h
    rw [a] at h
    rw [map_sub,sub_eq_zero];exact add_left_cancel h⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv z := Subtype.ext (Prod.ext ((Prod.mk.inj z.property).1.symm) (sub_add_cancel _ _))

variable [Fintype X] [Fintype Y]
theorem likelihood (p : Y × X) :
    mass (fun z => (E z,coupled M z)) p / (mass E p * mass (coupled M) p) =
     (Nat.card (Y ⧸ M.range) : ℝ) := by
  unfold mass
  rw [←Nat.card_congr (firstFiber p),←Nat.card_congr (secondFiber M p),
    ←Nat.card_congr (jointFiber M p),Nat.card_prod]
  have c := M.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange M).toEquiv] at c
  rw [c,M.range.card_eq_card_quotient_mul_card_addSubgroup]
  push_cast
  have h₁ : (Nat.card M.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h₂ : (Nat.card M.range : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h₃ : (Nat.card (Y ⧸ M.range) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

theorem abelian_mi : MI E (coupled M) = Real.log (Nat.card (Y ⧸ M.range)) := by
  unfold MI
  simp only [likelihood,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem lattice (D d N : ℝ) (nz : Real.log N ≠ 0) :
    Real.log N / D * (Real.log (Nat.card (Y ⧸ M.range)) / (d * Real.log N)) =
      MI E (coupled M) / (d * D) := by
  rw [abelian_mi,div_mul_div_comm,mul_left_comm D d,mul_comm D,
    ←mul_assoc d,mul_comm _ (Real.log N),mul_assoc (Real.log N) d D,mul_div_mul_left _ _ nz]

end Note.Information
