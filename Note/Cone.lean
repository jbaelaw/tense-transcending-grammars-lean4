module
public import Note.Envelope

@[expose] public section
noncomputable section
/-! Witnesses on the actual metric ultrapower. The factorial scale and truncation
argument follow abc-lean 6b1a33c, New.Lift.Height.Limit, specialized directly
to AdelicModel. Neither a FiltrationCone existence theorem nor a height existence
theorem is used. -/
open NumberField IsDedekindDomain Discrete CatZeroCone CatZeroCone.Ultralimit Filter
  RankModule ValuedModule Topology RealFiltration
open scoped NNReal
namespace Note.Cone
variable {K : Type} [Field K] [NumberField K] (A : AdelicModel K)
abbrev Space := Ultrapower A.M.Filtration
abbrev U := (hyperfilter ℕ : Filter ℕ)
abbrev m (k : ℕ) := (k.factorial : ℝ)
theorem mp (k) : 0 < m k := by exact_mod_cast Nat.factorial_pos k
theorem growth : Tendsto m U atTop :=
  (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).mono_left Nat.hyperfilter_le_atTop

abbrev normed (k : ℕ) (w : A.M.Filtration) := (k.factorial : ℝ≥0)⁻¹ • w
def Legal (R k : ℕ) (w : A.M.Filtration) : Prop :=
  w.HasIntegerJumps (k.factorial*R) ∧ w.StepsIn {V | IsDefinableFrom A.steps V}

theorem trivial (R k : ℕ) : Legal A R k 0 :=
  ⟨HasIntegerJumps.zero.mono (Nat.zero_le _),stepsIn_zero .top .bot⟩

abbrev charge (k : ℕ) (w : A.M.Filtration) := A.height w / m k ^ 2

def W : Set (Space A × ℝ) := {p | ∃ (R : ℕ) (w : ℕ → A.M.Filtration),
  (∀ k, Legal A R k (w k)) ∧ Represents (fun k => normed A k (w k)) p.1 ∧
  ∀ᶠ k in U, charge A k (w k) ≤ p.2}

theorem zero : (0,0) ∈ W A := by
  refine ⟨0,fun _ => 0,trivial A 0,?_,by simp [charge]⟩
  simpa [normed] using (Represents.zero (𝒰:=hyperfilter ℕ) (X:=fun _ => A.M.Filtration))

theorem lower : Envelope.Lower (W A) := by
  rintro ξ c ⟨R,w,good,_,event⟩
  obtain ⟨C,le⟩ := A.exists_height_truncate_le
  apply le_of_tendsto ((growth.const_div_atTop (-(C * R))).congr' (EventuallyEq.refl _ _))
  filter_upwards [event] with k h
  have a := le (good k).1 0
  simp only [Nat.cast_zero,truncate_zero,A.height_zero,add_zero,Nat.cast_mul] at a
  refine le_trans ?_ h
  change -(C * R) / m k ≤ A.height _ / (m k)^2
  rw [div_le_div_iff₀ (mp k) (pow_pos (mp k) 2)]
  unfold m
  nlinarith only [mul_le_mul_of_nonneg_right a (mp k).le]

theorem envelope_max (L : ℝ) (h : 0 < L) :
    IsGreatest {f | Envelope.admissible (W A) L f} (Envelope.H (W A) L) ∧
    (∀ x, 0 ≤ Envelope.H (W A) L x ∧ Envelope.H (W A) L x ≤ L * ‖x‖) ∧
    (∀ L' ≥ L, Envelope.H (W A) L ≤ Envelope.H (W A) L') ∧
    (∀ x, Envelope.H (W A) L x = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∃ ξ c, (ξ,c) ∈ W A ∧ c < ε ∧ dist x ξ < ε) :=
  ⟨Envelope.envelope_max (lower A) ⟨_,zero A⟩ h.le,Envelope.bounds (lower A) (zero A) h.le,
    fun _ => Envelope.mono (lower A) ⟨_,zero A⟩ h.le,
    Envelope.zero_iff (lower A) ⟨_,zero A⟩ h⟩

theorem bounded (R : ℕ) (w : ℕ → A.M.Filtration) (h : ∀ k, Legal A R k (w k)) :
    Represents (fun k => normed A k (w k))
      (ofFamily (hyperfilter ℕ) (fun k => normed A k (w k))) := by
  refine ⟨⟨(R:ℝ) * Real.sqrt (ValuedLattice.val (⊤ : A.M.Sub Unit)),?_⟩,rfl⟩
  rw [eventually_map]
  apply Eventually.of_forall
  intro k
  change ‖normed A k (w k)‖ ≤ _
  have a := (h k).1.isBounded.norm_le (by positivity)
  rw [normed,CatZeroCone.norm_smul,NNReal.coe_inv,NNReal.coe_natCast,
    inv_mul_le_iff₀ (mp k)]
  rw [Nat.cast_mul] at a
  exact a.trans_eq (mul_assoc _ _ _)

theorem index_cut {ι : Type} [Fintype ι] {V : A.M.Sub ι} (P : A.Presentation V) (q : ℝ) :
    q < P.index ↔ ∃ s n, q < A.lattices.index s n P.p P.A.sub := by
  let f := fun 𝔮 : HeightOneSpectrum (𝓞 K) =>
    𝔮.normalizedLogNorm * (A.lattices 𝔮).index P.p P.A.sub
  have lim (s : Finset _) : Tendsto (fun n => A.lattices.index s n P.p P.A.sub)
      atTop (𝓝 (∑ 𝔮 ∈ s, f 𝔮)) :=
    tendsto_finsetSum s fun 𝔮 _ => (tendsto_atTop_ciSup
      ((A.lattices 𝔮).truncatedIndex_mono ..) (P.hasFiniteIndex 𝔮)).const_mul _
  constructor
  · intro h
    obtain ⟨s,b⟩ := (P.hasSum_index.eventually (lt_mem_nhds h)).exists
    exact ⟨s,((lim s).eventually (lt_mem_nhds b)).exists⟩
  · rintro ⟨s,n,h⟩
    apply h.trans_le
    apply ge_of_tendsto P.hasSum_index
    filter_upwards [eventually_ge_atTop s] with t sub
    apply (A.lattices.index_mono sub).trans
    exact ge_of_tendsto (lim t) (by
      filter_upwards [eventually_ge_atTop n] with k le
      exact Finset.sum_le_sum fun 𝔮 _ =>
        mul_le_mul_of_nonneg_left ((A.lattices 𝔮).truncatedIndex_mono _ _ le) 𝔮.normalizedLogNorm_pos.le)

def bit (a : A.Definable) (q : ℚ) := (q:ℝ) < A.η a

def Cert (V : A.M.Sub Unit) (v : ℚ) :=
  ∃ P : A.Presentation V, P.FitsIn 0 ∧
  ∃ (a b : ℚ), ∃ s n, bit A P.kernel a ∧ ¬ bit A P.A b ∧
    (v:ℝ) < a + A.lattices.index s n P.p P.A.sub - b - Real.log P.q * dim V

theorem cert_iff {V : A.M.Sub Unit} (ok : IsDefinableFrom A.steps V) (q : ℚ) :
    Cert A V q ↔ (q:ℝ) < A.boxDeg 0 V := by
  constructor
  · rintro ⟨P,fit,a,b,s,n,h,k,l⟩
    apply lt_of_lt_of_le _ fit.le_boxDeg
    have d := (index_cut A P _).mpr ⟨s,n,lt_of_lt_of_le
      (show (q:ℝ) + Real.log P.q * dim V + b - a < A.lattices.index s n P.p P.A.sub by linarith) le_rfl⟩
    unfold bit at h k
    unfold AdelicModel.Presentation.deg
    linarith [not_lt.mp k]
  · intro h
    have := AdelicModel.nonempty_fitsIn ok 0
    have witness : ∃ P : {P : A.Presentation V // P.FitsIn 0}, (q:ℝ) < P.val.deg := by
      by_contra! e
      exact h.not_ge (ciSup_le e)
    obtain ⟨⟨P,fit⟩,bound⟩ := witness
    change (q:ℝ) < P.deg at bound
    unfold AdelicModel.Presentation.deg at bound
    obtain ⟨a,l,u⟩ := exists_rat_btwn (show (q:ℝ) + Real.log P.q * dim V +
      A.η P.A - P.index < A.η P.kernel by linarith)
    obtain ⟨b,k,v⟩ := exists_rat_btwn (show A.η P.A <
      a + P.index - Real.log P.q * dim V - q by linarith)
    obtain ⟨s,n,le⟩ := (index_cut A P ((q:ℝ)+Real.log P.q * dim V + b - a)).mp (by linarith)
    exact ⟨P,fit,a,b,s,n,u,not_lt.mpr k.le,by linarith⟩

end Note.Cone
