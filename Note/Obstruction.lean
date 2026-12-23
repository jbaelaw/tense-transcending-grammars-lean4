module
public import Note.Candidate

/-! The transfer assumption is not a theorem for arbitrary local log-volume
families. All the variables in Mixed and LowerTail have their v2 meanings. -/
@[expose] public section
noncomputable section
open NumberField ValuedModule RankModule Discrete Gaussian Matrix
open scoped NNReal
namespace Note.Obstruction
open GaussianData

def gap (J : Family) (x : PartitionProfile) : ℝ :=
  J.pairLogVolume (x,1) 0 - J.pairLogVolume (x,1) (-5)

theorem gap_bound (J : Family) (x : PartitionProfile) :
    gap J x ≤ 5 * (1 - dim ((J.filtration x).step (-1))) := by
  simpa [gap,GaussianLogVolume.filtration,J.dim_stepInClosure] using!
    J.pairLogVolume_sub_le (x,1) 5

theorem gap_le (J : Family) (x : PartitionProfile) : gap J x ≤ 5 := by
  have p : 0 ≤ dim ((J.filtration x).step (-1)) :=
    dim_bot.ge.trans (dim_mono bot_le)
  linarith [gap_bound J x]

theorem zero_gap (J : Family) : gap J 0 ≤ 0 := by
  have z : J.filtration 0 = 0 := by
    have h := J.filtration_smul 0 0
    simpa using h
  have h := gap_bound J 0
  rw [z,RealFiltration.step_zero,ite_eq_left (by norm_num),dim_top] at h
  simpa using h

theorem variance_witness : ∃ ξ : Vector, siteVariance ξ = 12 := by
  let η : Vector := Finsupp.single (2,0) 1
  have pos : 0 < siteVariance η := by
    simp [η,siteVariance]
    exact Real.log_pos one_lt_two
  refine ⟨Real.sqrt (12/siteVariance η) • η,?_⟩
  rw [siteVariance_smul,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ pos.ne']

theorem positive_gap (J : Family) : ∃ x, Real.exp (-5) ≤ gap J x := by
  obtain ⟨ξ,v⟩ := variance_witness
  exact ⟨(1:LocalPerm) • PartitionProfile.ofCoeffs ξ,J.le_pairLogVolume_sub 1 ξ v⟩

theorem mix_pair {J H : Family} {t : ℝ} (e : Mixed J H t) (x : PartitionProfile) (b : ℝ) :
    H.pairLogVolume (x,1) b = mix t (J.pairLogVolume (0,1) b)
      (J.pairLogVolume (GaussianData.c • x,1) b) (J.pairLogVolume (x,1) b) := by
  let w (x : PartitionProfile) : Unit ⊕ Unit → Label :=
    Sum.elim (fun _ => (x,1)) (fun _ => (0,b))
  have sc (a : ℝ≥0) : scale a ∘ w x = w (a • x) := by
    funext i
    cases i
    · rfl
    · exact Prod.ext (smul_zero a) rfl
  have m := e.globalEq (1 : Matrix Unit Unit ℚ).bordered (w x)
  rw [sc,sc,zero_smul] at m
  exact m

theorem gap_mix {J H : Family} {t : ℝ} (e : Mixed J H t) (x : PartitionProfile) :
    gap H x = mix t (gap J 0) (gap J (GaussianData.c • x)) (gap J x) := by
  unfold gap
  rw [mix_pair e,mix_pair e];unfold mix;ring

theorem contracts {J H : Family} {t M : ℝ} (e : Mixed J H t)
    (a : 0 ≤ t) (b : t ≤ 1/100) (h : ∀ x, gap J x ≤ M) (x) :
    gap H x ≤ (19/20)*M := by
  rw [gap_mix e]
  exact (mix_mono a b (zero_gap J) (h _) (h _)).trans_eq (by
    unfold mix Threshold.γ Threshold.α;ring)

def Successor (J : Family) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/100 ∧ ∃ H : Family, Mixed J H t

theorem obstruction : ∃ J : Family, ¬ Successor J := by
  by_contra! every
  have reach (n : ℕ) : ∃ J : Family, ∀ x, gap J x ≤ (19/20)^n * 5 := by
    induction n with
    | zero =>
      obtain ⟨J⟩ := LocalLogVolumeFamily.nonempty ℚ
      exact ⟨J,fun x => by simpa using gap_le J x⟩
    | succ n ih =>
      obtain ⟨J,h⟩ := ih
      obtain ⟨t,a,b,H,e⟩ := every J
      refine ⟨H,fun x => ?_⟩
      rw [pow_succ',mul_assoc]
      exact contracts e a b h x
  obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one (show 0 < Real.exp (-5)/5 by positivity)
    (show (19:ℝ)/20 < 1 by norm_num)
  obtain ⟨J,h⟩ := reach n
  obtain ⟨x,lo⟩ := positive_gap J
  exact ((lt_div_iff₀ (by norm_num)).mp k).not_ge (lo.trans (h x))

theorem lowerTail_impossible {J : Family} (bad : ¬Successor J)
    (t : ℝ) (p : 0 ≤ t) (q : t ≤ 1/100) : ¬LowerTail J t := by
  intro h
  exact bad ⟨t,p,q,construct J p q h,mixture J p q h⟩

theorem no_inputs {J : Family} (bad : ¬Successor J)
    (ξ : Vector) (v : siteVariance ξ = 12) : ¬Candidate.Inputs J ξ := by
  intro d
  obtain ⟨a,_,hi,u,w,small,k⟩ := pick J ξ v d.positive 0
  have z : Candidate.Regular J ξ a := ⟨hi,u,w,small,k⟩
  obtain ⟨p,q⟩ := Threshold.small (d.positive a hi) small
  exact lowerTail_impossible bad _ p.le (q.trans (by norm_num)) (d.transfer _ z)

theorem counterexample :
    ∃ (J : Family) (ξ : Vector), siteVariance ξ = 12 ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1/100 → ¬LowerTail J t ∧ ¬∃ H, Mixed J H t) ∧
      ¬Candidate.Inputs J ξ := by
  obtain ⟨J,bad⟩ := obstruction
  obtain ⟨ξ,v⟩ := variance_witness
  exact ⟨J,ξ,v,fun t p q => ⟨lowerTail_impossible bad t p q,fun h => bad ⟨t,p,q,h⟩⟩,
    no_inputs bad ξ v⟩

end Note.Obstruction
