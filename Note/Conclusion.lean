module
public import Note.HadamardSharp


/-! ### Diagram -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Charts
open GaussianData Note.Graph
open Saturation (gen Expr F project Part atScale)
variable {ι κ τ ν : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ν]
  {J H : Family} {t : ℝ}
abbrev Z := Uniformizer.Z

structure Chart (H : Family) (B : H.model.Definable) where
  I : Type
  [fi : Fintype I]
  [de : DecidableEq I]
  p : I → Label
  f : Matrix B.ι I Z
  g : Matrix I B.ι Z
  left : g*f=1
  src : B.sub = (gen H p).map (f.mapAlgebraMap ℚ)
attribute [instance] Chart.fi Chart.de

theorem bottom (H : Family) (k : Part) :
    H.stepInClosure (atScale k (0,-1)) = ⊥ := by
  have e : atScale k (0,-1) = (0,-1) := by cases k <;> simp [atScale,scale]
  rw [e]
  change (H.filtration 0).step 1 = ⊥
  rw [Dimensions.fzero,RealFiltration.step_zero,ite_eq_right (by norm_num)]

theorem evaluate (J : Family) (k : Part) [DecidableEq ι] [DecidableEq κ]
    (p : ι → Label) (f : Matrix κ ι Z) :
    Saturation.eval J (atScale k)
      ((PPFormula.box p).mapSup f (PPFormula.box fun _ => (0,-1))) =
      (gen J (atScale k ∘ p)).map (f.mapAlgebraMap ℚ) := by
  let V := fun a => J.stepInClosure (atScale k a)
  have h := PPFormula.eval_mapSup (PPFormula.box p) f (PPFormula.box fun _ => (0,-1))
    (algebraMap Z ℚ) (N:=J.model.M) V
  erw [PPFormula.eval_box,PPFormula.eval_box] at h
  have eq : (Sub.box fun _ : κ => V (0,-1)) = ⊥ := by
    unfold V
    simp only [bottom]
    exact Sub.bot_pow
  erw [eq] at h;exact h

variable {B : H.model.Definable}
theorem proj (c : Chart H B) (e : Mixed J H t) (l : Saturation.Live t) (k : Part) :
    project J k (H:=H) B.mem = (gen J (atScale k ∘ c.p)).map (c.f.mapAlgebraMap ℚ) := by
  classical
  rw [←evaluate]
  exact Saturation.computes e l k _ _ ((evaluate H .one c.p c.f).trans c.src.symm)

theorem base_count {O : Type} [CommRing O] [Algebra Z O] {D : ConvexLogVolume O}
    (u : Saturation.Realized J D) (c : Chart H B) (k : Part) (n : ℕ) (v : Matrix ν B.ι Z)
    {d : ν → ℕ} (le : ∀ j,d j ≤ n) :
    Saturation.count u.L ((gen J (atScale k ∘ c.p)).map (c.f.mapAlgebraMap ℚ)) n v d =
      Affine.count D n ((v*c.f).mapAlgebraMap O) (atScale k ∘ c.p) d := by
  classical
  erw [Saturation.count,Retract.output u.L _ _ c.g c.left _ v (ball_le_box le)]
  simp only [gen,IntegralStructure.lattice,u.box]
  rfl

theorem fee (c : Chart H B) (e : Mixed J H t) (l : Saturation.Live t) (k : Part)
    (s : Finset Uniformizer.Prime) (n : ℕ) (v : Matrix ν B.ι Z)
    {d : ν → ℕ} (le : ∀ j,d j ≤ n) :
    Saturation.fee J (project J k (H:=H) B.mem) s n v d =
      Affine.δ J s n (v*c.f) (atScale k ∘ c.p) d := by
  rw [proj c e l k]
  apply sum_congr rfl
  intro P _
  exact congrArg (P.normalizedLogNorm * ·) (congrArg₂ (· - ·)
    (base_count (Saturation.standard J) c k n v le) (base_count (Saturation.localAt J P) c k n v le))

theorem direct_images (M : RankModule ℚ) (A : M.Sub ι) (B : M.Sub κ)
    (f : Matrix τ ι ℚ) (g : Matrix ν κ ℚ) :
    (A.directSum B).map (fromBlocks f 0 0 g) = (A.map f).directSum (B.map g) := by
  have on (x : ι ⊕ κ → M.Carrier) :
      (fromBlocks f 0 0 g).onTuples x = Sum.elim (f.onTuples (x ∘ Sum.inl)) (g.onTuples (x ∘ Sum.inr)) := by
    funext i;cases i <;> simp [onTuples_apply,Fintype.sum_sum_type]
  apply Sub.ext_iff.mpr;intro x
  simp only [Sub.mem_directSum,Sub.mem_map,on]
  constructor
  · rintro ⟨y,⟨h,k⟩,rfl⟩
    exact ⟨⟨_,h,rfl⟩,⟨_,k,rfl⟩⟩
  · rintro ⟨⟨a,h,e⟩,⟨b,k,l⟩⟩
    refine ⟨Sum.elim a b,⟨h,k⟩,?_⟩
    funext i;cases i with
    | inl j => exact congrFun e j
    | inr j => exact congrFun l j

def add {D : H.model.Definable} (c : Chart H B) (d : Chart H D) :
    Chart H (B.directSum D) where
  I := c.I ⊕ d.I
  p := Sum.elim c.p d.p
  f := fromBlocks c.f 0 0 d.f
  g := fromBlocks c.g 0 0 d.g
  left := by rw [fromBlocks_multiply];simp [c.left,d.left]
  src := by
    have e : gen H (Sum.elim c.p d.p) = (gen H c.p).directSum (gen H d.p) := Sub.box_sum _
    rw [e]
    change B.sub.directSum D.sub = _
    rw [c.src,d.src]
    simpa only [mapAlgebraMap,fromBlocks_map,Matrix.map_zero _ (map_zero _)] using!
      (direct_images H.model.M (gen H c.p) (gen H d.p) (c.f.mapAlgebraMap ℚ) (d.f.mapAlgebraMap ℚ)).symm

end Note.Charts
end
end

/-! ### Copies -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Charts
open GaussianData Note.Graph
open Saturation (gen Expr F project Part atScale)
variable {ι κ τ ν : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ν]
  {J H : Family} {t : ℝ}
open Discrete.PartitionProfile GaussianModel.Definable Arithmetic

def shift (g : LocalPerm) (p : Label) : Label := (g • p.1,p.2)
theorem shifted (H : Family) (g : LocalPerm) (p : Label) :
    H.stepInClosure (shift g p) =
      (H.model.action (Symmetry.ofLocalPerm g)).app (H.stepInClosure p) :=
  Subtype.ext (H.step_smul (Symmetry.ofLocalPerm g) p)

theorem shift_dim (H : Family) (g : LocalPerm) (p : Label) :
    Panel.r H (shift g p) = Panel.r H p := by
  unfold Panel.r
  rw [shifted]
  exact (H.model.action (Symmetry.ofLocalPerm g)).dim_app _

theorem commute (g) (p) (z) : scale z (shift g p) = shift g (scale z p) :=
  Prod.ext (PartitionProfile.localPerm_nnreal_smul_comm g z p.1).symm rfl

def move {B : H.model.Definable} (g : LocalPerm) (c : Chart H B) : Chart H (g • B) where
  I := c.I
  p := shift g ∘ c.p
  f := c.f
  g := c.g
  left := c.left
  src := by
    let σ := H.model.action (Symmetry.ofLocalPerm g)
    change σ.app B.sub = _
    rw [c.src,σ.app_map]
    have eq : σ.app (gen H c.p) = gen H (shift g ∘ c.p) :=
      (σ.isLax.map_box _).trans (by simp only [gen,Function.comp_apply,shifted];rfl)
    rw [eq]

def side (H : Family) (p : ι → Label) (i : ι) : H.model.steps :=
  ⟨H.stepInClosure (p i),H.steps_model.ge ⟨p i,rfl⟩⟩

def boxChart (H : Family) (a : ι → H.model.steps) [DecidableEq ι] : Chart H (box a) where
  I := ι
  p := fun i => Classical.choose (H.steps_model.le (a i).property)
  f := 1
  g := 1
  left := Matrix.one_mul _
  src := by
    simp only [mapAlgebraMap,Matrix.map_one _ (map_zero _) (map_one _),Sub.map_one]
    apply congrArg Sub.box
    funext i
    exact (Classical.choose_spec (H.steps_model.le (a i).property)).symm

def single (H : Family) (p : Label) (k : ℕ) :
    Chart H (graph H k ⟨H.stepInClosure p,H.steps_model.ge ⟨p,rfl⟩⟩) where
  I := Unit
  p := fun _ => p
  f := Lengths.col k
  g := Lengths.back
  left := Lengths.left_inv _
  src := by erw [Lengths.graph_map,gen,Sub.box_unit];rfl

def origin (H : Family) : Chart H zero where
  I := Empty
  p := nofun
  f := 1
  g := 1
  left := Matrix.one_mul _
  src := by
    apply Sub.ext_iff.mpr
    intro x
    have e : x=0 := by funext i;exact i.elim
    rw [e]
    exact iff_of_true ((points _).zero_mem) ((points _).zero_mem)

abbrev object (H : Family) (p : Label) (k : ℕ) :=
  graph H k ⟨H.stepInClosure p,H.steps_model.ge ⟨p,rfl⟩⟩

def many (H : Family) (p : Label) (k : ℕ) :
    (gs : List LocalPerm) → Chart H (copies H (object H p k) gs)
  | [] => origin H
  | g::gs => add (move g (single H p k)) (many H p k gs)

theorem many_spec (H : Family) (p : Label) {k : ℕ} (kp : 0 < k) (gs : List LocalPerm) :
    let c := many H p k gs
    Fintype.card c.I = gs.length ∧
    (∀ i, ∃ g, c.p i = shift g p) ∧
    (∀ i, Tensor.mass (c.f i) ≤ (k:ℝ)) := by
  induction gs with
  | nil =>
    refine ⟨?_,fun i => Empty.elim i,fun i => Empty.elim i⟩
    change Fintype.card Empty = _;simp
  | cons g gs ih =>
    obtain ⟨card,pres,mass⟩ := ih
    let a := many H p k gs
    refine ⟨?_,?_,?_⟩
    · change Fintype.card (Unit ⊕ a.I) = _
      rw [Fintype.card_sum,Fintype.card_unit,card,List.length_cons,add_comm]
    · intro i
      change Unit ⊕ a.I at i
      cases i with
      | inl _ => exact ⟨g,rfl⟩
      | inr i => exact pres i
    · intro i
      change Bool ⊕ (copies H (object H p k) gs).ι at i
      change Tensor.mass ((fromBlocks (Lengths.col k) 0 0 a.f) i) ≤ _
      have h0 : house (0:ℚ) = 0 := by simp [house]
      cases i with
      | inl i =>
        have one : house (1:ℚ)=1 := by simp [house]
        have h : house (k:ℚ)=(k:ℝ) := by simpa [one] using house_nat_mul (1:ℚ) k
        cases i <;> simp [Lengths.col,Tensor.mass,Fintype.sum_sum_type,one,h,h0]
        exact_mod_cast kp
      | inr i =>
        simpa [Tensor.mass,Fintype.sum_sum_type,a,h0] using! mass i

end Note.Charts
end
end

/-! ### ApplyWeights -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Charts
open GaussianData Note.Graph
open Saturation (gen Expr F project Part atScale)
variable {ι κ τ ν : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ν]
  {J H : Family} {t : ℝ}
open Arithmetic

abbrev X {ι κ ν : Type} [Fintype ι] (v : Matrix ν (ι ⊕ κ) Z) := fun j => Tensor.mass ((v j) ∘ Sum.inl)
abbrev Y {ι κ ν : Type} [Fintype κ] (v : Matrix ν (ι ⊕ κ) Z) := fun j => Tensor.mass ((v j) ∘ Sum.inr)
abbrev reduce (v : Matrix ν (ι ⊕ κ) Z) (f : Matrix ι τ Z) :=
  (v.toCols₁*f).fromCols v.toCols₂

theorem join_fee {B : H.model.Definable} (u : Chart H B)
    (e : Mixed J H t) (l : Saturation.Live t) (k : Part) [DecidableEq κ]
    (z : κ → H.model.steps) (s : Finset Uniformizer.Prime) (n : ℕ)
    (v : Matrix ν (B.ι ⊕ κ) Z) {d : ν → ℕ} (le : ∀ j,d j ≤ n) :
    Saturation.fee J (project J k (H:=H) (B.directSum (.box z)).mem) s n v d =
      Affine.δ J s n (reduce v u.f)
        (atScale k ∘ (Sum.elim u.p (boxChart H z).p)) d := by
  have eq : v * (fromBlocks u.f 0 0 (1:Matrix κ κ Z)) = reduce v u.f := by
    have h := fromCols_mul_fromBlocks v.toCols₁ v.toCols₂ u.f 0 0 (1:Matrix κ κ Z)
    simpa only [fromCols_toCols,Matrix.mul_zero,add_zero,zero_add,Matrix.mul_one] using! h
  exact (fee (add u (boxChart H z)) e l k s n v le).trans
    (congrArg (fun w => Affine.δ J s n w (atScale k ∘ (Sum.elim u.p (boxChart H z).p)) d) eq)

omit [Fintype κ] [Fintype ν] in
theorem mass (v : Matrix ν (ι ⊕ κ) Z) {f : Matrix ι τ Z} {m : ℝ}
    (k : ∀ i, Tensor.mass (f i) ≤ m) (j) : Tensor.mass ((v.toCols₁*f) j) ≤ m * X v j := by
  apply (v.toCols₁.mass_mul_le k j).trans_eq
  rw [X,Tensor.mass,mul_comm,Finset.sum_mul];rfl

def weights {τ κ : Type} (d : ℕ) : τ ⊕ κ → ℕ := Sum.elim (fun _ => d) (fun _ => 1)

theorem price (J : Family) (v : Matrix ν (ι ⊕ κ) Z) {f : Matrix ι τ Z} {m : ℝ}
    (k : ∀ i, Tensor.mass (f i) ≤ m)
    (w : τ ⊕ κ → Label) {r : ℝ}
    (value : ∀ i, Panel.r J (w (.inl i))=r) (smooth : ∀ i,Panel.Smooth J (w (.inl i)))
    (p : Threshold.Parameters) {n : ℕ} {d : ν → ℕ} (le : ∀ j,d j ≤ n) :
    ∀ᶠ s in atTop, Threshold.weighted r m (Fintype.card τ) (Fintype.card κ) (X v) (Y v)
      (Affine.δ J s n (reduce v f) w d) p := by
  obtain ⟨a,b,D⟩ := p
  by_cases test : 0 < a ∧ 0 < b ∧ 0 < D ∧ min a b = 1
  · obtain ⟨ap,bp,dp,ab⟩ := test
    have h := Panel.O1 J w (a:=weights a) (b:=weights b) (D:=weights D)
      (reduce v f) (n:=n) (by rintro (i|i) <;> simp [weights,ab])
        (by rintro (i|i) <;> simp [weights,dp]) le (by
          rintro (i|i) l
          · exact smooth _
          · simp [weights] at l)
    filter_upwards [h] with s hs
    intro _ _ _ _
    have charge : Panel.columns J w (weights a) (weights b) (weights D) =
        (Fintype.card τ:ℝ)*(log (a+(b:ℝ))-r*log a-(1-r)*log b+r*log D) +
        (Fintype.card κ:ℝ)*log 2 := by
      unfold Panel.columns
      rw [Fintype.sum_sum_type]
      simp [weights,value,one_add_one_eq_two];ring
    rw [charge] at hs
    apply hs.trans
    apply add_le_add le_rfl
    apply sum_le_sum
    intro j _
    have pos : 0 ≤ Panel.load (reduce v f) (weights D) j := by unfold Panel.load; positivity
    apply log_le_log (by positivity)
    have eq : Panel.load (reduce v f) (weights D) j =
        Tensor.mass ((v.toCols₁*f) j) / D + Y v j := by
      rw [Panel.load,Fintype.sum_sum_type,Tensor.mass,Finset.sum_div]
      simp only [weights,reduce,fromCols_apply_inl,fromCols_apply_inr,Sum.elim_inl,Sum.elim_inr,
        Nat.cast_one,div_one]
      rfl
    rw [eq,←add_assoc]
    exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (mass v k j)
      (by positivity))) le_rfl
  · exact Eventually.of_forall (fun _ a b d m => (test ⟨a,b,d,m⟩).elim)

end Note.Charts
end
end

/-! ### ApplySharp -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Charts
open GaussianData Note.Graph
open Saturation (gen Expr F project Part atScale)
variable {ι κ τ ν : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ν]
  {J H : Family} {t : ℝ}

omit [Fintype ι] [Fintype ν] in
theorem erased_le (p : ι → Label) (v : Matrix ν ι Z) (j i) :
    ‖Pivots.erase p v j i‖ ≤ ‖v j i‖ := by
  simp only [Pivots.erase,Pivots.activeBit,Matrix.of_apply]
  split <;> simp only [Nat.cast_zero,Nat.cast_one,mul_one,mul_zero,norm_zero] <;> first | exact norm_nonneg _ | rfl

theorem capA (J : Family) (s : Finset Uniformizer.Prime)
    (v : Matrix ν (ι ⊕ κ) Z) {f : Matrix ι τ Z}
    (k : ∀ i,Tensor.mass (f i) ≤ 2)
    (w : τ ⊕ κ → Label) {z : ℝ} (zl : 1 ≤ z) (zh : z ≤ 2)
    {n : ℕ} {d : ν → ℕ} (le : ∀ j,d j ≤ n) :
    Affine.δ J s n (reduce v f) (scale 0 ∘ w) d ≤
    Fintype.card τ*log (2/z)+Fintype.card κ*log 2 +
      ∑ i,log (max 1 (z*X v i + Y v i/2)) := by
  have zp : 0 < z := by linarith
  let D : τ ⊕ κ → ℝ := Sum.elim (fun _ => 2/z) (fun _ => 2)
  have dp : ∀ i,1 ≤ D i := by
    rintro (i|i)
    · exact (one_le_div zp).mpr zh
    · exact one_le_two
  have a := Pivots.O2 J s w (reduce v f) le D dp
  have charge : (∑ i,log (D i)) = Fintype.card τ*log (2/z)+Fintype.card κ*log 2 := by
    simp [D,Fintype.sum_sum_type]
  rw [charge] at a
  apply a.trans
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  apply log_le_log (zero_lt_one.trans_le (le_max_left ..)) (max_le_max le_rfl _)
  apply le_trans (sum_le_sum (fun i _ => div_le_div_of_nonneg_right (erased_le w (reduce v f) j i)
    (zero_le_one.trans (dp i))))
  rw [Fintype.sum_sum_type]
  change (∑ i, ‖(v.toCols₁*f) j i‖/(2/z)) + ∑ i, ‖v.toCols₂ j i‖/2 ≤ _
  rw [←sum_div,←sum_div]
  apply add_le_add _ le_rfl
  exact (div_le_div_of_nonneg_right (mass v k j) (by positivity : 0 ≤ 2/z)).trans_eq
    (by field_simp)

theorem capB (J : Family) (s : Finset Uniformizer.Prime)
    (v : Matrix ν (ι ⊕ κ) Z) (f : Matrix ι τ Z)
    (w : τ ⊕ κ → Label) (neg : ∀ i,(w (.inl i)).2 < 0)
    {n : ℕ} {d : ν → ℕ} (le : ∀ j,d j ≤ n) :
    Affine.δ J s n (reduce v f) (scale 0 ∘ w) d ≤
    Fintype.card κ*log 2 + ∑ i,log (max 1 (1+Y v i)) := by
  have a := Pivots.O2 J s w (reduce v f) le (fun _ => 1) (fun _ => le_rfl)
  simp only [log_one,sum_const_zero,zero_add,div_one] at a
  refine a.trans (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg one_le_two))))
  apply sum_le_sum
  intro j _
  apply log_le_log (zero_lt_one.trans_le (le_max_left ..)) (max_le_max le_rfl _)
  rw [Fintype.sum_sum_type]
  have z (i : τ) : Pivots.erase w (reduce v f) j (.inl i) = 0 := by
    simp [Pivots.erase,Pivots.activeBit,(neg i).not_ge]
  simp only [z,norm_zero,sum_const_zero,zero_add]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  exact sum_le_sum fun i _ => erased_le w (reduce v f) j (.inr i)

end Note.Charts
end
end

/-! ### Regularity -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Charts
open GaussianData Note.Graph
open Saturation (gen Expr F project Part atScale)
variable {ι κ τ ν : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ν]
  {J H : Family} {t : ℝ}
open Discrete.PartitionProfile RealFiltration

abbrev mark (ξ : GaussianData.Vector) (a : ℝ) : Label := (ofCoeffs ξ,-a)
theorem pair_bound (J : Family) (ξ : GaussianData.Vector) (b : ℝ) :
    1 ≤ prob J (-ξ) b + prob J ξ (-b) := by
  have e := J.one_le_dim_step_add_dim_step 1 ((-ξ),-b)
  change 1 ≤ dim (J.stepInClosure (ofCoeffs (-ξ),-b)) +
    dim (J.stepInClosure (ofCoeffs ξ,-(-b)))
  rw [J.dim_stepInClosure,J.dim_stepInClosure]
  simpa [frame] using! e

theorem pair_disjoint (J : Family) (ξ : GaussianData.Vector) {b c : ℝ} (a : 0 < b+c) :
    prob J (-ξ) b + prob J ξ c ≤ 1 := by
  let U := J.filtration (ofCoeffs (-ξ))
  let V := J.filtration (ofCoeffs ξ)
  have p := U.step_inf_step_le_step_coneAdd V b c
  have z : ConeAdd.coneAdd U V = 0 := by
    unfold U V;rw [←J.filtration_ofCoeffs_add,neg_add_cancel,ofCoeffs_zero,Dimensions.fzero]
  rw [z,step_zero,ite_eq_right a.not_ge] at p
  have e : dim (U.step b ⊔ V.step c) + dim (U.step b ⊓ V.step c) = _ :=
    val_sup_add_val_inf (U.step b) (V.step c)
  rw [bot_unique p,dim_bot,add_zero] at e
  exact e.symm.le.trans ((dim_mono le_top).trans_eq (by simp))

theorem opposite (J : Family) (ξ : GaussianData.Vector) {a : ℝ}
    (p : ContinuousAt (prob J ξ) a) : ContinuousAt (prob J (-ξ)) (-a) := by
  have eq : prob J (-ξ) (-a) = 1-prob J ξ a := (Dimensions.complementary J ξ a p).1
  have lo : Tendsto (fun x => 1-prob J ξ (-x)) (𝓝 (-a)) (𝓝 (1-prob J ξ a)) :=
    tendsto_const_nhds.sub (p.tendsto.comp (f:=fun x => -x) (by simpa using!
      (continuousAt_id (x:=-a)).neg.tendsto))
  let f (x : ℝ) := a+2*|x+a|
  have hi : Tendsto (fun x => 1-prob J ξ (f x)) (𝓝 (-a)) (𝓝 (1-prob J ξ a)) :=
    tendsto_const_nhds.sub (p.tendsto.comp (f:=f) (by
      have h : Continuous f := by unfold f;fun_prop
      simpa [show f (-a) = a by simp [f]] using! (h.continuousAt (x:=-a)).tendsto))
  unfold ContinuousAt
  rw [eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro x;linarith [pair_bound J ξ x]
  · intro x
    by_cases e : x = -a
    · subst x;simp [eq,f]
    · have k : 0 < |x+a| := abs_pos.mpr (by intro h;apply e;linarith)
      have l : 0 < x + f x := by unfold f;linarith [neg_le_abs (x+a)]
      linarith [pair_disjoint J ξ l]

theorem smooth (J : Family) (ξ : GaussianData.Vector) {a : ℝ}
    (p : ContinuousAt (prob J ξ) a) : Panel.Smooth J (mark ξ a) := by
  have h : ContinuousAt (fun b => prob J ξ (-b)) (-a) :=
    ContinuousAt.comp (x:=-a) (g:=prob J ξ) (f:=fun x => -x) (by simpa using p) (continuousAt_id.neg)
  simpa [Panel.Smooth,Panel.r,mark,prob,atLevel] using! h

theorem moved (J : Family) (g : LocalPerm) {u : Label} (p : Panel.Smooth J u) :
    Panel.Smooth J (shift g u) := by
  have e : (fun b => Panel.r J ((shift g u).1,b)) = fun b => Panel.r J (u.1,b) :=
    funext fun b => shift_dim J g (u.1,b)
  rw [Panel.Smooth,e];exact p

theorem value_shift (J : Family) (ξ : GaussianData.Vector) (a : ℝ) {z : ℝ≥0} (zp : z ≠ 0)
    (g : LocalPerm) :
    Panel.r J (scale z (shift g (mark ξ a))) = prob J ξ (a/z) := by
  rw [commute,shift_dim];exact Dimensions.scaled J zp ξ a

theorem smooth_scaled (J : Family) (ξ : GaussianData.Vector) (a : ℝ) {z : ℝ≥0} (zp : z ≠ 0)
    (g : LocalPerm) (p : ContinuousAt (prob J ξ) (a/z)) :
    Panel.Smooth J (scale z (shift g (mark ξ a))) := by
  rw [commute]
  apply moved
  have eq : (fun b => Panel.r J ((scale z (mark ξ a)).1,b)) = fun b => prob J ξ ((-b)/z) := by
    funext b
    have h := Dimensions.scaled J zp ξ (-b)
    rw [neg_neg] at h
    exact h
  rw [Panel.Smooth,eq]
  change ContinuousAt _ (-a)
  have fc : ContinuousAt (fun b : ℝ => (-b)/(z:ℝ)) (-a) := continuousAt_id.neg.div_const _
  exact ContinuousAt.comp (f:=fun b : ℝ => (-b)/(z:ℝ)) (by simpa using p) fc

end Note.Charts
end
end

/-! ### Combine -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Charts
open GaussianData Note.Graph
open Saturation (gen Expr F project Part atScale)
variable {ι κ τ ν : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ν]
  {J H : Family} {t : ℝ}
open Arithmetic
open Threshold (Parameters)

variable {q : Label} {m : ℕ} {r s : ℝ}
structure Ratings (J : Family) (q : Label) (r s : ℝ) : Prop where
  base : Panel.r J q = r
  small : Panel.r J (scale c q) = s
  regular : Panel.Smooth J q
  regularC : Panel.Smooth J (scale c q)

set_option maxHeartbeats 700000 in
theorem rate (e : Mixed J H t) (l : Saturation.Live t) (z : Ratings J q r s)
    (mp : 0 < m) (gs : List LocalPerm) (a : κ → H.model.steps)
    (v : Matrix ν ((copies H (object H q m) gs).ι ⊕ κ) Z)
    {n : ℕ} {d : ν → ℕ} (le : ∀ i,d i ≤ n) (u w : Parameters) :
    let B := (copies H (object H q m) gs).directSum (GaussianModel.Definable.box a)
    ∀ᶠ P in atTop,
      Threshold.weighted s m gs.length (Fintype.card κ) (X v) (Y v)
        ((Saturation.parts J H).scaleC P B n v d) u ∧
      Threshold.weighted r m gs.length (Fintype.card κ) (X v) (Y v)
        ((Saturation.parts J H).scale1 P B n v d) w := by
  classical
  intro B
  let h := many H q m gs
  let p := Sum.elim h.p (boxChart H a).p
  obtain ⟨card,points,bnd⟩ := many_spec H q mp gs
  have p1 (i) : Panel.r J (p (Sum.inl i)) = r ∧ Panel.Smooth J (p (Sum.inl i)) := by
    obtain ⟨g,hg⟩ := points i
    have h' : p (Sum.inl i) = shift g q := hg
    rw [h',shift_dim]
    exact ⟨z.base,moved _ _ z.regular⟩
  have p2 (i) : Panel.r J ((scale c ∘ p) (Sum.inl i)) = s ∧
      Panel.Smooth J ((scale c ∘ p) (Sum.inl i)) := by
    obtain ⟨g,hg⟩ := points i
    have h' : p (Sum.inl i) = shift g q := hg
    rw [Function.comp_apply,h',commute,shift_dim]
    exact ⟨z.small,moved _ _ z.regularC⟩
  have h₁ := price J v (f:=h.f) bnd p (fun i => (p1 i).1) (fun i => (p1 i).2) w le
  have h₂ := price J v (f:=h.f) bnd (scale c ∘ p) (fun i => (p2 i).1) (fun i => (p2 i).2) u le
  filter_upwards [h₁,h₂] with P m1 m2
  change Fintype.card h.I = gs.length at card
  have ec : (Saturation.parts J H).scaleC P B n v d =
      Affine.δ J P n (reduce v h.f) (scale c ∘ p) d := join_fee h e l .middle a P n v le
  have e1 : (Saturation.parts J H).scale1 P B n v d =
      Affine.δ J P n (reduce v h.f) p d := join_fee h e l .one a P n v le
  rw [←card,ec,e1]
  exact ⟨m2,m1⟩

theorem allA (e : Mixed J H t) (l : Saturation.Live t) (z : Ratings J q (1-r) (1-s))
    (u w : Parameters) (z₀ : ℝ) :
    Note.Graph.Bound H (Saturation.parts J H) (priceA u w z₀) r s t (object H q 2) := by
  classical
  intro gs _ μ _ a ρ _ v n d le
  let B := (copies H (object H q 2) gs).directSum (GaussianModel.Definable.box a)
  let h := many H q 2 gs
  let p := Sum.elim h.p (boxChart H a).p
  have m := rate e l z (show 0 < (2:ℕ) by decide) gs a v le u w
  filter_upwards [m] with P hP
  refine ⟨?_,by simpa only [Nat.cast_ofNat] using! hP⟩
  intro lo hi
  obtain ⟨card,_,bound⟩ := many_spec H q (show 0 < (2:ℕ) by decide) gs
  change Fintype.card h.I = gs.length at card
  have b : ∀ i,Tensor.mass (h.f i) ≤ 2 := by simpa only [Nat.cast_ofNat] using! bound
  have a' := capA J P v b p lo hi le
  rw [card] at a'
  exact (join_fee h e l .zero a P n v le).le.trans a'

theorem allB (e : Mixed J H t) (l : Saturation.Live t) (z : Ratings J q r s)
    (neg : q.2 < 0) (kp : 0 < Threshold.L t) (u w : Parameters) :
    Note.Graph.Bound H (Saturation.parts J H) (priceB u w) r s t (object H q (Threshold.L t)) := by
  classical
  intro gs _ μ _ a ρ _ v n d le
  let h := many H q (Threshold.L t) gs
  let p := Sum.elim h.p (boxChart H a).p
  have m := rate e l z kp gs a v le u w
  filter_upwards [m] with P hP
  refine ⟨?_,hP⟩
  have ne (i) : (p (.inl i)).2 < 0 := by
    obtain ⟨g,y⟩ := (many_spec H q kp gs).2.1 i
    have k : p (.inl i) = shift g q := y
    rw [k];exact neg
  exact (join_fee h e l .zero a P n v le).le.trans (capB J P v h.f p ne le)

end Note.Charts
end
end

/-! ### Closure -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House

namespace Note.Conclusion
open GaussianData Charts Candidate
open Discrete.PartitionProfile
variable {J H : Family} {ξ : GaussianData.Vector} {a : ℝ}

theorem rated (ξ : GaussianData.Vector) (a : ℝ) (p : ContinuousAt (prob J ξ) a)
    (q : ContinuousAt (prob J ξ) (a/Tail.c)) :
    Ratings J (mark ξ a) (prob J ξ a) (prob J ξ (a/Tail.c)) := by
  have nz : c≠0 := ne_of_gt (NNReal.coe_pos.mp (by norm_num [c]))
  have e : (c:ℝ) = Tail.c := by norm_num [c,Tail.c]
  refine ⟨rfl,?_,smooth J ξ p,?_⟩
  · unfold Panel.r mark
    rw [Dimensions.scaled J nz ξ a,e]
  · have w := smooth_scaled J ξ a nz 1 (by rwa [e])
    have id : shift 1 (mark ξ a) = mark ξ a := Prod.ext (one_smul _ _) rfl
    rwa [id] at w

theorem rated_left (reg : Regular J ξ a) :
    Ratings J (mark (-ξ) (-a)) (1-prob J ξ a) (1-smallStep J ξ a) := by
  obtain ⟨_,p,q,_,_⟩ := reg
  have l := rated (-ξ) (-a) (opposite J ξ p)
    (by rw [neg_div];exact opposite J ξ q)
  have x : prob J (-ξ) (-a) = 1-prob J ξ a := (Dimensions.complementary J ξ a p).1
  have y : prob J (-ξ) (-(a/Tail.c)) = 1-smallStep J ξ a :=
    (Dimensions.complementary J ξ (a/Tail.c) q).1
  rw [neg_div,x,y] at l
  exact l

theorem parameters (reg : Regular J ξ a) :
    Saturation.Live (weight J ξ a) ∧ 0 < span J ξ a := by
  have pos : 0 < prob J ξ a := by
    have h := reg.2.2.2.1
    have nn : 0 ≤ prob J ξ a := dim_bot.ge.trans (dim_mono bot_le)
    exact nn.lt_of_ne (by intro e;rw [←e,log_zero] at h;norm_num at h)
  obtain ⟨p,q⟩ := Threshold.small pos reg.2.2.2.1
  have l := (Threshold.floor_spec p q).1
  exact ⟨⟨p,q.trans (by norm_num)⟩,Nat.cast_pos.mp (zero_lt_one.trans_le l)⟩

theorem components (reg : Regular J ξ a) (e : Mixed J H (weight J ξ a)) :
    ∃ D : Note.Graph.Components H, Note.Graph.Decomposes H D (weight J ξ a) ∧
      (∀ u v z, Note.Graph.Bound H D (Note.Graph.priceA u v z) (prob J ξ a)
        (smallStep J ξ a) (weight J ξ a) (A ξ H a)) ∧
      (∀ u v, Note.Graph.Bound H D (Note.Graph.priceB u v) (prob J ξ a)
        (smallStep J ξ a) (weight J ξ a) (B J ξ H a)) := by
  obtain ⟨l,k⟩ := parameters reg
  exact ⟨Saturation.parts J H,Saturation.O4 e,allA e l (rated_left reg),
    allB e l (rated ξ a reg.2.1 reg.2.2.1) (neg_lt_zero.mpr reg.1) k⟩

/-- All the inputs in the v2 interface, for every source from the rank
construction, with no premise on the desired prices. -/
theorem inputs (src : RankTail.FromRanks J) (h : siteVariance ξ = 12) :
    Inputs J ξ where
  positive := RankTail.positive src ξ h
  transfer := by
    intro b reg
    obtain ⟨p,_⟩ := parameters reg
    exact RankTail.transfer src p.1.le p.2
  components := fun _ reg _ e => components reg e
  lattice := Table.O5 J ξ

def Gap (J : Family) (ξ : GaussianData.Vector) (a : ℝ) (H : Family) :=
  Arithmetic.minimum H (A ξ H a) + Arithmetic.minimum H (B J ξ H a) <
    Arithmetic.minimum H ((A ξ H a).directSum (B J ξ H a))

theorem at_level (src : RankTail.FromRanks J) (h : siteVariance ξ = 12)
    (reg : Regular J ξ a) (e : Mixed J H (weight J ξ a)) : Gap J ξ a H := by
  have r := RankTail.positive src ξ h a reg.1
  have s := RankTail.positive src ξ h (a/Tail.c) (div_pos reg.1 (by norm_num [Tail.c]))
  have data := inputs src h
  obtain ⟨D,m,x,y⟩ := components reg e
  obtain ⟨p,q⟩ := Threshold.small r reg.2.2.2.1
  exact Note.Graph.nonadditivity H r s reg.2.2.2.1 reg.2.2.2.2
    (left ξ H a) (right ξ H a) (data.lattice _ reg H e) D m
      (Note.Graph.chooseA r s p q x) (Note.Graph.chooseB r s p q y)

theorem from_ranks (src : RankTail.FromRanks J) (h : siteVariance ξ = 12) (cutoff : ℝ) :
    ∃ b > cutoff, Regular J ξ b ∧ ∃ H : Family, Mixed J H (weight J ξ b) ∧ Gap J ξ b H :=
  builds_conditional J ξ h (inputs src h) cutoff

/-- A single initial family works in every direction of variance 12 and
above every cutoff. The mixed family is constructed after selecting the level. -/
theorem exists_source :
    ∃ J : Family, RankTail.FromRanks J ∧ ∀ ξ : GaussianData.Vector, siteVariance ξ = 12 →
      Inputs J ξ ∧ ∀ cutoff : ℝ, ∃ a > cutoff, Regular J ξ a ∧
        ∃ H : Family, Mixed J H (weight J ξ a) ∧ Gap J ξ a H := by
  obtain ⟨J,h⟩ := RankTail.exists_source
  exact ⟨J,h,fun _ v => ⟨inputs h v,from_ranks h v⟩⟩

theorem builds_nonadditive :
    ∃ (H : Family) (X Y : H.model.Definable),
      Arithmetic.minimum H X + Arithmetic.minimum H Y < Arithmetic.minimum H (X.directSum Y) := by
  obtain ⟨ξ,h⟩ := Obstruction.variance_witness
  obtain ⟨J,_,valid⟩ := exists_source
  obtain ⟨b,_,_,H,_,g⟩ := (valid ξ h).2 0
  exact ⟨H,A ξ H b,B J ξ H b,g⟩

end Note.Conclusion
end
end
