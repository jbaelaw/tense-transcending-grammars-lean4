module
public import Note.HadamardWeighted


/-! ### Pivots -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Pivots
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ ν : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ν]

def Earlier {E : Type} [AddCommGroup E] [Module ℚ E] (v : κ → E) (d : κ → ℕ) (s : Finset κ) (i : κ) :=
  v i ∈ Submodule.span ℚ (v '' {j | j ∈ s ∧ d i ≤ d j})

omit [Fintype κ] in
theorem greedy {E : Type} [AddCommGroup E] [Module ℚ E] (v : κ → E) (d : κ → ℕ) (s : Finset κ) :
    ∃ t : Finset κ, t ⊆ s ∧ LinearIndepOn ℚ v (t:Set κ) ∧ ∀ i ∈ s, Earlier v d t i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s;exact ⟨∅,by simp [linearIndepOn_empty]⟩
    obtain ⟨i,hi,least⟩ := s.exists_min_image d h
    obtain ⟨t,ts,l,r⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
    have sub := ts.trans (Finset.erase_subset _ _)
    by_cases e : v i ∈ Submodule.span ℚ (v '' (t:Set κ))
    · refine ⟨t,sub,l,fun j hj => ?_⟩
      by_cases k : j=i
      · subst j
        exact Submodule.span_mono (Set.image_mono (show (t:Set κ) ⊆ {j | j ∈ t ∧ d i ≤ d j} from
          fun j a => ⟨a,least j (sub a)⟩)) e
      · exact r j (Finset.mem_erase.mpr ⟨k,hj⟩)
    · refine ⟨insert i t,Finset.insert_subset hi sub,by rw [coe_insert];exact l.insert e,?_⟩
      intro j hj
      by_cases k : j=i
      · subst j;exact Submodule.subset_span ⟨i,⟨mem_insert_self ..,le_rfl⟩,rfl⟩
      · exact Submodule.span_mono (Set.image_mono
          (show {p | p ∈ t ∧ d j ≤ d p} ⊆ {p | p ∈ insert i t ∧ d j ≤ d p} from
          fun _ a => ⟨Finset.mem_insert_of_mem a.1,a.2⟩)) (r j (Finset.mem_erase.mpr ⟨k,hj⟩))

omit [Fintype κ] in
theorem columns (v : Matrix κ ι ℚ) (surj : Function.Surjective v.mulVec) :
    ∃ s : Finset ι, Function.Surjective (v.submatrix id (Subtype.val : s → ι)).mulVec ∧
      LinearIndependent ℚ (v.submatrix id (Subtype.val : s → ι)).col := by
  obtain ⟨s,_,li,sp⟩ := greedy v.col (fun _ => 0) univ
  let w := v.submatrix id (Subtype.val : s → ι)
  refine ⟨s,?_,li.linearIndependent⟩
  have top : Submodule.span ℚ (Set.range v.col) = ⊤ := by
    rw [←range_mulVecLin];exact LinearMap.range_eq_top.mpr surj
  have eq : Submodule.span ℚ (Set.range w.col) = ⊤ := by
    apply top_unique
    rw [←top]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.span_mono _ (sp i (mem_univ _))
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨⟨j,hj.1⟩,rfl⟩
  rw [←range_mulVecLin] at eq
  exact LinearMap.range_eq_top.mp eq

def cnt (P : PlaceModule O) (v : Matrix κ ι O) (d : κ → ℕ) :=
  (P.ball 0 ι).conditions v (target P d)

theorem restrict_rows (P : PlaceModule O) (v : Matrix κ ι O) (d : κ → ℕ) (s : Finset κ) :
    cnt P (v.submatrix (Subtype.val : s → κ) id) (d ∘ Subtype.val) ≤ cnt P v d := by
  rw [cnt,cnt,Sub.conditions_eq,Sub.conditions_eq]
  apply sub_le_sub le_rfl;apply val_mono
  intro x h
  obtain ⟨hx,a⟩ := Sub.mem_infComap.mp h
  refine Sub.mem_infComap.mpr ⟨hx,Box.sides.mpr (fun i => ?_)⟩
  simpa only [onTuples_apply,submatrix_apply,id_eq,Function.comp_apply] using! Box.sides.mp a i.val

theorem restrict_full (P : PlaceModule ℚ) (v : Matrix κ ι ℚ) (d : κ → ℕ) (s : Finset κ)
    (h : ∀ i,Earlier v.row d s i) :
    cnt P (v.submatrix (Subtype.val : s → κ) id) (d ∘ Subtype.val) = cnt P v d := by
  apply le_antisymm (restrict_rows ..)
  rw [cnt,cnt,Sub.conditions_eq,Sub.conditions_eq]
  apply sub_le_sub le_rfl;apply val_mono
  intro x hx
  obtain ⟨b,a⟩ := Sub.mem_infComap.mp hx
  refine Sub.mem_infComap.mpr ⟨b,Box.sides.mpr (fun i => ?_)⟩
  let D := (P.ball (d i) Unit).toSubmodule
  suffices ∀ r ∈ Submodule.span ℚ (v.row '' {j | j ∈ s ∧ d i ≤ d j}), (∑ j, r j • x j) ∈ D by
    rw [onTuples_apply]
    exact Sub.mem_toSubmodule.mp (this _ (h i))
  intro r hr
  induction hr using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,⟨m,p⟩,rfl⟩ := hy
    apply Sub.mem_toSubmodule.mpr
    have k := Box.sides.mp a (⟨j,m⟩ : s)
    apply (show P.ball (d j) Unit ≤ P.ball (d i) Unit from ball_antitone (by exact_mod_cast p))
    simpa only [onTuples_apply,submatrix_apply,id_eq,Function.comp_apply,Matrix.row] using! k
  | zero => simp
  | add y z _ _ h k => simpa [add_smul,sum_add_distrib] using D.add_mem h k
  | smul t y _ h => simpa [smul_smul,Finset.smul_sum] using D.smul_mem t h

end Note.Pivots
end
end

/-! ### Minor -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Pivots
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ ν : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ν]
variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem integral_left (v : Matrix κ ι Z)
    (li : LinearIndependent ℚ (v.mapAlgebraMap ℚ).col) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : Matrix ι κ Z, u*v = Uniformizer.diag Z (fun _ => m) := by
  have p : LinearIndependent ℚ (v.mapAlgebraMap ℚ)ᵀ.row := li
  obtain ⟨B,b⟩ := mulVec_surjective_iff_exists_right_inverse.mp p.mulVec_surjective
  have e : Bᵀ*v.mapAlgebraMap ℚ = 1 := by
    simpa only [transpose_mul,transpose_transpose,transpose_one] using congrArg transpose b
  let m := ∏ i, ∏ j, (Bᵀ i j).den
  have mp : 0 < m := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
  have ints (i j) : ∃ a : Z, algebraMap Z ℚ a = (m:ℚ) * Bᵀ i j := by
    have k : (Bᵀ i j).den ∣ m := dvd_trans
      (Finset.dvd_prod_of_mem (fun j => (Bᵀ i j).den) (mem_univ j))
      (Finset.dvd_prod_of_mem (fun i => ∏ j,(Bᵀ i j).den) (mem_univ i))
    obtain ⟨r,h⟩ := k
    refine ⟨(r:Z)*(Bᵀ i j).num,?_⟩
    rw [h,map_mul,map_intCast];push_cast;rw [mul_comm _ (r:ℚ),mul_assoc,Rat.den_mul_eq_num]
  choose a ha using ints
  let u : Matrix ι κ Z := .of a
  have q : u.mapAlgebraMap ℚ = (m:ℚ) • Bᵀ := Matrix.ext fun i j => ha i j
  refine ⟨m,mp,u,?_⟩
  have f : (u*v).mapAlgebraMap ℚ = (Uniformizer.diag Z (fun _ => m) : Matrix ι ι Z).mapAlgebraMap ℚ := by
    rw [Uniformizer.diag_map,show (u*v).mapAlgebraMap ℚ = u.mapAlgebraMap ℚ * v.mapAlgebraMap ℚ from Matrix.map_mul,
      q,Matrix.smul_mul,e,Matrix.smul_one_eq_diagonal];rfl
  exact Matrix.ext fun i j => (IsFractionRing.injective Z ℚ) (congrFun (congrFun f i) j)

omit [DecidableEq κ] in
theorem deep_kernel (J : Family) (P : Uniformizer.Prime) (v : Matrix κ ι Z)
    (li : LinearIndependent ℚ (v.mapAlgebraMap ℚ).col) (e : ι → ℕ) :
    ∀ᶠ N : ℕ in atTop, ((J.Δ P).placeModule.ball 0 ι).infComap
      (v.mapAlgebraMap R) ((J.Δ P).placeModule.ball N κ) ≤ target (J.Δ P).placeModule e := by
  obtain ⟨m,mp,u,eq⟩ := integral_left v li
  let D := (J.Δ P).placeModule
  filter_upwards [eventually_ge_atTop (ord m P + univ.sup e)] with N hN
  have p : ord m P ≤ N := by omega
  intro x hx
  obtain ⟨x0,b⟩ := Sub.mem_infComap.mp hx
  have z := Sub.mem_hom.mp
    (mem_hom_of_le_ball (le_refl (D.ball N κ)) (le_refl (D.ball N ι)) (u.mapAlgebraMap R)) _ b
  have mul : u.mapAlgebraMap R * v.mapAlgebraMap R = Uniformizer.diag R (fun _ => m) := by
    rw [←diag_map (L:=R)]
    exact (Matrix.map_mul (f:=algebraMap Z R)).symm.trans (congrArg (mapAlgebraMap R) eq)
  erw [←onTuples_mul,mul] at z
  rw [ball_eq_box] at z x0
  apply Box.sides.mpr;intro i
  have a : (fun _ : Unit => x i) ∈ (D.ball 0 Unit).infComap (scalar m) (D.ball N Unit) := by
    refine Sub.mem_infComap.mpr ⟨Box.sides.mp x0 i,?_⟩
    have q := Box.sides.mp z i
    simp only [Uniformizer.action] at q
    simpa [Uniformizer.scalar] using! q
  rw [preimage J P mp p] at a
  have k := Finset.le_sup (f:=e) (mem_univ i)
  exact (show D.ball (↑(N-ord m P:ℕ)) Unit ≤ D.ball (e i) Unit from ball_antitone (by omega)) a

omit [DecidableEq ι] in
theorem full (J : Family) (v : Matrix κ ι ℚ)
    (onto : Function.Surjective v.mulVec) {D : J.placeModule.Sub κ}
    (le : D ≤ J.placeModule.ball 0 κ) :
    (J.placeModule.ball 0 ι).mapSup v D = J.placeModule.ball 0 κ := by
  obtain ⟨s,h⟩ := mulVec_surjective_iff_exists_right_inverse.mp onto
  refine le_antisymm (Sub.mapSup_le_iff.mpr ⟨mem_hom_of_le_ball le_rfl le_rfl v,le⟩) ?_
  intro x hx
  have m := Sub.mem_hom.mp (mem_hom_of_le_ball (le_refl (J.placeModule.ball 0 κ))
    (le_refl (J.placeModule.ball 0 ι)) s) x hx
  refine Sub.mem_mapSup.mpr ⟨_,m,0,(points D).zero_mem,?_⟩
  rw [add_zero,←onTuples_mul,h,onTuples_one]

omit [DecidableEq κ] [Fintype κ] in
theorem scale_onto (v : Matrix κ ι Z) (onto : Function.Surjective (v.mapAlgebraMap ℚ).mulVec)
    (k : ι → ℕ) (pos : ∀ i,0 < k i) :
    Function.Surjective ((v*Uniformizer.diag Z k).mapAlgebraMap ℚ).mulVec := by
  intro y;obtain ⟨x,rfl⟩ := onto y
  have e : (v*Uniformizer.diag Z k).mapAlgebraMap ℚ = v.mapAlgebraMap ℚ * Uniformizer.diag ℚ k :=
    (Matrix.map_mul (f:=algebraMap Z ℚ)).trans (by rw [←diag_map (L:=ℚ) k])
  refine ⟨fun i => x i/(k i:ℚ),?_⟩
  rw [e,←mulVec_mulVec]
  congr 1;funext i;rw [Uniformizer.diag,mulVec_diagonal]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (pos i).ne')

end Note.Pivots
end
end

/-! ### IndexLoss -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Pivots
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ ν : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ν]

def imageCost (P : PlaceModule O) (v : Matrix κ ι O) (d : κ → ℕ) :=
  val ((P.ball 0 ι).mapSup v (target P d))

def loss (J : Family) (s : Finset Uniformizer.Prime) (v : Matrix κ ι Z) (d : κ → ℕ) :=
  ∑ P ∈ s, P.normalizedLogNorm *
    (cnt J.placeModule (v.mapAlgebraMap ℚ) d -
    cnt (J.Δ P).placeModule (v.mapAlgebraMap R) d)

theorem ball_le (P : PlaceModule O) (d : κ → ℕ) :
    target P d ≤ P.ball 0 κ := by
  rw [ball_eq_box]
  exact Sub.box_mono fun i => ball_antitone (by simp)

theorem val_target (P : PlaceModule O) (d : κ → ℕ) :
    val (target P d) = -∑ i,(d i:ℝ) := by simp [target,Box.volume,val_ball]

theorem diff (J : Family) (P : Uniformizer.Prime) (v : Matrix κ ι Z) (d : κ → ℕ)
    (onto : Function.Surjective (v.mapAlgebraMap ℚ).mulVec) :
    cnt J.placeModule (v.mapAlgebraMap ℚ) d - cnt (J.Δ P).placeModule (v.mapAlgebraMap R) d =
    -imageCost (J.Δ P).placeModule (v.mapAlgebraMap R) d := by
  classical
  rw [cnt,cnt,Sub.conditions,Sub.conditions,val_target,val_target,full J _ onto (ball_le ..),val_ball]
  unfold imageCost;push_cast;ring

theorem extends_loss (J : Family) (v : Matrix κ ι Z) (d : κ → ℕ)
    (onto : Function.Surjective (v.mapAlgebraMap ℚ).mulVec)
    {s t : Finset Uniformizer.Prime} (le : s ⊆ t) : loss J s v d ≤ loss J t v d := by
  apply sum_le_sum_of_subset_of_nonneg le
  intro P _ _
  rw [diff J P v d onto]
  apply mul_nonneg P.normalizedLogNorm_pos.le
  apply neg_nonneg.mpr
  have h := val_mono (show ((J.Δ P).placeModule.ball 0 ι).mapSup (v.mapAlgebraMap R)
    (target (J.Δ P).placeModule d) ≤ (J.Δ P).placeModule.ball 0 κ from
      Sub.mapSup_le_iff.mpr ⟨mem_hom_of_le_ball le_rfl le_rfl _,ball_le _ _⟩)
  simpa [imageCost,val_ball] using! h

theorem basic (J : Family) (s : Finset Uniformizer.Prime) (v : Matrix κ ι Z) (N : ℕ)
    (onto : Function.Surjective (v.mapAlgebraMap ℚ).mulVec) :
    (∑ P ∈ s, P.normalizedLogNorm *
      (-imageCost (J.Δ P).placeModule (v.mapAlgebraMap R) (fun _ => N))) ≤ v.hadamardSize := by
  classical
  let q := Panel.depth (fun _ : κ => N)
  have eq {O : Type} [CommRing O] [Algebra Z O] (V : ConvexLogVolume O) :
      V.vol (v.bordered.mapAlgebraMap O) (Sum.elim 0 q) =
      imageCost V.placeModule (v.mapAlgebraMap O) (fun _ => N) := by
    have e : v.bordered.mapAlgebraMap O = (v.mapAlgebraMap O).bordered := by
      simp [mapAlgebraMap,bordered,fromCols_map]
    rw [e,←V.val_bordered,Panel.atzero]
    unfold q;rw [Panel.to_ball];rfl
  have z : imageCost J.placeModule (v.mapAlgebraMap ℚ) (fun _ => N) = 0 := by
    rw [imageCost,full J _ onto (ball_le ..),val_ball];simp
  have h := (J.sum_loss_mem_Icc s v.bordered_mulVec_surjective (Sum.elim 0 q)).2
  simp only [eq,z,zero_sub] at h
  simpa [hadamardSize,bordered] using! h

theorem normalized (P : PlaceModule O) (v : Matrix κ ι O) (d : κ → ℕ)
    (e : ι → ℕ) (N : ℕ)
    (h : (P.ball 0 ι).infComap v (P.ball N κ) ≤ target P e)
    (le : ∀ i,d i ≤ N) :
    val ((target P e).mapSup v (P.ball N κ)) ≤ imageCost P v d - ∑ i,(e i:ℝ) := by
  have k : (target P e).infComap v (P.ball N κ) =
      (P.ball 0 ι).infComap v (P.ball N κ) := by
    apply le_antisymm (Sub.infComap_mono (ball_le _ _) le_rfl)
    exact fun x hx => Sub.mem_infComap.mpr ⟨h hx,(Sub.mem_infComap.mp hx).2⟩
  have a := val_mapSup_add_val_infComap (target P e) v (P.ball N κ)
  have b := val_mapSup_add_val_infComap (P.ball 0 ι) v (P.ball N κ)
  have c := val_mono (Sub.mapSup_mono (t:=v) (le_refl (P.ball 0 ι)) (ball_le_box le))
  rw [k,val_target] at a
  rw [val_ball] at b
  simp only [Int.cast_zero,zero_mul,neg_zero,zero_add] at b
  unfold imageCost target
  unfold target at a
  linarith only [a,b,c]

theorem gain [DecidableEq ι] (J : Family) (P : Uniformizer.Prime) (v : Matrix κ ι Z) (d : κ → ℕ)
    (li : LinearIndependent ℚ (v.mapAlgebraMap ℚ).col) (k : ι → ℕ) :
    ∀ᶠ N : ℕ in atTop,
      imageCost (J.Δ P).placeModule ((v*Uniformizer.diag Z k).mapAlgebraMap R) (fun _ => N) ≤
      imageCost (J.Δ P).placeModule (v.mapAlgebraMap R) d - ∑ i,(ord (k i) P:ℝ) := by
  classical
  let e := fun i => ord (k i) P
  let T := (J.Δ P).placeModule
  filter_upwards [deep_kernel J P v li e,eventually_ge_atTop (univ.sup d)] with N a b
  have m : Uniformizer.diag R k ∈ (T.ball 0 ι).hom (target T e) := by
    rw [ball_eq_box];apply diag_maps;intro i
    exact (Sub.mapSup_le_iff.mp (below J P (k i) (e i) le_rfl)).1
  have w := normalized T (v.mapAlgebraMap R) d e N a
    (fun i => (Finset.le_sup (f:=d) (mem_univ i)).trans b)
  apply le_trans _ w
  have z : (v*Uniformizer.diag Z k).mapAlgebraMap R = v.mapAlgebraMap R * Uniformizer.diag R k :=
    (Matrix.map_mul (f:=algebraMap Z R)).trans (by rw [←diag_map (L:=R) k])
  rw [imageCost,z,target,←ball_eq_box]
  apply val_mono
  apply Sub.mapSup_le_iff.mpr
  refine ⟨Sub.mem_hom.mpr ?_,Sub.right_le_mapSup ..⟩
  intro x hx;rw [onTuples_mul]
  exact Sub.mem_hom.mp (Sub.mem_hom_mapSup ..) _ (Sub.mem_hom.mp m _ hx)

end Note.Pivots
end
end

/-! ### Capacity -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Pivots
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ ν : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ν]

variable (J : Family) (s : Finset Uniformizer.Prime) (v : Matrix κ ι Z) (d : κ → ℕ)
    (onto : Function.Surjective (v.mapAlgebraMap ℚ).mulVec)
    (li : LinearIndependent ℚ (v.mapAlgebraMap ℚ).col)
include onto li
theorem int_bound (k : ι → ℕ) (pos : ∀ i,0 < k i) :
    loss J s v d + ∑ i,log (k i) ≤
      ∑ j,log (1 + ∑ i, ‖v j i‖*(k i:ℝ)) := by
  classical
  obtain ⟨t,sub,p⟩ := ((eventually_ge_atTop s).and (Filter.eventually_all.mpr
    (fun i => Panel.paid (k i)))).exists
  obtain ⟨N,hN⟩ := ((Filter.eventually_all_finset t).mpr (fun P _ => gain J P v d li k)).exists
  have b := basic J t (v*Uniformizer.diag Z k) N (scale_onto v onto k pos)
  have fee : (∑ P ∈ t,P.normalizedLogNorm * ∑ i,(ord (k i) P:ℝ)) = ∑ i,log (k i) := by
    simpa using Panel.sum_cols t (fun _ => 1) k p
  have a : loss J t v d + ∑ i,log (k i) ≤ (v*Uniformizer.diag Z k).hadamardSize := by
    apply le_trans _ b
    rw [loss,←fee,←sum_add_distrib]
    apply sum_le_sum
    intro P hp
    rw [diff J P v d onto,←mul_add]
    apply mul_le_mul_of_nonneg_left _ P.normalizedLogNorm_pos.le
    linarith only [hN P hp]
  apply le_trans (add_le_add (extends_loss J v d onto sub) le_rfl) (a.trans_eq _)
  apply sum_congr rfl
  intro j _
  have eq : Tensor.mass ((v*Uniformizer.diag Z k) j) = ∑ i, ‖v j i‖*(k i:ℝ) := by
    unfold Tensor.mass
    apply sum_congr rfl
    intro i _
    have f (m : ℕ) (z : Z) : ‖(m:Z)*z‖ = m*‖z‖ := by
      rw [House.norm_eq_house,House.norm_eq_house];simpa using! house_nat_mul (z:ℚ) m
    rw [Uniformizer.diag,mul_diagonal,mul_comm,f,mul_comm]
  rw [eq,add_comm]

def score (v : Matrix κ ι Z) (D : ι → ℝ) (j : κ) :=
  max 1 (∑ i, ‖v j i‖ / D i)

theorem minor (D : ι → ℝ) (dp : ∀ i, 0 < D i) :
    loss J s v d ≤ (∑ i,log (D i)) + ∑ j,log (score v D j) := by
  have card : Fintype.card κ = Fintype.card ι := by
    apply le_antisymm
    · rw [←mulVec_surjective_iff_rank_eq_card.mp onto]
      exact rank_le_card_width _
    · simpa using li.fintype_card_le_finrank
  have h : Tendsto (fun x : ℝ => (∑ i,log (D i)) +
      ∑ j,log (score v D j + (1 + Tensor.mass (v j))/x)) atTop
      (𝓝 ((∑ i,log (D i)) + ∑ j, log (score v D j))) := by
    apply Tendsto.const_add
    apply tendsto_finsetSum
    intro j _
    have p : 0 < score v D j := zero_lt_one.trans_le (le_max_left ..)
    have q := (tendsto_const_nhds (x:=score v D j)).add
      (tendsto_id.const_div_atTop (1 + Tensor.mass (v j)))
    rw [add_zero] at q
    exact q.log p.ne'
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop 0] with x xp
  let k := fun i => ⌈x/D i⌉₊
  have pos (i) : 0 < k i := Nat.ceil_pos.mpr (div_pos xp (dp i))
  have a := int_bound J s v d onto li k pos
  have low : ∑ i : ι, (log x-log (D i)) ≤ ∑ i, log (k i) := by
    apply sum_le_sum
    intro i _
    rw [←log_div xp.ne' (dp i).ne']
    exact log_le_log (div_pos xp (dp i)) (Nat.le_ceil _)
  have high : (∑ j, log (1+ ∑ i, ‖v j i‖ * (k i:ℝ))) ≤
      ∑ j, (log x + log (score v D j + (1+Tensor.mass (v j))/x)) := by
    apply sum_le_sum
    intro j _
    have u : 0 < score v D j := zero_lt_one.trans_le (le_max_left ..)
    have z : 0 ≤ Tensor.mass (v j) := Tensor.mass_nonneg
    rw [←log_mul xp.ne' (by positivity)]
    apply log_le_log (by positivity)
    have sub : (∑ i, ‖v j i‖*(k i:ℝ)) ≤ ∑ i, (x*(‖v j i‖/D i) + ‖v j i‖) := by
      apply sum_le_sum
      intro i _
      have b := (Nat.ceil_lt_add_one (div_pos xp (dp i)).le).le
      exact (mul_le_mul_of_nonneg_left b (norm_nonneg (v j i))).trans_eq (by ring)
    rw [sum_add_distrib,←Finset.mul_sum] at sub
    rw [mul_add,mul_div_cancel₀ _ xp.ne']
    have w : (∑ i, ‖v j i‖ / D i) ≤ score v D j := le_max_right ..
    unfold Tensor.mass
    linarith only [sub,mul_le_mul_of_nonneg_left w xp.le]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at low
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,card] at high
  linarith only [a,low,high]

end Note.Pivots
end
end

/-! ### Sharp -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Pivots
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ ν : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ν]

theorem restrict_cols (P : PlaceModule O) (v : Matrix κ ι O) (d : κ → ℕ)
    (f : ν → ι) : imageCost P (v.submatrix id f) d ≤ imageCost P v d := by
  let t := (selectionMatrix O f)ᵀ
  have eq : v.submatrix id f = v*t := by
    have a := congrArg transpose (selectionMatrix_mul f vᵀ)
    rw [transpose_mul,transpose_transpose] at a
    exact a.symm
  rw [eq]
  apply val_mono
  apply Sub.mapSup_le_iff.mpr
  refine ⟨Sub.mem_hom.mpr ?_,Sub.right_le_mapSup ..⟩
  intro x hx
  rw [onTuples_mul]
  exact Sub.mem_hom.mp (Sub.mem_hom_mapSup ..) _
    (Sub.mem_hom.mp (mem_hom_of_le_ball (le_refl (P.ball 0 ν)) (le_refl (P.ball 0 ι)) t) x hx)

theorem fewer (s : Finset ι) (f : ι → ℝ) (p : ∀ i,0 ≤ f i) :
    (∑ i : s,f i) ≤ ∑ i,f i := by
  rw [←Finset.sum_subtype s (fun _ => Iff.rfl)]
  exact Finset.sum_le_univ_sum_of_nonneg p

theorem allCols (J : Family) (s : Finset Uniformizer.Prime) (v : Matrix κ ι Z) (d : κ → ℕ)
    (onto : Function.Surjective (v.mapAlgebraMap ℚ).mulVec)
    (D : ι → ℝ) (dp : ∀ i, 1 ≤ D i) :
    loss J s v d ≤ (∑ i,log (D i)) + ∑ j,log (score v D j) := by
  classical
  obtain ⟨t,h,k⟩ := columns (v.mapAlgebraMap ℚ) onto
  let f : t → ι := Subtype.val
  let u := v.submatrix id f
  have b : Function.Surjective (u.mapAlgebraMap ℚ).mulVec := h
  have a : loss J s v d ≤ loss J s u d := by
    apply sum_le_sum
    intro P _
    rw [diff J P _ _ onto,diff J P _ _ b]
    exact mul_le_mul_of_nonneg_left (neg_le_neg
      (restrict_cols (J.Δ P).placeModule (v.mapAlgebraMap R) d f)) P.normalizedLogNorm_pos.le
  apply le_trans (a.trans (minor J s u d b k (D ∘ f) (fun i => zero_lt_one.trans_le (dp _))))
  apply add_le_add (fewer t (fun i => log (D i)) (fun i => log_nonneg (dp _)))
  apply sum_le_sum;intro j _
  apply log_le_log (zero_lt_one.trans_le (le_max_left ..))
  exact max_le_max le_rfl (fewer t (fun i => ‖v j i‖/D i)
    (fun i => div_nonneg (norm_nonneg _) (zero_le_one.trans (dp i))))

theorem sharp (J : Family) (s : Finset Uniformizer.Prime) (v : Matrix κ ι Z) (d : κ → ℕ)
    (D : ι → ℝ) (dp : ∀ i, 1 ≤ D i) :
    loss J s v d ≤ (∑ i,log (D i)) + ∑ j,log (score v D j) := by
  classical
  obtain ⟨t,_,li,e⟩ := greedy (v.mapAlgebraMap ℚ).row d univ
  let f : t → κ := Subtype.val
  let u := v.submatrix f id
  have a : LinearIndependent ℚ (u.mapAlgebraMap ℚ).row := li.linearIndependent
  have l : loss J s v d ≤ loss J s u (d ∘ f) := by
    apply sum_le_sum
    intro P _
    have k : cnt J.placeModule (u.mapAlgebraMap ℚ) (d ∘ f) =
        cnt J.placeModule (v.mapAlgebraMap ℚ) d := restrict_full _ _ _ t (fun i => e i (mem_univ i))
    rw [k]
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (restrict_rows (J.Δ P).placeModule (v.mapAlgebraMap R) d t)) P.normalizedLogNorm_pos.le
  exact (l.trans (allCols J s u (d ∘ f) a.mulVec_surjective D dp)).trans
    (add_le_add le_rfl (fewer t (fun j => log (score v D j)) (fun j => log_nonneg (le_max_left ..))))

end Note.Pivots
end
end

/-! ### ZeroScale -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Pivots
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ ν : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ν]

def activeBit (p : Label) : ℕ := if 0 ≤ p.2 then 1 else 0

theorem fixed (V : ConvexLogVolume O) (p : Label) (n : ℕ) :
    V.stepLattice (scale 0 p) n =
      (V.placeModule.ball 0 Unit).mapSup (scalar (activeBit p)) (V.placeModule.ball n Unit) := by
  rw [show scale 0 p = (0,p.2) by simp [scale]]
  have b := V.isRay_stepLattice (0,p.2)
  by_cases h : 0 ≤ p.2
  · rw [activeBit,ite_eq_left h,Uniformizer.scalar,Nat.cast_one,one_smul,Sub.mapSup_one,
      sup_eq_left.mpr (ball_antitone (by simp))]
    apply le_antisymm (b.mem_Icc n).2
    apply ge_of_tendsto' ((V.tendsto_layers _).apply_nhds n)
    intro u
    have m := V.monotone_layers 0 (show (0:ℝ) ≤ (u:ℝ)*p.2 from mul_nonneg u.2 h) n
    have z : u • ((0,p.2):Label) = (0,(u:ℝ)*p.2) := Prod.ext (smul_zero u) rfl
    rw [z]
    exact (V.layers_zero n).ge.trans m
  · have a : p.2 < 0 := lt_of_not_ge h
    rw [activeBit,ite_eq_right h,Uniformizer.scalar,Nat.cast_zero,zero_smul]
    have eq : (V.placeModule.ball 0 Unit).mapSup 0 (V.placeModule.ball n Unit) =
        V.placeModule.ball n Unit := le_antisymm
      (Sub.mapSup_le_iff.mpr ⟨Submodule.zero_mem _,le_rfl⟩) (Sub.right_le_mapSup ..)
    rw [eq]
    refine le_antisymm ?_ (b.mem_Icc n).1
    let u : ℝ≥0 := ⟨n/(-p.2),div_nonneg (by positivity) (neg_nonneg.mpr a.le)⟩
    have z : u • ((0,p.2):Label) = (0,-(n:ℝ)) := by
      refine Prod.ext (smul_zero u) ?_
      change n/(-p.2)*p.2 = -(n:ℝ)
      rw [div_neg,neg_mul,div_mul_cancel₀ _ a.ne]
    apply (V.stepLattice_le _ u n).trans
    rw [z,Panel.layers]
    have e : V.lattice (0,-(n:ℝ)) = V.placeModule.ball n Unit := by
      rw [V.ball_eq_lattice,Int.cast_natCast]
    rw [e]
    exact sup_le inf_le_right le_rfl

def erase (p : ι → Label) (v : Matrix κ ι Z) : Matrix κ ι Z :=
  .of fun j i => v j i * (activeBit (p i):Z)

omit [Fintype κ] in
theorem erase_col (p : ι → Label) (v : Matrix κ ι Z) [DecidableEq ι] :
    erase p v = v * Uniformizer.diag Z (activeBit ∘ p) := by
  apply Matrix.ext;intro i j
  rw [Uniformizer.diag,mul_diagonal];rfl

theorem erase_count [Algebra Z O] (V : ConvexLogVolume O) (p : ι → Label) (v : Matrix κ ι Z)
    {d : κ → ℕ} {n : ℕ} (le : ∀ j,d j ≤ n) :
    Affine.count V n (v.mapAlgebraMap O) (scale 0 ∘ p) d =
      cnt V.placeModule ((erase p v).mapAlgebraMap O) d := by
  classical
  have e : Sub.box (fun i => V.stepLattice ((scale 0 ∘ p) i) n) =
      (V.placeModule.ball 0 ι).mapSup (Uniformizer.diag O (activeBit ∘ p)) (V.placeModule.ball n ι) := by
    rw [ball_eq_box (ι:=ι),ball_eq_box (ι:=ι) (n:ℤ),Uniformizer.diag,Box.diag]
    simp only [Function.comp_apply,fixed]
  have k : (erase p v).mapAlgebraMap O = v.mapAlgebraMap O * Uniformizer.diag O (activeBit ∘ p) := by
    rw [erase_col,←Uniformizer.diag_map (L:=O)];exact Matrix.map_mul
  rw [Affine.count,stepBox,e,cnt,k,Sub.conditions,Sub.conditions,Sub.mapSup_mapSup
    (mem_hom_of_le_ball le_rfl (ball_le_box le) _)]
  rfl

theorem erase_eq (J : Family) (s : Finset Uniformizer.Prime) (p : ι → Label) (v : Matrix κ ι Z)
    {d : κ → ℕ} {n : ℕ} (le : ∀ j,d j ≤ n) :
    Affine.δ J s n v (scale 0 ∘ p) d = loss J s (erase p v) d := by
  apply sum_congr rfl
  intro P _
  exact congrArg (P.normalizedLogNorm * ·)
    (congrArg₂ (· - ·) (erase_count J.toConvexLogVolume p v le) (erase_count (J.Δ P) p v le))

theorem O2 (J : Family) (s : Finset Uniformizer.Prime) (p : ι → Label) (v : Matrix κ ι Z)
    {d : κ → ℕ} {n : ℕ} (le : ∀ j,d j ≤ n) (D : ι → ℝ) (dp : ∀ i,1 ≤ D i) :
    Affine.δ J s n v (scale 0 ∘ p) d ≤
      (∑ i,log (D i)) + ∑ j,log (max 1 (∑ i,‖erase p v j i‖/D i)) :=
  (erase_eq J s p v le).le.trans (sharp J s _ _ D dp)

end Note.Pivots
end
end
