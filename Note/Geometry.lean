module
public import Note.Positive
public import Note.Obstruction


/-! ### Affine -/
@[expose] public section
noncomputable section
open NumberField ValuedModule Discrete Gaussian Matrix Filter Real Set RankModule
  PlaceModule MetricLattice Topology
open scoped NNReal
namespace Note.Affine
open GaussianData
variable {O : Type} [CommRing O] {J H : ConvexLogVolume O} {t : ℝ}

def Relation (J H : ConvexLogVolume O) (t : ℝ) :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ O) (p : κ → Label),
    H.vol v p = mix t (J.vol v (scale 0 ∘ p)) (J.vol v (scale c ∘ p)) (J.vol v p)

theorem pair (e : Relation J H t) (p : Label) (r : ℝ) :
    H.pairLogVolume p r = mix t (J.pairLogVolume (scale 0 p) r)
      (J.pairLogVolume (scale c p) r) (J.pairLogVolume p r) := by
  let w (p : Label) : Unit ⊕ Unit → Label :=
    Sum.elim (fun _ => p) (fun _ => (0,r))
  have sc (a : ℝ≥0) : scale a ∘ w p = w (scale a p) := by
    funext i;cases i
    · rfl
    · exact Prod.ext (smul_zero a) rfl
  have m := e (1 : Matrix Unit Unit O).bordered (w p)
  rw [sc,sc] at m
  exact m

theorem layer (e : Relation J H t) (p : Label) (u : ℝ≥0) (n : ℕ) :
    val (H.layers (u • p) n) =
    mix t (val (J.layers (u • scale 0 p) n)) (val (J.layers (u • scale c p) n))
      (val (J.layers (u • p) n)) := by
  have sc (z) : scale z (u • p) = u • scale z p := Prod.ext (smul_comm z u p.1) rfl
  simp only [ConvexLogVolume.layers,val_layer,ConvexLogVolume.val_lattice_sup_ball,pair e,sc,mix]
  ring

theorem limit {I : Type*} {F : Filter I} {a b d : I → ℝ} {u v w : ℝ}
    (t : ℝ) (p : Tendsto a F (𝓝 u)) (q : Tendsto b F (𝓝 v)) (r : Tendsto d F (𝓝 w)) :
    Tendsto (fun i => mix t (a i) (b i) (d i)) F (𝓝 (mix t u v w)) :=
  ((p.const_mul _).add (q.const_mul _)).add (r.const_mul _)

theorem step (e : Relation J H t) (p : Label) :
    dim (H.step p) = mix t (dim (J.step (scale 0 p))) (dim (J.step (scale c p))) (dim (J.step p)) := by
  have lim (D : ConvexLogVolume O) (q : Label) :
      Tendsto (fun u : ℝ≥0 => val (D.layers (u • q) 1)) atTop (𝓝 (dim (D.step q)-1)) := by
    have z := val_ray (D.step q) 1
    change val (D.stepLattice q 1) = _ at z
    have a : val (D.stepLattice q 1) = dim (D.step q)-1 := by simpa [dim] using! z
    rw [←a]
    exact continuous_val.continuousAt.tendsto.comp ((D.tendsto_layers q).apply_nhds 1)
  have h := (lim H p).congr' (Eventually.of_forall fun i => layer e p i 1)
  have m := tendsto_nhds_unique h (limit t (lim J _) (lim J _) (lim J _))
  unfold mix Threshold.γ at *
  linarith

theorem dim_mixed {J H : Family} (e : Mixed J H t) (p : Label) :
    dim (H.stepInClosure p) = mix t (dim (J.stepInClosure (scale 0 p)))
      (dim (J.stepInClosure (scale c p))) (dim (J.stepInClosure p)) := by
  rw [H.dim_stepInClosure,J.dim_stepInClosure,J.dim_stepInClosure,J.dim_stepInClosure]
  exact step (J:=J.toConvexLogVolume) (H:=H.toConvexLogVolume) e.globalEq p

end Note.Affine
end
end

/-! ### Count -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Discrete Gaussian Matrix Filter Set RankModule
  PlaceModule MetricLattice Topology
open scoped NNReal
namespace Note.Affine
open GaussianData
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]
variable {J H : ConvexLogVolume O} {t : ℝ}

def finite (D : ConvexLogVolume O) (v : Matrix ι κ O) (p : κ → Label) (d : ι → ℕ) :=
  (D.placeModule.ball 0 κ ⊓ Sub.box (D.lattice ∘ p)).conditions v
      (Sub.box fun i => D.placeModule.ball (d i) Unit)

def count (D : ConvexLogVolume O) (n : ℕ) (v : Matrix ι κ O) (p : κ → Label) (d : ι → ℕ) :=
  ((Sub.box fun i => D.step (p i)).1 n).conditions v (Sub.box fun i => D.placeModule.ball (d i) Unit)

theorem hom (t a b d x y z u w : ℝ) :
    (mix t a b d - u) - (mix t x y z - w) =
    mix t ((a-u)-(x-w)) ((b-u)-(y-w)) ((d-u)-(z-w)) := by
  unfold mix Threshold.γ;ring

theorem finite_mix (e : Relation J H t) (v : Matrix ι κ O) (p : κ → Label) (d : ι → ℕ) :
    finite H v p d =
      mix t (finite J v (scale 0 ∘ p) d) (finite J v (scale c ∘ p) d) (finite J v p d) := by
  classical
  have z (a : ℝ≥0) : scale a ∘ (0 : κ → Label) = 0 := scale_fixed a _ (by simp)
  have q (a : ℝ≥0) : scale a ∘ (fun i => ((0,-((d i : ℕ):ℝ)):Label)) =
      (fun i => ((0,-((d i : ℕ):ℝ)):Label)) := scale_fixed a _ (by simp)
  unfold Relation at e
  simp only [finite,ConvexLogVolume.ball_eq_lattice,Int.cast_natCast,
    ConvexLogVolume.conditions_inf_box,ConvexLogVolume.conditions_ball,e,scale_elim,z,q]
  simp [Fintype.sum_sum_type,scale,mix,Threshold.γ,Function.comp_def]
  ring

theorem counts (e : Relation J H t) {n : ℕ} (v : Matrix ι κ O) (p : κ → Label)
    {d : ι → ℕ} (le : ∀ j, d j ≤ n) :
    count H n v p d =
    mix t (count J n v (scale 0 ∘ p) d) (count J n v (scale c ∘ p) d) (count J n v p d) := by
  have lim (D : ConvexLogVolume O) (w : κ → Label) :
      Tendsto (fun u : ℝ≥0 => finite D v (u • w) d) atTop (𝓝 (count D n v w d)) :=
    D.tendsto_conditions v w (ball_le_box le)
  have eq (u : ℝ≥0) : finite H v (u • p) d =
      mix t (finite J v (u • (scale 0 ∘ p)) d)
        (finite J v (u • (scale c ∘ p)) d) (finite J v (u • p) d) := by
    rw [finite_mix e,scale_mul,scale_mul]
  exact tendsto_nhds_unique ((lim H p).congr eq) (limit t (lim J _) (lim J _) (lim J _))

def δ (J : Family) (s : Finset Note.Graph.Prime) (n : ℕ) (v : Matrix ι κ (𝓞 ℚ))
    (p : κ → Label) (d : ι → ℕ) :=
  J.countDefect s ((Sub.box fun i => J.step (p i)).1 n)
    (fun P => (Sub.box fun i => (J.Δ P).step (p i)).1 n) v d

theorem decomposition {J H : Family} (e : Mixed J H t)
    (s : Finset Note.Graph.Prime) {n : ℕ} (v : Matrix ι κ (𝓞 ℚ)) (p : κ → Label)
    {d : ι → ℕ} (le : ∀ j, d j ≤ n) :
    δ H s n v p d = mix t (δ J s n v (scale 0 ∘ p) d)
      (δ J s n v (scale c ∘ p) d) (δ J s n v p d) := by
  let main (J : Family) (w : κ → Label) := count J.toConvexLogVolume n (v.mapAlgebraMap ℚ) w d
  let loc (J : Family) (w : κ → Label) (P : Note.Graph.Prime) :=
    count (J.Δ P) n (v.mapAlgebraMap _) w d
  let term (J : Family) (w : κ → Label) (P : Note.Graph.Prime) :=
    P.normalizedLogNorm * (main J w - loc J w P)
  have asSum (J : Family) (w) : δ J s n v w d = ∑ P ∈ s, term J w P := rfl
  rw [asSum,asSum,asSum,asSum,←sum_mix]
  apply Finset.sum_congr rfl
  intro P _
  have gl : main H p = mix t (main J (scale 0 ∘ p)) (main J (scale c ∘ p)) (main J p) :=
    counts (H:=H.toConvexLogVolume) (J:=J.toConvexLogVolume) e.globalEq _ _ le
  have l : loc H p P = mix t (loc J (scale 0 ∘ p) P) (loc J (scale c ∘ p) P) (loc J p P) :=
    counts (H:=H.Δ P) (J:=J.Δ P) (e.localEq P) _ _ le
  unfold term
  rw [gl,l,weighted]

end Note.Affine
end
end

/-! ### Dimensions -/
@[expose] public section
noncomputable section
open NumberField ValuedModule Discrete Gaussian Filter Set RankModule RealFiltration
  MetricLattice Topology
open scoped NNReal
namespace Note.Dimensions
open GaussianData

variable {J H : Family} {t : ℝ}
theorem fzero (J : Family) : J.filtration 0 = 0 := by
  simpa using J.filtration_smul 0 0

theorem scaled (J : Family) {k : ℝ≥0} (h : k ≠ 0) (ξ : GaussianData.Vector) (a : ℝ) :
    dim (J.stepInClosure (scale k (PartitionProfile.ofCoeffs ξ,-a))) = prob J ξ (a/k) := by
  change dim ((J.filtration (k • PartitionProfile.ofCoeffs ξ)).step a) = _
  rw [J.filtration_smul,step_smul h]
  rfl

theorem scaled_zero (J : Family) (ξ : GaussianData.Vector) (a : ℝ) :
    dim (J.stepInClosure (scale 0 (PartitionProfile.ofCoeffs ξ,-a))) =
      if a ≤ 0 then 1 else 0 := by
  change dim ((J.filtration ((0:ℝ≥0) • PartitionProfile.ofCoeffs ξ)).step a) = _
  rw [zero_smul,fzero,step_zero]
  split <;> simp [dim_top,dim_bot]

theorem prob_mix (e : Mixed J H t) (ξ : GaussianData.Vector) {a : ℝ} (ap : 0 < a) :
    prob H ξ a = Threshold.dim (prob J ξ a) (prob J ξ (a/Tail.c)) t := by
  have h := Affine.dim_mixed e (PartitionProfile.ofCoeffs ξ,-a)
  rw [scaled_zero,ite_eq_right (not_le.mpr ap),scaled J (show c ≠ 0 by
    exact ne_of_gt (NNReal.coe_pos.mp (by norm_num [c])))] at h
  have l : (c:ℝ) = Tail.c := by norm_num [c,Tail.c]
  rw [l,mix,mul_zero,zero_add] at h
  exact h

theorem continuity (e : Mixed J H t) (ξ : GaussianData.Vector) {a : ℝ} (ap : 0 < a)
    (p : ContinuousAt (prob J ξ) a) (q : ContinuousAt (prob J ξ) (a/Tail.c)) :
    ContinuousAt (prob H ξ) a := by
  have d : ContinuousAt (fun z => z/Tail.c) a := continuousAt_id.div_const _
  have g : ContinuousAt (fun z => Threshold.dim (prob J ξ z) (prob J ξ (z/Tail.c)) t) a :=
    (continuousAt_const.mul (q.comp (f:=fun z => z/Tail.c) d)).add (continuousAt_const.mul p)
  exact g.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds ap] with b h
    exact prob_mix e ξ h)

theorem complementary (J : Family) (ξ : GaussianData.Vector) (a : ℝ)
    (h : ContinuousAt (prob J ξ) a) :
    let U := (atLevel J (-ξ) (-a)).val
    let V := (atLevel J ξ a).val
    dim U = 1 - dim V ∧ dim (U ⊓ V) = 0 ∧ U ⊔ V = ⊤ := by
  let F := J.filtration (PartitionProfile.ofCoeffs (-ξ))
  let G := J.filtration (PartitionProfile.ofCoeffs ξ)
  let U := F.step (-a)
  have opposite : ConeAdd.coneAdd F G = 0 := by
    unfold F G
    rw [←J.filtration_ofCoeffs_add,neg_add_cancel,PartitionProfile.ofCoeffs_zero,fzero]
  have whole : U ⊔ G.step a = ⊤ := by
    apply top_unique
    have w := F.step_coneAdd_le_sup G (-a) a
    simpa only [opposite,neg_add_cancel,step_zero,ite_eq_left le_rfl] using w
  have bound (b : ℝ) (hb : a < b) : dim U + prob J ξ b ≤ 1 := by
    have z : U ⊓ G.step b = ⊥ := by
      have w := F.step_inf_step_le_step_coneAdd G (-a) b
      rw [opposite,step_zero,ite_eq_right (by linarith : ¬ -a+b ≤ 0)] at w
      exact bot_unique w
    have k := val_sup_add_val_inf U (G.step b)
    have le := dim_mono (le_top (a:=U ⊔ G.step b))
    change dim (U ⊔ G.step b) + dim (U ⊓ G.step b) = dim U + dim (G.step b) at k
    rw [z,dim_bot] at k
    change dim U + dim (G.step b) ≤ 1
    rw [←k,add_zero]
    simpa using le
  have hi : dim U + prob J ξ a ≤ 1 :=
    le_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi a) h).const_add (dim U))
      (eventually_nhdsWithin_of_forall bound)
  have k := val_sup_add_val_inf U (G.step a)
  change dim (U ⊔ G.step a) + dim (U ⊓ G.step a) = dim U + dim (G.step a) at k
  rw [whole,dim_top,Fintype.card_unit,Nat.cast_one] at k
  have lo : 0 ≤ dim (U ⊓ G.step a) := dim_bot.ge.trans (dim_mono bot_le)
  change dim U + dim (G.step a) ≤ 1 at hi
  change dim U = 1-dim (G.step a) ∧ dim (U ⊓ G.step a)=0 ∧ U ⊔ G.step a=⊤
  exact ⟨by linarith,by linarith,whole⟩

end Note.Dimensions
end
end

/-! ### Retract -/
@[expose] public section
noncomputable section
open NumberField ValuedModule Discrete Gaussian Matrix Filter RankModule
  PlaceModule MetricLattice
namespace Note.Retract
variable {O K R ι κ ν : Type} [CommRing O] [CommRing R] [Field K]
  [Algebra O K] [Algebra O R] [Fintype ι] [Fintype κ] [Fintype ν]
  {P : PlaceModule R} {M : RankModule K}
  (L : P.IntegralStructure O M)

theorem maps (A : M.Sub ι) (t : Matrix κ ι O) (n : ℕ)
    {x} (h : x ∈ L.lattice A n) :
    (t.mapAlgebraMap R).onTuples x ∈ L.lattice (A.map (t.mapAlgebraMap K)) n :=
  Sub.mem_hom.mp (Sub.mapSup_le_iff.mp (L.mapSup_lattice_le t A n)).1 x h

theorem lift [DecidableEq ι] [DecidableEq κ] (S : M.Sub ι)
    (f : Matrix κ ι O) (g : Matrix ι κ O) (inv : g*f=1) (n : ℕ) :
    L.lattice (S.map (f.mapAlgebraMap K)) n =
      (L.lattice S n).mapSup (f.mapAlgebraMap R) (P.ball n κ) := by
  apply le_antisymm _ (L.mapSup_lattice_le f S n)
  intro x hx
  have m := maps L _ g n hx
  have eq : (g.mapAlgebraMap K) * (f.mapAlgebraMap K) = 1 := by
    simp [mapAlgebraMap,←Matrix.map_mul,inv]
  rw [Sub.map_map,eq,Sub.map_one] at m
  have z := maps L _ (1-f*g) n hx
  have diff (A : Type) [CommRing A] [Algebra O A] :
      (1-f*g).mapAlgebraMap A = 1 - (f.mapAlgebraMap A)*(g.mapAlgebraMap A) := by
    unfold mapAlgebraMap
    rw [Matrix.map_sub _ (map_sub (algebraMap O A)),Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Sub.map_map,diff K,Matrix.sub_mul,Matrix.mul_assoc,eq,Matrix.one_mul,Matrix.mul_one,sub_self,Sub.map_zero,L.lattice_bot] at z
  rw [diff] at z
  apply Sub.mem_mapSup.mpr
  refine ⟨_,m,_,z,?_⟩
  rw [←onTuples_mul]
  let w := f.mapAlgebraMap R * g.mapAlgebraMap R
  change w.onTuples x + (1-w).onTuples x = x
  funext j
  simp only [Pi.add_apply,onTuples_apply,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib,
    add_sub_cancel]
  exact congrFun (onTuples_one x) j

theorem output [DecidableEq ι] [DecidableEq κ] (S : M.Sub ι)
    (f : Matrix κ ι O) (g : Matrix ι κ O) (inv : g*f=1) (n : ℕ)
    (u : Matrix ν κ O) {D : P.Sub ν} (deep : P.ball n ν ≤ D) :
    (L.lattice (S.map (f.mapAlgebraMap K)) n).conditions (u.mapAlgebraMap R) D =
      (L.lattice S n).conditions ((u*f).mapAlgebraMap R) D := by
  rw [lift L S f g inv,Sub.conditions,Sub.conditions,
    Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl deep _)]
  simp [mapAlgebraMap,Matrix.map_mul]

theorem split_output {N : ValuedModule R} (A : N.Sub ι) (B : N.Sub κ) (D : N.Sub ν)
    (s : Matrix ν ι R) (t : Matrix ν κ R) :
    (A.directSum B).conditions (s.fromCols t) D ≤ A.conditions s D + B.conditions t D := by
  let X := A.mapSup s D
  let Y := B.mapSup t D
  have le : (A.directSum B).mapSup (s.fromCols t) D ≤ X ⊔ Y := by
    intro w h
    obtain ⟨u,hu,z,hz,rfl⟩ := Sub.mem_mapSup.mp h
    obtain ⟨a,b⟩ := Sub.mem_directSum.mp hu
    apply Sub.mem_sup.mpr
    refine ⟨_,Sub.mem_mapSup.mpr ⟨_,a,z,hz,rfl⟩,_,Sub.mem_mapSup.mpr ⟨_,b,0,?_,rfl⟩,?_⟩
    · exact (points D).zero_mem
    · rw [onTuples_fromCols,add_zero,add_right_comm]
  have low : D ≤ X ⊓ Y := le_inf
    (Sub.mapSup_le_iff.mp (show X ≤ X from le_rfl)).2
    (Sub.mapSup_le_iff.mp (show Y ≤ Y from le_rfl)).2
  unfold Sub.conditions
  have a := val_mono le
  have b := val_mono low
  have k := val_sup_add_val_inf X Y
  unfold X Y at *
  linarith

end Note.Retract
end
end

/-! ### Lengths -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Discrete Gaussian Matrix Filter RankModule
  PlaceModule MetricLattice GaussianModel.Definable
namespace Note.Lengths
open Note.Graph
abbrev Z := 𝓞 ℚ
abbrev R := 𝓞 (AlgebraicClosure ℚ)
def col (k : ℕ) : Matrix Bool Unit Z := .of (fun i _ => if i then k else 1)
def row (k : ℕ) : Matrix Unit Bool Z := .of (fun _ i => if i then k else 0)
def back : Matrix Unit Bool Z := .of (fun _ i => if i then 0 else 1)
def mult (k : ℕ) : Matrix Unit Unit Z := (k:Z) • 1

theorem left_inv (k : ℕ) : back * col k = 1 := by
  ext i j;simp [Matrix.mul_apply,back,col]
theorem product (k x : ℕ) : row x * col k = mult (k*x) := by
  ext i j;simp [Matrix.mul_apply,row,col,mult,mul_comm]
theorem test (x y : ℕ) : testRow x y = (row x).fromCols (row y) := by
  ext i j;cases j <;> rfl
theorem graph_map (H : GaussianData.Family) (W : H.model.steps) (k : ℕ) :
    (graph H k W).sub = W.val.map ((col k).mapAlgebraMap ℚ) := by
  have e : (col k).mapAlgebraMap ℚ =
      Matrix.of (fun i (_ : Unit) => if i then (k:ℚ) else 1) := by
    ext i j;cases i <;> simp [col,mapAlgebraMap]
  rw [e];rfl

variable {G : GaussianModel ℚ} {P : Prime} (L : LocalLattices G P)
theorem lowers (k : ℕ) {e : ℕ} (mem : (k:Z) ∈ P.asIdeal ^ e) (n : ℕ)
    (le : e ≤ n) : (mult k).mapAlgebraMap R ∈
    (L.place.ball (↑(n-e:ℕ)) Unit).hom (L.place.ball n Unit) := by
  have h : algebraMap Z R (k:Z) ∈ (L.place.ballInterval e).annihilator :=
    L.pow_le_annihilator e mem
  have div : (mult k).mapAlgebraMap R ∈
      (L.place.ball 0 Unit).hom (L.place.ball e Unit) := by
    refine (L.place.ballInterval e).mem_hom_of_map_eq_zero (A:=⊤) (B:=⊥) ?_
    have w := Ideal.Quotient.eq_zero_iff_mem.2 h
    simp at w
    simp [mult,Matrix.smul_one_eq_diagonal,w]
  have a := (L.place.twist (↑(n-e:ℕ))).isLax.mem_hom ((mult k).mapAlgebraMap R) div
  rw [twist_ball,twist_ball,add_zero,show (↑(n-e:ℕ):ℤ)+e=n by omega] at a
  exact a

theorem scalar (k : ℕ) (W : G.M.Sub Unit) :
    ∀ᶠ n : ℕ in atTop, (L.lattice W n).conditions ((mult k).mapAlgebraMap R) (L.place.ball n Unit)
      ≤ (n-ord k P)*dim W := by
  obtain ⟨e,ee,mem⟩ := exists_divisor_eq (k:Z) P
  filter_upwards [eventually_ge_atTop e] with n le
  let D := L.place.ball (↑(n-e:ℕ)) Unit
  let X := L.lattice W n
  have sub : X ⊓ D ≤ X.infComap ((mult k).mapAlgebraMap R) (L.place.ball n Unit) := by
    intro x hx
    exact Sub.mem_infComap.mpr ⟨(Sub.mem_inf.mp hx).1,Sub.mem_hom.mp (lowers L k mem n le)
      _ (Sub.mem_inf.mp hx).2⟩
  have a := val_sup_add_val_inf X D
  have eq : X ⊔ D = L.lattice W (n-e) := (L.isRay W).sup_ball (Nat.sub_le _ _)
  rw [eq,L.val_lattice] at a
  have d : val D = -((n:ℝ)-e) := by simp [D,val_ball,Nat.cast_sub le]
  have o : ord k P = e := by simp [ord,ee]
  rw [Sub.conditions_eq,o]
  simp only [Fintype.card_unit,Nat.cast_one,Nat.cast_sub le] at a
  have v := val_mono sub
  unfold X D at *
  linarith only [v,d,a]

theorem row_count (H : GaussianData.Family) (W : H.model.steps) (k x : ℕ) (P : Prime) (n : ℕ) :
    ((H.localLattices P).lattice (graph H k W).sub n).conditions ((row x).mapAlgebraMap R)
      ((H.localLattices P).place.ball n Unit) =
    ((H.localLattices P).lattice W.val n).conditions ((mult (k*x)).mapAlgebraMap R)
      ((H.localLattices P).place.ball n Unit) := by
  rw [graph_map,←product]
  exact Retract.output _ _ _ back (left_inv k) _ _ le_rfl

theorem lengths (H : GaussianData.Family) (U V : H.model.steps) (k x y : ℕ) (P : Prime) :
    ∀ᶠ n : ℕ in atTop, count H U V k x y P n ≤
      (n-ord (2*x) P)*dim U.val+(n-ord (k*y) P)*dim V.val := by
  filter_upwards [scalar (H.localLattices P) (2*x) U.val,scalar (H.localLattices P) (k*y) V.val]
    with n a b
  rw [←row_count] at a b
  unfold count
  have eq : (H.localLattices P).lattice (pair H U V k).sub n =
      ((H.localLattices P).lattice (graph H 2 U).sub n).directSum
        ((H.localLattices P).lattice (graph H k V).sub n) :=
    ((H.localLattices P).isLax_lattice n).map_directSum (graph H 2 U).sub (graph H k V).sub
  rw [eq,test]
  refine le_trans ?_ (add_le_add a b)
  simpa only [mapAlgebraMap,fromCols_map] using! Retract.split_output
    ((H.localLattices P).lattice (graph H 2 U).sub n)
    ((H.localLattices P).lattice (graph H k V).sub n)
    ((H.localLattices P).place.ball n Unit) ((row x).mapAlgebraMap R) ((row y).mapAlgebraMap R)

end Note.Lengths
end
end

/-! ### Table -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Discrete Gaussian Matrix Filter RankModule
  PlaceModule MetricLattice GaussianModel.Definable
namespace Note.Table
open Note.Graph Note.Lengths GaussianData
variable {M : RankModule ℚ} {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

theorem fromCols (A : M.Sub ι) (B : M.Sub κ) (s : Matrix ν ι ℚ) (t : Matrix ν κ ℚ) :
    (A.directSum B).map (s.fromCols t) = A.map s ⊔ B.map t := by
  apply Sub.ext_iff.mpr;intro x
  simp only [Sub.mem_map,Sub.mem_sup,Sub.mem_directSum,onTuples_fromCols]
  constructor
  · rintro ⟨z,⟨p,q⟩,rfl⟩
    exact ⟨_,⟨_,p,rfl⟩,_,⟨_,q,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,p,rfl⟩,_,⟨v,q,rfl⟩,rfl⟩
    exact ⟨Sum.elim u v,⟨p,q⟩,rfl⟩

theorem smul (U : M.Sub Unit) (m : ℕ) (mp : 0 < m) :
    U.map ((mult m).mapAlgebraMap ℚ) = U := by
  have eq (x : Unit → M.Carrier) : ((mult m).mapAlgebraMap ℚ).onTuples x = (m:ℚ) • x := by
    funext j;simp [onTuples_apply,mapAlgebraMap,mult]
  apply Sub.ext_iff.mpr;intro x
  rw [Sub.mem_map]
  constructor
  · rintro ⟨u,p,rfl⟩
    rw [eq];exact (points U).smul_mem _ p
  · intro h
    refine ⟨_,(points U).smul_mem (m:ℚ)⁻¹ h,?_⟩
    rw [eq,smul_inv_smul₀ (by positivity : (m:ℚ) ≠ 0)]

theorem graph_image (H : Family) (U : H.model.steps) (k x : ℕ) (hk : 0 < k) (hx : 0 < x) :
    (graph H k U).sub.map ((row x).mapAlgebraMap ℚ) = U.val := by
  erw [graph_map,Sub.map_map]
  have e : (row x).mapAlgebraMap ℚ * (col k).mapAlgebraMap ℚ =
      (mult (k*x)).mapAlgebraMap ℚ := by
    rw [←Lengths.product];simp only [mapAlgebraMap,Matrix.map_mul]
  erw [e,smul U.val _ (Nat.mul_pos hk hx)]

theorem image (H : Family) (U V : H.model.steps) (k x y : ℕ) (hk : 0 < k) (hx : 0 < x)
    (hy : 0 < y) : (pair H U V k).sub.map ((testRow x y).mapAlgebraMap ℚ) = U.val ⊔ V.val := by
  have h := fromCols (M:=H.model.M) (graph H 2 U).sub (graph H k V).sub
    ((row x).mapAlgebraMap ℚ) ((row y).mapAlgebraMap ℚ)
  erw [graph_image H U 2 x (by decide) hx,graph_image H V k y hk hy] at h
  rw [test]
  simpa only [mapAlgebraMap,fromCols_map] using! h

theorem table {H : Family} (ξ : GaussianData.Vector) {a : ℝ}
    (hc : ContinuousAt (prob H ξ) a) {k : ℕ} (kp : 0 < k) :
    LatticeTable H (atLevel H (-ξ) (-a)) (atLevel H ξ a) k (prob H ξ a) := by
  obtain ⟨u,m,f⟩ := Dimensions.complementary H ξ a hc
  refine ⟨u,rfl,m,f,?_,?_⟩
  · intro x y xp yp
    rw [image H _ _ _ _ _ kp xp yp,f,dim_top,Fintype.card_unit,Nat.cast_one]
  · intro x y _ _ P
    have l := lengths H (atLevel H (-ξ) (-a)) (atLevel H ξ a) k x y P
    rw [u] at l
    exact l

theorem O5 (J : Family) (ξ : GaussianData.Vector) (a : ℝ) (reg : Candidate.Regular J ξ a)
    (H : Family) (e : Mixed J H (Candidate.weight J ξ a)) :
    LatticeTable H (Candidate.left ξ H a) (Candidate.right ξ H a)
      (Candidate.span J ξ a) (Candidate.dimension J ξ a) := by
  obtain ⟨p,u,v,big,r⟩ := reg
  have pp : 0 < prob J ξ a := by
    have nn : 0 ≤ prob J ξ a := dim_bot.ge.trans (dim_mono bot_le)
    exact nn.lt_of_ne (by intro eq;rw [←eq,Real.log_zero] at big;norm_num at big)
  obtain ⟨tp,ts⟩ := Threshold.small pp big
  have kp : 0 < Candidate.span J ξ a :=
    Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (Threshold.floor_spec tp ts).1)
  have h := table ξ (Dimensions.continuity e ξ p u v) kp
  rw [Dimensions.prob_mix e ξ p] at h
  exact h
end Note.Table
end
end

/-! ### PositiveWitness -/
@[expose] public section
noncomputable section
open Discrete Gaussian
namespace Note.Obstruction
open GaussianData

def Positive (J : Family) :=
  ∀ ξ, siteVariance ξ = 12 → ∀ a : ℝ, 0 < a → 0 < prob J ξ a

theorem stable {J H : Family} {t : ℝ} (mix : Mixed J H t)
    (tp : 0 ≤ t) (tq : t ≤ 1/100) (p : Positive J) : Positive H := by
  intro ξ h a ap
  rw [Dimensions.prob_mix mix ξ ap]
  have up := p ξ h (a/Tail.c) (div_pos ap (by norm_num [Tail.c]))
  have g : 0 < Threshold.γ t := by unfold Threshold.γ Threshold.α;linarith
  exact add_pos_of_pos_of_nonneg (mul_pos g up) (mul_nonneg tp (p ξ h a ap).le)

/-- Even strict positivity on every positive level and every direction of
variance 12 cannot guarantee the existence of a single admissible mixture. -/
theorem obstruction_positive : ∃ J : Family, Positive J ∧ ¬ Successor J := by
  by_contra! each
  have reach (n : ℕ) : ∃ J : Family, Positive J ∧ ∀ x, gap J x ≤ (19/20)^n * 5 := by
    induction n with
    | zero =>
      obtain ⟨J,src⟩ := RankTail.exists_source
      exact ⟨J,RankTail.positive src,fun x => by simpa using gap_le J x⟩
    | succ n ih =>
      obtain ⟨J,pos,h⟩ := ih
      obtain ⟨t,a,b,H,e⟩ := each J pos
      refine ⟨H,stable e a b pos,fun x => ?_⟩
      rw [pow_succ',mul_assoc]
      exact contracts e a b h x
  obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one (show 0 < Real.exp (-5)/5 by positivity)
    (show (19:ℝ)/20 < 1 by norm_num)
  obtain ⟨J,_,h⟩ := reach n
  obtain ⟨x,lo⟩ := positive_gap J
  exact ((lt_div_iff₀ (by norm_num)).mp k).not_ge (lo.trans (h x))

theorem regular_counterexample :
    ∃ (J : Family) (ξ : GaussianData.Vector), siteVariance ξ = 12 ∧ Positive J ∧
      ¬Candidate.Inputs J ξ ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1/100 → ¬LowerTail J t ∧ ¬∃ H, Mixed J H t) ∧
      ∀ B : ℝ, ∃ a > B, Candidate.Regular J ξ a ∧
        0 < Candidate.weight J ξ a ∧ Candidate.weight J ξ a ≤ 1/100 ∧
        ¬LowerTail J (Candidate.weight J ξ a) ∧
        ¬∃ H, Mixed J H (Candidate.weight J ξ a) := by
  obtain ⟨J,pos,bad⟩ := obstruction_positive
  obtain ⟨ξ,h⟩ := variance_witness
  have impossible (t) (tp : 0 ≤ t) (tq : t ≤ 1/100) : ¬LowerTail J t ∧ ¬∃ H, Mixed J H t :=
    ⟨lowerTail_impossible bad t tp tq,fun e => bad ⟨t,tp,tq,e⟩⟩
  refine ⟨J,ξ,h,pos,no_inputs bad ξ h,impossible,?_⟩
  intro B
  obtain ⟨a,ba,ap,z,u,sm,k⟩ := pick J ξ h (pos ξ h) B
  obtain ⟨tp,tq⟩ := Threshold.small (pos ξ h a ap) sm
  have hi : Candidate.weight J ξ a ≤ 1/100 := tq.trans (by norm_num)
  exact ⟨a,ba,⟨ap,z,u,sm,k⟩,tp,hi,impossible _ tp.le hi⟩

theorem not_all_inputs :
    ¬∀ (J : Family) (ξ : GaussianData.Vector), siteVariance ξ = 12 → Candidate.Inputs J ξ := by
  obtain ⟨J,ξ,h,_,no,_⟩ := regular_counterexample
  exact fun all => no (all J ξ h)

end Note.Obstruction
end
end
