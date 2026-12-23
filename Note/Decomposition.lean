module
public import Note.Geometry


/-! ### Saturation -/
@[expose] public section
noncomputable section
open ValuedModule Matrix Filter Set RankModule PlaceModule MetricLattice Topology
namespace Note.Saturation
variable {O K R ι κ ν : Type} [CommRing O] [CommRing R] [Field K] [Algebra O K] [Algebra O R]
  [Fintype ι] [Fintype κ] [Fintype ν] {P : PlaceModule R} {M : RankModule K}

theorem inf_image (X : P.Sub ι) (f : Matrix κ ι R) {B D : P.Sub κ} (le : B ≤ D) :
    D ⊓ X.mapSup f B = (X.infComap f D).mapSup f B := by
  apply Sub.ext_iff.mpr; intro z
  simp only [Sub.mem_inf,Sub.mem_mapSup,Sub.mem_infComap]
  constructor
  · rintro ⟨h,x,a,y,b,rfl⟩
    exact ⟨x,⟨a,by simpa using! (points D).sub_mem h (le b)⟩,y,b,rfl⟩
  · rintro ⟨x,⟨a,h⟩,y,b,rfl⟩
    exact ⟨(points D).add_mem h (le b),x,a,y,b,rfl⟩

theorem sup_image (X : P.Sub ι) (f : Matrix κ ι R) {B D : P.Sub κ} (le : B ≤ D) :
    X.mapSup f B ⊔ D = X.mapSup f D := by
  apply le_antisymm (sup_le (Sub.mapSup_mono le_rfl le) (Sub.right_le_mapSup ..))
  exact Sub.mapSup_le_iff.mpr ⟨Sub.hom_mono le_rfl le_sup_left
    (Sub.mapSup_le_iff.mp (le_refl (X.mapSup f B))).1,le_sup_right⟩

def target (P : PlaceModule R) (d : ν → ℕ) := Sub.box fun i => P.ball (d i) Unit
def count (L : P.IntegralStructure O M) (X : M.Sub ι) (n : ℕ) (u : Matrix ν ι O) (d : ν → ℕ) :=
  (L.lattice X n).conditions (u.mapAlgebraMap R) (target P d)

theorem shift_target (d : ν → ℕ) (k : ℕ) :
    (P.twist k).app (target P d) = target P (fun j => k+d j) := by
  rw [target,(P.twist k).isLax.map_box]
  simp [target,twist_ball]

theorem twist_layer (L : P.IntegralStructure O M) (X : M.Sub ι) (k n : ℕ) :
    (P.twist k).app (L.lattice X n) = P.ball k ι ⊓ L.lattice X (k+n) := by
  have h := congrArg (P.twist k).app ((L.isRay X).ball_inf_twist k n)
  rw [Hom.app_inf,twist_ball,←twist_add,add_zero,add_neg_cancel] at h
  simpa using h.symm

theorem shift_count (L : P.IntegralStructure O M) (X : M.Sub ι) (k n : ℕ)
    (u : Matrix ν ι O) (d : ν → ℕ) :
    count L X n u d = (P.ball k ι ⊓ L.lattice X (k+n)).conditions
      (u.mapAlgebraMap R) (target P fun j => k+d j) := by
  rw [←twist_layer,←shift_target,count,Sub.conditions,Sub.conditions,←Hom.app_mapSup,val_twist,val_twist]
  ring

variable (L : P.IntegralStructure O M) (X : M.Sub ι) (f : Matrix κ ι O)
def Y (k) := (L.lattice X k).mapSup (f.mapAlgebraMap R) (P.ball k κ)

theorem mod_depth {k m : ℕ} (km : k ≤ m) : Y L X f m ⊔ P.ball k κ = Y L X f k := by
  rw [Y,sup_image _ _ (ball_antitone (by exact_mod_cast km)),Y]
  rw [←sup_ball_mapSup _ _ (le_refl (P.ball k κ)),(L.isRay X).sup_ball km]

theorem loss (k n : ℕ) :
    val (P.ball k κ ⊓ L.lattice (X.map (f.mapAlgebraMap K)) (k+n)) -
    val (P.ball k κ ⊓ Y L X f (k+n)) =
      L.truncatedIndex f X (k+n) - L.truncatedIndex f X k := by
  let A := X.map (f.mapAlgebraMap K)
  have a := val_sup_add_val_inf (P.ball k κ) (L.lattice A (k+n))
  have b := val_sup_add_val_inf (P.ball k κ) (Y L X f (k+n))
  rw [sup_comm,(L.isRay A).sup_ball (Nat.le_add_right k n)] at a
  rw [sup_comm,mod_depth L X f (Nat.le_add_right k n)] at b
  unfold A at a
  unfold Y at *
  rw [IntegralStructure.truncatedIndex,IntegralStructure.truncatedIndex]
  linarith

theorem split {n : ℕ} (u : Matrix ν κ O) {d : ν → ℕ} (le : ∀ j, d j ≤ n) (k : ℕ) :
    count L X (k+n) (f.fromRows (u*f)) (Sum.elim (fun _ => k) (fun j => k+d j)) -
      count L X (k+n) f (fun _ => k) =
    (P.ball k κ ⊓ Y L X f (k+n)).conditions (u.mapAlgebraMap R) (target P fun j => k+d j) := by
  have h : P.ball (↑(k+n:ℕ)) ν ≤ target P (fun j => k+d j) :=
    ball_le_box (fun j => Nat.add_le_add_left (le j) k)
  have z : target P (Sum.elim (fun _ : κ => k) (fun j => k+d j)) =
      (P.ball k κ).directSum (target P fun j => k+d j) := by
    rw [ball_eq_box (ι:=κ)];exact Sub.box_sum _
  have eq : target P (fun _ : κ => k) = P.ball k κ := (ball_eq_box _).symm
  rw [count,count,z,eq,Y,inf_image _ _ (ball_antitone (by omega))]
  simp only [mapAlgebraMap,fromRows_map,Matrix.map_mul,Sub.conditions_fromRows,add_sub_cancel_left]
  rw [Sub.conditions,Sub.conditions,Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl h _)]

theorem tendsto_image (bd : L.HasFiniteIndex f X) {n : ℕ} (u : Matrix ν κ O)
    {d : ν → ℕ} (le : ∀ j, d j ≤ n) :
    Tendsto (fun k : ℕ =>
      count L X (k+n) (f.fromRows (u*f)) (Sum.elim (fun _ => k) (fun j => k+d j)) -
      count L X (k+n) f (fun _ => k)) atTop (𝓝 (count L (X.map (f.mapAlgebraMap K)) n u d)) := by
  let i := L.truncatedIndex f X
  let c := count L (X.map (f.mapAlgebraMap K)) n u d
  have m := tendsto_atTop_ciSup (L.truncatedIndex_mono f X) bd
  have t : Tendsto (fun k => c - (i (k+n)-i k)) atTop (𝓝 c) := by
    simpa only [sub_self,sub_zero] using!
      (tendsto_const_nhds (x:=c)).sub ((m.comp (tendsto_add_atTop_nat n)).sub m)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds
  · intro k
    dsimp only [c,i]
    rw [shift_count L _ k,split L X f u le]
    apply sub_le_comm.mpr
    rw [←loss]
    exact (Sub.conditions_sub_mem_Icc (inf_le_inf le_rfl
      (L.mapSup_lattice_le f X (k+n)))).2
  · intro k
    dsimp only [c,i]
    rw [shift_count L (X.map _) k,split L X f u le]
    exact sub_nonneg.mp (Sub.conditions_sub_mem_Icc
      (inf_le_inf le_rfl (L.mapSup_lattice_le f X (k+n)))).1

end Note.Saturation
end
end

/-! ### ImageLimits -/
@[expose] public section
noncomputable section
open NumberField ValuedModule Matrix Filter Set RankModule PlaceModule MetricLattice Topology Gaussian
namespace Note.Saturation
variable {O K R ι κ ν : Type} [CommRing O] [CommRing R] [Field K] [Algebra O K] [Algebra O R]
  [Fintype ι] [Fintype κ] [Fintype ν] {P : PlaceModule R} {M : RankModule K}
  (L : P.IntegralStructure O M) (X : M.Sub ι) (f : Matrix κ ι O)

theorem constant (n : ℕ) :
    count L X n f (fun _ => n) =
    n * dim (X.map (f.mapAlgebraMap K)) - L.truncatedIndex f X n := by
  rw [count,target,←ball_eq_box]
  exact L.conditions_lattice f X n

theorem tendsto_kernel (bd : L.HasFiniteIndex f X) {n : ℕ} (u : Matrix ν ι O)
    {d : ν → ℕ} (le : ∀ j, d j ≤ n) :
    Tendsto (fun k : ℕ =>
      count L X (k+n) (f.fromRows u) (Sum.elim (fun _ => k+n) d) -
      count L X (k+n) f (fun _ => k+n)) atTop
      (𝓝 (count L (X.infKer (f.mapAlgebraMap K)) n u d)) := by
  let i := L.truncatedIndex f X
  let c := count L (X.infKer (f.mapAlgebraMap K)) n u d
  have m := tendsto_atTop_ciSup (L.truncatedIndex_mono f X) bd
  have t : Tendsto (fun k => c + (i (k+n)-i k)) atTop (𝓝 c) := by
    simpa only [sub_self,add_zero] using!
      (tendsto_const_nhds (x:=c)).add ((m.comp (tendsto_add_atTop_nat n)).sub m)
  have h (k) :
      (↑(k+n:ℕ):ℝ) * dim (X.map (f.mapAlgebraMap K)) + c -
      count L X (k+n) (f.fromRows u) (Sum.elim (fun _ => k+n) d) ∈ Icc (i k) (i (k+n)) := by
    rw [Nat.add_comm k n];exact L.conditions_infKer_sub_mem_Icc f X le u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · intro k;dsimp only;rw [constant];unfold c i at *;linarith only [(h k).2]
  · intro k;dsimp only;rw [constant];unfold c i at *;linarith only [(h k).1]

theorem linear {a b h x y w z : ℝ} :
    GaussianData.mix a b h x - GaussianData.mix a y w z =
    GaussianData.mix a (b-y) (h-w) (x-z) := by unfold GaussianData.mix;ring

open GaussianData
abbrev Z := 𝓞 ℚ
abbrev F (H : Family) (ι : Type) [Fintype ι] := H.model.M.Sub ι

structure Realized (H : Family) (V : ConvexLogVolume R) [Algebra Z R] where
  L : V.placeModule.IntegralStructure Z H.model.M
  box : ∀ {ι : Type} [Fintype ι] (p : ι → Label),
    L.app (Sub.box fun j => H.stepInClosure (p j)) = Sub.box (fun j => V.step (p j))
  finite : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {X : F H ι}, IsDefinableFrom H.model.steps X →
    ∀ f : Matrix κ ι Z, L.HasFiniteIndex f X

def standard (H : Family) : Realized H H.toConvexLogVolume where
  L := H.trivialLattices
  box p := H.trivialLattices_app_box p
  finite := by
    intro ι κ _ _ X mem f
    exact ⟨0,Set.forall_mem_range.mpr (H.truncatedIndex_trivialLattices_le ⟨X,mem⟩ f)⟩

def localAt (H : Family) (P : Note.Graph.Prime) : Realized H (H.Δ P) where
  L := (H.localLattices P).toIntegralStructure
  box p := ((Reduction.isLax _).map_box _).trans (by simp only [LocalLogVolumeFamily.localLattices_step])
  finite := by
    intro ι κ _ _ X mem f
    let B : H.model.Definable := ⟨X,mem⟩
    let A := AdelicRecords.ofFamily H
    refine ⟨(A.η B + f.hadamardSize - A.η (B.infKer f))/P.normalizedLogNorm,
      Set.forall_mem_range.mpr ?_⟩
    intro n
    rw [le_div_iff₀' P.normalizedLogNorm_pos,le_sub_iff_add_le']
    simpa [GlobalLattices.index] using!
      A.η_infKer_add_le B f {P} n

end Note.Saturation
end
end

/-! ### Presentations -/
@[expose] public section
noncomputable section
open NumberField ValuedModule Matrix Filter Set RankModule PlaceModule MetricLattice Topology Gaussian
namespace Note.Saturation
open GaussianData
variable {R ι κ ν : Type} [CommRing R] [Algebra Z R]
  [Fintype ι] [Fintype κ] [Fintype ν]
  {J H : Family} {t : ℝ} {U V : ConvexLogVolume R}
  (a : Realized H U) (b : Realized J V)

def Same (a : Realized H U) (b : Realized J V) (t : ℝ)
    (X : F H ι) (A B C : F J ι) : Prop :=
  ∀ {ν : Type} [Fintype ν] (n : ℕ) (u : Matrix ν ι Z) (d : ν → ℕ), (∀ j, d j ≤ n) →
    count a.L X n u d = mix t (count b.L A n u d) (count b.L B n u d) (count b.L C n u d)

abbrev gen (H : Family) (p : ι → Label) : F H ι := Sub.box fun j => H.stepInClosure (p j)

theorem generated (H : Family) (p : ι → Label) : IsDefinableFrom H.model.steps (gen H p) :=
  .box fun j => .of_mem (H.steps_model.ge ⟨p j,rfl⟩)

theorem same_base (e : Affine.Relation V U t) (p : ι → Label) :
    Same a b t (gen H p) (gen J (scale 0 ∘ p)) (gen J (scale c ∘ p)) (gen J p) := by
  intro ν _ n u d le
  simp only [count,IntegralStructure.lattice,gen,a.box,b.box]
  exact Affine.counts e (u.mapAlgebraMap R) p le

theorem limiting {x y z w : ℝ} {f p q v : ℕ → ℝ}
    (u : Tendsto f atTop (𝓝 x)) (l : Tendsto p atTop (𝓝 y)) (m : Tendsto q atTop (𝓝 z))
    (n : Tendsto v atTop (𝓝 w)) (h : ∀ k, f k = mix t (p k) (q k) (v k)) :
    x = mix t y z w := tendsto_nhds_unique (u.congr h) (Affine.limit t l m n)

variable {a b} {X : F H ι} {A B C : F J ι}
theorem Same.ker (h : Same a b t X A B C)
    (hx : IsDefinableFrom H.model.steps X)
    (ha : IsDefinableFrom J.model.steps A) (hb : IsDefinableFrom J.model.steps B)
    (hc : IsDefinableFrom J.model.steps C) (f : Matrix κ ι Z) :
    Same a b t (X.infKer (f.mapAlgebraMap ℚ)) (A.infKer (f.mapAlgebraMap ℚ))
      (B.infKer (f.mapAlgebraMap ℚ)) (C.infKer (f.mapAlgebraMap ℚ)) := by
  intro ν _ n u d le
  apply limiting (tendsto_kernel _ _ _ (a.finite hx f) u le)
    (tendsto_kernel _ _ _ (b.finite ha f) u le) (tendsto_kernel _ _ _ (b.finite hb f) u le)
    (tendsto_kernel _ _ _ (b.finite hc f) u le)
  intro k
  have p : ∀ j, (Sum.elim (fun _ : κ => k+n) d j) ≤ k+n := by
    intro j;cases j <;> simp;exact (le _).trans (Nat.le_add_left ..)
  rw [h _ _ _ p, h _ f _ (fun _ => le_rfl),linear]

theorem Same.image (h : Same a b t X A B C)
    (hx : IsDefinableFrom H.model.steps X)
    (ha : IsDefinableFrom J.model.steps A) (hb : IsDefinableFrom J.model.steps B)
    (hc : IsDefinableFrom J.model.steps C) (f : Matrix κ ι Z) :
    Same a b t (X.map (f.mapAlgebraMap ℚ)) (A.map (f.mapAlgebraMap ℚ))
      (B.map (f.mapAlgebraMap ℚ)) (C.map (f.mapAlgebraMap ℚ)) := by
  intro ν _ n u d le
  apply limiting (tendsto_image _ _ _ (a.finite hx f) u le)
    (tendsto_image _ _ _ (b.finite ha f) u le) (tendsto_image _ _ _ (b.finite hb f) u le)
    (tendsto_image _ _ _ (b.finite hc f) u le)
  intro k
  have p : ∀ j, (Sum.elim (fun _ : κ => k) (fun j => k+d j) j) ≤ k+n := by
    intro j;cases j <;> simp [le]
  rw [h _ _ _ p,h _ f _ (fun _ => Nat.le_add_right k n),linear]

abbrev Expr (ι : Type) := PPFormula Z Label ι
abbrev eval (J : Family) (s : Label → Label) (w : Expr ι) : F J ι :=
  w.eval (algebraMap Z ℚ) (fun p => J.stepInClosure (s p))

theorem same (a : Realized H U) (b : Realized J V)
    (e : Affine.Relation V U t) (w : Expr ι) :
    Same a b t (eval H id w) (eval J (scale 0) w) (eval J (scale c) w) (eval J id w) := by
  exact Same.image (Same.ker (same_base a b e w.label) (generated H _) (generated J _)
    (generated J _) (generated J _) w.eqn) ((generated H _).infKer _) ((generated J _).infKer _)
      ((generated J _).infKer _) ((generated J _).infKer _) w.out

theorem identity [DecidableEq ι] (J : Family) (A : F J ι) :
    count (standard J).L A 1 (1 : Matrix ι ι Z) (fun _ => 1) = dim A := by
  let l := (standard J).L
  have ge := (l.isRay A).mem_Icc 1
  rw [count,target,←ball_eq_box,Sub.conditions,show (1 : Matrix ι ι Z).mapAlgebraMap ℚ = 1 by
    simp [mapAlgebraMap],Sub.mapSup_one,sup_of_le_left ge.1,l.val_lattice,val_ball]
  simp

theorem dim_eval (e : Mixed J H t) (w : Expr ι) :
    dim (eval H id w) =
      mix t (dim (eval J (scale 0) w)) (dim (eval J (scale c) w)) (dim (eval J id w)) := by
  classical
  simpa only [identity] using (same (standard H) (standard J) e.globalEq w
    1 (1 : Matrix ι ι Z) (fun _ => 1) (fun _ => le_rfl))

end Note.Saturation
end
end

/-! ### Projection -/
@[expose] public section
noncomputable section
open NumberField ValuedModule Matrix Filter Set RankModule PlaceModule MetricLattice Topology Gaussian
namespace Note.Saturation
open GaussianData
variable {J H : Family} {t : ℝ} {ι κ ν : Type}
  [Fintype ι] [Fintype κ] [Fintype ν]

theorem presentation (H : Family) {X : F H ι} (h : IsDefinableFrom H.model.steps X) :
    ∃ w : Expr ι, eval H id w = X :=
  PPFormula.exists_eval_eq (H.model.steps_union_bot_top.trans H.steps_model).le h

def decode (H : Family) {X : F H ι} (h : IsDefinableFrom H.model.steps X) : Expr ι :=
  (presentation H h).choose

theorem decode_eq (H : Family) {X : F H ι} (h : IsDefinableFrom H.model.steps X) :
    eval H id (decode H h) = X := (presentation H h).choose_spec

theorem join (J : Family) (s : Label → Label) [DecidableEq ι] (w v : Expr ι) :
    eval J s (w.mapSup 1 v) = eval J s w ⊔ eval J s v := by
  have h := PPFormula.eval_mapSup w 1 v (algebraMap Z ℚ) (N:=J.model.M)
    (fun x => J.stepInClosure (s x))
  rw [Matrix.map_one _ (map_zero _) (map_one _),Sub.mapSup_one] at h
  exact h

def Live (t : ℝ) := 0 < t ∧ t ≤ 1/100

theorem strict {a b c x y z : ℝ} (p : Live t) (l : a ≤ x) (m : b ≤ y) (n : c ≤ z)
    (h : mix t x y z = mix t a b c) : x ≤ a ∧ y ≤ b ∧ z ≤ c := by
  have ap : 0 < Threshold.α := by norm_num [Threshold.α]
  have cp : 0 < Threshold.γ t := by unfold Threshold.γ Threshold.α;linarith [p.2]
  have s := mul_le_mul_of_nonneg_left l ap.le
  have k := mul_le_mul_of_nonneg_left m cp.le
  have d := mul_le_mul_of_nonneg_left n p.1.le
  unfold mix at h
  exact ⟨le_of_mul_le_mul_left (by linarith) ap,le_of_mul_le_mul_left (by linarith) cp,
    le_of_mul_le_mul_left (by linarith) p.1⟩

theorem preserves (e : Mixed J H t) (p : Live t) {v w : Expr ι}
    (l : eval H id v ≤ eval H id w) :
    eval J (scale 0) v ≤ eval J (scale 0) w ∧ eval J (scale c) v ≤ eval J (scale c) w ∧
      eval J id v ≤ eval J id w := by
  classical
  have z := dim_eval e (v.mapSup 1 w)
  rw [join,join,join,join,sup_eq_right.mpr l,dim_eval e w] at z
  obtain ⟨a,b,d⟩ := strict p (dim_mono le_sup_right) (dim_mono le_sup_right) (dim_mono le_sup_right) z.symm
  exact ⟨sup_eq_right.mp (eq_of_le_of_val_le le_sup_right a).symm,
    sup_eq_right.mp (eq_of_le_of_val_le le_sup_right b).symm,
    sup_eq_right.mp (eq_of_le_of_val_le le_sup_right d).symm⟩

inductive Part where | zero | middle | one
def atScale : Part → Label → Label
  | .zero => scale 0
  | .middle => scale c
  | .one => id

theorem well_defined (e : Mixed J H t) (p : Live t) {v w : Expr ι}
    (h : eval H id v = eval H id w) (k : Part) :
    eval J (atScale k) v = eval J (atScale k) w := by
  obtain ⟨a,b,d⟩ := preserves e p h.le
  obtain ⟨a',b',d'⟩ := preserves e p h.ge
  cases k
  · exact le_antisymm a a'
  · exact le_antisymm b b'
  · exact le_antisymm d d'

def project (J : Family) (k : Part) {X : F H ι} (h : IsDefinableFrom H.model.steps X) : F J ι :=
  eval J (atScale k) (decode H h)

theorem computes (e : Mixed J H t) (p : Live t) (k : Part) {X : F H ι}
    (h : IsDefinableFrom H.model.steps X) (w : Expr ι) (hw : eval H id w = X) :
    project J k (H:=H) h = eval J (atScale k) w :=
  well_defined e p ((decode_eq H h).trans hw.symm) k

theorem all_dimensions (e : Mixed J H t) (X : H.model.Definable) :
    dim X.sub = mix t (dim (project J .zero (H:=H) X.mem))
      (dim (project J .middle (H:=H) X.mem)) (dim (project J .one (H:=H) X.mem)) := by
  have u := dim_eval e (decode H X.mem)
  rw [decode_eq] at u
  exact u

def fee (H : Family) (X : F H ι) (s : Finset Note.Graph.Prime) (n : ℕ)
    (v : Matrix ν ι Z) (d : ν → ℕ) : ℝ :=
  ∑ P ∈ s, P.normalizedLogNorm * (count (standard H).L X n v d - count (localAt H P).L X n v d)

def parts (J H : Family) : Note.Graph.Components H where
  scale0 s X n {_} [_] v d := fee J (project J .zero (H:=H) X.mem) s n v d
  scaleC s X n {_} [_] v d := fee J (project J .middle (H:=H) X.mem) s n v d
  scale1 s X n {_} [_] v d := fee J (project J .one (H:=H) X.mem) s n v d

theorem O4 (e : Mixed J H t) : Note.Graph.Decomposes H (parts J H) t := by
  intro s X n ν _ v d le
  let w := decode H X.mem
  let f (L : Family) (Y : F L X.ι) (P : Note.Graph.Prime) :=
    P.normalizedLogNorm * (count (standard L).L Y n v d - count (localAt L P).L Y n v d)
  change (∑ P ∈ s, f H X.sub P) = mix t
    (∑ P ∈ s,f J (eval J (scale 0) w) P) (∑ P ∈ s,f J (eval J (scale c) w) P)
    (∑ P ∈ s,f J (eval J id w) P)
  rw [←sum_mix]
  apply Finset.sum_congr rfl
  intro P _
  have a := same (standard H) (standard J) e.globalEq w n v d le
  have b := same (localAt H P) (localAt J P) (e.localEq P) w n v d le
  have eq : eval H id w = X.sub := decode_eq H X.mem
  rw [eq] at a b
  unfold f
  rw [a,b,weighted]

end Note.Saturation
end
end
