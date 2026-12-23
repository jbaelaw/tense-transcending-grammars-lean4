module
public import Note.Decomposition


/-! ### Uniformizer -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real
open scoped NNReal NumberField.House
namespace Note.Uniformizer
open GaussianData
abbrev Z := 𝓞 ℚ
abbrev R := 𝓞 (AlgebraicClosure ℚ)
abbrev Prime := Note.Graph.Prime

def scalar {O : Type} [CommRing O] (m : ℕ) : Matrix Unit Unit O := (m:O) • 1
abbrev ord (m : ℕ) (P : Prime) : ℕ := ⌊Note.Graph.ord m P⌋₊

theorem order (m : ℕ) (P : Prime) :
    Note.Graph.ord m P = (ord m P:ℝ) ∧ (m:Z) ∈ P.asIdeal ^ ord m P := by
  obtain ⟨e,a,b⟩ := exists_divisor_eq (m:Z) P
  simpa [ord,Note.Graph.ord,a] using b

theorem natural {O : Type} [CommRing O] [Algebra Z O] (m : ℕ) :
    (scalar (O:=Z) m).mapAlgebraMap O = scalar m := by
  ext i j;simp [scalar,mapAlgebraMap]

theorem comp {O : Type} [CommRing O] (a b) :
    scalar (O:=O) (a*b) = scalar a * scalar b := by
  ext i j;simp [scalar,Matrix.mul_apply]

theorem field (J : Family) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    val ((J.placeModule.ball 0 Unit).mapSup (scalar m) (J.placeModule.ball n Unit)) = 0 := by
  have e : (J.placeModule.ball 0 Unit).mapSup (scalar m) (J.placeModule.ball n Unit)
      = J.placeModule.ball 0 Unit := by
    refine le_antisymm (Sub.mapSup_le_iff.mpr
      ⟨mem_hom_of_le_ball le_rfl le_rfl _,ball_antitone (by simp)⟩) ?_
    intro x hx
    apply Sub.mem_mapSup.mpr
    refine ⟨_,(points _).smul_mem (m:ℚ)⁻¹ hx,0,(points _).zero_mem,?_⟩
    rw [add_zero];funext i
    simp [scalar,inv_smul_smul₀ (by positivity : (m:ℚ)≠0)]
  rw [e,val_ball];simp

def image (J : Family) (P : Prime) (m n : ℕ) :=
  ((J.Δ P).placeModule.ball 0 Unit).mapSup (scalar m) ((J.Δ P).placeModule.ball n Unit)

theorem bound (J : Family) (s : Finset Prime) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ P ∈ s, P.normalizedLogNorm * (-val (image J P m n)) ≤ log ((m:ℝ)+1) := by
  let f := scalar (O:=Z) m
  let p : Unit → Label := fun _ => (0,-(n:ℝ))
  have h := (J.sum_loss_mem_Icc s f.bordered_mulVec_surjective (Sum.elim 0 p)).2
  have vol {O : Type} [CommRing O] [Algebra Z O] (V : ConvexLogVolume O) :
      V.vol (f.bordered.mapAlgebraMap O) (Sum.elim 0 p) =
      val ((V.placeModule.ball 0 Unit).mapSup (scalar m) (V.placeModule.ball n Unit)) := by
    have eq : f.bordered.mapAlgebraMap O = (scalar m).bordered := by
      unfold bordered mapAlgebraMap f
      rw [fromCols_map,Matrix.map_one _ (map_zero _) (map_one _)]
      exact congrArg (fun v : Matrix Unit Unit O => v.fromCols (1:Matrix Unit Unit O)) (natural m)
    rw [eq,←V.val_bordered,Sub.box_unit,Sub.box_unit,V.ball_eq_lattice,V.ball_eq_lattice]
    simp [p,Prod.zero_eq_mk]
  have u : house (m:ℚ) = (m:ℝ) := by
    have w : house (1:ℚ) = 1 := by simp [house]
    simpa [w] using house_nat_mul (1:ℚ) m
  simp only [vol,field J hm,zero_sub] at h
  have v : house (1:ℚ) = 1 := by simp [house]
  simpa [image,bordered,mass_fromCols,f,Tensor.mass,scalar,u,v] using! h

theorem below (J : Family) (P : Prime) (m n : ℕ) (h : ord m P ≤ n) :
    image J P m n ≤ (J.Δ P).placeModule.ball (ord m P) Unit := by
  have a := (J.Δ P).smul_mem_hom (J.hasOrderGE P (ord m P) _ (order m P).2)
  refine Sub.mapSup_le_iff.mpr ⟨?_,ball_antitone (by exact_mod_cast h)⟩
  simpa [scalar] using! a

theorem induction_step (J : Family) (P : Prime) (m n k : ℕ) :
    image J P (m^(k+1)) (n+k*ord m P) ≤
      ((J.Δ P).placeModule.twist (↑(k*ord m P:ℕ))).app (image J P m n) := by
  let D := (J.Δ P).placeModule
  have shift (j : ℕ) :
      scalar (m^j) ∈ (D.ball 0 Unit).hom (D.ball (↑(j*ord m P:ℕ)) Unit) := by
    induction j with
    | zero => simp [scalar,Sub.one_mem_hom_iff_le]
    | succ j ih =>
      have a := (Sub.mapSup_le_iff.mp (below J P m (ord m P) le_rfl)).1
      have b := (D.twist (↑(j*ord m P:ℕ))).isLax.mem_hom (scalar m) a
      rw [twist_ball,twist_ball,add_zero,← Nat.cast_add,← Nat.succ_mul] at b
      rw [pow_succ',comp]
      apply Sub.mem_hom.mpr
      intro x hx
      rw [onTuples_mul]
      exact Sub.mem_hom.mp b _ (Sub.mem_hom.mp ih _ hx)
  rw [image,image,Hom.app_mapSup,twist_ball,twist_ball,add_zero,pow_succ',comp,
    add_comm (↑(k*ord m P:ℕ):ℤ),←Nat.cast_add]
  refine Sub.mapSup_le_iff.mpr ⟨?_,Sub.right_le_mapSup ..⟩
  apply Sub.mem_hom.mpr
  intro x hx
  rw [onTuples_mul]
  exact Sub.mem_hom.mp (Sub.mem_hom_mapSup ..) _ (Sub.mem_hom.mp (shift k) _ hx)

end Note.Uniformizer
end
end

/-! ### BallExact -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset
namespace Note.Uniformizer
open GaussianData

theorem power_bound (J : Family) (s : Finset Prime) {m : ℕ} (hm : 0 < m)
    (cover : (divisor (m:Z)).support ⊆ s) (d : Prime → ℕ) (k : ℕ) :
    (∑ P ∈ s, P.normalizedLogNorm * (-val (image J P m (d P)))) + k*log (m:ℝ) ≤
      log ((m:ℝ)^(k+1)+1) := by
  let N := s.sup (fun P => d P + k*ord m P)
  have e : log (m:ℝ) = ∑ P ∈ s, P.normalizedLogNorm * ord m P := by
    rw [←Note.Graph.product _ cover]
    exact Finset.sum_congr rfl fun P _ => by rw [(order m P).1]
  refine le_trans ?_ (show (∑ P ∈ s,P.normalizedLogNorm *
       (-val (image J P (m^(k+1)) N))) ≤ log ((m:ℝ)^(k+1)+1) by
         simpa using bound J s (pow_pos hm (k+1)) N)
  rw [e,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro P hp
  have le : d P + k*ord m P ≤ N := Finset.le_sup (f:=fun Q => d Q+k*ord m Q) hp
  have a : image J P (m^(k+1)) N ≤ image J P (m^(k+1)) (d P+k*ord m P) :=
    Sub.mapSup_mono le_rfl (ball_antitone (by exact_mod_cast le))
  have b := val_mono (a.trans (induction_step J P m (d P) k))
  rw [val_twist,Fintype.card_unit] at b
  push_cast at b
  linarith only [mul_le_mul_of_nonneg_left b P.normalizedLogNorm_pos.le]

theorem aggregate (J : Family) (s : Finset Prime) {m : ℕ} (hm : 1 < m)
    (cover : (divisor (m:Z)).support ⊆ s) (d : Prime → ℕ) :
    (∑ P ∈ s, P.normalizedLogNorm * (-val (image J P m (d P)))) ≤ log (m:ℝ) := by
  let x : ℝ := m
  have p : 1 < x := by unfold x;exact_mod_cast hm
  have pos := zero_lt_one.trans p
  apply le_of_forall_gt_imp_ge_of_dense
  intro y h
  have hy : 0 < y-log x := sub_pos.mpr h
  obtain ⟨k,large⟩ := pow_unbounded_of_one_lt (1/(y-log x)) p
  have small : 1/(x^(k+1)) < y-log x := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hy).mp (large.trans_le (pow_le_pow_right₀ p.le (Nat.le_succ k)))
  have kpos : 0 < x^(k+1) := by positivity
  have hlog := log_le_sub_one_of_pos (show 0 < (x^(k+1)+1)/(x^(k+1)) by positivity)
  rw [log_div (by positivity) kpos.ne',add_div,div_self kpos.ne',log_pow] at hlog
  have b := power_bound J s (show 0 < m by omega) cover d k
  push_cast at hlog
  unfold x at *
  linarith only [small,hlog,b]

theorem exact_image (J : Family) (P : Prime) {m : ℕ} (hm : 0 < m) {n : ℕ} (h : ord m P ≤ n) :
    image J P m n = (J.Δ P).placeModule.ball (ord m P) Unit := by
  classical
  apply MetricLattice.eq_of_le_of_val_le (below J P m n h)
  rw [val_ball,Fintype.card_unit];push_cast
  by_cases one : m=1
  · subst m
    have e : ord 1 P = 0 := by simp [ord,Note.Graph.ord]
    have k : image J P 1 n = (J.Δ P).placeModule.ball 0 Unit := by
      simp only [image,scalar,Nat.cast_one,one_smul,Sub.mapSup_one,sup_eq_left.mpr
        (ball_antitone (show (0:ℤ) ≤ n by simp))]
    rw [e,k,val_ball];simp
  let s := insert P (divisor (m:Z)).support
  let d := fun Q => max n (ord m Q)
  have inc : (divisor (m:Z)).support ⊆ s := subset_insert _ _
  have a := aggregate J s (show 1 < m by omega) inc d
  rw [←Note.Graph.product _ inc] at a
  have b (Q : Prime) (_ : Q ∈ s) : Q.normalizedLogNorm * Note.Graph.ord m Q ≤
      Q.normalizedLogNorm * (-val (image J Q m (d Q))) := by
    have k := val_mono (below J Q m (d Q) (le_max_right ..))
    rw [val_ball,Fintype.card_unit] at k
    push_cast at k
    rw [(order m Q).1]
    exact mul_le_mul_of_nonneg_left (by linarith) Q.normalizedLogNorm_pos.le
  by_contra! strict
  refine a.not_gt (sum_lt_sum b ⟨P,mem_insert_self _ _,?_⟩)
  rw [(order m P).1,show d P = n from max_eq_left h]
  exact mul_lt_mul_of_pos_left (by linarith) P.normalizedLogNorm_pos

end Note.Uniformizer
end
end

/-! ### Shifts -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal
namespace Note.Uniformizer
open GaussianData
variable {O : Type} [CommRing O]
theorem stable {M : ValuedModule O} (X : M.Sub Unit) (m : ℕ) :
    scalar m ∈ X.hom X := by simpa using! Sub.mem_pow_hom_pow (scalar (O:=O) m) X

theorem maps_shift (D : ConvexLogVolume O) {m e : ℕ}
    (ord : scalar m ∈ (D.placeModule.ball 0 Unit).hom (D.placeModule.ball e Unit))
    (q : Label) : scalar m ∈ (D.lattice q).hom (D.lattice (q.1,q.2-e)) := by
  obtain ⟨g,⟨ξ,b⟩,rfl⟩ := exists_frame q
  let v (x : ℝ) := frame g (x • ξ,b)
  let f (x : ℝ) := val ((D.lattice (v x)).mapSup (scalar m)
    (D.lattice (frame g (x • ξ,b-e))))
  let w (x : ℝ) : Unit ⊕ Unit → GaussianData.Vector × ℝ :=
    Sum.elim (fun _ => (x • ξ,b)) (fun _ => (x • ξ,b-e))
  let z := fun _ : Unit ⊕ Unit => g
  have eval (x) : f x = D.vol (scalar m).bordered (frames z (w x)) := by
    have eq : frames z (w x) = Sum.elim (fun _ : Unit => v x)
        (fun _ : Unit => frame g (x • ξ,b-e)) := by funext i;cases i <;> rfl
    rw [eq,←D.val_bordered,Sub.box_unit,Sub.box_unit];rfl
  have cv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ u v hu hv he
    have eq : w (u • x+v • y) = u • w x + v • w y := by
      funext i
      cases i <;> apply Prod.ext <;> simp [w,add_smul,smul_smul,←add_mul,he]
    rw [eval,eval,eval,eq]
    exact (D.convexOn (bordered_mulVec_surjective (scalar m)) z).2 trivial trivial hu hv he
  have hi (x) : f x ≤ b := by
    have k := D.lattice_mono (v x).1 (show (v x).2-e ≤ (v x).2 by simp)
    have le : (D.lattice (v x)).mapSup (scalar m) (D.lattice ((v x).1,(v x).2-e)) ≤ D.lattice (v x) :=
      Sub.mapSup_le_iff.mpr ⟨stable _ _,k⟩
    exact (val_mono le).trans_eq (D.val_lattice _)
  have zero : f 0 ≤ b-e := by
    have k : scalar m ∈ (D.lattice (0,b)).hom (D.lattice (0,b-e)) := by
      have mm := (D.labelAction (.ofAdd b,1)).isLax.mem_hom (scalar m) ord
      rw [D.ball_eq_lattice,D.ball_eq_lattice] at mm
      simpa [ConvexLogVolume.lattice,D.labelAction_lattice,Label.vadd_def,sub_eq_neg_add] using! mm
    have le : (D.lattice (0,b)).mapSup (scalar m) (D.lattice (0,b-e)) ≤ D.lattice (0,b-e) :=
      Sub.mapSup_le_iff.mpr ⟨k,le_rfl⟩
    simpa [f,v] using! (val_mono le).trans_eq (D.val_lattice _)
  have u := (cv.eq_of_forall_le hi 1 0).le.trans zero
  have eq : (D.lattice (frame g (ξ,b))).mapSup (scalar m) (D.lattice (frame g (ξ,b-e))) ≤
      D.lattice (frame g (ξ,b-e)) := by
    apply (eq_of_le_of_val_le (Sub.right_le_mapSup ..) _).ge
    rw [D.val_lattice]
    simpa [f,v] using! u
  exact (Sub.mapSup_le_iff.mp eq).1

theorem moves (J : Family) (P : Prime) (m : ℕ) (q : Label) :
    scalar m ∈ ((J.Δ P).lattice q).hom ((J.Δ P).lattice (q.1,q.2-ord m P)) :=
  maps_shift _ (Sub.mapSup_le_iff.mp (below J P m (ord m P) le_rfl)).1 q

theorem preimage (J : Family) (P : Prime) {m : ℕ} (mp : 0 < m) {n : ℕ}
    (le : ord m P ≤ n) :
    ((J.Δ P).placeModule.ball 0 Unit).infComap (scalar m) ((J.Δ P).placeModule.ball n Unit) =
      (J.Δ P).placeModule.ball (↑(n-ord m P:ℕ)) Unit := by
  symm
  apply eq_of_le_of_val_le
  · have a := Note.Lengths.lowers (J.localLattices P) m (order m P).2 n le
    change (scalar (O:=Z) m).mapAlgebraMap R ∈ _ at a
    rw [natural] at a
    exact fun _ h => Sub.mem_infComap.mpr ⟨ball_antitone (by simp) h,Sub.mem_hom.mp a _ h⟩
  · have z := val_mapSup_add_val_infComap ((J.Δ P).placeModule.ball 0 Unit) (scalar m)
      ((J.Δ P).placeModule.ball n Unit)
    have e := exact_image J P mp le
    unfold image at e
    rw [e] at z
    simp only [val_ball,Fintype.card_unit,Int.cast_natCast,Int.cast_zero,Nat.cast_one,Nat.cast_sub le,Int.cast_sub] at *
    linarith

end Note.Uniformizer
end
end

/-! ### Box -/
@[expose] public section
noncomputable section
open ValuedModule Matrix Filter Set RankModule PlaceModule MetricLattice Topology Gaussian Finset
namespace Note.Box
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ] {P : PlaceModule O}
  {M : ValuedModule O}
theorem sides {X : ι → M.Sub Unit} {x : ι → M.Carrier} :
    x ∈ Sub.box X ↔ ∀ i, (fun _ : Unit => x i) ∈ X i := by
  simp only [Sub.mem_box,Sub.mem_toSubmodule]

theorem pick (X : ι → M.Sub Unit) (i : ι) (B : M.Sub Unit) :
    (Sub.box X).mapSup (selectionMatrix O fun _ : Unit => i) B = X i ⊔ B := by
  classical
  apply Sub.ext_iff.mpr
  intro v
  constructor
  · rintro h
    obtain ⟨u,hu,y,hy,rfl⟩ := Sub.mem_mapSup.mp h
    rw [onTuples_selectionMatrix]
    exact Sub.mem_sup.mpr ⟨_,sides.mp hu i,y,hy,rfl⟩
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Sub.mem_sup.mp h
    let u (j : ι) := if j=i then x () else 0
    refine Sub.mem_mapSup.mpr ⟨u,sides.mpr ?_,y,hy,?_⟩
    · intro j
      by_cases k : j=i
      · subst j;simpa [u] using! hx
      · simp only [u,ite_eq_right k];exact (points _).zero_mem
    · rw [onTuples_selectionMatrix,show u ∘ (fun _ : Unit => i) = x by funext j;simp [u]]

theorem change_one [DecidableEq ι] (X Y : ι → M.Sub Unit) (i : ι)
    (eq : ∀ j, j≠i → X j = Y j) :
    val (Sub.box X) - val (Sub.box Y) = val (X i) - val (Y i) := by
  let f := selectionMatrix O (fun _ : Unit => i)
  have same : (Sub.box X).infComap f (Y i) = (Sub.box Y).infComap f (X i) := by
    apply Sub.ext_iff.mpr
    intro v
    simp only [Sub.mem_infComap,sides,f,onTuples_selectionMatrix,Function.comp_def]
    constructor
    · rintro ⟨h,k⟩
      refine ⟨fun j => ?_,h i⟩
      by_cases a : j=i
      · subst j;exact k
      · rw [←eq _ a];exact h _
    · rintro ⟨h,k⟩
      refine ⟨fun j => ?_,h i⟩
      by_cases a : j=i
      · subst j;exact k
      · rw [eq _ a];exact h _
  have p := val_mapSup_add_val_infComap (Sub.box X) f (Y i)
  have q := val_mapSup_add_val_infComap (Sub.box Y) f (X i)
  rw [same,pick] at p
  rw [pick,sup_comm] at q
  linarith

theorem volume (X : ι → P.Sub Unit) : val (Sub.box X) = ∑ i, val (X i) := by
  classical
  let f := fun (s : Finset ι) i => if i ∈ s then X i else P.ball 0 Unit
  have h (s : Finset ι) : val (Sub.box (f s)) = ∑ i ∈ s, val (X i) := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : f ∅ = fun _ => P.ball 0 Unit := by funext;simp [f]
      rw [eq,←ball_eq_box,val_ball,sum_empty];simp
    | @insert i s hi ih =>
      have e := change_one (f (insert i s)) (f s) i (by intro j h;simp [f,h])
      have a : f (insert i s) i = X i := by simp [f]
      have b : f s i = P.ball 0 Unit := by simp [f,hi]
      rw [a,b,val_ball,ih] at e
      rw [sum_insert hi];push_cast at e;linarith
  simpa [f] using h univ

theorem diag (X Y : ι → M.Sub Unit) [DecidableEq ι] (m : ι → ℕ) :
    (Sub.box X).mapSup (diagonal fun i => (m i:O)) (Sub.box Y) =
      Sub.box fun i => (X i).mapSup (Uniformizer.scalar (m i)) (Y i) := by
  apply Sub.ext_iff.mpr
  intro v
  have calc' (i : ι) (x : ι → M.Carrier) :
      (diagonal fun j => (m j:O)).onTuples x i = (m i:O) • x i := by
    simp [onTuples_apply,diagonal_apply]
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Sub.mem_mapSup.mp h
    apply sides.mpr;intro i
    refine Sub.mem_mapSup.mpr ⟨_,sides.mp hx i,_,sides.mp hy i,?_⟩
    funext u;simp [Uniformizer.scalar,calc']
  · intro h
    choose x hx y hy hs using (fun i => Sub.mem_mapSup.mp (sides.mp h i))
    refine Sub.mem_mapSup.mpr ⟨fun i => x i (),sides.mpr hx,fun i => y i (),sides.mpr hy,?_⟩
    funext i
    simpa [Uniformizer.scalar,calc'] using congrFun (hs i) ()

end Note.Box
end
end

/-! ### ScalarLoss -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal
namespace Note.Uniformizer
open GaussianData
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]

theorem step_dim (J : Family) (P : Prime) (p : Label) :
    dim ((J.Δ P).step p) = dim (J.stepInClosure p) := by
  have k := J.dim_span_step_eq P (1 : Matrix Unit Unit Z) (fun _ => p)
  simpa [mapAlgebraMap,Sub.map_one] using! k

theorem value_step (J : Family) (P : Prime) (p : Label) (n : ℕ) :
    val ((J.Δ P).stepLattice p n) = n*(dim (J.stepInClosure p)-1) := by
  rw [←step_dim J P]
  simpa [dim] using! val_ray ((J.Δ P).step p) n

theorem cost (J : Family) (P : Prime) {m : ℕ} (mp : 0 < m) (p : Label)
    {n : ℕ} (le : ord m P ≤ n) :
    let V := J.Δ P
    let X := V.stepLattice p n
    val X - val (X.mapSup (scalar m) (V.placeModule.ball n Unit)) =
      (ord m P:ℝ)*dim (J.stepInClosure p) := by
  let V := J.Δ P
  let X := V.stepLattice p n
  have ray := V.isRay_stepLattice p
  have eq : X.infComap (scalar m) (V.placeModule.ball n Unit) =
      X ⊓ V.placeModule.ball (↑(n-ord m P:ℕ)) Unit := by
    rw [←preimage J P mp le]
    apply Sub.ext_iff.mpr
    intro v
    simp only [Sub.mem_inf,Sub.mem_infComap]
    exact ⟨fun h => ⟨h.1,(ray.mem_Icc n).2 h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have a := val_sup_add_val_inf X (V.placeModule.ball (↑(n-ord m P:ℕ)) Unit)
  have b := val_mapSup_add_val_infComap X (scalar m) (V.placeModule.ball n Unit)
  have cut : X ⊔ V.placeModule.ball (↑(n-ord m P:ℕ)) Unit =
      V.stepLattice p (n-ord m P) := ray.sup_ball (Nat.sub_le _ _)
  rw [eq,val_ball] at b
  rw [cut,val_ball] at a
  dsimp only
  unfold X V at *
  simp only [Fintype.card_unit,Nat.cast_one,Int.cast_natCast,value_step,
    Nat.cast_sub le,Int.cast_sub] at a b ⊢
  linarith only [a,b]

theorem box_cost (J : Family) (P : Prime) [DecidableEq ι] (m : ι → ℕ)
    (mp : ∀ i, 0 < m i) (p : ι → Label) {n : ℕ} (le : ∀ i, ord (m i) P ≤ n) :
    let W := Sub.box fun i => (J.Δ P).stepLattice (p i) n
    val W - val (W.mapSup (diagonal fun i => (m i:R)) ((J.Δ P).placeModule.ball n ι)) =
      ∑ i, (ord (m i) P:ℝ)*dim (J.stepInClosure (p i)) := by
  dsimp only
  rw [ball_eq_box (ι:=ι),Box.diag,Box.volume,Box.volume,←sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => cost J P (mp i) (p i) (le i)

theorem field_scalar {M : ValuedModule ℚ} (X : M.Sub Unit)
    {m : ℕ} (mp : 0 < m) (B : M.Sub Unit) :
    X.mapSup (scalar m) B = X ⊔ B := by
  apply le_antisymm
  · apply Sub.mapSup_le_iff.mpr
    exact ⟨Sub.hom_mono le_rfl le_sup_left (stable _ _),le_sup_right⟩
  · refine sup_le ?_ (Sub.right_le_mapSup ..)
    intro x hx
    refine Sub.mem_mapSup.mpr ⟨_,(points _).smul_mem (m:ℚ)⁻¹ hx,0,(points _).zero_mem,?_⟩
    rw [add_zero];funext j;simp [scalar,inv_smul_smul₀ (by positivity : (m:ℚ) ≠ 0)]

theorem stepBox {O : Type} [CommRing O] (V : ConvexLogVolume O) (p : ι → Label) (n : ℕ) :
    (Sub.box fun i => V.step (p i)).1 n = Sub.box fun i => V.stepLattice (p i) n :=
  (isLax_ray n).map_box _

end Note.Uniformizer
end
end

/-! ### Rescale -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal
namespace Note.Uniformizer
open GaussianData
open Saturation (target)
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

def diag (O : Type) [CommRing O] (d : ι → ℕ) : Matrix ι ι O := diagonal fun i => (d i:O)
theorem action {W : Type*} [AddCommGroup W] [Module O W] (d : ι → ℕ) (x : ι → W) (i) :
    (diag O d).onTuples x i = (d i:O) • x i := by simp [diag,onTuples_apply,diagonal_apply]
theorem diag_maps {M : ValuedModule O} (d : ι → ℕ) {X Y : ι → M.Sub Unit}
    (h : ∀ i, scalar (d i) ∈ (X i).hom (Y i)) : diag O d ∈ (Sub.box X).hom (Sub.box Y) := by
  apply Sub.mem_hom.mpr;intro x hx;apply Box.sides.mpr
  intro i;simp only [action]
  simpa [scalar] using! Sub.mem_hom.mp (h i) _ (Box.sides.mp hx i)

theorem scaled_target (J : Family) (P : Prime) (m : ℕ) (d : ι → ℕ) :
    diag R (fun _ => m) ∈ (target (J.Δ P).placeModule d).hom
      (target (J.Δ P).placeModule fun i => ord m P + d i) := by
  apply diag_maps
  intro i
  have a := Note.Lengths.lowers (J.localLattices P) m (order m P).2 (ord m P+d i) (by omega)
  rw [Nat.add_sub_cancel_left] at a
  change (scalar (O:=Z) m).mapAlgebraMap R ∈ _ at a
  rw [natural] at a
  exact a

omit [DecidableEq ι] [DecidableEq κ] in
theorem mono_comp {M : ValuedModule O} (X : M.Sub ι) (v : Matrix κ ι O)
    {A B : M.Sub κ} {u : Matrix κ κ O} (h : u ∈ A.hom B) :
    X.conditions (u*v) B ≤ X.conditions v A := by
  rw [Sub.conditions_eq,Sub.conditions_eq]
  apply sub_le_sub le_rfl
  apply val_mono
  intro x hx
  obtain ⟨p,z⟩ := Sub.mem_infComap.mp hx
  exact Sub.mem_infComap.mpr ⟨p,by rw [onTuples_mul];exact Sub.mem_hom.mp h _ z⟩

omit [Fintype ι] in
theorem diag_map {L : Type} [CommRing L] [Algebra Z L] (d : ι → ℕ) :
    (diag Z d).mapAlgebraMap L = diag L d := by
  ext i j;by_cases h : i=j <;> simp [mapAlgebraMap,diag,h]

def Scales (w v : Matrix κ ι Z) (m : ℕ) (D : ι → ℕ) :=
  w * diag Z D = diag Z (fun _ => m) * v

theorem Scales.eq {w v : Matrix κ ι Z} {m D} (e : Scales w v m D)
    (O : Type) [CommRing O] [Algebra Z O] :
    w.mapAlgebraMap O * diag O D = diag O (fun _ => m) * v.mapAlgebraMap O := by
  rw [←diag_map (L:=O) D,←diag_map (L:=O) (fun _ : κ => m)]
  unfold mapAlgebraMap
  have k := congrArg (fun w : Matrix κ ι Z => w.map (algebraMap Z O)) e
  exact (Matrix.map_mul (L:=w) (M:=diag Z D) (f:=algebraMap Z O)).symm.trans
    (k.trans (Matrix.map_mul (L:=diag Z (fun _ : κ => m)) (M:=v) (f:=algebraMap Z O)))

theorem scale_local (J : Family) (P : Prime) (p : ι → Label) {n : ℕ}
    {w v : Matrix κ ι Z} {m D} (e : Scales w v m D) (dp : ∀ i, 0 < D i)
    (d : κ → ℕ) (high : ∀ j, ord m P + d j ≤ n) (col : ∀ i, ord (D i) P ≤ n) :
    Affine.count (J.Δ P) n (w.mapAlgebraMap R) p (fun j => ord m P+d j) ≤
      Affine.count (J.Δ P) n (v.mapAlgebraMap R) p d +
        ∑ i, (ord (D i) P:ℝ)*dim (J.stepInClosure (p i)) := by
  let V := J.Δ P
  let X := Sub.box fun i => V.stepLattice (p i) n
  let B := V.placeModule.ball n ι
  let T := target V.placeModule fun j => ord m P + d j
  have sub : X.mapSup (diag R D) B ≤ X := by
    apply Sub.mapSup_le_iff.mpr
    refine ⟨diag_maps _ (fun i => stable _ _),?_⟩
    unfold B;rw [ball_eq_box]
    exact Sub.box_mono fun i => ((V.isRay_stepLattice (p i)).mem_Icc n).1
  have c := (Sub.conditions_sub_mem_Icc (u:=w.mapAlgebraMap R) (D:=T) sub).2
  have eq : (X.mapSup (diag R D) B).conditions (w.mapAlgebraMap R) T =
       X.conditions (diag R (fun _ => m)*v.mapAlgebraMap R) T := by
    have hom : (w.mapAlgebraMap R) ∈ B.hom T := mem_hom_of_le_ball le_rfl (ball_le_box high) _
    rw [Sub.conditions,Sub.conditions,Sub.mapSup_mapSup hom,e.eq]
  rw [eq] at c
  have a := mono_comp X (v.mapAlgebraMap R) (scaled_target J P m d)
  have f : val X - val (X.mapSup (diag R D) B) = _ := box_cost J P D dp p col
  rw [f] at c
  unfold Affine.count
  rw [stepBox]
  exact le_trans (sub_le_iff_le_add'.mp c) (add_le_add_left a _)

theorem scale_field (J : Family) (p : ι → Label) {n : ℕ}
    {w v : Matrix κ ι Z} {m D} (e : Scales w v m D) (mp : 0 < m) (dp : ∀ i, 0 < D i)
    (d : κ → ℕ) (le : ∀ j,d j ≤ n) :
    Affine.count J.toConvexLogVolume n (w.mapAlgebraMap ℚ) p d =
      Affine.count J.toConvexLogVolume n (v.mapAlgebraMap ℚ) p d := by
  let V := J.toConvexLogVolume
  let X := Sub.box fun i => V.stepLattice (p i) n
  let T := target V.placeModule d
  have eq : X.mapSup (diag ℚ D) (V.placeModule.ball n ι) = X := by
    unfold X diag;rw [ball_eq_box (ι:=ι),Box.diag]
    exact congrArg Sub.box (funext fun i => (field_scalar _ (dp i) _).trans
      (sup_eq_left.mpr ((V.isRay_stepLattice (p i)).mem_Icc n).1))
  have a := Sub.mapSup_mapSup (u:=w.mapAlgebraMap ℚ)
    (mem_hom_of_le_ball le_rfl (ball_le_box le) _) X (diag ℚ D)
  rw [eq,e.eq] at a
  have same : X.infComap (diag ℚ (fun _ : κ => m)*v.mapAlgebraMap ℚ) T =
      X.infComap (v.mapAlgebraMap ℚ) T := by
    apply Sub.ext_iff.mpr
    intro x
    have q : diag ℚ (fun _ : κ => m) ∈ T.hom T := diag_maps _ (fun _ => stable _ _)
    simp only [Sub.mem_infComap,onTuples_mul]
    exact and_congr_right fun _ => ⟨fun h => by
      have f := (points T).smul_mem (m:ℚ)⁻¹ h
      rwa [show (m:ℚ)⁻¹ • (diag ℚ (fun _ : κ => m)).onTuples ((v.mapAlgebraMap ℚ).onTuples x) =
        (v.mapAlgebraMap ℚ).onTuples x by
          funext i;rw [Pi.smul_apply];erw [action (O:=ℚ) (fun _ : κ => m),inv_smul_smul₀ (by positivity : (m:ℚ)≠0)]] at f,
        fun h => Sub.mem_hom.mp q _ h⟩
  unfold Affine.count
  rw [stepBox]
  change X.conditions _ T = X.conditions _ T
  have h : X.conditions (w.mapAlgebraMap ℚ) T =
      X.conditions (diag ℚ (fun _ : κ => m)*v.mapAlgebraMap ℚ) T := by rw [Sub.conditions,Sub.conditions]; exact congrArg (fun X => MetricLattice.val X-MetricLattice.val T) a
  rw [h,Sub.conditions_eq,Sub.conditions_eq,same]

end Note.Uniformizer
end
end
