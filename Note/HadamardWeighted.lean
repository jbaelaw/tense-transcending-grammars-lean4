module
public import Note.Scaling


/-! ### Panel -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Panel
open Uniformizer GaussianData
variable {ι κ τ O : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

theorem pad (V : ConvexLogVolume O) (T : Matrix κ ι O) (p : ι → Label) (q : κ → Label)
    (onto : Function.Surjective T.mulVec) :
    V.vol T p ≤ V.vol T.bordered (Sum.elim p q) := by
  let u : Matrix (ι ⊕ κ) ι O := Matrix.fromRows 1 0
  have eq : (1:Matrix κ κ O)*T.bordered*u = T := by
    unfold u;rw [Matrix.one_mul,bordered,fromCols_mul_fromRows];simp
  have labels : u.RespectsLabels p (Sum.elim p q) := by
    intro i j h
    cases i with
    | inl k =>
      have a : k=j := by by_contra e;simp [u,e] at h
      subst k;exact le_rfl
    | inr k => simp [u] at h
  have a := V.mul_mul_le 1 u labels rfl T.bordered_mulVec_surjective (by rw [eq];exact onto)
  rw [eq] at a;exact a

theorem unpad (V : ConvexLogVolume O) (T : Matrix κ ι O) (p : ι → Label) (q : κ → Label)
    (pre : ∀ y : κ → O, ∃ x, T *ᵥ x = y ∧ ∀ i, x i ≠ 0 → ∀ j, q j ≤ p i) :
    V.vol T.bordered (Sum.elim p q) ≤ V.vol T p := by
  choose x hit ok using pre
  let w : Matrix ι κ O := Matrix.of fun i j => x ((1:Matrix κ κ O).col j) i
  have ri : T*w = 1 := by
    ext i j
    exact congrFun (hit ((1:Matrix κ κ O).col j)) i
  let u := (1:Matrix ι ι O).fromCols w
  have eq : (1:Matrix κ κ O)*T*u = T.bordered := by
    unfold u;rw [Matrix.one_mul,mul_fromCols,ri,Matrix.mul_one]
  have labels : u.RespectsLabels (Sum.elim p q) p := by
    intro i j h
    cases j with
    | inl k =>
      have a : i=k := by by_contra e;simp [u,e] at h
      subst k;exact le_rfl
    | inr k => exact ok ((1:Matrix κ κ O).col k) i h k
  have a := V.mul_mul_le 1 u labels rfl (fun z => ⟨x z,hit z⟩ : Function.Surjective T.mulVec)
    (by rw [eq];exact T.bordered_mulVec_surjective)
  rw [eq] at a;exact a

abbrev Cols (ι κ : Type) := (ι ⊕ (ι ⊕ κ)) ⊕ κ

def T (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι O) : Matrix (ι ⊕ κ) (Cols ι κ) O :=
  (((diag O b).fromRows w).fromCols
    (fromBlocks (diag O a) 0 0 (diag O (fun _ : κ => m)))).fromCols (fromRows 0 1)

def depth (d : ι → ℕ) : ι → Label := fun i => (0,-(d i:ℝ))
def lab (p : ι → Label) (d : κ → ℕ) (N : ℕ) : Cols ι κ → Label :=
  Sum.elim (Sum.elim 0 (Sum.elim p (depth d))) (depth fun _ => N)

variable (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι O)

theorem apply_T (x y : ι → O) (z : κ → O) :
    T a b m w *ᵥ Sum.elim (Sum.elim x (Sum.elim y 0)) z =
      Sum.elim (fun i => (b i:O)*x i + (a i:O)*y i) (w *ᵥ x + z) := by
  simp [T,Uniformizer.diag,fromCols_mulVec,fromRows_mulVec,funext_iff,Matrix.mulVec,dotProduct,diagonal_apply]

theorem onto (cut : ∀ i, a i = 1 ∨ b i = 1) : Function.Surjective (T a b m w).mulVec := by
  intro z
  let x := fun i => if b i=1 then z (.inl i) else 0
  let y := fun i => if b i=1 then 0 else z (.inl i)
  refine ⟨Sum.elim (Sum.elim x (Sum.elim y 0)) (z ∘ Sum.inr - w *ᵥ x),?_⟩
  rw [apply_T,add_sub_cancel]
  funext i
  cases i with
  | inl i =>
    by_cases h : b i=1
    · simp [x,y,h]
    · simp [x,y,h,(cut i).resolve_right h]
  | inr i => rfl

theorem dominates (J : Family) (v : Matrix κ ι ℚ) (p : ι → Label) (d : κ → ℕ) (N : ℕ)
    (bp : ∀ i, 0 < b i) :
    J.vol (T a b m v).bordered (Sum.elim (lab p d N) (depth fun _ => N)) ≤
      J.vol (T a b m v) (lab p d N) := by
  apply unpad
  intro z
  let x (i) := z (.inl i) / (b i:ℚ)
  refine ⟨Sum.elim (Sum.elim x (Sum.elim 0 0)) (z ∘ Sum.inr - v *ᵥ x),?_,?_⟩
  · rw [apply_T,add_sub_cancel]
    funext i
    cases i with
    | inl i => simp [x,mul_div_cancel₀ _ (show (b i:ℚ) ≠ 0 by exact_mod_cast (bp i).ne')]
    | inr i => rfl
  · rintro ((i|i)|i) h j
    · exact ⟨rfl,show -(N:ℝ) ≤ 0 by simp⟩
    · cases i <;> simp at h
    · exact le_rfl

omit [Fintype ι] [Fintype κ] in
theorem map_T {S : Type} [CommRing S] [Algebra Z S] (v : Matrix κ ι Z) :
    (T a b m v).mapAlgebraMap S = T a b m (v.mapAlgebraMap S) := by
  have eq (x : ι → ℕ) := diag_map (L:=S) x
  have q (x : κ → ℕ) := diag_map (L:=S) x
  unfold mapAlgebraMap at *
  simp [T,fromCols_map,fromRows_map,fromBlocks_map,eq,q]

end Note.Panel
end
end

/-! ### PanelLoss -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Panel
open Uniformizer GaussianData
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι Z)
theorem size :
    ∑ i, log (Tensor.mass (T a b m w i)) =
    (∑ i, log ((a i:ℝ)+b i)) + ∑ j, log (1+(m:ℝ)+Tensor.mass (w j)) := by
  have h (v : ℕ) : house (v:ℚ) = (v:ℝ) := by
    have q : house (1:ℚ) = 1 := by simp [house]
    simpa [q] using house_nat_mul (1:ℚ) v
  have one : house (1:ℚ) = 1 := by simp [house]
  have zero : house (0:ℚ) = 0 := by simp [house]
  rw [Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl;intro i _
    simp [T,Tensor.mass,Uniformizer.diag,diagonal_apply,h,zero,
      Fintype.sum_sum_type, apply_ite,add_comm]
  · apply sum_congr rfl;intro i _
    simp [T,Tensor.mass,Uniformizer.diag,diagonal_apply,h,one,zero,Matrix.one_apply,
      Fintype.sum_sum_type,apply_ite,add_comm,add_left_comm,add_assoc]

def price {O : Type} [CommRing O] [Algebra Z O] (V : ConvexLogVolume O)
    (p : ι → Label) (d : κ → ℕ) (N : ℕ) :=
  V.vol (T a b m (w.mapAlgebraMap O)).bordered (Sum.elim (lab p d N) (depth fun _ => N))

theorem loss (J : Family) (cut : ∀ i, a i=1 ∨ b i=1) (bp : ∀ i, 0 < b i)
    (p : ι → Label) (d : κ → ℕ) (N : ℕ) (s : Finset Prime) :
    (∑ P ∈ s, P.normalizedLogNorm * (price a b m w J.toConvexLogVolume p d N -
      price a b m w (J.Δ P) p d N)) ≤
    (∑ i, log ((a i:ℝ)+b i)) + ∑ j, log (1+(m:ℝ)+Tensor.mass (w j)) := by
  have u := (J.sum_loss_mem_Icc s (onto a b m w cut) (lab p d N)).2
  rw [←size]
  apply le_trans _ u
  refine sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_ P.normalizedLogNorm_pos.le
  rw [map_T,map_T]
  exact sub_le_sub (dominates a b m J _ _ _ _ bp)
    (pad _ _ _ _ (onto _ _ _ _ cut))

end Note.Panel
end
end

/-! ### PanelValue -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Panel
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ τ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype τ]
  {M : ValuedModule O} {P : PlaceModule O}
theorem chain (A : M.Sub ι) (B : M.Sub κ) (D : M.Sub τ) (s : Matrix τ ι O) (t : Matrix τ κ O) :
    (A.directSum B).mapSup (s.fromCols t) D = A.mapSup s (B.mapSup t D) := by
  apply Sub.ext_iff.mpr;intro x
  simp only [Sub.mem_mapSup,Sub.mem_directSum,onTuples_fromCols]
  constructor
  · rintro ⟨y,⟨h,k⟩,z,g,rfl⟩
    exact ⟨_,h,_,⟨_,k,_,g,rfl⟩,(add_assoc _ _ _).symm⟩
  · rintro ⟨u,h,_,⟨v,k,z,g,rfl⟩,rfl⟩
    exact ⟨Sum.elim u v,⟨h,k⟩,z,g,add_assoc _ _ _⟩

theorem block (A B : M.Sub ι) (C D : M.Sub κ) (s : Matrix ι ι O) (t : Matrix κ κ O) :
    (A.directSum C).mapSup (fromBlocks s 0 0 t) (B.directSum D) =
      (A.mapSup s B).directSum (C.mapSup t D) := by
  have on (x : ι ⊕ κ → M.Carrier) :
      (fromBlocks s 0 0 t).onTuples x = Sum.elim (s.onTuples (x ∘ Sum.inl)) (t.onTuples (x ∘ Sum.inr)) := by
    funext i;cases i <;> simp [onTuples_apply,Fintype.sum_sum_type]
  apply Sub.ext_iff.mpr;intro x
  simp only [Sub.mem_directSum,Sub.mem_mapSup,on]
  constructor
  · rintro ⟨y,⟨h,k⟩,z,⟨u,v⟩,rfl⟩
    exact ⟨⟨_,h,_,u,rfl⟩,⟨_,k,_,v,rfl⟩⟩
  · rintro ⟨⟨a,p,b,q,e⟩,⟨c,r,d,l,f⟩⟩
    refine ⟨Sum.elim a c,⟨p,r⟩,Sum.elim b d,⟨q,l⟩,?_⟩
    funext i;cases i with
    | inl j => exact congrFun e j
    | inr j => exact congrFun f j

theorem boxes (A : ι → P.Sub Unit) (B : κ → P.Sub Unit) :
    val ((Sub.box A).directSum (Sub.box B)) = val (Sub.box A) + val (Sub.box B) := by
  have e : Sub.box (Sum.elim A B) = (Sub.box A).directSum (Sub.box B) := Sub.box_sum _
  rw [←e,Box.volume,Box.volume,Box.volume,Fintype.sum_sum_type];rfl

theorem row_volume (A : P.Sub τ) (v : Matrix ι τ O) (w : Matrix κ τ O)
    (B : ι → P.Sub Unit) (D : κ → P.Sub Unit) :
    val (A.mapSup (v.fromRows w) ((Sub.box B).directSum (Sub.box D))) =
      val (A.mapSup v (Sub.box B)) + val ((A.infComap v (Sub.box B)).mapSup w (Sub.box D)) := by
  have h := A.conditions_fromRows w (Sub.box D) v (Sub.box B)
  unfold Sub.conditions at h
  rw [boxes] at h
  linarith

theorem to_ball (V : ConvexLogVolume O) (d : ι → ℕ) :
    Sub.box (V.lattice ∘ depth d) = target V.placeModule d := by
  simp [target,ConvexLogVolume.ball_eq_lattice,depth,Function.comp_def]

theorem atzero (V : ConvexLogVolume O) :
    Sub.box (V.lattice ∘ (0:ι → Label)) = V.placeModule.ball 0 ι := by
  rw [ball_eq_box (ι:=ι)]
  simp [ConvexLogVolume.ball_eq_lattice,Prod.zero_eq_mk,Function.comp_def]

theorem atN (V : ConvexLogVolume O) (N : ℕ) :
    Sub.box (V.lattice ∘ depth (fun _ : ι => N)) = V.placeModule.ball N ι := by
  rw [to_ball,target,←ball_eq_box]

variable [DecidableEq ι] [DecidableEq κ] [Algebra Z O]

def input (V : ConvexLogVolume O) (p : ι → Label) (a : ι → ℕ) (N : ℕ) :=
  (Sub.box (V.lattice ∘ p)).mapSup (Uniformizer.diag O a) (V.placeModule.ball N ι)
def slack (V : ConvexLogVolume O) (m : ℕ) (d : κ → ℕ) (N : ℕ) :=
  (target V.placeModule d).mapSup (Uniformizer.diag O (fun _ => m)) (V.placeModule.ball N κ)

theorem eval (V : ConvexLogVolume O) (p : ι → Label) (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι Z)
    (d : κ → ℕ) (N : ℕ) :
    price a b m w V p d N =
    val ((V.placeModule.ball 0 ι).mapSup ((Uniformizer.diag O b).fromRows (w.mapAlgebraMap O))
     ((input V p a N).directSum (slack V m d N))) := by
  rw [price,←V.val_bordered,atN]
  have z : Sub.box (V.lattice ∘ lab p d N) =
      ((V.placeModule.ball 0 ι).directSum ((Sub.box (V.lattice ∘ p)).directSum
      (target V.placeModule d))).directSum (V.placeModule.ball N κ) := by
    rw [←atzero,←to_ball,←atN]
    simp [Sub.ext_iff,lab]
  rw [z,T,chain]
  have down : (V.placeModule.ball N κ).mapSup
      ((0:Matrix ι κ O).fromRows 1) (V.placeModule.ball N (ι ⊕ κ)) =
      V.placeModule.ball N (ι ⊕ κ) :=
    le_antisymm (Sub.mapSup_le_iff.mpr ⟨mem_hom_of_le_ball le_rfl le_rfl _,le_rfl⟩)
      (Sub.right_le_mapSup ..)
  have s : V.placeModule.ball N (ι ⊕ κ) =
      (V.placeModule.ball N ι).directSum (V.placeModule.ball N κ) := Sub.box_sum _
  rw [down,chain,s,block]
  rfl

end Note.Panel
end
end

/-! ### Cut -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Panel
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]

def base (V : ConvexLogVolume O) (p : Label) := val (V.lattice p ⊔ V.placeModule.ball 0 Unit)

def sink (V : ConvexLogVolume O) (p : Label) (e N : ℕ) :=
  V.lattice (p.1,p.2-e) ⊔ V.placeModule.ball N Unit

def topCost (V : ConvexLogVolume O) (p : Label) (e b N : ℕ) :=
  val ((V.placeModule.ball 0 Unit).mapSup (scalar b) (sink V p e N))

def rest (V : ConvexLogVolume O) (p : Label) (e b N : ℕ) :=
  (V.placeModule.ball 0 Unit).infComap (scalar b) (sink V p e N)

def saving (V : ConvexLogVolume O) (p : Label) (a b n : ℕ) :=
  if a=0 then val (V.layers p n) - val (V.layers p (n+b))
  else (a:ℝ) + val (V.layers (p.1,p.2-a) a)

theorem modular (V : ConvexLogVolume O) (q : V.placeModule.Sub Unit) (b n : ℕ) :
    let X := V.placeModule.ball 0 Unit
    let B := V.placeModule.ball n Unit
    val (X.mapSup (scalar b) q) + val (X.infComap (scalar b) q ⊔ B) =
      val (B.mapSup (scalar b) q) := by
  intro X B
  have a := val_mapSup_add_val_infComap X (scalar b) q
  have d := val_mapSup_add_val_infComap B (scalar b) q
  have h := val_sup_add_val_inf (X.infComap (scalar b) q) B
  have eq : X.infComap (scalar b) q ⊓ B = B.infComap (scalar b) q := by
    apply Sub.ext_iff.mpr
    intro v;simp only [Sub.mem_inf,Sub.mem_infComap]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨ball_antitone (by simp) a.1,a.2⟩,a.1⟩⟩
  rw [eq] at h
  have x : val X = 0 := by unfold X;rw [val_ball];simp
  linarith

theorem layers (V : ConvexLogVolume O) (p : Label) (n : ℕ) :
    V.layers p n = (V.placeModule.ball 0 Unit ⊓ V.lattice p) ⊔ V.placeModule.ball n Unit := by
  simp [ConvexLogVolume.layers,PlaceModule.layer]

theorem layerValue (V : ConvexLogVolume O) (p : Label) (n : ℕ) :
    val (V.layers p n) = val (V.lattice p ⊔ V.placeModule.ball n Unit) - base V p := by
  simp [ConvexLogVolume.layers,val_layer,base]

theorem b_cut (J : Family) (P : Prime) (p : Label) (b n N : ℕ)
    (high : n+ord b P ≤ N) :
    let V := J.Δ P
    topCost V p 0 b N + relVal (rest V p 0 b N) (V.layers p n) ≤
      base V p - saving V p 0 (ord b P) n := by
  intro V
  let B := V.placeModule.ball n Unit
  let Y := sink V p 0 N
  have eq : Y = V.lattice p ⊔ V.placeModule.ball N Unit := by simp [Y,sink]
  have l : V.placeModule.ball 0 Unit ⊓ V.lattice p ≤ rest V p 0 b N := by
    intro x h
    have g := Sub.mem_inf.mp h
    apply Sub.mem_infComap.mpr
    exact ⟨g.1,show _ ∈ Y by rw [eq];exact
      (show V.lattice p ≤ _ from le_sup_left) (Sub.mem_hom.mp (stable _ b) _ g.2)⟩
  have e : rest V p 0 b N ⊔ V.layers p n = rest V p 0 b N ⊔ B := by
    rw [layers,←sup_assoc,sup_eq_left.mpr l]
  have h : scalar b ∈ B.hom (V.placeModule.ball (↑(n+ord b P:ℕ)) Unit) := by
    have k := Note.Lengths.lowers (J.localLattices P) b (order b P).2 (n+ord b P) (by omega)
    rw [Nat.add_sub_cancel] at k
    change (scalar (O:=Z) b).mapAlgebraMap R ∈ _ at k
    rw [natural] at k
    exact k
  have j : B.mapSup (scalar b) Y ≤ V.lattice p ⊔ V.placeModule.ball (↑(n+ord b P:ℕ)) Unit := by
    rw [eq]
    exact Sub.mapSup_le_iff.mpr ⟨Sub.hom_mono le_rfl le_sup_right h,
      sup_le_sup le_rfl (ball_antitone (by exact_mod_cast high))⟩
  rw [relVal_eq_val_sup_sub,e,saving,ite_eq_left rfl,layerValue V p (n+ord b P)]
  have k := modular V Y b n
  unfold topCost rest
  unfold Y B at *
  linarith only [val_mono j,k]

theorem a_cut (V : ConvexLogVolume O) (p : Label) (a n N : ℕ)
    (ap : a ≠ 0) (high : n ≤ N) :
    topCost V p a 1 N + relVal (rest V p a 1 N) (V.layers p n) ≤
      base V p - saving V p a 0 n := by
  let Y := V.lattice (p.1,p.2-a)
  have m : Y ≤ V.lattice p := V.lattice_mono p.1 (sub_le_self _ (by positivity))
  have sub : rest V p a 1 N ≤ V.layers p n := by
    rw [rest,sink,Uniformizer.scalar,Nat.cast_one,one_smul,Sub.infComap_one,layers,
      inf_sup_assoc_of_le _ (ball_antitone (by simp))]
    exact inf_le_inf le_rfl (sup_le_sup m (ball_antitone (by exact_mod_cast high)))
  have cost : topCost V p a 1 N = base V (p.1,p.2-a) := by
    rw [topCost,sink,Uniformizer.scalar,Nat.cast_one,one_smul,Sub.mapSup_one,
      sup_left_comm,sup_eq_left.mpr (ball_antitone (by simp))]
    rfl
  have e := val_twist (a:ℤ) (V.lattice p ⊔ V.placeModule.ball 0 Unit)
  rw [Hom.app_sup,V.twist_lattice,twist_ball,add_zero,Fintype.card_unit] at e
  push_cast at e
  rw [cost,relVal_eq_val_sup_sub,sup_eq_right.mpr sub,sub_self,add_zero,
    saving,ite_eq_right ap,layerValue]
  unfold base
  linarith

theorem cut (J : Family) (P : Prime) (p : Label) {a b n N : ℕ}
    (cut : a=1 ∨ b=1) (high : n+ord b P ≤ N) :
    let V := J.Δ P
    topCost V p (ord a P) b N + relVal (rest V p (ord a P) b N) (V.layers p n) ≤
      base V p - saving V p (ord a P) (ord b P) n := by
  intro V
  have o : ord 1 P = 0 := by simp [ord,Note.Graph.ord]
  by_cases h : ord a P = 0
  · rw [h];exact b_cut J P p b n N high
  · have be : b = 1 := cut.resolve_left (fun k => h (k ▸ o))
    subst b;rw [o];exact a_cut V p _ _ _ h (by omega)

end Note.Panel
end
end

/-! ### Compare -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Panel
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]

theorem rel {M : ValuedModule O} (X Y : ι → M.Sub Unit) (w : Matrix κ ι O) (D : M.Sub κ) :
    (Sub.box X).conditions w D ≤ (Sub.box Y).conditions w D + ∑ i,relVal (X i) (Y i) := by
  have ge : 0 ≤ (Sub.box Y).conditions w D - (Sub.box X ⊓ Sub.box Y).conditions w D :=
    (Sub.conditions_sub_mem_Icc inf_le_right).1
  have h : (Sub.box X).conditions w D - (Sub.box X ⊓ Sub.box Y).conditions w D ≤
      relVal (Sub.box X) (Sub.box Y) := (Sub.conditions_sub_mem_Icc inf_le_left).2
  have k : relVal (Sub.box X) (Sub.box Y) ≤ ∑ i,relVal (X i) (Y i) :=
    relVal_pi_le (.sigmaPUnit _) _ _
  linarith

theorem nested {M : ValuedModule O} {A B : M.Sub ι} (l : A ≤ B) {X Y : M.Sub κ}
    (r : X ≤ Y) : A.directSum X ≤ B.directSum Y := by
  intro v h
  exact Sub.mem_directSum.mpr (And.imp (fun h => l h) (fun h => r h) (Sub.mem_directSum.mp h))

variable [DecidableEq ι] [DecidableEq κ]
theorem cut_inputs {M : ValuedModule O} (X Y : ι → M.Sub Unit) (b : ι → ℕ) :
    (Sub.box X).infComap (Uniformizer.diag O b) (Sub.box Y) =
      Sub.box (fun i => (X i).infComap (scalar (b i)) (Y i)) := by
  apply Sub.ext_iff.mpr;intro x
  simp only [Sub.mem_infComap,Box.sides,Uniformizer.action,forall_and]
  simp [Uniformizer.scalar]
  intro _;rfl

def calcPrice (V : ConvexLogVolume O) (b : ι → ℕ) (w : Matrix κ ι O)
    (Y : ι → V.placeModule.Sub Unit) (d : κ → ℕ) :=
  val ((V.placeModule.ball 0 ι).mapSup ((Uniformizer.diag O b).fromRows w)
    ((Sub.box Y).directSum (target V.placeModule d)))

omit [DecidableEq κ] in
theorem formula (V : ConvexLogVolume O) (b : ι → ℕ) (w : Matrix κ ι O)
    (Y : ι → V.placeModule.Sub Unit) (d : κ → ℕ) :
    calcPrice V b w Y d =
      (∑ i,val ((V.placeModule.ball 0 Unit).mapSup (scalar (b i)) (Y i))) +
      (Sub.box fun i => (V.placeModule.ball 0 Unit).infComap (scalar (b i)) (Y i)).conditions w
        (target V.placeModule d) - ∑ j,(d j:ℝ) := by
  unfold calcPrice target
  rw [row_volume,ball_eq_box (ι:=ι),cut_inputs,Uniformizer.diag,Box.diag,Box.volume,Sub.conditions]
  have z : val (Sub.box fun j => V.placeModule.ball (d j) Unit) = -∑ j,(d j:ℝ) := by
    simp [Box.volume,val_ball]
  rw [z];ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem approx (V : ConvexLogVolume O) (p : ι → Label) (n : ℕ) (w : Matrix κ ι O)
    {d : κ → ℕ} (le : ∀ j,d j ≤ n) :
    (Sub.box fun i => V.layers (p i) n).conditions w (target V.placeModule d) = Affine.finite V w p d := by
  have q : layer 0 n (Sub.box (V.lattice ∘ p)) = Sub.box (fun i => V.layers (p i) n) :=
    (isLax_layer ..).map_box _
  rw [←q]
  simp [layer,Sub.conditions,target,Affine.finite,sup_ball_mapSup _ _ (ball_le_box le)]

theorem upper (J : Family) (P : Uniformizer.Prime) (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι Z)
    (p : ι → Label) (d : κ → ℕ) (n N : ℕ) (cut' : ∀ i,a i=1 ∨ b i=1)
    (high : ∀ i,n+ord (b i) P ≤ N) (dep : ∀ j, ord m P+d j ≤ n) (nn : n ≤ N) :
    let V := J.Δ P
    price a b m w V p d N ≤
      (∑ i, base V (p i)) + Affine.finite V (w.mapAlgebraMap R) p (fun j => ord m P+d j) -
      (∑ j,(d j:ℝ)) - (∑ i,saving V (p i) (ord (a i) P) (ord (b i) P) n) -
        Fintype.card κ*(ord m P:ℝ) := by
  intro V
  let Y := fun i => sink V (p i) (ord (a i) P) N
  let d' := fun j => ord m P + d j
  have u : input V p a N ≤ Sub.box Y := by
    rw [input,ball_eq_box (ι:=ι),Uniformizer.diag,Box.diag]
    apply Sub.box_mono
    intro i
    exact Sub.mapSup_le_iff.mpr ⟨Sub.hom_mono le_rfl le_sup_left (moves J P (a i) (p i)),le_sup_right⟩
  have z : slack V m d N ≤ target V.placeModule d' :=
    Sub.mapSup_le_iff.mpr ⟨scaled_target J P m d,ball_le_box (fun j => (dep j).trans nn)⟩
  have l : price a b m w V p d N ≤ calcPrice V b (w.mapAlgebraMap R) Y d' := by
    rw [eval];exact val_mono (Sub.mapSup_mono le_rfl (nested u z))
  apply le_trans l
  let X := fun i => rest V (p i) (ord (a i) P) (b i) N
  let T := fun i => V.layers (p i) n
  have r := rel X T (w.mapAlgebraMap R) (target V.placeModule d')
  have h : (∑ i,topCost V (p i) (ord (a i) P) (b i) N) + ∑ i,relVal (X i) (T i) ≤
      (∑ i,base V (p i)) - ∑ i,saving V (p i) (ord (a i) P) (ord (b i) P) n := by
    rw [←sum_add_distrib,←sum_sub_distrib]
    exact sum_le_sum fun i _ => cut J P (p i) (cut' i) (high i)
  have s : (∑ j, (d' j:ℝ)) = Fintype.card κ*(ord m P:ℝ) + ∑ j,(d j:ℝ) := by
    simp [d',sum_add_distrib]
  rw [formula,s,←approx V p n _ dep]
  dsimp only [X,Y,T,d',topCost,rest] at r h ⊢
  linarith only [r,h]

end Note.Panel
end
end

/-! ### Global -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Panel
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]
open Saturation (target)
variable [DecidableEq ι] [DecidableEq κ]

theorem lower (J : Family) (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι Z)
    (p : ι → Label) (d : κ → ℕ) (N : ℕ)
    (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i) (mp : 0 < m) :
    let V := J.toConvexLogVolume
    (∑ i,base V (p i)) + Affine.finite V (w.mapAlgebraMap ℚ) p d - ∑ j,(d j:ℝ) ≤
      price a b m w V p d N := by
  intro V
  let Y := V.lattice ∘ p
  have u : Sub.box Y ≤ input V p a N := by
    rw [input,ball_eq_box (ι:=ι),Uniformizer.diag,Box.diag]
    apply Sub.box_mono;intro i
    rw [field_scalar _ (ap i)]
    exact le_sup_left
  have z : target V.placeModule d ≤ slack V m d N := by
    rw [slack,ball_eq_box (ι:=κ),target,Uniformizer.diag,Box.diag]
    apply Sub.box_mono;intro i
    rw [field_scalar _ mp]
    exact le_sup_left
  have c : calcPrice V b (w.mapAlgebraMap ℚ) Y d ≤ price a b m w V p d N := by
    rw [eval];exact val_mono (Sub.mapSup_mono le_rfl (nested u z))
  apply le_trans _ c
  rw [formula]
  have eq : (∑ i,val ((V.placeModule.ball 0 Unit).mapSup (scalar (b i)) (Y i))) =
      ∑ i,base V (p i) := by
    apply sum_congr rfl
    intro i _;rw [field_scalar _ (bp i),sup_comm];rfl
  rw [eq]
  apply sub_le_sub _ le_rfl
  apply add_le_add le_rfl
  apply sub_nonneg.mp
  apply (Sub.conditions_sub_mem_Icc (u:=w.mapAlgebraMap ℚ) (D:=target V.placeModule d) ?_).1
  rw [ball_eq_box]
  change Sub.pi _ _ ⊓ Sub.pi _ _ ≤ _
  rw [Sub.pi_inf_pi]
  refine Sub.pi_mono fun i => ?_
  intro x h
  obtain ⟨r,l⟩ := Sub.mem_inf.mp h
  exact Sub.mem_infComap.mpr ⟨r,Sub.mem_hom.mp (stable _ _) _ l⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem nonnegative (J : Family) (s : Finset Uniformizer.Prime) (p : ι → Label) :
    0 ≤ ∑ P ∈ s,P.normalizedLogNorm *
       ((∑ i,base J.toConvexLogVolume (p i)) - ∑ i,base (J.Δ P) (p i)) := by
  have valEq {O : Type} [CommRing O] [Algebra Z O] (V : ConvexLogVolume O) (q : Label) :
      V.vol ((1 : Matrix Unit Unit Z).bordered.mapAlgebraMap O)
        (Sum.elim (fun _ => q) 0) = base V q := by
    have e : (1 : Matrix Unit Unit Z).bordered.mapAlgebraMap O =
        (1:Matrix Unit Unit O).bordered := by simp [mapAlgebraMap,bordered,fromCols_map]
    rw [e,←V.val_bordered,Sub.box_unit,atzero,Sub.mapSup_one];rfl
  simp only [←sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  have h := (J.sum_loss_mem_Icc s (bordered_mulVec_surjective (1:Matrix Unit Unit Z))
    (Sum.elim (fun _ => p i) 0)).1
  simpa only [valEq] using! h

def adjusting (J : Family) (s : Finset Uniformizer.Prime) (p : ι → Label)
    (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι Z) (d : κ → ℕ) (n : ℕ) :=
  ∑ P ∈ s,P.normalizedLogNorm *
    ((Affine.finite J.toConvexLogVolume (w.mapAlgebraMap ℚ) p d -
      Affine.finite (J.Δ P) (w.mapAlgebraMap R) p (fun j => ord m P + d j)) +
      (∑ i,saving (J.Δ P) (p i) (ord (a i) P) (ord (b i) P) n) +
      Fintype.card κ*(ord m P:ℝ))

theorem finite_bound (J : Family) (s : Finset Uniformizer.Prime) (p : ι → Label)
    (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι Z) (d : κ → ℕ) (n : ℕ)
    (cut' : ∀ i,a i=1 ∨ b i=1) (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i) (mp : 0 < m)
    (dep : ∀ P ∈ s, ∀ j, ord m P+d j ≤ n) :
    adjusting J s p a b m w d n ≤
      (∑ i,log ((a i:ℝ)+b i)) + ∑ j,log (1+(m:ℝ)+Tensor.mass (w j)) := by
  let N := n+s.sup (fun P => univ.sup (fun i => ord (b i) P))
  have r : n ≤ N := Nat.le_add_right _ _
  have l := lower J a b m w p d N ap bp mp
  apply le_trans _ (loss a b m w J cut' bp p d N s)
  apply le_trans (le_add_of_nonneg_left (nonnegative J s p))
  unfold adjusting
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro P hp
  have high (i) : n+ord (b i) P ≤ N := by
    have k := Finset.le_sup (s:=s) (f:=fun Q => univ.sup (fun i => ord (b i) Q)) hp
    exact Nat.add_le_add_left ((Finset.le_sup (s:=univ) (f:=fun j => ord (b j) P) (mem_univ i)).trans k) n
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ P.normalizedLogNorm_pos.le
  have u := upper J P a b m w p d n N cut' high (dep P hp) r
  dsimp only at u l
  linarith only [u,l]
end Note.Panel
end
end

/-! ### Saving -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Panel
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]

abbrev r (J : Family) (p : Label) := dim (J.stepInClosure p)
def Smooth (J : Family) (p : Label) :=
  ContinuousAt (fun b => r J (p.1,b)) p.2

theorem lim (J : Family) (P : Uniformizer.Prime) (p : Label) (n : ℕ) :
    Tendsto (fun u : ℝ≥0 => val ((J.Δ P).layers (u • p) n)) atTop
      (𝓝 (n*(r J p-1))) := by
  rw [show n*(r J p-1) = val ((J.Δ P).stepLattice p n) from (value_step J P p n).symm]
  exact continuous_val.continuousAt.tendsto.comp (((J.Δ P).tendsto_layers p).apply_nhds n)

theorem displaced (J : Family) (P : Uniformizer.Prime) {p : Label} (hc : Smooth J p) (m n : ℕ) :
    Tendsto (fun u : ℝ≥0 => val ((J.Δ P).layers ((u • p).1,(u • p).2-m) n)) atTop
      (𝓝 (n*(r J p-1))) := by
  let f := fun u : ℝ≥0 => p.2 - (m:ℝ)/u
  have l : Tendsto f atTop (𝓝 p.2) := by
    simpa only [sub_zero] using!
      (tendsto_const_nhds (x:=p.2)).sub ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop (m:ℝ))
  have lo : Tendsto (fun u : ℝ≥0 => n*(r J (p.1,f u) - 1)) atTop (𝓝 (n*(r J p-1))) :=
    ((hc.tendsto.comp l).sub_const _).const_mul _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo (lim J P p n)
  · filter_upwards [eventually_gt_atTop 0] with u hu
    have e : ((u • p).1,(u • p).2-(m:ℝ)) = u • ((p.1,f u) : Label) := by
      refine Prod.ext rfl ?_
      change (u:ℝ)*p.2-m = (u:ℝ)*(p.2-(m:ℝ)/u)
      rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
    rw [e]
    exact (value_step J P (p.1,f u) n).symm.le.trans (val_mono ((J.Δ P).stepLattice_le _ u n))
  · exact Eventually.of_forall fun u =>
      val_mono ((J.Δ P).monotone_layers (u • p).1 (sub_le_self _ (Nat.cast_nonneg m)) n)

def rebate (J : Family) (P : Uniformizer.Prime) (p : Label) (a b : ℕ) :=
  r J p*(ord a P:ℝ) + (1-r J p)*(ord b P:ℝ)

theorem lim_saving (J : Family) (P : Uniformizer.Prime) (p : Label) {a b : ℕ}
    (ab : a=1 ∨ b=1) (hc : a ≠ 1 → Smooth J p) (n : ℕ) :
    Tendsto (fun u : ℝ≥0 => saving (J.Δ P) (u • p) (ord a P) (ord b P) n) atTop
      (𝓝 (rebate J P p a b)) := by
  have e : ord 1 P = 0 := by simp [ord,Note.Graph.ord]
  by_cases h : ord a P=0
  · simp only [saving,rebate,h,ite_true,Nat.cast_zero,mul_zero,zero_add]
    convert (lim J P p n).sub (lim J P p (n+ord b P)) using 2
    push_cast;ring
  · have ha : a ≠ 1 := fun q => h (q ▸ e)
    have be := ab.resolve_left ha
    simp only [saving,rebate,be,e,Nat.cast_zero,mul_zero,add_zero,ite_eq_right h]
    convert (displaced J P (hc ha) (ord a P) (ord a P)).const_add (ord a P:ℝ) using 2
    ring

def raw (J : Family) (s : Finset Uniformizer.Prime) (p : ι → Label)
    (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι Z) (d : κ → ℕ) (n : ℕ) :=
  ∑ P ∈ s,P.normalizedLogNorm *
    ((Affine.count J.toConvexLogVolume n (w.mapAlgebraMap ℚ) p d -
      Affine.count (J.Δ P) n (w.mapAlgebraMap R) p (fun j => ord m P + d j)) +
      (∑ i,rebate J P (p i) (a i) (b i)) + Fintype.card κ*(ord m P:ℝ))

variable [DecidableEq ι] [DecidableEq κ]
theorem raw_bound (J : Family) (s : Finset Uniformizer.Prime) (p : ι → Label)
    (a b : ι → ℕ) (m : ℕ) (w : Matrix κ ι Z) (d : κ → ℕ) (n : ℕ)
    (ab : ∀ i,a i=1 ∨ b i=1) (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i) (mp : 0 < m)
    (hc : ∀ i,a i ≠ 1 → Smooth J (p i)) (dn : ∀ j,d j ≤ n)
    (dep : ∀ P ∈ s, ∀ j, ord m P+d j ≤ n) :
    raw J s p a b m w d n ≤
      (∑ i,log ((a i:ℝ)+b i)) + ∑ j,log (1+(m:ℝ)+Tensor.mass (w j)) := by
  have l : Tendsto (fun u : ℝ≥0 => adjusting J s (u • p) a b m w d n)
      atTop (𝓝 (raw J s p a b m w d n)) :=
    tendsto_finsetSum s fun P hp => .const_mul _ <| .add_const _ <| .add
      ((J.tendsto_conditions _ p (ball_le_box dn)).sub
        ((J.Δ P).tendsto_conditions _ p (ball_le_box (dep P hp))))
      (tendsto_finsetSum univ fun i _ => lim_saving J P _ (ab i) (hc i) n)
  exact le_of_tendsto' l fun u => finite_bound J s (u • p) a b m w d n ab ap bp mp dep

end Note.Panel
end
end

/-! ### Product -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Panel
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]

theorem change_depth (V : ConvexLogVolume O) {n N : ℕ} (w : Matrix κ ι O) (p : ι → Label)
    {d : κ → ℕ} (dn : ∀ j,d j ≤ n) (le : n ≤ N) :
    Affine.count V N w p d = Affine.count V n w p d := by
  let A := Sub.box fun i => V.step (p i)
  have t := A.2.sup_ball le
  unfold Affine.count Sub.conditions
  exact congrArg (fun Z => MetricLattice.val Z - _) ((sup_ball_mapSup (A.1 N) w
    (ball_le_box dn)).symm.trans (by rw [t]))

def Paid (s : Finset Uniformizer.Prime) (m : ℕ) :=
  ∑ P ∈ s, P.normalizedLogNorm * (ord m P:ℝ) = log (m:ℝ)

theorem paid (m : ℕ) : ∀ᶠ s in atTop, Paid s m := by
  classical
  filter_upwards [eventually_ge_atTop (divisor (m:Z)).support] with s h
  unfold Paid
  rw [←Note.Graph.product m h]
  exact sum_congr rfl fun i _ => by rw [(order m i).1]

theorem Paid.mul {s : Finset Uniformizer.Prime} {m n : ℕ} (a : Paid s m) (b : Paid s n)
    (mp : 0 < m) (np : 0 < n) : Paid s (m*n) := by
  unfold Paid at *
  have h (P : Uniformizer.Prime) :
      (ord (m*n) P:ℝ) = (ord m P:ℝ)+(ord n P:ℝ) := by
    rw [←(order (m*n) P).1,←(order m P).1,←(order n P).1]
    unfold Note.Graph.ord
    rw [Nat.cast_mul,divisor_mul (mul_ne_zero (Nat.cast_ne_zero.mpr mp.ne') (Nat.cast_ne_zero.mpr np.ne'))];rfl
  simp only [h,mul_add,sum_add_distrib,a,b,Nat.cast_mul,log_mul (by positivity : (m:ℝ) ≠ 0)
    (by positivity : (n:ℝ) ≠ 0)]

theorem Paid.pow {s : Finset Uniformizer.Prime} {m : ℕ} (a : Paid s m)
    (p : 0 < m) (k : ℕ) : Paid s (m^(k+1)) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul a (pow_pos p _) p

theorem sum_cols (s : Finset Uniformizer.Prime) (x : ι → ℝ)
    (D : ι → ℕ) (h : ∀ i,Paid s (D i)) :
    (∑ P ∈ s,P.normalizedLogNorm * (∑ i,(ord (D i) P:ℝ)*x i)) =
      ∑ i,x i*log (D i) := by
  simp only [Finset.mul_sum,←mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [←sum_mul,(show _ = _ from h i),mul_comm]

def extra (J : Family) (p : ι → Label) (a b D : ι → ℕ) (P : Uniformizer.Prime) :=
  (∑ i, rebate J P (p i) (a i) (b i)) -
    ∑ i, (ord (D i) P:ℝ)*r J (p i)

def charge (J : Family) (p : ι → Label) (a b D : ι → ℕ) :=
  ∑ i, (r J (p i)*log (a i)+(1-r J (p i))*log (b i)-r J (p i)*log (D i))

theorem collect (J : Family) (p : ι → Label) (a b D : ι → ℕ)
    {s : Finset Uniformizer.Prime} (pa : ∀ i,Paid s (a i)) (pb : ∀ i,Paid s (b i))
    (pd : ∀ i,Paid s (D i)) :
    (∑ P ∈ s,P.normalizedLogNorm * extra J p a b D P) = charge J p a b D := by
  unfold extra rebate charge
  simp only [sum_add_distrib,mul_sub,sum_sub_distrib,mul_add]
  have ea := sum_cols s (fun i => r J (p i)) a pa
  have eb := sum_cols s (fun i => 1-r J (p i)) b pb
  have ed := sum_cols s (fun i => r J (p i)) D pd
  simp only [mul_comm] at *
  linarith only [ea,eb,ed]

variable [DecidableEq ι] [DecidableEq κ]
theorem raw_ge (J : Family) (s : Finset Uniformizer.Prime) (p : ι → Label)
    (a b D : ι → ℕ) (m : ℕ) (w v : Matrix κ ι Z) {d : κ → ℕ} (n : ℕ)
    (dp : ∀ i,0 < D i) (mp : 0 < m) (dn : ∀ j,d j ≤ n)
    (pa : ∀ i,Paid s (a i)) (pb : ∀ i,Paid s (b i)) (pd : ∀ i,Paid s (D i)) (pm : Paid s m)
    (sc : Scales w v m D) {N} (le : n ≤ N)
    (dep : ∀ P ∈ s, ∀ j, ord m P+d j ≤ N) (col : ∀ P ∈ s,∀ i,ord (D i) P ≤ N) :
    Affine.δ J s n v p d + charge J p a b D + Fintype.card κ*log m ≤
      raw J s p a b m w d N := by
  have e := scale_field J p sc mp dp d (n:=N) (fun j => (dn j).trans le)
  rw [change_depth _ (v.mapAlgebraMap ℚ) _ dn le] at e
  have c := collect J p a b D pa pb pd
  unfold Paid at pm
  rw [←c,←pm,Finset.mul_sum,Affine.δ,LocalLogVolumeFamily.countDefect,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro P hp
  have h := scale_local J P p sc dp d (dep P hp) (col P hp)
  rw [change_depth _ _ _ dn le] at h
  rw [mul_left_comm (Fintype.card κ:ℝ),←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ P.normalizedLogNorm_pos.le
  rw [e]
  unfold extra
  dsimp only [r]
  unfold Affine.count at *
  linarith only [h]

end Note.Panel
end
end

/-! ### WeightedResult -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule Matrix Filter Set RankModule PlaceModule
  MetricLattice Topology Gaussian Real Finset Discrete
open scoped NNReal NumberField.House
namespace Note.Panel
open Uniformizer GaussianData
open Saturation (target)
variable {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ]
def enlarge (v : Matrix κ ι Z) (m : ℕ) (D : ι → ℕ) : Matrix κ ι Z :=
  Matrix.of fun j i => (↑(m / D i) : Z)*v j i

def load (v : Matrix κ ι Z) (D : ι → ℕ) (j : κ) :=
  ∑ i, ‖v j i‖ / (D i:ℝ)

omit [Fintype κ] in
theorem size_enlarge (v : Matrix κ ι Z) {m : ℕ} (D : ι → ℕ)
    (div : ∀ i,D i ∣ m) (j : κ) :
    Tensor.mass (enlarge v m D j) = m*load v D j := by
  unfold Tensor.mass load
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have h (k : ℕ) (z : Z) : ‖(k:Z)*z‖ = k*‖z‖ := by
    rw [House.norm_eq_house,House.norm_eq_house]
    simpa using! house_nat_mul (z:ℚ) k
  rw [enlarge,of_apply,h,Nat.cast_div_charZero (div i)]
  ring

theorem changed [DecidableEq ι] [DecidableEq κ] (v : Matrix κ ι Z) {m : ℕ} (D : ι → ℕ)
    (div : ∀ i,D i ∣ m) : Scales (enlarge v m D) v m D := by
  unfold Scales Uniformizer.diag
  apply Matrix.ext;intro j i
  erw [mul_diagonal,diagonal_mul]
  simp only [enlarge,Matrix.of_apply]
  rw [mul_right_comm,←Nat.cast_mul,Nat.div_mul_cancel (div i)]

def columns (J : Family) (p : ι → Label) (a b D : ι → ℕ) :=
  ∑ i, (log ((a i:ℝ)+b i) - r J (p i)*log (a i) - (1-r J (p i))*log (b i) +
    r J (p i)*log (D i))

theorem approximate (J : Family) (p : ι → Label) {s : Finset Uniformizer.Prime}
    {a b D : ι → ℕ} {m : ℕ} (v : Matrix κ ι Z) {d : κ → ℕ} {n : ℕ}
    (ab : ∀ i,a i=1 ∨ b i=1) (ap : ∀ i, 0 < a i) (bp : ∀ i,0 < b i)
    (dp : ∀ i,0 < D i) (mp : 0 < m) (dn : ∀ j,d j ≤ n)
    (hc : ∀ i,a i≠1 → Smooth J (p i)) (div : ∀ i,D i ∣ m)
    (pa : ∀ i,Paid s (a i)) (pb : ∀ i,Paid s (b i)) (pd : ∀ i,Paid s (D i)) (pm : Paid s m) :
    Affine.δ J s n v p d ≤ columns J p a b D +
      ∑ j,log (1+load v D j + 1/(m:ℝ)) := by
  classical
  let U := s.sup (fun P => ord m P + univ.sup (fun i => ord (D i) P))
  let N := n+U
  have hi P (h : P ∈ s) : ord m P + univ.sup (fun i => ord (D i) P) ≤ U :=
    Finset.le_sup (f:=fun Q => ord m Q + univ.sup (fun i => ord (D i) Q)) h
  have dep (P) (h : P ∈ s) (j) : ord m P + d j ≤ N := by unfold N;have := hi P h;have := dn j;omega
  have cl (P) (h : P ∈ s) (i) : ord (D i) P ≤ N := by
    have k := Finset.le_sup (f:=fun i => ord (D i) P) (mem_univ i)
    unfold N;have := hi P h;omega
  have x := raw_ge J s p a b D m (enlarge v m D) v n dp mp dn pa pb pd pm
    (changed v D div) (Nat.le_add_right n U) dep cl
  have k := x.trans (raw_bound J s p _ _ _ _ d N ab ap bp mp hc (fun j => (dn j).trans
    (Nat.le_add_right n U)) dep)
  have eq (j) : log (1+(m:ℝ)+Tensor.mass (enlarge v m D j)) =
      log (m:ℝ) + log (1+load v D j + 1/(m:ℝ)) := by
    have nn : 0 ≤ load v D j := by unfold load;positivity
    rw [←log_mul (by positivity) (by positivity),size_enlarge v D div]
    congr 1;field_simp;ring
  simp only [eq,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at k
  unfold columns charge at *
  simp only [sum_add_distrib,sum_sub_distrib] at *
  linarith

theorem O1 (J : Family) (p : ι → Label) {a b D : ι → ℕ} (v : Matrix κ ι Z)
    {d : κ → ℕ} {n : ℕ} (ab : ∀ i,min (a i) (b i) = 1)
    (dp : ∀ i,0 < D i) (dn : ∀ j,d j ≤ n) (hc : ∀ i,1 < a i → Smooth J (p i)) :
    ∀ᶠ s : Finset Uniformizer.Prime in atTop,
      Affine.δ J s n v p d ≤ columns J p a b D + ∑ j,log (1+load v D j) := by
  classical
  have ap (i) : 0 < a i := by have := ab i;omega
  have bp (i) : 0 < b i := by have := ab i;omega
  have k (i) : a i=1 ∨ b i=1 := by have := ab i;omega
  let M := 2 * ∏ i,D i
  have hp : 1 < M := by
    have q : 0 < ∏ i,D i := Finset.prod_pos (fun i _ => dp i)
    unfold M;omega
  have m (l : ℕ) : 0 < M^(l+1) := pow_pos (by omega) _
  have div (l : ℕ) (i : ι) : D i ∣ M^(l+1) := by
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem D (mem_univ i)) _) _
  have allPaid (f : ι → ℕ) : ∀ᶠ s in atTop, ∀ i,Paid s (f i) :=
    eventually_all.mpr fun i => paid _
  filter_upwards [allPaid a,allPaid b,allPaid D,paid M] with s pa pb pd pm
  have z : Tendsto (fun l : ℕ => (1:ℝ)/(↑(M^(l+1)):ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hp).comp (tendsto_add_atTop_nat 1))).const_div_atTop _
  have limit : Tendsto (fun l : ℕ => columns J p a b D +
      ∑ j,log (1+load v D j + 1/(↑(M^(l+1)):ℝ))) atTop
        (𝓝 (columns J p a b D + ∑ j,log (1+load v D j))) := by
    apply Tendsto.const_add
    apply tendsto_finsetSum
    intro j _
    have nn : 0 ≤ load v D j := by unfold load;positivity
    exact ((by simpa using z.const_add (1+load v D j) :
      Tendsto (fun l => 1+load v D j + 1/(↑(M^(l+1)):ℝ)) atTop (𝓝 (1+load v D j)))).log
        (by positivity)
  exact ge_of_tendsto' limit fun l => approximate J p v k ap bp dp (m l) dn
    (fun i ne => hc i (by have := ap i;omega)) (div l) pa pb pd (pm.pow (by omega) l)

end Note.Panel
end
end
