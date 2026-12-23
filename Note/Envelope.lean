module
public import Note.Degree

@[expose] public section
noncomputable section
namespace Note.Envelope
open Set
variable {Z : Type*} [MetricSpace Z]
variable (W : Set (Z × ℝ)) (L : ℝ)
def costs (x : Z) := {t : ℝ | ∃ y c, (y,c) ∈ W ∧ t = c + L * dist x y}
def H (x : Z) := sInf (costs W L x)
def Lower : Prop := ∀ {z c}, (z,c) ∈ W → 0 ≤ c

variable {W L}
theorem lb (nonneg : Lower W) (pos : 0 ≤ L) (x) : 0 ∈ lowerBounds (costs W L x) := by
  rintro _ ⟨y,c,p,rfl⟩
  exact add_nonneg (nonneg p) (mul_nonneg pos dist_nonneg)

theorem exists_cost (ne : W.Nonempty) (L : ℝ) (x) : (costs W L x).Nonempty := by
  obtain ⟨⟨y,c⟩,h⟩ := ne
  exact ⟨_,y,c,h,rfl⟩

theorem via (nonneg : Lower W) (pos : 0 ≤ L) (x : Z) {y c} (p : (y,c) ∈ W) :
    H W L x ≤ c + L * dist x y :=
  csInf_le ⟨_,lb nonneg pos x⟩ ⟨y,c,p,rfl⟩

theorem lt_iff (nonneg : Lower W) (ne : W.Nonempty) (pos : 0 ≤ L) (x : Z) (q : ℝ) :
    H W L x < q ↔ ∃ y c, (y,c) ∈ W ∧ c + L * dist x y < q := by
  constructor
  · intro h
    by_contra! a
    apply h.not_ge
    apply le_csInf (exists_cost ne L x)
    rintro _ ⟨y,c,b,rfl⟩
    exact a y c b
  · rintro ⟨y,c,a,b⟩;exact (via nonneg pos _ a).trans_lt b

def admissible (W : Set (Z × ℝ)) (L : ℝ) (f : Z → ℝ) :=
  (∀ x y, |f x - f y| ≤ L * dist x y) ∧ (∀ {y c}, (y,c) ∈ W → f y ≤ c)

theorem envelope_max (nonneg : Lower W) (ne : W.Nonempty) (pos : 0 ≤ L) :
    IsGreatest {f | admissible W L f} (H W L) := by
  have side (x y) : H W L x - H W L y ≤ L * dist x y := by
    rw [sub_le_comm]
    apply le_csInf (exists_cost ne L y)
    rintro _ ⟨z,c,m,rfl⟩
    have t := mul_le_mul_of_nonneg_left (dist_triangle x y z) pos
    linarith [via nonneg pos x m]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    exact abs_sub_le_iff.mpr ⟨side x y,by rw [dist_comm];exact side y x⟩
  · intro y c m;simpa using via nonneg pos y m
  · rintro f ⟨a,b⟩ x
    apply le_csInf (exists_cost ne L x)
    rintro _ ⟨y,c,m,rfl⟩
    linarith [(abs_sub_le_iff.mp (a x y)).1,b m]

theorem bounds [Zero Z] (nonneg : Lower W) (zero : (0,0) ∈ W) (pos : 0 ≤ L) (x : Z) :
    0 ≤ H W L x ∧ H W L x ≤ L * dist x 0 :=
  ⟨le_csInf (exists_cost ⟨_,zero⟩ L x) (lb nonneg pos x),by simpa using via nonneg pos x zero⟩

theorem mono (nonneg : Lower W) (ne : W.Nonempty) (pos : 0 ≤ L) {M : ℝ} (le : L ≤ M) :
    H W L ≤ H W M := by
  intro x
  apply le_csInf (exists_cost ne M x)
  rintro _ ⟨y,c,m,rfl⟩
  exact (via nonneg pos x m).trans (by gcongr)

theorem zero_iff (nonneg : Lower W) (ne : W.Nonempty) (pos : 0 < L) (x : Z) :
    H W L x = 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ y c, (y,c) ∈ W ∧ c < ε ∧ dist x y < ε := by
  constructor
  · intro h ε ep
    obtain ⟨y,c,m,b⟩ := (lt_iff nonneg ne pos.le x (min ε (L*ε))).mp
      (h ▸ lt_min ep (mul_pos pos ep))
    obtain ⟨a,d⟩ := lt_min_iff.mp b
    refine ⟨y,c,m,by linarith [mul_nonneg pos.le (dist_nonneg (x:=x) (y:=y))],?_⟩
    exact lt_of_mul_lt_mul_left (by linarith [nonneg m] : L * dist x y < L * ε) pos.le
  · intro h
    apply le_antisymm _ (le_csInf (exists_cost ne L x) (lb nonneg pos.le x))
    by_contra! bad
    let ε := H W L x / (1+L)
    obtain ⟨y,c,m,a,b⟩ := h ε (div_pos bad (by positivity))
    have d : ε*(1+L) = H W L x := div_mul_cancel₀ _ (by positivity)
    linarith [via nonneg pos.le x m,mul_lt_mul_of_pos_left b pos]

abbrev Record (Z : Type*) := Z → ℚ → Prop
def B (W : Set (Z × ℝ)) : Record Z := fun y r => ∃ c, (y,c) ∈ W ∧ c < r
def T (L : ℝ) (R : Record Z) : Record Z :=
  fun x q => ∃ y r, R y r ∧ r + L * dist x y < (q : ℝ)

theorem composition (pos : 0 ≤ L) {M : ℝ} (p : 0 ≤ M) (R : Record Z) :
    T L (T M R) = T (min L M) R := by
  funext x q
  apply propext
  constructor
  · rintro ⟨y,r,⟨z,s,a,b⟩,c⟩
    refine ⟨z,s,a,?_⟩
    have h := mul_le_mul_of_nonneg_left (dist_triangle x y z) (le_min pos p)
    linarith [mul_le_mul_of_nonneg_right (min_le_left L M) (dist_nonneg (x:=x) (y:=y)),
      mul_le_mul_of_nonneg_right (min_le_right L M) (dist_nonneg (x:=y) (y:=z))]
  · rintro ⟨z,s,a,b⟩
    rcases le_total L M with le|le
    · rw [min_eq_left le] at b
      obtain ⟨r,l,u⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr b)
      exact ⟨z,r,⟨z,s,a,by simpa using l⟩,lt_sub_iff_add_lt.mp u⟩
    · rw [min_eq_right le] at b
      obtain ⟨r,l,u⟩ := exists_rat_btwn b
      exact ⟨x,r,⟨z,s,a,l⟩,by simpa using u⟩

theorem idempotent (pos : 0 ≤ L) (R : Record Z) : T L (T L R) = T L R := by
  simpa using composition pos pos R

def op (W : Set (Z × ℝ)) (L : ℝ) : Record Z →o Record Z where
  toFun R := B W ⊔ T L R
  monotone' := by
    intro R S h x q
    rintro (b|⟨y,r,a,l⟩)
    · exact Or.inl b
    · exact Or.inr ⟨y,r,h y r a,l⟩

theorem record_lfp (nonneg : Lower W) (ne : W.Nonempty) (pos : 0 ≤ L) :
    (fun x (q : ℚ) => H W L x < q) = (op W L).lfp ∧ (op W L).lfp = T L (B W) := by
  have e : (op W L).lfp = T L (B W) := by
    apply le_antisymm
    · apply OrderHom.lfp_le
      change B W ⊔ T L (T L (B W)) ≤ _
      rw [idempotent pos]
      apply sup_le _ le_rfl
      rintro x q ⟨c,m,b⟩
      obtain ⟨r,l,u⟩ := exists_rat_btwn b
      exact ⟨x,r,⟨c,m,l⟩,by simpa using u⟩
    · have eq : B W ⊔ T L (op W L).lfp = (op W L).lfp := (op W L).map_lfp
      have h : B W ≤ (op W L).lfp := le_sup_left.trans_eq eq
      rintro x q ⟨y,r,a,l⟩
      exact (le_sup_right.trans_eq eq : T L (op W L).lfp ≤ _) x q ⟨y,r,h y r a,l⟩
  refine ⟨?_,e⟩
  rw [e]
  funext x q
  apply propext
  rw [lt_iff nonneg ne pos]
  constructor
  · rintro ⟨y,c,m,b⟩
    obtain ⟨r,l,u⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr b)
    exact ⟨y,r,⟨c,m,l⟩,lt_sub_iff_add_lt.mp u⟩
  · rintro ⟨y,r,⟨c,m,l⟩,b⟩
    exact ⟨y,c,m,by linarith⟩

theorem step_record {X : Type*} [SemilatticeSup X] [OrderBot X]
    (F : ℝ → X) (h : Antitone F) (t : ℝ) :
    (∀ a b, a ≤ b → b ≤ F t → a ≤ F t) ∧
    (∀ s ≤ t, ∀ a, a ≤ F t → a ≤ F s) ∧
    (∀ a b, a ⊔ b ≤ F t ↔ a ≤ F t ∧ b ≤ F t) ∧
    ⊥ ≤ F t ∧ IsGreatest {a | a ≤ F t} (F t) ∧ ∀ z, IsGreatest {a | a ≤ F t} z → z = F t :=
  ⟨fun _ _ => le_trans,fun _ l _ k => k.trans (h l),fun _ _ => sup_le_iff,bot_le,
    ⟨le_rfl,fun _ e => e⟩,fun _ a => a.unique ⟨le_rfl,fun _ e => e⟩⟩

end Note.Envelope
