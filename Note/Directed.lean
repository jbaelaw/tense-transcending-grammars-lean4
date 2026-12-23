module
public import InvariantPrices.Duality
public import Mathlib.Analysis.Subadditive
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Prices Finset Filter Topology
open scoped Classical
noncomputable section
namespace Note.Directed
variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable {R : Rel A} {s t : Finset G} {a b : A} {n : ℕ}

theorem sum_cosets (l : Rules G R) (bs : Block s) {c : ℝ}
    (p : R (n • orb s a) (n • orb s b) c)
    (closed : ∀ g ∈ t, ∀ j ∈ s, g*j ∈ t) :
    R (n • orb t a) (n • orb t b) (t.card*(c/s.card)) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with e|⟨g,hg⟩
    · simpa [e,orb] using l.refl 0
    let u := s.image (g * ·)
    have inc : u ⊆ t := by
      intro y h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact closed _ hg j hj
    have mem : g ∈ u := mem_image.mpr ⟨1,bs.unit,mul_one _⟩
    have sub : t \ u ⊂ t := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hg)).2 mem⟩
    have k := ih _ sub (by
      intro z hz j hj
      obtain ⟨hm,ne⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨closed _ hm _ hj,fun hu => ne ?_⟩
      obtain ⟨i,hi,e⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨i*j⁻¹,bs.mul _ hi _ (bs.inv _ hj),by rw [←mul_assoc,e];simp⟩)
    have r (x : A) : n • orb (t \ u) x + g • (n • orb s x) = n • orb t x := by
      have o : g • orb s x = orb u x := by
        unfold orb u
        rw [sum_image (fun _ _ _ _ h => mul_left_cancel h),Finset.smul_sum]
        exact sum_congr rfl (fun j _ => (mul_smul g j x).symm)
      rw [smul_comm g n,o,←smul_add]
      unfold orb
      rw [sum_sdiff inc]
    have z := l.pair k (l.act p g)
    rw [r,r] at z
    have co : (↑(t \ u).card:ℝ) + s.card = t.card := by
      have e := card_sdiff_add_card_eq_card inc
      rw [show u.card = s.card from card_image_of_injective _ (fun _ _ e => mul_left_cancel e)] at e
      exact_mod_cast e
    rwa [←co,add_mul,mul_div_cancel₀ _ bs.positive.ne']

theorem rate_mono (l : Rules G R) (safe : Safe R) (a b : A)
    (bs : Block s) (bt : Block t) (inc : s ⊆ t) (hn : 0 < n)
    {m : ℕ} (hm : 0 < m) (dvd : n ∣ m) :
    rate R a b t m ≤ rate R a b s n := by
  obtain ⟨j,rfl⟩ := dvd
  have nj : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have mul := mul_pos pn bs.positive
  rw [rate,rate,le_div_iff₀ mul]
  apply le_csInf (show {c | R (n • orb s a) (n • orb s b) c}.Nonempty from l.reachable _ _)
  intro c h
  have p := sum_cosets l bs h (t:=t) (fun g hg i hi => bt.mul _ hg _ (inc hi))
  have d := l.cost_le safe (l.copies p j)
  rw [←mul_smul,←mul_smul,Nat.mul_comm j] at d
  push_cast
  have sp := bs.positive
  have tp := bt.positive
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_right d mul.le
  field_simp at e
  linarith [mul_le_mul_of_nonneg_left e pn.le]

theorem directed_limit (lf : LF G) (l : Rules G R) (safe : Safe R) (a b : A)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ s : Finset G, Block s ∧ ∃ n : ℕ, 0 < n ∧
      ∀ t : Finset G, Block t → s ⊆ t → ∀ m : ℕ, 0 < m → n ∣ m →
        |rate R a b t m - Prices.ceiling G R a b| < ε := by
  obtain ⟨r,⟨u,b',k,p,rfl⟩,h⟩ :=
    exists_lt_of_csInf_lt (rates_nonempty G R a b)
      (show Prices.ceiling G R a b < Prices.ceiling G R a b + ε by linarith)
  refine ⟨u,b',k,p,fun t ht inc m hm dvd => ?_⟩
  have a' := below_any_rate lf l safe a b ht hm
  rw [abs_of_nonneg (sub_nonneg.mpr a')]
  linarith [rate_mono l safe a b b' ht inc p hm dvd]

theorem subadd (l : Rules G R) (safe : Safe R) (a b : A) :
    Subadditive (fun n : ℕ => cost R (n • a) (n • b)) := by
  intro k j
  simp only [add_smul]
  rw [←sub_le_iff_le_add]
  apply le_csInf (show {c | R (k • a) (k • b) c}.Nonempty from l.reachable _ _)
  intro c hc
  rw [sub_le_comm]
  apply le_csInf (show {d | R (j • a) (j • b) d}.Nonempty from l.reachable _ _)
  intro d hd
  rw [sub_le_iff_le_add,add_comm d]
  exact l.cost_le safe (l.pair hc hd)

theorem fekete (lf : LF G) (l : Rules G R) (safe : Safe R) (a b : A) (bs : Block s) :
    Tendsto (rate R a b s) atTop
      (𝓝 (sInf ((rate R a b s) '' Set.Ici 1))) := by
  let f (k : ℕ) := cost R (k • orb s a) (k • orb s b) / s.card
  have h : Subadditive f := by
    intro i j
    unfold f
    rw [←add_div]
    exact div_le_div_of_nonneg_right (subadd l safe _ _ i j) bs.positive.le
  have eq : rate R a b s = (fun n : ℕ => f n / n) := by
    funext m;rw [rate,mul_comm (m:ℝ),div_mul_eq_div_div]
  have bd : BddBelow (Set.range fun n => f n / n) := by
    refine ⟨min 0 (Prices.ceiling G R a b),?_⟩
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => simp
    | succ n =>
      have e := below_any_rate lf l safe a b bs (Nat.succ_pos n)
      rw [eq] at e;exact (min_le_right _ _).trans e
  have lim : Tendsto (rate R a b s) atTop (𝓝 h.lim) := eq.symm ▸ h.tendsto_lim bd
  have lb : h.lim ∈ lowerBounds ((rate R a b s) '' Set.Ici 1) := by
    rintro _ ⟨n,p,rfl⟩
    rw [eq]
    exact h.lim_le_div bd (Nat.ne_of_gt p)
  have iden : sInf ((rate R a b s) '' Set.Ici 1) = h.lim := by
    refine le_antisymm ?_ (le_csInf (show ((rate R a b s) '' Set.Ici 1).Nonempty from ⟨_,1,Set.self_mem_Ici,rfl⟩) lb)
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop 1] with n p
    exact csInf_le ⟨_,lb⟩ ⟨n,p,rfl⟩
  rwa [iden]

end Note.Directed
