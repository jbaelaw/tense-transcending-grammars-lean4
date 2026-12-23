module
public import Note.Cone

@[expose] public section
noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit Filter RankModule ValuedModule
  Topology RealFiltration Finset
open scoped NNReal
namespace Note.Cone
variable {K : Type} [Field K] [NumberField K] (A : AdelicModel K)
abbrev width (R k : ℕ) := k.factorial * R
abbrev atStep (w : A.M.Filtration) (R k j : ℕ) :=
  w.step ((width R k : ℝ) - j)

/-- One finite table of rational bounds. Cert requires an actual integral
presentation and two rational cut answers for each step. -/
structure Record (R k : ℕ) where
  y : A.M.Filtration
  ok : Legal A R k y
  q : Fin (2 * width R k) → ℚ
  cert : ∀ j, Cert A (atStep A y R k j.val) (q j)

variable {A} {R k : ℕ}
def amount (Z : Record A R k) : ℝ :=
  -((∑ j, (Z.q j : ℝ)) - (width R k : ℝ) * A.boxDeg 0 (⊤ : A.M.Sub Unit)) / m k ^ 2

def C (L : ℝ) (x : A.M.Filtration) (Z : Record A R k) :=
  L * dist x (normed A k Z.y) + amount Z

theorem charge_eq {w : A.M.Filtration} (h : Legal A R k w) :
    charge A k w =
      -((∑ j : Fin (2 * width R k), A.boxDeg 0 (atStep A w R k j.val)) -
        (width R k : ℝ) * A.boxDeg 0 (⊤ : A.M.Sub Unit)) / m k ^ 2 := by
  unfold charge AdelicModel.height atStep width
  rw [h.1.lovasz_eq_sum A.boxDeg_bot,←Fin.sum_univ_eq_sum_range]

theorem sound (Z : Record A R k) : charge A k Z.y ≤ amount Z := by
  rw [charge_eq Z.ok,amount]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply neg_le_neg
  exact sub_le_sub (Finset.sum_le_sum (fun j _ => ((cert_iff A (Z.ok.2 _) _).mp (Z.cert j)).le)) le_rfl

theorem complete {w : A.M.Filtration} (h : Legal A R k w) :
    ∃ Z : Record A R k, Z.y = w ∧ amount Z ≤ charge A k w + 2 * (R:ℝ) / m k := by
  let f (j : Fin (2 * width R k)) := A.boxDeg 0 (atStep A w R k j.val)
  choose q hq using (fun j => exists_rat_btwn (show f j - 1 < f j by linarith))
  let Z : Record A R k :=
    ⟨w,h,q,fun j => (cert_iff A (h.2 _) _).mpr (hq j).2⟩
  refine ⟨Z,rfl,?_⟩
  have a : ∑ j, f j - ↑(2 * width R k) ≤ ∑ j, (q j : ℝ) := by
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hq j).1.le)
    simpa [sum_sub_distrib] using b
  rw [amount,charge_eq h]
  change -((∑ j, (q j : ℝ)) - _) / _ ≤ -((∑ j, f j) - _) / _ + _
  have p : m k ≠ 0 := (mp k).ne'
  field_simp
  simp only [width,Nat.cast_mul,Nat.cast_ofNat] at a
  unfold m
  linarith

theorem filtration_obs {x : Space A} {v : ℕ → A.M.Filtration}
    (hx : Represents v x) {L : ℝ} (pos : 0 < L) (q : ℝ) :
    Envelope.H (W A) L x < q ↔
      ∃ R : ℕ, ∃ r : ℚ, (r:ℝ) < q ∧
        ∀ᶠ k in U, ∃ Z : Record A R k, C L (v k) Z < r := by
  rw [Envelope.lt_iff (lower A) ⟨_,zero A⟩ pos.le]
  constructor
  · rintro ⟨ξ,c,⟨R,w,legal,rep,event⟩,b⟩
    obtain ⟨r,hr,rq⟩ := exists_rat_btwn b
    refine ⟨R,r,rq,?_⟩
    have t : Tendsto (fun k => L * dist (v k) (normed A k (w k)) + (c + 2 * (R:ℝ) / m k))
        U (𝓝 (L * dist x ξ + (c+0))) :=
      ((hx.tendsto_dist rep).const_mul _).add
        (tendsto_const_nhds.add (growth.const_div_atTop _))
    filter_upwards [t.eventually (gt_mem_nhds (by linarith : L * dist x ξ + (c+0) < (r:ℝ))),
      event] with k limit low
    obtain ⟨Z,hz,d⟩ := complete (legal k)
    refine ⟨Z,?_⟩
    rw [C,hz]
    change L * dist (v k) (normed A k (w k)) + (c + 2 * (R:ℝ) / m k) < r at limit
    change charge A k (w k) ≤ c at low
    linarith
  · rintro ⟨R,r,rq,wit⟩
    have choices (k : ℕ) : ∃ w : A.M.Filtration, Legal A R k w ∧
        ( (∃ Z : Record A R k, C L (v k) Z < r) →
          L * dist (v k) (normed A k w) + charge A k w < r) := by
      by_cases b : ∃ Z : Record A R k, C L (v k) Z < r
      · obtain ⟨Z,h⟩ := b
        exact ⟨Z.y,Z.ok,fun _ => lt_of_le_of_lt (add_le_add_right (sound Z) _) h⟩
      · exact ⟨0,trivial A R k,fun h => (b h).elim⟩
    choose w ok using choices
    let ξ : Space A := ofFamily (hyperfilter ℕ) (fun k => normed A k (w k))
    have rep : Represents (fun k => normed A k (w k)) ξ := bounded A R w (fun k => (ok k).1)
    obtain ⟨t,rt,tq⟩ := exists_between rq
    refine ⟨ξ,t - L * dist x ξ,⟨R,w,fun k => (ok k).1,rep,?_⟩,by linarith⟩
    have d := ((hx.tendsto_dist rep).const_mul L).eventually
      (lt_mem_nhds (by linarith : L * dist x ξ + r - t < L * dist x ξ))
    filter_upwards [wit,d] with k a b
    change L * dist x ξ + r - t < L * dist (v k) (normed A k (w k)) at b
    linarith [(ok k).2 a]

end Note.Cone
