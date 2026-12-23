module
public import Note.Candidate

/-! The midpoint argument below generalizes GaussianRank.laplace_add_le_rankAllOnes_add
in abc-lean 6b1a33c (see NOTICE). In particular the row direction is free. -/
@[expose] public section
noncomputable section
open NumberField ValuedModule Discrete Gaussian Matrix Filter Real Set
open scoped NNReal
namespace Note.RankTail
open GaussianData GaussianRank
abbrev Dir := GaussianData.Vector
def A (y : Dir × ℝ) (v : Dir) := laplace ((1/2:ℝ) • y.1 - v, y.2/2)
def B (y : Dir × ℝ) (v : Dir) := laplace (y.1-v,y.2)
def C (y : Dir × ℝ) (v : Dir) := laplace (y.1-(2:ℝ) • v,y.2)
def gain (y : Dir × ℝ) (v : Dir) (u : ℝ) := 2*u*(A y v-B y v)-u^2*C y v

variable (N : GaussianRank ℚ) (g : LocalPerm)
local notation "o" => (0 : Unit → Label)
local notation "⟦" p "⟧" => fun _ : Unit => frame g p

theorem midpoint (y : Dir × ℝ) (v : Dir) {u : ℝ} (hu : 0 < u) :
    laplace y + gain y v u ≤ N.rankAllOnes o (Sum.elim ⟦y⟧ o) := by
  let r := (v,log u)
  let E (s t : ℝ) := N.rank ⟦s • r⟧ ⟦t • y⟧ 1
  let z (θ : ℝ) : (Unit ⊕ Unit → _) × (Unit ⊕ Unit → _) :=
    (Sum.elim 0 fun _ => (2*θ) • r, Sum.elim (fun _ => y) fun _ => θ • y)
  let R (θ) := N.rankAllOnes (frame g ∘ (z θ).1) (frame g ∘ (z θ).2)
  have convex : R (1/2) ≤ 1/2*R 0 + 1/2*R 1 := by
    have mean : z (1/2) = (1/2:ℝ) • z 0 + (1/2:ℝ) • z 1 := by
      norm_num [z,funext_iff,←add_smul,smul_smul]
    simp only [R,mean]
    exact (N.convexOn_prod (fun _ => g) (fun _ => g) _).2 trivial trivial one_half_pos.le
      one_half_pos.le (add_halves 1)
  have start : R 0 ≤ N.rankAllOnes o (Sum.elim ⟦y⟧ o) :=
    N.rankAllOnes_mono (by simp [z]) (by simp [z])
  have middle : E 0 1 + E 1 (1/2) ≤ R (1/2) + E 1 1 := by
    convert N.add_le_rank_fromBlocks_add _ _ _ _ _ _ (.of 1) _ <;>
      simp [z,funext_iff,← Matrix.ext_iff]
  have last : R 1 ≤ E 0 1 + E 2 1 := by
    simpa [R,E,z,N.rank_frame_one] using! N.rank_const_le g (z 1).1 y _
  have e : E 0 1 = laplace y := by simp [E,N.rank_frame_one]
  have a : E 1 (1/2) = u*A y v := by
    simp only [E,N.rank_frame_one,one_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      r,A,laplace]
    conv_rhs => lhs; rw [←exp_log hu]
    rw [←exp_add];congr 1;ring
  have b : E 1 1 = u*B y v := by
    simp only [E,N.rank_frame_one,one_smul,r,B,laplace]
    conv_rhs => lhs; rw [←exp_log hu]
    rw [←exp_add];congr 1;ring
  have d : E 2 1 = u^2*C y v := by
    simp only [E,N.rank_frame_one,one_smul,r,C,laplace,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    conv_rhs => lhs; lhs; rw [←exp_log hu]
    rw [←exp_nat_mul,←exp_add];congr 1;push_cast;ring
  unfold gain
  rw [e,a,b] at middle
  rw [e,d] at last
  linarith

theorem slope (y : Dir × ℝ) (v : Dir) {u : ℝ} (hu : 0 < u)
    {x : ℝ} (hx : x ≤ 0) {δ : ℝ≥0} (hδ : δ ∈ Ioc 0 1) :
    gain y v u - exp x ≤
      (N.dilationSlope δ).pairLogVolume (frame g y) 0 -
      (N.dilationSlope δ).pairLogVolume (frame g y) x := by
  apply le_trans _ (N.pairLogVolume_sub_le_of_small_scale (frame g y) hx hδ)
  have k := midpoint N g y v hu
  have z : N.rankAllOnes o (Sum.elim ⟦y⟧ o) =
      (N.dilationSlope 1).pairLogVolume (frame g y) 0 + 1 := by
    simp [pairLogVolume_dilationSlope,Pi.zero_def,Prod.zero_eq_mk]
  rw [z] at k
  linarith [N.pairLogVolume_le g y x (right_mem_Ioc.2 one_pos)]

open RankFamily in
def FromRanks (J : Family) :=
  ∃ (μ : (RankFamily ℚ → ℝ) →ₗ[ℝ] ℝ) (hμ : (smallScaleFilter ℚ).IsGeneralizedLimit μ)
    (inv : ∀ a f, (smallScaleFilter ℚ).BoundedAtFilter f → μ (f ∘ rotate a) = μ f),
    J.toGaussianLogVolume = gaussianMeanSlope hμ inv

open RankFamily in
theorem mean {J : Family} (source : FromRanks J) (g : LocalPerm) (y : Dir × ℝ) (v : Dir)
    {u : ℝ} (hu : 0 < u) {x : ℝ} (hx : x ≤ 0) :
    gain y v u - exp x ≤ J.pairLogVolume (frame g y) 0 - J.pairLogVolume (frame g y) x := by
  obtain ⟨μ,hμ,inv,e⟩ := source
  rw [e]
  have bounded := boundedAtFilter_dilationSlope (K:=ℚ) rank (bordered_mulVec_surjective (1:Matrix Unit Unit ℚ))
  refine (hμ.le_apply ((bounded _).sub (bounded _)) ?_).trans_eq (map_sub ..)
  exact eventually_scale_mem_Ioc.mono fun i => slope i.rank _ _ _ hu hx

end Note.RankTail
end
end
