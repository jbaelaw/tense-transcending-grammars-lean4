import TTG.Simultaneous
import AdelicRecords

/-! No choice of a height is an input. The Hadamard inequality is discharged
by the log-volume family, also in the arbitrary-order construction. -/
noncomputable section
open Prices
namespace TTG
namespace System

variable {G X : Type*} [Group G] [Zero X] [Add X] [MulAction G X]
variable {R : Rel X} (p : Presented G R) (lf : LF G) (s : SafeAtZero R)

def ofPresentation : System G X p.Space :=
  ⟨p.relation,p.rules,lf,p.quotient_safe.mpr s,p.tag,p.reps⟩

theorem concrete : (ofPresentation p lf s).H = {h | Compatible G R h} := by
  ext h
  constructor
  · rintro ⟨f,v,rfl⟩
    exact ⟨v.zero,fun x y => v.plus (p.tag x) (p.tag y),
      fun g x => v.inv g (p.tag x),fun x y c e => v.pay ((p.represented x y c).mpr e)⟩
  · intro v
    change Compatible G R h at v
    have eq : ∀ x y, p.setoid.r x y → h x = h y := by
      intro x y k
      change Equiv0 R x y at k
      linarith [v.2.2.2 x y 0 k.1,v.2.2.2 y x 0 k.2]
    let F : p.Space → ℝ := Quotient.lift h eq
    refine ⟨F,⟨v.1,?_,?_,?_⟩,rfl⟩
    · intro a b
      obtain ⟨x,rfl⟩ := p.reps a
      obtain ⟨y,rfl⟩ := p.reps b
      exact v.2.1 x y
    · intro g a
      obtain ⟨x,rfl⟩ := p.reps a
      exact v.2.2.1 g x
    · intro a b c u
      obtain ⟨x,rfl⟩ := p.reps a
      obtain ⟨y,rfl⟩ := p.reps b
      exact v.2.2.2 x y c ((p.represented x y c).mp u)
end System

namespace Adelic
open Discrete GaussianModel.Definable AdelicRecords
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd
variable {K : Type} [Field K] [NumberField K]
variable (L : Gaussian.LocalLogVolumeFamily K)

theorem safePrices : SafeAtZero (GlobalLattices.Builds L.localLattices) :=
  fun {_} p => L.hadamardBound _ p

def prices := System.ofPresentation (presentation L.localLattices)
  finiteSites (safePrices L)

theorem identifies : (prices L).H = {h | Compatible LocalPerm
    (GlobalLattices.Builds L.localLattices) h} :=
  System.concrete (presentation L.localLattices) finiteSites (safePrices L)

abbrev Order := Visit (L.model.Definable × ℚ)

theorem admissible (π : Order L) :
    Compatible LocalPerm (GlobalLattices.Builds L.localLattices) ((prices L).η π) := by
  have h := ((prices L).record π).1
  rw [identifies] at h
  exact h

theorem all_orders :
    Set.range (prices L).η = {h | Compatible LocalPerm (GlobalLattices.Builds L.localLattices) h ∧
      ∀ g, Compatible LocalPerm (GlobalLattices.Builds L.localLattices) g → g ≤ h → g = h} := by
  rw [((prices L).greedy_minimal).1]
  simp only [System.Minimal,identifies,Set.mem_ofPred_eq]

private theorem rearrange {a b c d : ℝ} (h : a-b ≤ c-d) : a+d ≤ b+c := by linarith

/-- The original model supplies the lattice fields. Its height and every law
involving the height are replaced, for the specified order. -/
def model (π : Order L) : AdelicModel K :=
  { ofFamily L with
    η := (prices L).η π
    η_add := (admissible L π).2.1
    η_smul := (admissible L π).2.2.1
    η_infKer_add_le := by
      intro A κ inst p s n
      have h := (admissible L π).2.2.2 A (A.infKer p) _ (GlobalLattices.Builds.infKer (B:=A) p s n)
      change (prices L).η π (A.infKer p) + GlobalLattices.index L.localLattices s n p A.sub ≤
        (prices L).η π A + p.hadamardSize
      exact rearrange h }

theorem exists_for_all_orders (K : Type) [Field K] [NumberField K] :
    ∃ L : Gaussian.LocalLogVolumeFamily K, ∀ π : Order L,
      ∃ M : AdelicModel K, M = model L π ∧
      Compatible LocalPerm M.lattices.Builds M.η ∧
      ∀ g, Compatible LocalPerm M.lattices.Builds g → g ≤ M.η → g = M.η := by
  obtain ⟨L⟩ := Gaussian.LocalLogVolumeFamily.nonempty K
  refine ⟨L,fun π => ⟨model L π,rfl,?_⟩⟩
  have h : (prices L).η π ∈ Set.range (prices L).η := ⟨π,rfl⟩
  rw [all_orders] at h
  exact h
end Adelic
end TTG

#print axioms TTG.Adelic.exists_for_all_orders
#print axioms TTG.Adelic.all_orders
#print axioms TTG.Adelic.admissible
