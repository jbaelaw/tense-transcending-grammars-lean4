module
public import New.Model.Adelic.Defs
public import InvariantPrices.Record

@[expose] public section

/-!
# The actual construction prices as a presentation

This module uses the original definitions of Definable, GlobalLattices and Builds.
The PP-formula argument and the finite-site observation adapt the corresponding
preparatory arguments in abc-lean (6b1a33c), Degree/Existence.lean, Apache-2.0.
That module and Adelic/Main.lean are absent from this distribution. The height
will be recovered from a binary record in the next module.
-/

open NumberField ValuedModule RankModule Matrix Discrete GaussianModel.Definable
open GlobalLattices

noncomputable section
namespace AdelicRecords

variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}
  {L : GlobalLattices G} {A B : G.Definable}

local instance priceZero : Zero G.Definable := ⟨zero⟩
local instance priceAdd : Add G.Definable := ⟨directSum⟩

/-- A finite set of permutations can be read on the same finite set of sites.
Use the whole finite subgroup on those sites, including its stabilizers. -/
theorem finiteSites : Prices.LF LocalPerm := by
  classical
  intro s
  obtain ⟨I, mem⟩ : ∃ I, ∀ g ∈ s, g.1 ∈ localPermsOn I :=
    (s.eventually_all.2 fun g _ => g.eventually_mem_localPermsOn).exists
  let H := (localPermsOn I).subgroupOf localPerms
  have fh : Finite H := inferInstanceAs (Finite ((localPermsOn I).subgroupOf localPerms))
  have fin : (H : Set LocalPerm).Finite := Set.finite_coe_iff.mp fh
  refine ⟨fin.toFinset, ?_, ?_⟩
  · constructor
    · exact fin.mem_toFinset.mpr H.one_mem
    · intro g hg k hk
      exact fin.mem_toFinset.mpr (H.mul_mem (fin.mem_toFinset.mp hg) (fin.mem_toFinset.mp hk))
    · intro g hg
      exact fin.mem_toFinset.mpr (H.inv_mem (fin.mem_toFinset.mp hg))
  · intro g hg
    exact fin.mem_toFinset.mpr (mem g hg)

attribute [local simp] Sub.ext_iff Sum.exists_fun_iff_exists_elim Sub.mem_map_selectionMatrix

theorem discardLeft : L.Builds (A.directSum B) B 0 :=
  .map Sum.inr (by simpa using fun _ _ => ⟨0, zero_mem _⟩)

theorem discardAll (A : G.Definable) : L.Builds A zero 0 :=
  .map Empty.elim (Subsingleton.elim _ _)

theorem unchanged (A : G.Definable) : L.Builds A A 0 := by
  have start : L.Builds A (zero.directSum A) 0 := .map _ (zero_directSum_eq_map A)
  simpa only [zero_add] using start.trans discardLeft

/-- Realize a definable space by a kernel, an integral graph and projection.
All indices in this preliminary construction may be taken over the empty set. -/
theorem construct (L : GlobalLattices G) (T : G.Definable) : ∃ c, L.Builds zero T c := by
  classical
  obtain @⟨κ, _, S, definable⟩ := T
  obtain ⟨w, rfl⟩ : ∃ w : PPFormula (𝓞 K) G.steps κ, w.eval (algebraMap ..) (↑) = S :=
    PPFormula.exists_eval_eq (by rw [G.steps_union_bot_top, Subtype.range_coe]) definable
  let allSpace (_ : κ) : G.steps := ⟨⊤, G.steps_union_bot_top.le (by simp)⟩
  let Z := (box w.label).infKer w.eqn
  let graph := (Z.directSum (box allSpace)).infKer (w.out.fromCols (-1))
  have image : w.eval (algebraMap ..) (↑) = graph.sub.map (selectionMatrix K .inr) := by
    simp [graph, Z, allSpace, PPFormula.eval, Sub.mem_map, fromCols_map, onTuples_fromCols,
      Matrix.map_neg, add_neg_eq_zero]
  have kernel : L.Builds zero Z _ := ((Builds.box _).trans discardLeft).trans (.infKer _ ∅ 0)
  have both : L.Builds Z graph _ := (Builds.box allSpace).trans (.infKer _ ∅ 0)
  exact ⟨_, (kernel.trans both).trans (.map Sum.inr image)⟩

/-- No value function occurs in this construction. The carrier is the original
type of definable subspaces with their coordinate sets. -/
theorem presentation (L : GlobalLattices G) : Prices.Presented LocalPerm L.Builds where
  trans := by
    intro x y z u v h k
    rw [add_comm u v]
    exact h.trans k
  frame h E := h.directSum E
  swap _ _ _ := .swap
  unit x := ⟨discardLeft, .map _ (zero_directSum_eq_map x)⟩
  build := construct L
  erase := discardAll
  act h g := h.smul g
  gzero := by
    intro g
    have e : g • (0 : G.Definable) = 0 := mk_congr (Reduction.app_bot _)
    change Prices.Equiv0 L.Builds (g • (0 : G.Definable)) 0
    rw [e]
    exact ⟨unchanged _, unchanged _⟩
  gadd := by
    intro g x y
    change Prices.Equiv0 L.Builds (g • x.directSum y) ((g • x).directSum (g • y))
    rw [smul_directSum]
    exact ⟨unchanged _, unchanged _⟩

/-- A step bundled with its original single coordinate. -/
def stepSpace (U : G.steps) : G.Definable := ⟨U.1, .of_mem U.2⟩

omit [NumberField K] in
theorem singletonBox (U : G.steps) :
    box (fun _ : Unit => U) = stepSpace U := by
  apply mk_congr
  apply Sub.ext
  intro x
  rw [Sub.mem_box]
  exact ⟨fun h => h (),fun h i => by cases i; exact h⟩

theorem stepPrice (L : GlobalLattices G) (U : G.steps) :
    L.Builds zero (stepSpace U) (Real.log 2) := by
  have h : L.Builds zero (box (fun _ : Unit => U)) _ :=
    (Builds.box _).trans discardLeft
  simpa only [singletonBox, Fintype.card_unit, Nat.cast_one, one_mul, zero_add] using h

/-- A profile and a level give an actual step, without a choice of presentation. -/
def filtrationStep (G : GaussianModel K) (x : PartitionProfile) (t : ℝ) : G.Definable :=
  stepSpace (G := G) ⟨(G.filtration x).step t, ⟨(x,t),rfl⟩⟩

end AdelicRecords
