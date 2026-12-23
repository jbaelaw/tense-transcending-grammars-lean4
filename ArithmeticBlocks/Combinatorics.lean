module
public import ArithmeticBlocks.Arithmetic
public import Mathlib
public import ArithmeticBlocks.Analysis
public import ArithmeticBlocks.Foundations

/- Derived from abc-lean 6b1a33c. Imports grouped and file scopes isolated.
   See LICENSE, NOTICE and the provenance manifest. -/

/- Original module New.Model.Geodesic.NormedPlane.Minimal -/
@[expose] public section

/-!
# Minimal geodesic functionals

This file ends the geometric half of step 2 (geodesic functional): it chooses, on a normed plane,
the functional for which `Geodesic.Main` proves Liouville's inequality. `𝓞 K` is the ring of
integers of a number field. A geodesic functional `F` is a rank function of tensors over `𝓞 K` with
legs at points of `ℝ²` whose distance, read off from identity matrices, is `ν (q - p)` for a norm
`ν` (`Basic`). It is minimal if every functional `H ≤ F` with the same distances equals `F`.
`Geodesic.Main` builds such an `H` that obeys the inequality, so `F` obeys it.

Main result (`HasNonTreeFunctional.exists_isCurved_isMinimal`): if the distance of some functional
breaks the four-point condition of trees, some geodesic functional is minimal, and its norm has
`ν (t, 1) = 1 + t ^ 2 + o(t ^ 2)`; the square gives the Gaussian factors of step 3. `Existence`
gives a normed plane. By Alexandrov's theorem the norm has a second-order expansion somewhere; with
this point and its tangent as axes, `ν (t, 1) = 1 + κ t ^ 2 + o(t ^ 2)`. For a polygonal norm
`κ = 0`, but for a functional approximate midpoints are close, so `κ > 0` (`curvature_pos`), and
scaling the first axis makes `κ = 1`. Compactness gives a minimal functional with these distances.
It is homogeneous (`IsMinimal.isHomogeneous`): moving the legs of a tensor from `y` to `t • y`
raises its value to the power `t`, for `t > 0`.
-/

open Filter Topology NumberField

namespace Tensor

variable {K : Type} [Field K] [NumberField K]

namespace Functional

variable (f : Functional (𝓞 K) Plane)

/-- No functional with the distances of `f` lies strictly below `f`, tensor by tensor. -/
def IsMinimal : Prop := MinimalFor (·.dist = f.dist) (⇑) f

/-- The functionals with the distances of `f` form a compact set for pointwise convergence
(`isCompact_of_dist_le`), so one of them is minimal. -/
theorem exists_isMinimal : ∃ g : Functional (𝓞 K) Plane, g.dist = f.dist ∧ g.IsMinimal := by
  have closed : IsClosed {g : Functional (𝓞 K) Plane | g.dist = f.dist} :=
    isClosed_eq (by fun_prop) continuous_const
  have compact := isCompact_of_dist_le closed 0 fun p => ⟨_, fun _ eq => (congrFun₂ eq 0 p).le⟩
  -- Its image in the space of all functions on tensors, ordered pointwise, has a minimal member.
  obtain ⟨_, -, ⟨g, same : g.dist = f.dist, rfl⟩, minimal⟩ :=
    (compact.image continuous_induced_dom).exists_le_minimal ⟨f, rfl, rfl⟩
  exact ⟨g, same, rfl, fun h eq => minimal ⟨h, eq.trans same, rfl⟩⟩

end Functional

/-- Let `F.comap y a` be the value of the tensor `a` with its legs placed at `y`. Moving the legs to
`t • y` with `t ≥ 1` raises it to at least the power `t`. For the value is log-convex in the
placement (`comap_le_rpow_mul_rpow`), and with all legs at the origin it is at most one. -/
theorem GeodesicFunctional.rpow_le_comap_smul (F : GeodesicFunctional (𝓞 K)) {V} (y : V → Plane) (a)
    {t : ℝ} (ht : 1 ≤ t) : F.comap y a ^ t ≤ F.comap (t • y) a := by
  have pos : 0 < t := by linarith
  have rest : 0 ≤ 1 - t⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ht)
  have free : F.comap 0 a ≤ 1 := F.le_one_of_rel (a.push_const_isAsympRestriction_scalar_one 0)
  rw [← Real.le_rpow_inv_iff_of_pos (by bound) (by bound) pos]
  calc _ ≤ F.comap 0 a ^ (1 - t⁻¹) * F.comap (t • y) a ^ t⁻¹ := by
        simpa [pos.ne'] using F.comap_le_rpow_mul_rpow a 0 (t • y) rest (inv_pos.2 pos).le (by simp)
    _ ≤ _ := mul_le_of_le_one_left (by bound) (Real.rpow_le_one (by bound) free rest)

/-- **Minimal implies homogeneous.** If `F` is minimal, moving the legs of a tensor from `y` to
`t • y` with `t > 0` raises its value to exactly the power `t`. -/
theorem Functional.IsMinimal.isHomogeneous {F : GeodesicFunctional (𝓞 K)} (minimal : F.IsMinimal) :
    F.IsHomogeneous := by
  refine ⟨fun y a (t : ℝ) pos => ?_⟩
  wlog large : 1 ≤ t generalizing y t
  · have back : F.comap y a = F.comap (t • y) a ^ t⁻¹ := by
      simpa [pos.ne'] using this (t • y) _ (inv_pos.2 pos) ((one_le_inv₀ pos).2 (by linarith))
    rw [back, Real.rpow_inv_rpow (nonneg ..) pos.ne']
  -- Let `g` move the legs from `p` to `p / t` and take the `t`-th power of the value. It has the
  -- same distances as `F` and lies below it, so by minimality it is `F`.
  let g := F.magnify 0 (inv_pos.2 pos)
  have same : g.dist = F.dist := funext₂ fun p q => by
    simp [g, F.dist_eq_norm_sub, ← smul_sub, map_smul_eq_mul, abs_of_pos pos, pos.ne']
  have below : ⇑g ≤ F.toFunctional := fun b => by
    simpa [g, Pi.smul_def, pos.ne'] using F.rpow_le_comap_smul (t⁻¹ • ·) b large
  have eq : ⇑F.toFunctional = g := (minimal.le_of_le same below).antisymm below
  simpa [g, Function.comp_def, pos.ne'] using congrFun eq (a.push (t • y))

/-- **A minimal curved functional.** If the metric of some functional on four points breaks the
four-point condition of trees, some geodesic functional `F` is minimal among the functionals with
the same distances, and `F.norm (t, 1) = 1 + t ^ 2 + o(t ^ 2)` (`IsCurved`). -/
theorem HasNonTreeFunctional.exists_isCurved_isMinimal (h : HasNonTreeFunctional K) :
    ∃ F : GeodesicFunctional (𝓞 K), F.IsCurved ∧ F.IsMinimal := by
  -- For some independent vectors `e`, `u` the norm of a normed plane has a second-order coefficient
  -- `κ`, which is positive.
  obtain ⟨G⟩ := h.nonempty_geodesicFunctional
  obtain ⟨e, u, κ, independent, unit, expansion⟩ := G.norm.exists_tendsto_mul_sub G.norm_pos
  have pos : 0 < κ := G.curvature_pos (independent.ne_zero 0) unit expansion
  -- Take `e / √κ` and `u` as axes, and a minimal functional with the distances in these axes.
  let A : Plane →ₗ[ℝ] Plane :=
    .coprod (.toSpanSingleton _ _ ((√κ)⁻¹ • e)) (.toSpanSingleton _ _ u)
  have axes (p : Plane) : A p = ((√κ)⁻¹ * p.1) • e + p.2 • u := by simp [A, smul_smul, mul_comm]
  have injective (p) (zero : A p = 0) : p = 0 := by
    simpa [Prod.ext_iff, pos.le, pos.ne'] using
      independent.eq_zero_of_pair ((axes p).symm.trans zero)
  obtain ⟨g, same, minimal⟩ := (G.comap A).exists_isMinimal
  let F : GeodesicFunctional (𝓞 K) :=
    { toFunctional := g
      norm := G.norm.comp A
      norm_pos p ne := G.norm_pos _ (mt (injective p) ne)
      dist_eq_norm_sub := by simp [same, G.dist_eq_norm_sub] }
  have square (x) : κ * ((√κ)⁻¹ * x) ^ 2 = x ^ 2 := by simp [mul_pow, pos.le, pos.ne']
  refine ⟨F, ⟨by simpa [F, axes], fun x => ?_⟩, minimal⟩
  simpa only [F, Seminorm.comp_apply, axes, square] using expansion ((√κ)⁻¹ * x)

end Tensor

end

/- Original module Lib.Combinatorics.SurfaceMap.Defs -/
@[expose] public section

/-!
# Maps on surfaces as rotation systems

The folder `Lib.Combinatorics.SurfaceMap` treats graphs drawn on surfaces for step 1 of the proof
(Seed), which cuts graphs of small genus into bounded pieces and tests planarity vertex by vertex.
Planarity and genus are defined by equations in groups, without topology; such equations survive
gluing and substitution. Read `Defs`, `Basic`, `Contraction`, `EdgeBound` and `Division`, with the
main theorem `card_cut_le`: a map of small genus and degrees at most four divides into bounded
connected clusters with few edges between them. `Run` and `Tour` prepare a local certificate of
planarity.

A *dart* is an edge in `E` with one of its two ends; its *partner* is the other dart of that edge.
A *map* `k` is a multiset of lists, one for each vertex, with its darts in cyclic order; vertices
indexed as `M v` give `univ.1.map M`. Its *legs* are the darts whose partner is missing, and the
list `out` gives them in some order (`IsCombinatorialMap`). Give the darts values in a group,
inverse ones to partners, and read a list of darts as a *word*, the product of its values. A map has
genus at most `γ` if the word `out` is always a product of conjugates of the words at the vertices,
each taken once, and of `γ` commutators (`GenusLE`). The planar case `γ = 0` (`IsDisc`) is
modelled on van Kampen's lemma. No comparison with the topological notions is proved or needed.

Reference: Esperet, Lévêque, 2021, §3 (rotation systems, after Heffter, Edmonds and Ringel); Lyndon,
Schupp, Combinatorial Group Theory, 1977, V.1 (van Kampen diagrams); Culler, Using surfaces to solve
equations in free groups, 1981 (genus and products of commutators).
-/

namespace PlaneNet

variable {E V : Type}

/-- A dart, or half-edge: an edge together with one of its two ends. -/
abbrev Dart (E : Type) := E × Bool

/-- The partner of a dart: the other dart of the same edge. -/
def Dart.flip (d : Dart E) : Dart E := (d.1, !d.2)

/-- The standard boundary list of a disc with `q` legs. The edges are those of the legs, numbered
`0, …, q - 1`, and the inner edges, named by `A`. The leg `i` is the dart `(i, false)`; its partner
`(i, true)` is the outer end, which lies at no vertex. The list holds the legs in increasing
order. -/
def legDarts (A : Type) (q : ℕ) : List (Dart (Fin q ⊕ A)) := .ofFn fun i => (.inl i, false)

/-- The map on darts that applies `f` to the names of the inner edges. The edges of the legs, which
are indexed by `Λ`, and the choice of an end are unchanged. -/
abbrev renameEdges {Λ A A' : Type} (f : A → A') :
    Dart (Λ ⊕ A) → Dart (Λ ⊕ A') := Prod.map (.map id f) id

/-- The multiset of all darts in the lists of `k`, counted with multiplicity. -/
abbrev dartsOf (k : Multiset (List (Dart E))) : Multiset (Dart E) := k.bind .ofList

open Classical in
/-- Let `σ` give each element its partner. The multiset `m` has the boundary `o` if it has no
repetitions and `o` consists of its unpaired elements, those whose partner does not occur. So
`{a, σ a, b}` has the boundary `{b}`, and an element that `σ` fixes counts as paired. The elements
are darts, with or without data. -/
@[mk_iff] structure HasBoundary {α : Type} (σ : α → α) (m o : Multiset α) : Prop where
  /-- No element occurs twice. -/
  nodup : m.Nodup
  /-- The boundary consists of the elements whose partner does not occur. -/
  eq_filter : o = m.filter (σ · ∉ m)

/-- The lists in `k`, of the darts at each vertex in cyclic order, form a map (a rotation system)
with the boundary list `out`: no dart occurs twice, and `out` lists once each the legs, the darts
that occur in `k` while their partner does not. -/
abbrev IsCombinatorialMap (k : Multiset (List (Dart E))) (out : List (Dart E)) : Prop :=
  HasBoundary Dart.flip (dartsOf k) out

/-- The vertices `u` and `v` are joined by an edge: some dart at `u` has its partner at `v`. A
vertex with a loop is joined to itself. -/
def IsAdjacent (M : V → List (Dart E)) (u v : V) : Prop := ∃ d ∈ M u, d.flip ∈ M v

/-- Let the vertices be grouped in clusters, where `v` lies in the cluster `a v`. The clusters are
connected: any two vertices of a cluster are joined by a path of edges inside the cluster. -/
def HasConnectedClusters {N : Type} (M : V → List (Dart E)) (a : V → N) : Prop :=
  ∀ u v, a u = a v → Relation.ReflTransGen (fun x y => a x = a y ∧ IsAdjacent M x y) u v

section Group
open Pointwise
variable {G : Type} [Group G]

variable (G) in
/-- The normal subsets of a group: those closed under conjugation, that is, the unions of conjugacy
classes. They form a commutative monoid, ordered by inclusion, so a product of conjugacy classes
over the vertices needs no order. Here `conjClass g ≤ S` means `g ∈ S`, and `1 ≤ S` means
`1 ∈ S`. -/
def normalSubsets : Submonoid (Set G) where
  carrier := {S | ∀ a, ∀ g ∈ S, a * g * a⁻¹ ∈ S}
  one_mem' := by simp
  mul_mem' := by
    rintro S T hS hT a _ ⟨s, hs, t, ht, rfl⟩
    exact ⟨_, hS a s hs, _, hT a t ht, by group⟩

instance : CommMonoid (normalSubsets G) where
  mul_comm :=
    -- A product `s t` is `s t s⁻¹` times `s`.
    have le (S T : normalSubsets G) : S * T ≤ T * S :=
      Set.mul_subset_iff.2 fun s hs t ht => ⟨_, T.2 s t ht, s, hs, by simp⟩
    fun S T => (le S T).antisymm (le T S)

instance : IsOrderedMonoid (normalSubsets G) where
  mul_le_mul_left _ _ h _ := Set.mul_subset_mul_right h

/-- The conjugacy class of an element. -/
def conjClass (g : G) : normalSubsets G :=
  ⟨conjugatesOf g, fun a _ hh => hh.trans (isConj_iff.2 ⟨a, rfl⟩)⟩

variable (G) in
/-- The set of all commutators. -/
def commutators : normalSubsets G := ⟨commutatorSet G, by
  rintro a _ ⟨x, y, rfl⟩
  exact ⟨_, _, (conjugate_commutatorElement ..).symm⟩⟩

end Group

/-- The lists in `k` lie on a surface with at most `γ` handles and one rim, which the legs reach in
the cyclic order of `out`: for all values `f` of the darts in a group such that partners have
inverse values, the word `out` is a product of conjugates of the words at the vertices, each taken
once, and of `γ` commutators. The value of a word `l` is the product `(l.map f).prod`. For `γ = 0`
the lists are *planar*. Two vertices with the lists `x e` and `e⁻¹ y` are planar with `out = x y`.
One vertex with the list `a b a⁻¹ b⁻¹` and no legs has genus at most `1` but not `0` (the torus).
The equation is the definition: the lists need not form a map, and no comparison with the genus of
a surface is proved. -/
def GenusLE (k : Multiset (List (Dart E))) (out : List (Dart E)) (γ : ℕ) : Prop :=
  ∀ ⦃G : Type⦄ [Group G] ⦃f : Dart E → G⦄, f.Semiconj Dart.flip Inv.inv →
    conjClass (out.map f).prod ≤ (k.map fun l => conjClass (l.map f).prod).prod * commutators G ^ γ

/-- A map of genus at most `γ` whose legs lie on the rim in the cyclic order of `out`. For
`out = []` the map is *closed*: the lists `x e`, `e⁻¹ y` and `y⁻¹ x⁻¹` form a triangle on the
sphere. -/
@[mk_iff] structure IsMapOfGenus (k : Multiset (List (Dart E))) (out : List (Dart E)) (γ : ℕ) :
    Prop extends toIsCombinatorialMap : IsCombinatorialMap k out where
  /-- The boundary word is a product of conjugates of the words at the vertices and of `γ`
  commutators. -/
  genusLE : GenusLE k out γ

/-- A disc: a planar map with the legs `0, …, q - 1`, which lie on the rim in this order. -/
abbrev IsDisc {A : Type} {q : ℕ} (k : Multiset (List (Dart (Fin q ⊕ A)))) : Prop :=
  IsMapOfGenus k (legDarts A q) 0

end PlaneNet


end

/- Original module Lib.Combinatorics.SurfaceMap.Basic -/
@[expose] public section

/-!
# Maps on surfaces: darts, words and conjugacy classes

This file proves the elementary facts on maps (graphs drawn on surfaces, given as rotation systems)
that `Lib.Combinatorics.SurfaceMap.Tour` and `New.Seed.PlaneGraphs.Discs` use. A *dart* is a
half-edge, and its *partner* is the other half of the edge. A map `k` lists the darts at each vertex
in cyclic order. Its *legs* are the darts whose partner is at no vertex, and `out` lists them. Give
the darts values in a group, inverse ones to partners, and read a list of darts as a word, the
product of its values. The map has genus at most `γ` if the word `out` is always a product of
conjugates of the words at the vertices, each taken once, and of `γ` commutators (`GenusLE`).

In such a family of lists, the number of occurrences of a dart less that of its partner, its
`excess`, is the same at the vertices as in `out` (`GenusLE.excess_eq`): give each dart its own
excess as a value. So if no dart is repeated at the vertices, and `out` contains no dart together
with its partner, the family is a map with the legs `out` (`GenusLE.isMapOfGenus`), as the excess
determines the unpaired elements (`HasBoundary.of_excess_eq`).
The file also has the rules for values of words and for
products of conjugacy classes, the deletion of edges (`IsMapOfGenus.filter`), and the vertex at
which a dart lies (`vertexOf`).
-/

open Finset
open Fintype (card)

namespace PlaneNet

variable {E E' V : Type} {M : V → List (Dart E)} {k : Multiset (List (Dart E))}
  {out : List (Dart E)} {γ : ℕ}

theorem Dart.flip_flip (d : Dart E) : d.flip.flip = d := by simp [Dart.flip]

/-- An edge has only two darts. -/
theorem Dart.eq_or_eq_flip {d d' : Dart E} (h : d'.1 = d.1) : d' = d ∨ d' = d.flip :=
  (Bool.eq_or_eq_not d'.2 d.2).imp (Prod.ext h) (Prod.ext h)

theorem IsAdjacent.symm {u v} (h : IsAdjacent M u v) : IsAdjacent M v u :=
  h.elim fun d ⟨here, there⟩ => ⟨d.flip, there, by rwa [d.flip_flip]⟩

/-! ### The excess of a dart over its partner -/

section Excess
variable {α β : Type} {σ : α → α} {τ : β → β} {f : α → β} {m o : Multiset α} {a : α}

open Classical in
/-- The *excess* of a multiset under an involution `σ`: for each `a`, the number of occurrences of
`a` less that of its partner `σ a`. For darts this is the 1-chain of a multiset of oriented edges.
Two multisets have the same excess if they agree once pairs `{a, σ a}` are cancelled, and the excess
is zero if the elements *pair up*, as in `{a, a, σ a, σ a}`. -/
noncomputable def excess (σ : α → α) : Multiset α →+ α → ℤ where
  toFun m a := m.count a - (m.map σ).count a
  map_zero' := by ext; simp
  map_add' m o := by ext; simp [add_sub_add_comm]

theorem excess_apply [DecidableEq α] (inv : σ.Involutive) (m a) :
    excess σ m a = m.count a - m.count (σ a) := by
  rw [← m.count_map_eq_count' _ inv.injective (σ a), inv]
  simp only [excess, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr!

theorem excess_flip [DecidableEq (Dart E)] (m) (d : Dart E) :
    excess Dart.flip m d = m.count d - m.count d.flip :=
  excess_apply Dart.flip_flip m d

theorem excess_flip_eq_zero [DecidableEq (Dart E)] {m} {d : Dart E} :
    excess Dart.flip m d = 0 ↔ m.count d.flip = m.count d := by
  rw [excess_flip]
  lia

theorem excess_eq_iff : excess σ m = excess σ o ↔ m + o.map σ = o + m.map σ := by
  classical
  simp only [funext_iff, Multiset.ext, excess, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.count_add, sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, Nat.cast_inj]

/-- Replacing each element by its partner changes the sign of the excess. -/
theorem excess_map_self (inv : σ.Involutive) (m) : excess σ (m.map σ) = -excess σ m := by
  simp [excess, funext_iff, inv _]

/-- A function that takes partners to partners keeps equalities of excesses. -/
theorem excess_map_eq (comm : f.Semiconj σ τ) (h : excess σ m = excess σ o) :
    excess τ (m.map f) = excess τ (o.map f) := by
  simpa [excess_eq_iff, comm _] using congr($(excess_eq_iff.1 h).map f)

/-- For an injective function that takes partners to partners, two multisets have the same excess if
and only if their images have. -/
theorem excess_map_eq_iff (comm : f.Semiconj σ τ) (inj : f.Injective) :
    excess τ (m.map f) = excess τ (o.map f) ↔ excess σ m = excess σ o := by
  rw [excess_eq_iff (σ := σ), ← Multiset.map_eq_map inj]
  simp [excess_eq_iff, comm _]

/-- Unions of multisets with the same excesses have the same excess. -/
theorem excess_bind_congr {C : Type} {S : Multiset C} {m o : C → Multiset α}
    (h : ∀ c, excess σ (m c) = excess σ (o c)) : excess σ (S.bind m) = excess σ (S.bind o) := by
  induction S using Multiset.induction <;> simp [*]

variable (inv : σ.Involutive)
include inv

/-- If `m` has the excess of `o`, an element of `m` has its partner in `m` or lies in `o`. -/
theorem mem_or_mem_of_excess_eq (h : excess σ m = excess σ o) (ha : a ∈ m) : σ a ∈ m ∨ a ∈ o := by
  classical
  have counts := congrFun h a
  simp only [excess_apply inv, ← Multiset.count_pos] at counts ha ⊢
  lia

/-- A multiset has the excess of its boundary. -/
theorem HasBoundary.excess_eq (h : HasBoundary σ m o) : excess σ m = excess σ o := by
  classical
  ext a
  simp only [h.eq_filter, excess_apply inv, Multiset.count_filter,
    Multiset.count_eq_of_nodup h.nodup, inv a]
  by_cases a ∈ m <;> by_cases σ a ∈ m <;> simp [*]

/-- A multiset without a pair `{a, σ a}` that has the excess of `m` is the boundary of `m`, if `m`
has no repetitions. -/
theorem HasBoundary.of_excess_eq (nodup : m.Nodup) (h : excess σ m = excess σ o)
    (reduced : ∀ a ∈ o, σ a ∉ o) : HasBoundary σ m o := by
  classical
  refine ⟨nodup, Multiset.ext.2 fun a => ?_⟩
  have counts := congrFun h a
  simp only [excess_apply inv, Multiset.count_filter, Multiset.count_eq_of_nodup nodup] at counts ⊢
  -- The excess is at most one, and one of `a` and `σ a` does not occur in `o`.
  grind [reduced a, Multiset.count_eq_zero]

omit inv

/-- The boundary consists of the elements that occur while their partner does not. -/
theorem HasBoundary.mem_out (h : HasBoundary σ m o) (a) : a ∈ o ↔ a ∈ m ∧ σ a ∉ m := by
  simp [h.eq_filter]

/-- The partner of a boundary element does not occur: the outer end of a leg lies at no vertex. -/
theorem HasBoundary.flip_notMem (h : HasBoundary σ m o) {a} (ha : a ∈ o) : σ a ∉ m :=
  ((h.mem_out a).1 ha).2

theorem HasBoundary.le (h : HasBoundary σ m o) : o ≤ m := by
  simp [h.eq_filter]

theorem HasBoundary.nodup_boundary (h : HasBoundary σ m o) : o.Nodup :=
  Multiset.nodup_of_le h.le h.nodup

/-- An injective function that takes partners to partners takes boundaries to boundaries. -/
theorem HasBoundary.map (h : HasBoundary σ m o) (comm : f.Semiconj σ τ) (inj : f.Injective) :
    HasBoundary τ (m.map f) (o.map f) := by
  refine ⟨h.nodup.map inj, ?_⟩
  rw [h.eq_filter, Multiset.filter_map]
  congr 2 with a
  rw [Function.comp, ← comm, Multiset.mem_map_of_injective inj]

end Excess

/-! ### Words and conjugacy classes -/

section Words
open FreeGroup
variable {G : Type} [Group G] {f : Dart E → G} {l m : List (Dart E)}

/-- A word that holds no dart together with its partner is reduced. -/
theorem isReduced_of_flip_notMem (loopless : ∀ d ∈ l, d.flip ∉ l) :
    FreeGroup.IsReduced l :=
  (List.pairwise_of_forall_mem_list fun _ ha b hb edge => (Dart.eq_or_eq_flip edge).elim
    (congrArg _) fun eq => absurd (eq ▸ ha) (loopless b hb)).isChain

/-- The value of one dart `d` may be changed to any `t`, and that of its partner to `t⁻¹`. Words
without these two darts are not affected. -/
theorem exists_semiconj_apply_eq (odd : f.Semiconj Dart.flip Inv.inv) (d t) :
    ∃ g : Dart E → G, g.Semiconj Dart.flip Inv.inv ∧ g d = t ∧
      ∀ l : List (Dart E), d ∉ l ∧ d.flip ∉ l → l.map g = l.map f := by
  classical
  let g (a) := if a = d then t else if a = d.flip then t⁻¹ else f a
  have inverse (a) : g a.flip = (g a)⁻¹ := by grind [odd a, inv_inv, Dart.flip, Dart.flip_flip]
  exact ⟨g, inverse, by simp [g], fun l absent => List.map_congr_left (by grind)⟩

/-- In the free group on the edges a word is the product of its letters. -/
theorem prod_map_mk (l : List (Dart E)) : (l.map (mk [·])).prod = mk l := by
  induction l <;> simp [*, one_eq_mk]

/-- A normal subset contains the conjugacy class of `g` if and only if it contains `g`. -/
theorem conjClass_le {g : G} {S : normalSubsets G} : conjClass g ≤ S ↔ g ∈ S.1 :=
  ⟨fun h => h (IsConj.refl g), fun h _ conj => (isConj_iff.1 conj).elim fun a eq => eq ▸ S.2 a g h⟩

@[simp] theorem conjClass_one : conjClass (1 : G) = 1 :=
  Subtype.ext (Set.ext fun _ => isConj_one_right)

/-- A conjugate of `a r b` is a conjugate of `a b` times a conjugate of `r`. -/
theorem conjClass_insert_le (a r b : G) :
    conjClass (a * r * b) ≤ conjClass (a * b) * conjClass r :=
  conjClass_le.2 ⟨_, .refl _, _, isConj_iff.2 ⟨b⁻¹, rfl⟩, by group⟩

theorem conjClass_mul_comm (a b : G) : conjClass (a * b) = conjClass (b * a) :=
  Subtype.ext (isConj_iff.2 ⟨b, by group⟩).conjugatesOf_eq

/-- The genus, read in the free group on the edges: the word `out` is a product of conjugates of the
words at the vertices and of `γ` commutators. -/
theorem GenusLE.conjClass_mk_le (h : GenusLE k out γ) : conjClass (mk out) ≤
    (k.map fun l => conjClass (mk l)).prod * commutators (FreeGroup E) ^ γ := by
  simpa only [prod_map_mk] using h (f := (mk [·])) fun _ => rfl

theorem conjClass_mul_le (g h : G) : conjClass (g * h) ≤ conjClass g * conjClass h := by
  simpa using conjClass_insert_le g h 1

/-- A conjugate of a product is a product of conjugates of the factors. -/
theorem conjClass_prod_le (l : List G) : conjClass l.prod ≤ (l.map conjClass).prod :=
  l.le_prod_of_submultiplicative conjClass conjClass_one.le conjClass_mul_le

/-- A conjugate of `g` times a conjugate of `g⁻¹` is a commutator. -/
theorem conjClass_mul_conjClass_inv_le (g : G) : conjClass g * conjClass g⁻¹ ≤ commutators G := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨a, rfl⟩ := isConj_iff.1 hx
  obtain ⟨b, rfl⟩ := isConj_iff.1 hy
  exact ⟨a * g * a⁻¹, b * a⁻¹, by simp only [commutatorElement_def]; group⟩

/-- Renaming the darts by a function that takes partners to partners does not raise the genus. -/
theorem GenusLE.map (h : GenusLE k out γ) {f : Dart E → Dart E'}
    (comm : f.Semiconj Dart.flip Dart.flip) : GenusLE (k.map (·.map f)) (out.map f) γ := by
  -- Give each dart the value of its image.
  intro G _ g odd
  simpa only [List.map_map, Multiset.map_map, Function.comp_def] using h (comm.trans odd)

open Pointwise in
/-- Give the darts (half-edges) values in a commutative group, inverse ones to the two darts of an
edge. For lists `k` on a surface of any genus with the rim `out` (`GenusLE`), the product of the
values along `out` is the product of the values of all darts in `k`. -/
theorem GenusLE.prod_map_eq {G : Type} [CommGroup G] (h : GenusLE k out γ) {f : Dart E → G}
    (odd : f.Semiconj Dart.flip Inv.inv) : (out.map f).prod = ((dartsOf k).map f).prod := by
  -- Conjugacy classes are single elements, so they multiply as these do. Commutators are trivial.
  let c : G →* normalSubsets G :=
    ⟨⟨conjClass, conjClass_one⟩, fun g h => by ext; simp [conjClass, conjugatesOf, eq_comm]⟩
  have abelian : commutators G = 1 := by
    ext g
    simp [commutators, commutatorSet, commutatorElement_def, eq_comm]
  have le : c (out.map f).prod ≤ c ((dartsOf k).map f).prod :=
    calc _ ≤ (k.map fun l => c (l.map f).prod).prod * commutators G ^ γ := h odd
      _ = c (k.map fun l => (l.map f).prod).prod := by simp [abelian, map_multiset_prod]
      _ = _ := by simp [Multiset.map_bind]
  exact (isConj_iff_eq.1 (conjClass_le.1 le)).symm

/-- **Counting darts on a surface.** The number of occurrences of a dart less that of its partner is
the same in the lists at the vertices as in the boundary list `out`. -/
theorem GenusLE.excess_eq (h : GenusLE k out γ) :
    excess Dart.flip (dartsOf k) = excess Dart.flip out := by
  -- Give each dart its own excess as a value. Then a product of values is the excess of the darts.
  let f (d : Dart E) := Multiplicative.ofAdd (excess Dart.flip {d})
  have odd (d) : f d.flip = (f d)⁻¹ := excess_map_self Dart.flip_flip {d}
  have value (m : Multiset (Dart E)) : (m.map f).prod = .ofAdd (excess Dart.flip m) := by
    induction m using Multiset.induction <;> simp [f, *, ← Multiset.singleton_add]
  exact (value _).symm.trans ((h.prod_map_eq odd).symm.trans (value out))

end Words

/-! ### Maps -/

/-- The inner darts of the lists `k` *pair up*: the two darts of each edge in `A` occur equally
often. Nothing is asked of the legs, the edges in `Λ`. -/
def InnerDartsPairUp {Λ A : Type} (k : Multiset (List (Dart (Λ ⊕ A)))) : Prop :=
  ∀ a b, excess Dart.flip (dartsOf k) (.inr a, b) = 0

/-- A family of genus at most `γ` that repeats no dart is a map with the boundary list `out`, if no
dart lies in `out` together with its partner. -/
theorem GenusLE.isMapOfGenus (h : GenusLE k out γ) (once : (dartsOf k).Nodup)
    (reduced : ∀ d ∈ out, d.flip ∉ out) : IsMapOfGenus k out γ where
  toIsCombinatorialMap := .of_excess_eq Dart.flip_flip once h.excess_eq reduced
  genusLE := h

/-- So a map of genus at most `γ` is a family of genus at most `γ` that repeats no dart and whose
boundary list holds no two partners. -/
theorem isMapOfGenus_iff_nodup : IsMapOfGenus k out γ ↔
    GenusLE k out γ ∧ (dartsOf k).Nodup ∧ ∀ d ∈ out, d.flip ∉ out :=
  ⟨fun map => ⟨map.genusLE, map.nodup, fun _ leg partner =>
    map.flip_notMem leg (Multiset.mem_of_le map.le partner)⟩,
      fun ⟨h, once, reduced⟩ => h.isMapOfGenus once reduced⟩

/-- A planar family without repeated darts is a disc. -/
theorem GenusLE.isDisc {A : Type} {q} {k} (planar : GenusLE k (legDarts A q) 0)
    (nodup : (dartsOf k).Nodup) : IsDisc k :=
  planar.isMapOfGenus nodup (by simp [legDarts, Dart.flip])

/-- One vertex that holds all legs is a disc. -/
theorem isDisc_legDarts {A : Type} {q} : IsDisc {legDarts A q} :=
  GenusLE.isDisc (by simp [GenusLE]) (by simp [legDarts, List.nodup_ofFn, Function.Injective])

/-- A disc has the inner end of each leg. -/
theorem IsMapOfGenus.leg_mem {A : Type} {q} {k : Multiset (List (Dart (Fin q ⊕ A)))}
    (disc : IsDisc k) (i) : (.inl i, false) ∈ dartsOf k :=
  Multiset.mem_of_le disc.le (List.mem_ofFn.2 ⟨i, rfl⟩)

/-- Let the property `p` of darts pass to partners. Deleting the edges whose darts lack it leaves a
map, and does not raise the genus. -/
theorem IsMapOfGenus.filter (map : IsMapOfGenus k out γ) {p : Dart E → Prop} [DecidablePred p]
    (closed : ∀ d, p d → p d.flip) : IsMapOfGenus (k.map (·.filter p)) (out.filter p) γ := by
  have legs (d) : d ∈ out ↔ d ∈ dartsOf k ∧ d.flip ∉ dartsOf k := map.mem_out d
  refine GenusLE.isMapOfGenus (fun G _ f odd => ?_) ?_ (by grind)
  · -- Give the darts of the deleted edges the value `1`.
    let g (d) := if p d then f d else 1
    have value (l : List (Dart E)) : (l.map g).prod = ((l.filter p).map f).prod := by
      induction l <;> grind [one_mul]
    have inverse (d) : g d.flip = (g d)⁻¹ := by grind [odd d, inv_one, d.flip_flip]
    simpa only [value, Multiset.map_map] using! map.genusLE inverse
  · simpa [Multiset.filter_bind, Multiset.bind_map] using map.nodup.filter p

/-- The darts of a family of lists, vertex by vertex. -/
theorem dartsOf_univ [Fintype V] : dartsOf (univ.1.map M) = ∑ v, .ofList (M v) :=
  Multiset.bind_map ..

/-- If no dart occurs twice in the family `M`, a dart lies at one vertex only. -/
theorem eq_of_nodup_dartsOf [Fintype V] (once : (dartsOf (univ.1.map M)).Nodup) (u v d)
    (hu : d ∈ M u) (hv : d ∈ M v) : u = v := by
  rw [dartsOf_univ] at once
  exact by_contra fun ne => Multiset.disjoint_left.1
    ((Multiset.nodup_bind.1 once).2.forall (mem_univ u) (mem_univ v) ne) hu hv

/-- No dart occurs twice after adding the list `l` if and only if this holds for `l` and for the
other lists, and `l` shares no dart with them. -/
theorem nodup_dartsOf_cons {l} : (dartsOf (l ::ₘ k)).Nodup ↔
    l.Nodup ∧ (dartsOf k).Nodup ∧ ∀ d ∈ l, ∀ m ∈ k, d ∉ m := by
  simp [Multiset.nodup_add, Multiset.disjoint_left, -Prod.forall, -Multiset.nodup_bind]

variable (M) in
/-- A vertex of `M` at which the dart `d` lies, or an arbitrary vertex if there is none. If no dart
is repeated, the vertex is unique (`vertexOf_eq`). -/
noncomputable def vertexOf [Nonempty V] (d : Dart E) : V := Classical.epsilon (d ∈ M ·)

/-- If no dart is repeated and `d` lies at the vertex `v`, then `vertexOf M d = v`. -/
theorem vertexOf_eq [Fintype V] [Nonempty V] {v d} (nodup : (dartsOf (univ.1.map M)).Nodup)
    (hd : d ∈ M v) : vertexOf M d = v :=
  eq_of_nodup_dartsOf nodup _ _ d (Classical.epsilon_spec (p := (d ∈ M ·)) ⟨v, hd⟩) hd

end PlaneNet

end

/- Original module New.Seed.PlaneGraphs.Discs -/
@[expose] public section

/-!
# Possible vertices whose gluings are discs

The folder `PlaneGraphs` supplies the planarity conditions for step 1 (Seed). There a number is
written as a weighted count of all graphs that can be glued from a given stock of vertices
(`VertexModels`), so the graph is not fixed, and every gluing has to be planar, or of small genus,
before the graphs can be cut up and redrawn with fewer vertices. `Discs` defines the planar property
of a stock. `Substitution`
shows that it is kept when vertices are replaced by plane graphs of degree at most four.
`PlanarityCertificate` has the main theorems: short labels on the edges, tested at each vertex,
enforce the property. Read the files in this order. The smallest picture, with two legs `0`, `1` and
one inner edge `a`, is a stock of three vertices that glue to two discs:
```
  ──0── u ──a── v ──1──        ──0── w ──1──
```

A *dart* is a half-edge, its *partner* is the other half, and a vertex is the cyclic list of its
darts. Edges in `Λ ⊕ A` or `Fin (e + 1) ⊕ A` are *legs* (left) or inner edges (right). The dart
`(inl i, false)` is the inner end of the leg `i`, which lies at a vertex; `legDarts` lists these in
order. A finite family of lists is a *map* (a rotation system, `IsCombinatorialMap`) if no dart
occurs twice, and a *disc* (`IsDisc`) if it is also
planar with the legs in this order. Planarity (`GenusLE` with genus `0`) is an equation, as for
van Kampen diagrams: read a dart and its partner as a group element and its inverse; then the word
of the legs is a product of conjugates of the words at the vertices, one of each. With `x₀`, `x₁`
for the legs, `u` and `v` give `(x₀ a) (a⁻¹ x₁) = x₀ x₁`. Each handle allows one commutator as a
further factor.

A stock of lists is good if every finite family taken from it that satisfies a counting condition is
a graph of the right kind. Families may repeat lists, as local tests only count darts; that no
repeat occurs is part of the conclusion. The lists *form discs* (`FormsDiscs`) if the nonempty
families in which inner darts pair up and the leg `0` is counted at most once (`ClosesInside`) are
discs. These are connected, as a component without the leg `0` would be such a family too. The list
of all legs forms discs (`formsDiscs_legDarts`).
-/

open Finset Classical
open Fintype (card)

namespace PlaneNet

variable {E H A : Type} {e : ℕ}

/-! ### The darts of a family of lists -/

/-- If all degrees are at most four, there are at most four times as many darts as vertices. -/
theorem card_dartsOf_le {M : H → List (Dart E)} (deg : ∀ h, (M h).length ≤ 4) (m : Multiset H) :
    (dartsOf (m.map M)).card ≤ 4 * m.card := by
  simpa [mul_comm] using! Multiset.sum_le_card_nsmul (m.map (M · |>.length)) 4 (by simp [deg])

/-- A family of nonempty lists that repeats no dart repeats no member. -/
theorem nodup_of_nodup_dartsOf {M : H → List (Dart E)} (ne : ∀ h, M h ≠ []) {m : Multiset H}
    (once : (dartsOf (m.map M)).Nodup) : m.Nodup := by
  refine Multiset.nodup_iff_ne_cons_cons.2 fun s rest twice => ?_
  have mem := List.head_mem (ne s)
  rw [twice, Multiset.map_cons] at once
  obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 once
  exact apart _ mem _ (by simp) mem

/-! ### Lists that form discs -/

variable {k : Multiset (List (Dart (Fin (e + 1) ⊕ A)))}

variable (k) in
/-- The counting condition under which lists are glued to one disc. The edges are the legs `0, …, e`
and inner ones. Of the legs only `0` is counted: when discs are joined along the others
(`VertexModels.Gluing`), nothing is known of those beforehand. -/
@[mk_iff] structure ClosesInside : Prop where
  /-- The two darts of each inner edge occur equally often. -/
  inner : InnerDartsPairUp k
  /-- The inner end of the leg `0` occurs at most once more than the outer end. -/
  leg : excess Dart.flip (dartsOf k) (.inl 0, false) ≤ 1
  /-- The family is not empty. -/
  ne_zero : k ≠ 0

/-- The counting condition holds if the inner darts pair up and the leg `0` is counted once. -/
theorem closesInside_of_eq_one (inner : InnerDartsPairUp k)
    (once : excess Dart.flip (dartsOf k) (.inl 0, false) = 1) : ClosesInside k :=
  ⟨inner, once.le, fun empty => by simp [empty] at once⟩

/-- All graphs that can be glued from the lists `M h` are discs with the legs `0, …, e`: a finite
family of the lists, repeats allowed, that satisfies the counting condition (`ClosesInside`) has no
dart twice and is planar with all legs in their order. For example, let `e = 1`, write `0, 1` for
the inner ends of the legs and `a, a'` for the darts of an inner edge. The lists `[0, a]` and
`[a', 1]` form discs. With the list `[a']` added they do not, as `[0, a]` and `[a']` close up
without the leg `1`. -/
def FormsDiscs (M : H → List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  ∀ m : Multiset H, ClosesInside (m.map M) → IsDisc (m.map M)

/-- **Discs are connected.** Let the lists `M v` form discs. A family `S` of them whose inner darts
pair up, such as a part of a disc that no inner edge leaves, is empty unless it holds the leg
`0`. -/
theorem FormsDiscs.eq_zero {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) {S}
    (members : ∀ l ∈ S, l ∈ Set.range M) (inner : InnerDartsPairUp S)
    (rootless : (.inl 0, false) ∉ dartsOf S) : S = 0 := by
  -- Otherwise it is a disc, which holds all legs.
  have leg : excess Dart.flip (dartsOf S) (.inl 0, false) ≤ 1 := by
    rw [excess_flip, Multiset.count_eq_zero.2 rootless]
    lia
  have : CanLift _ H M (· ∈ Set.range M) := ⟨fun _ => id⟩
  lift S to Multiset H using members
  exact by_contra fun ne => rootless ((h S ⟨inner, leg, ne⟩).leg_mem 0)

/-- Lists that form discs are not empty. -/
theorem FormsDiscs.ne_nil {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) (v) :
    M v ≠ [] := fun empty => by
  simpa [InnerDartsPairUp, empty] using h.eq_zero (S := {M v}) (by simp)

/-- Lists taken from lists that form discs form discs. -/
theorem FormsDiscs.comp {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) {H' : Type} {M'}
    (g : H' → H) (eq : ∀ h, M' h = M (g h)) : FormsDiscs M' := by
  obtain rfl := funext eq
  exact fun m => by simpa using h (m.map g)

/-- The only graph glued from the list of all legs is a single vertex, which is a disc. -/
theorem formsDiscs_legDarts : FormsDiscs fun _ : Unit => legDarts Empty (e + 1) := by
  rintro m ⟨-, once, ne⟩
  -- Each vertex has the leg `0` once, so there is just one vertex.
  have count : excess Dart.flip (dartsOf (m.map fun _ => legDarts Empty (e + 1))) (.inl 0, false) =
      m.card := by
    simp [Multiset.bind, Multiset.join, excess_flip, legDarts, Dart.flip, List.ofFn_succ]
  have some : 0 < m.card := Multiset.card_pos.2 (mt Multiset.map_eq_zero.2 ne)
  have one : m.card = 1 := by lia
  simpa [one] using isDisc_legDarts

end PlaneNet

end

/- Original module Lib.Combinatorics.SurfaceMap.Contraction -/
@[expose] public section

/-!
# Contracting connected parts of a map

This file shows that a connected part of a graph drawn on a surface can be replaced by one vertex
without raising the genus. A *dart* is a half-edge, and its *partner* is the other half of the edge.
A map (a rotation system) has for each vertex the list of its darts in cyclic order,
with no dart twice; its *legs* are the darts whose partner is at no vertex. If the darts have values
in a group, inverse at partners, a list of darts is a word, the product of its values. Genus at most
`γ` (`GenusLE`) is a condition on products of conjugates of the words at the vertices.

If an edge `e` joins two vertices with the lists `l e z` and `x e⁻¹ y`, it may be contracted, which
leaves one vertex with the list `l y x z` (`isMapOfGenus_contract`), and a small loop `e e⁻¹` may be
deleted or put in (`isMapOfGenus_loop`). Absorb one vertex after the other along a spanning tree,
keeping its edges as small loops (`HasConnectedClusters.exists_merged`), and then delete all
loops. So a connected cluster of vertices contracts (`ContractsTo`) to one vertex that lists its
legs in some order (`HasConnectedClusters.exists_contractsTo`). Merging or contracting the parts of
a division into such clusters does not raise the genus (`IsMapOfGenus.contract`). This serves
`Lib.Combinatorics.SurfaceMap.Division`, `Lib.Combinatorics.SurfaceMap.Tour` and
`New.Seed.VertexReduction.Patches`.

Reference: Mullin, On the enumeration of tree-rooted maps, 1967, pp. 175-176 (the planar case);
Bernardi, Chapuy, A bijection for covered maps, arXiv 1001.1592, §2, Prop. 3.1; Lyndon, Schupp,
Combinatorial Group Theory, 1977, II.2.
-/

open Finset

namespace PlaneNet

variable {E V G : Type} [Group G] {M : V → List (Dart E)} {k p : Multiset (List (Dart E))}
  {out l x y z : List (Dart E)} {d : Dart E} {γ : ℕ}

/-! ### Removing one edge -/

theorem mem_dartsOf_cons : d ∈ dartsOf (l ::ₘ k) ↔ d ∈ l ∨ d ∈ dartsOf k := by
  simp [-Multiset.mem_bind]

/-- Two partners do not change the excess. -/
theorem excess_cons_cons_flip {D} : excess Dart.flip (d ::ₘ d.flip ::ₘ D) = excess Dart.flip D := by
  simp [excess_eq_iff, d.flip_flip, Multiset.cons_swap]

/-- Two partners may be added without repetition if and only if their edge is new. -/
theorem nodup_cons_cons_flip {D} :
    (d ::ₘ d.flip ::ₘ D).Nodup ↔ D.Nodup ∧ ∀ a ∈ D, a.1 ≠ d.1 := by
  obtain ⟨e, _ | _⟩ := d <;> simp [Dart.flip] <;> grind

/-- Two neighbours in a list are two more darts. -/
theorem dartsOf_loop {c} :
    dartsOf ((x ++ d :: c :: y) ::ₘ k) = d ::ₘ c ::ₘ dartsOf ((x ++ y) ::ₘ k) := by
  simp [← Multiset.coe_add, ← Multiset.cons_coe]

/-- **Deleting a small loop.** Two partners that stand side by side may be deleted. This keeps maps,
their legs and their genus, and so does putting them back if their edge occurs nowhere else. -/
theorem isMapOfGenus_loop : IsMapOfGenus ((x ++ d :: d.flip :: y) ::ₘ k) out γ ↔
    IsMapOfGenus ((x ++ y) ::ₘ k) out γ ∧ ∀ a ∈ dartsOf ((x ++ y) ::ₘ k), a.1 ≠ d.1 := by
  -- The words have the same values, and there are two more darts.
  have genus : GenusLE ((x ++ d :: d.flip :: y) ::ₘ k) out γ ↔ GenusLE ((x ++ y) ::ₘ k) out γ :=
    forall₄_congr fun G _ f odd => by simp [odd d]
  simp only [isMapOfGenus_iff_nodup, genus, dartsOf_loop, nodup_cons_cons_flip]
  tauto

/-- Contracting an edge removes just its two darts. -/
theorem dartsOf_contract {c} : dartsOf ((l ++ d :: z) ::ₘ (x ++ c :: y) ::ₘ k) =
    d ::ₘ c ::ₘ dartsOf ((l ++ (y ++ x) ++ z) ::ₘ k) := by
  simp [← Multiset.coe_add, ← Multiset.cons_coe, add_assoc, add_comm, add_left_comm]

/-- **Contracting an edge.** The lists `l d z` and `x d⁻¹ y` may be replaced by `l y x z`, and
conversely if the edge of `d` occurs nowhere else. -/
theorem isMapOfGenus_contract : IsMapOfGenus ((l ++ d :: z) ::ₘ (x ++ d.flip :: y) ::ₘ k) out γ ↔
    IsMapOfGenus ((l ++ (y ++ x) ++ z) ::ₘ k) out γ ∧
      ∀ a ∈ dartsOf ((l ++ (y ++ x) ++ z) ::ₘ k), a.1 ≠ d.1 := by
  constructor
  · intro map
    obtain ⟨genus, once, reduced⟩ := isMapOfGenus_iff_nodup.1 map
    rw [dartsOf_contract, nodup_cons_cons_flip] at once
    refine ⟨GenusLE.isMapOfGenus (fun G _ f odd => ?_) once.1 reduced, once.2⟩
    -- Give `d` the value of `y x`. The edge occurs nowhere else, and it is not a leg.
    obtain ⟨g, inverse, edge, same⟩ := exists_semiconj_apply_eq odd d ((y ++ x).map f).prod
    have boundary : out.map g = out.map f :=
      same _ (by simp [← Multiset.mem_coe (l := out), map.eq_filter, d.flip_flip])
    have unchanged (w) (hw : w ∈ [l, x, y, z] ∨ w ∈ k) : w.map g = w.map f :=
      same w (by grind [mem_dartsOf_cons, Multiset.mem_bind, Multiset.mem_coe, Dart.flip])
    -- Then the two words have the value of `l y x z` and the value `1`.
    obtain ⟨value, one⟩ : ((l ++ d :: z).map g).prod = ((l ++ (y ++ x) ++ z).map f).prod ∧
        ((x ++ d.flip :: y).map g).prod = 1 := by
      simp [unchanged, inverse d, edge, mul_assoc]
    have others : (k.map fun w => conjClass (w.map g).prod) =
        k.map fun w => conjClass (w.map f).prod :=
      Multiset.map_congr rfl fun w hw => by rw [unchanged w (.inr hw)]
    simpa only [Multiset.map_cons, Multiset.prod_cons, boundary, value, one, others, conjClass_one,
      one_mul] using genus inverse
  · simp only [isMapOfGenus_iff_nodup, dartsOf_contract, nodup_cons_cons_flip]
    refine fun ⟨⟨genus, once, reduced⟩, absent⟩ => ⟨fun G _ f odd => ?_, ⟨once, absent⟩, reduced⟩
    -- The word `l y x z` arises from `l d z` by inserting `d⁻¹ y x`, a rotation of `x d⁻¹ y`.
    have insert : conjClass ((l ++ (y ++ x) ++ z).map f).prod ≤
        conjClass ((l ++ d :: z).map f).prod * conjClass ((x ++ d.flip :: y).map f).prod := by
      simpa [odd d, conjClass_mul_comm (x.map f).prod, mul_assoc] using conjClass_insert_le
        ((l ++ [d]).map f).prod ((d.flip :: y ++ x).map f).prod (z.map f).prod
    grw [genus odd, Multiset.map_cons, Multiset.prod_cons, insert]
    simp [mul_assoc]

/-- Let a plane map have one vertex, with the list `d l`, and the boundary list `d x`. If no two
partners stand side by side in `l`, then `l = x`: the vertex has no loops. -/
theorem IsMapOfGenus.eq_of_isReduced (map : IsMapOfGenus {d :: l} (d :: x) 0)
    (reduced : FreeGroup.IsReduced l) : l = x := by
  classical
  obtain ⟨genus, once, legs⟩ := isMapOfGenus_iff_nodup.1 map
  -- In the free group, give `d` the value `l⁻¹`. The edge of this leg does not occur again.
  obtain ⟨g, odd, edge, kept⟩ :=
    exists_semiconj_apply_eq (f := (FreeGroup.mk [·])) (fun _ => rfl) d (FreeGroup.mk l)⁻¹
  have vertex : d ∉ l ∧ d.flip ∉ l :=
    ⟨by simp_all, fun mem => map.flip_notMem (.head x) (by simp [mem])⟩
  have rim : d ∉ x ∧ d.flip ∉ x :=
    ⟨(List.nodup_cons.1 map.nodup_boundary).1, fun mem => legs d (.head x) (.tail d mem)⟩
  -- The word at the vertex has the value `1`, and so has its conjugate, the boundary word.
  have one : (FreeGroup.mk l)⁻¹ * FreeGroup.mk x = 1 := by
    simpa [edge, kept l vertex, kept x rim, prod_map_mk, conjClass_le, -FreeGroup.inv_mk] using
      genus odd
  -- The boundary list is reduced too, as it holds no two partners.
  have boundary : FreeGroup.IsReduced x := (isReduced_of_flip_notMem legs).tail
  rw [← reduced.reduce_eq, ← boundary.reduce_eq, FreeGroup.reduce.sound (inv_mul_eq_one.1 one)]

/-! ### Rotating a list -/

/-- A dart of a family lies in the list of some vertex. -/
theorem exists_eq_append_cons (mem : d ∈ dartsOf k) : ∃ x y k', k = (x ++ d :: y) ::ₘ k' := by
  obtain ⟨l, hl, there⟩ := Multiset.mem_bind.1 mem
  obtain ⟨x, y, rfl⟩ := List.append_of_mem there
  exact ⟨x, y, Multiset.exists_cons_of_mem hl⟩

/-- Rotating a list keeps the multiset of darts. -/
theorem dartsOf_rotate : dartsOf ((x ++ y) ::ₘ k) = dartsOf ((y ++ x) ::ₘ k) := by
  simp only [Multiset.cons_bind, ← Multiset.coe_add, add_comm]

/-- Rotating a list keeps maps, their legs and their genus. -/
theorem isMapOfGenus_rotate :
    IsMapOfGenus ((x ++ y) ::ₘ k) out γ ↔ IsMapOfGenus ((y ++ x) ::ₘ k) out γ := by
  simp only [isMapOfGenus_iff, dartsOf_rotate (x := x), GenusLE, Multiset.map_cons, List.map_append,
    List.prod_append, conjClass_mul_comm]

/-! ### Contraction -/

variable (p l) in
/-- The list `l` may *replace* the lists `p`: in any map that contains `p`, putting one vertex with
the list `l` in their place keeps the boundary list and does not raise the genus. -/
def IsReplacedBy : Prop :=
  ∀ k out γ, IsMapOfGenus (p + k) out γ → IsMapOfGenus (l ::ₘ k) out γ

open Classical in
/-- Deleting the loops at a vertex of a map keeps the boundary list and does not raise the genus. -/
theorem IsMapOfGenus.filter_loops (map : IsMapOfGenus (l ::ₘ k) out γ) :
    IsMapOfGenus (l.filter (·.flip ∉ l) ::ₘ k) out γ := by
  -- An edge is a loop at `l` unless it is *open*: one of its darts is missing.
  let Open (d : Dart E) := d ∉ l ∨ d.flip ∉ l
  have closed (d) : Open d → Open d.flip := by grind [d.flip_flip]
  have vertex : l.filter Open = l.filter (·.flip ∉ l) :=
    List.filter_congr (by simp +contextual [Open])
  -- The edges at other vertices and the edges of legs are open, so they are not deleted.
  obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 map.nodup
  have kept {w : List (Dart E)} (all : ∀ d ∈ w, Open d) : w.filter Open = w :=
    List.filter_eq_self.2 (by simpa using all)
  have others : k.map (·.filter Open) = k.map id :=
    k.map_congr rfl fun w hw => kept fun d hd => .inl (apart d · w hw hd)
  have boundary : out.filter Open = out :=
    kept fun d leg => .inr fun mem => map.flip_notMem leg (by simpa using .inl mem)
  simpa only [Multiset.map_cons, vertex, others, boundary, k.map_id] using map.filter closed

section
variable {N : Type} [Fintype V] [DecidableEq N] {a : V → N}

/-- Let the vertex `v` lie in the cluster `a v`, and let the clusters be connected. All vertices of
the cluster `n` can be merged into one, whose list `w` has all their darts. In any map `w` may take
their place without raising the genus (`IsReplacedBy`). -/
theorem HasConnectedClusters.exists_merged (h : HasConnectedClusters M a) (n) :
    let p := (univ.filter (a · = n)).1.map M
    ∃ w, .ofList w = dartsOf p ∧ IsReplacedBy p w := by
  set S := univ.filter (a · = n)
  obtain empty | ⟨r, hr⟩ := S.eq_empty_or_nonempty
  · exact ⟨[], by simp [empty, IsReplacedBy, isMapOfGenus_iff, GenusLE]⟩
  -- Take a maximal part `K` of the cluster that contains `r` and can be merged.
  let Merges (K : Finset V) :=
    K ⊆ S ∧ ∃ w, .ofList w = dartsOf (K.1.map M) ∧ IsReplacedBy (K.1.map M) w
  obtain ⟨K, root, ⟨part, w, darts, merges⟩, maximal⟩ :=
    Finite.exists_le_maximal (p := Merges) (a := {r}) ⟨by simpa, M r, by simp [IsReplacedBy]⟩
  -- It is the whole cluster. Follow a path from `r`: no edge leads from a vertex `u` of `K` to a
  -- vertex `v` of the cluster outside `K`.
  suffices union : ∀ v, a r = a v → v ∈ K by
    obtain rfl : K = S := part.antisymm fun v hv => union v (by grind)
    exact ⟨w, darts, merges⟩
  refine fun v same => (h r v same).rec (root (by simp)) ?_
  intro u v _ ⟨same, joined⟩ (hu : u ∈ K)
  have member : v ∈ S := by simpa [S, same] using part hu
  by_contra hv
  -- Else write `w = l d z` and `M v = x d⁻¹ y`. Contract the edge, and put it back as a loop.
  obtain ⟨d, near, far⟩ := joined
  have mem : d ∈ Multiset.ofList w := by simpa [darts] using ⟨u, hu, near⟩
  obtain ⟨l, z, rfl⟩ := List.append_of_mem mem
  obtain ⟨x, y, eq⟩ := List.append_of_mem far
  have more : Merges (cons v K hv) := by
    refine ⟨cons_subset.2 ⟨member, part⟩, l ++ (y ++ x) ++ d :: d.flip :: z, ?_,
      fun k out γ map => ?_⟩
    · simpa [← darts, eq, add_comm] using dartsOf_loop.trans (dartsOf_contract (k := 0)).symm
    · exact isMapOfGenus_loop.2 (isMapOfGenus_contract.1 (merges _ out γ (by simpa [eq] using map)))
  exact hv (maximal more (subset_cons hv) (mem_cons_self v K))

variable (p out) in
/-- The map `p` *contracts* to the list `out` of its legs: as a part of a larger map it may be
replaced by one vertex with this list, without raising the genus. For example, two vertices with the
lists `x e` and `e⁻¹ y` contract to `x y`. -/
structure ContractsTo : Prop extends toIsCombinatorialMap : IsCombinatorialMap p out where
  /-- One vertex with the list `out` may replace the lists in `p`. -/
  replaces : IsReplacedBy p out

/-- **Contraction.** If no dart is repeated, each connected cluster contracts to some list of its
legs. -/
theorem HasConnectedClusters.exists_contractsTo (h : HasConnectedClusters M a)
    (once : (dartsOf (univ.1.map M)).Nodup) (n) :
    ∃ out, ContractsTo ((univ.filter (a · = n)).1.map M) out := by
  -- Merge all vertices, then delete the loops. The darts on the other edges remain.
  classical
  obtain ⟨w, darts, merges⟩ := h.exists_merged n
  have part : dartsOf ((univ.filter (a · = n)).1.map M) ≤ dartsOf (univ.1.map M) := by
    simpa only [Multiset.bind_map] using! sum_le_sum_of_subset (subset_univ _)
  refine ⟨w.filter (·.flip ∉ w), ⟨Multiset.nodup_of_le part once, ?_⟩,
    fun k out γ map => (merges k out γ map).filter_loops⟩
  -- The legs of the cluster are the darts in `w` whose partner is not in `w`.
  rw [← darts, Multiset.filter_coe]
  exact congrArg _ (List.filter_congr (by simp))

end

/-- **Contraction does not raise the genus.** Let a map of genus at most `γ` consist of parts `P c`,
and let one vertex with the list `o c` replace each part (`h`). Then the lists `o c` form a map of
genus at most `γ` with the same boundary. -/
theorem IsMapOfGenus.contract {C : Type} {S : Multiset C} {P o}
    (h : ∀ c, IsReplacedBy (P c) (o c))
    (map : IsMapOfGenus (S.bind P) out γ) : IsMapOfGenus (S.map o) out γ := by
  -- Replace one part after the other, beside the lists `k` that have been put in already.
  suffices ∀ k, IsMapOfGenus (S.bind P + k) out γ → IsMapOfGenus (S.map o + k) out γ by
    simpa [map] using this 0
  clear map
  induction S using Multiset.induction with
  | empty => exact fun _ => id
  | cons c S ih =>
    intro k map
    have first : IsMapOfGenus (o c ::ₘ (S.bind P + k)) out γ :=
      h c _ out γ (by simpa [add_assoc] using map)
    simpa using ih (o c ::ₘ k) (by simpa using first)

end PlaneNet

end

/- Original module Lib.Combinatorics.SurfaceMap.Run -/
@[expose] public section

/-!
# Nested chords in a word of darts

This file treats words whose letters are *darts* (half-edges of a map, each with a *partner*) and
numbers on the darts that show how such a word cancels; `Lib.Combinatorics.SurfaceMap.Tour` applies
this to the walk round a spanning tree. Read a word from the left and keep a stack, as for brackets:
a dart either opens a *chord*, and its partner goes on the stack, or it is the top of the stack,
closes its chord and is removed. A *state* is a short record of the stack: the name of the present
face between the chords, and the time since it was first entered. A certificate claims for each
chord the states before and after its earlier dart. The word is a *run* (`IsRun`) if the claims fit
together, and they describe the stack in each face (`IsStack`). A run may also skip a part of the
word that is checked elsewhere (`HasEntry`).
-/

open Classical

namespace PlaneNet

variable {E : Type}

/-! ### States and runs

A word whose letters are darts (half-edges) is read from the left. An edge with both darts in the
word is a *chord*: its earlier dart *opens* it and leads to a new face, its later dart *closes* it.
A face is named by the time (the number of darts passed) at which it was first entered. A *state* is
the pair of the present face and its age, the time since then. A certificate `ν` gives a dart that
opens a chord the state before it, and its partner the state after it. For example, with `x'` the
partner of `x`, the states along `a b b' c c' a'` are `(0, 0)`, `(1, 0)`, `(2, 0)`, `(1, 2)`,
`(4, 0)`, `(1, 4)`, `(0, 6)`. So `c` has the state `(1, 2)`, `c'` has `(4, 0)` and `a'` has
`(1, 0)`. -/

/-- The time of a state (face, age): the time at which the face was first entered plus its age. -/
abbrev time (q : ℕ × ℕ) : ℕ := q.1 + q.2

variable (ν : Dart E → ℕ × ℕ)

/-- The states `ν` claim that `d` is the later dart of a chord: its state is the new face that
begins right after its partner. -/
abbrev IsClosing (d : Dart E) : Prop := ν d = (time (ν d.flip) + 1, 0)

/-- `IsRun ν q l r`: the word `l` is a *run*, that is, reading it dart by dart leads from the state
`q` (the present face and its age) to the state `r`, in accordance with the states that the
certificate `ν` gives to the darts and their partners. -/
inductive IsRun : ℕ × ℕ → List (Dart E) → ℕ × ℕ → Prop
  /-- The empty word leaves the state as it is. -/
  | nil {q} : IsRun q [] q
  /-- Jump from the state of the dart to the later state of its partner. This is an opening bracket,
  or it leaves out a part of the word that is checked elsewhere. -/
  | jumps {d l r} : time (ν d) < time (ν d.flip) → IsRun (ν d.flip) l r → IsRun (ν d) (d :: l) r
  /-- A closing bracket is met in the face of its state, which began right after its partner, `n`
  letters ago. It leads back to the face of the partner, which has aged by these letters and the two
  brackets. -/
  | closes {d l r n} : IsClosing ν d → IsRun (ν d.flip + (0, n + 2)) l r →
      IsRun ((ν d).1, n) (d :: l) r

/-- `IsStack ν f s`: the list `s` is the *stack* in the face `f`, that is, it holds the later darts
of the chords that are open, the innermost first. They close one after the other and lead from the
face `f` to the face `0`. For example, after `a b b' c` in the word `a b b' c c' a'` the stack is
`c' a'`, in the face `4` that `c`, the fourth dart, has opened. -/
def IsStack : ℕ → List (Dart E) → Prop
  | f, [] => f = 0
  | f, d :: s => IsClosing ν d ∧ (ν d).1 = f ∧ IsStack (ν d.flip).1 s

/-- The test at a vertex besides the root, for states (face, age of the face) on the darts. The walk
round the tree enters the vertex at a dart `d` of its cyclic list `m = x d y`, the *entry*. Reading
the other darts in cyclic order from `d`, that is `y x`, is a run from the state of the partner of
`d` to a state `p`. The state of `d` is `p`, older by two, one for each dart of the edge. The face
of `p` was first entered no later than the start of this run: the chords opened in it are closed. -/
def HasEntry (m : List (Dart E)) : Prop := ∃ x d y p, m = x ++ d :: y ∧
  IsRun ν (ν d.flip) (y ++ x) p ∧ ν d = p + (0, 2) ∧ p.1 ≤ time (ν d.flip)

/-- The states `ν` and `μ` agree on both darts of each edge that occurs in `D`. -/
def AgreeOn (D : Multiset (Dart E)) (ν μ : Dart E → ℕ × ℕ) : Prop :=
  ∀ a ∈ D, ∀ b, ν (a.1, b) = μ (a.1, b)

variable {ν} {q r r' : ℕ × ℕ} {ν' : Dart E → ℕ × ℕ} {l w s t : List (Dart E)} {d : Dart E} {f : ℕ}

/-- The empty word is a run between equal states only. -/
@[simp] theorem isRun_nil : IsRun ν q [] r ↔ q = r := by grind [cases IsRun, intro IsRun]

/-- Renaming the darts by a function that takes partners to partners keeps runs. -/
theorem isRun_map {E' : Type} {f : Dart E' → Dart E} (comm : f.Semiconj Dart.flip Dart.flip) {l} :
    IsRun ν q (l.map f) r ↔ IsRun (ν ∘ f) q l r := by
  induction l generalizing q <;> grind [cases IsRun, intro IsRun, comm _]

/-- A run reads only the states on the edges of its darts. -/
theorem isRun_congr (same : AgreeOn w ν' ν) : IsRun ν' q w r ↔ IsRun ν q w r := by
  replace same (d) (mem : d ∈ w) : ν' d = ν d ∧ ν' d.flip = ν d.flip := ⟨same d mem _, same d mem _⟩
  induction w generalizing q <;> grind [cases IsRun, intro IsRun]

/-- States `μ` on the edges of `D` can be extended to a further edge by any states `p` and `r`. -/
theorem exists_agreeOn_cons_iff {D} (absent : ∀ a ∈ D, a.1 ≠ d.1) (μ p r) : ∃ μ',
    ∀ ν, AgreeOn (d ::ₘ d.flip ::ₘ D) ν μ' ↔ ν d = p ∧ ν d.flip = r ∧ AgreeOn D ν μ := by
  refine ⟨fun a => if a.1 = d.1 then if a.2 = d.2 then p else r else μ a, fun ν => ?_⟩
  simp +contextual [AgreeOn, Dart.flip, absent, Bool.forall_bool' d.2, and_assoc, -Prod.forall,
    -Bool.forall_bool]

/-- A concatenation of two lists is a run if and only if the first list is a run to some
intermediate state and the second is a run from that state. -/
theorem isRun_append : IsRun ν q (l ++ w) r ↔ ∃ p, IsRun ν q l p ∧ IsRun ν p w r := by
  induction l generalizing q <;> grind [cases IsRun, intro IsRun]

/-- A last dart that closes a chord is met in the face of its state, and leads back to the face of
its partner. -/
theorem isRun_concat_of_isClosing (closes : IsClosing ν d) : IsRun ν q (w ++ [d]) r ↔
    ∃ p, IsRun ν q w p ∧ (ν d).1 = p.1 ∧ r = ν d.flip + (0, p.2 + 2) := by
  rw [isRun_append]
  grind [cases IsRun, intro IsRun]

/-- If the last dart of a run closes no chord, it jumps. -/
theorem IsRun.of_concat (h : IsRun ν q (w ++ [d]) r) (jumps : ¬IsClosing ν d) :
    IsRun ν q w (ν d) ∧ time (ν d) < time (ν d.flip) ∧ r = ν d.flip := by
  grind [isRun_append.1 h, cases IsRun]

namespace IsRun
variable (h : IsRun ν q w r)
include h

/-- Time does not decrease along a run. -/
theorem le : time q ≤ time r := by
  induction h <;> grind [Prod.fst_add, Prod.snd_add]

/-- The states on the edges of a run are no later than its end. -/
theorem time_le (mem : d ∈ w) : time (ν d) ≤ time r ∧ time (ν d.flip) ≤ time r := by
  induction h <;> grind [→ IsRun.le, Prod.fst_add, Prod.snd_add]

/-- A dart of a run closes a chord, or it is met during the run and jumps forwards. -/
theorem isClosing_or_lt (mem : d ∈ w) :
    IsClosing ν d ∨ time q ≤ time (ν d) ∧ time (ν d) < time (ν d.flip) := by
  induction h <;> grind [Prod.fst_add, Prod.snd_add]

/-- A run is determined by its first state: each run from `q` that begins with `w` passes `r`. -/
theorem append_iff : IsRun ν q (w ++ l) r' ↔ IsRun ν r l r' := by
  induction h <;> grind [cases IsRun, intro IsRun]

end IsRun

/-- A list that passes the test `HasEntry` has a dart, its entry, that closes no chord. The time of
its state is at least that of each dart of the list, and larger than that of each partner. -/
theorem HasEntry.exists_latest (h : HasEntry ν l) : ∃ d ∈ l, ¬IsClosing ν d ∧
    ∀ a ∈ l, time (ν a) ≤ time (ν d) ∧ time (ν a.flip) < time (ν d) := by
  obtain ⟨x, d, y, p, rfl, run, exit, -⟩ := h
  -- The entry has a positive age, and it is later than the end `p` of the run along `y x`.
  refine ⟨d, by simp, by simp [exit, Prod.ext_iff], fun a mem => ?_⟩
  have late : time p < time (ν d) := by simp [exit, time]
  obtain rfl | inside : a = d ∨ a ∈ y ++ x := by grind
  · exact ⟨le_rfl, run.le.trans_lt late⟩
  · obtain ⟨own, partner⟩ := run.time_le inside
    lia

/-! ### Stacks -/

/-- Two partners cannot both close a chord, as each would come later than the other. -/
theorem IsClosing.not_flip (h : IsClosing ν d) : ¬IsClosing ν d.flip := by grind [d.flip_flip]

namespace IsStack
variable (h : IsStack ν f s)
include h

/-- The darts on a stack close chords, in faces that are no later than the present one. -/
theorem isClosing_and_le : ∀ d ∈ s, IsClosing ν d ∧ (ν d).1 ≤ f := by
  induction s generalizing f <;> grind [IsStack]

/-- A dart that does not close a chord is not on a stack. -/
theorem notMem (opens : ¬IsClosing ν d) : d ∉ s := fun mem => opens (h.isClosing_and_le d mem).1

/-- Two stacks in the same face are equal if darts with the same face are equal: both begin with a
dart of this face, which leads to the next. -/
theorem eq_of_face_injective (h' : IsStack ν f t)
    (same : ∀ a ∈ s, ∀ b ∈ t, (ν a).1 = (ν b).1 → a = b) : s = t := by
  induction s generalizing f t <;> cases t <;> grind [IsStack]

end IsStack

/-- Open `n` chords one after the other from the state `(0, 0)`, in the order `i = n - 1, …, 0`: the
earlier dart of the chord `i` has the state (face, age) `(n - 1 - i, 0)`. Then the list of their
later darts `a i` is the stack in the face `n`. -/
theorem isStack_ofFn {n : ℕ} {a : Fin n → Dart E}
    (states : ∀ i, IsClosing ν (a i) ∧ ν (a i).flip = (n - i.succ, 0)) : IsStack ν n (.ofFn a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨closing, partner⟩ := states 0
    have rest : IsStack ν n (.ofFn fun i => a i.succ) := ih fun i => by simpa using states i.succ
    rw [List.ofFn_succ]
    exact ⟨closing, by simp [show ν (a 0) = _ from closing, partner], by simpa [partner] using rest⟩

end PlaneNet

end

/- Original module Lib.Combinatorics.SurfaceMap.Tour -/
@[expose] public section

/-!
# Certificates for the walk round a plane map

This file carries the certificates of `Lib.Combinatorics.SurfaceMap.Run` from one word to a *disc*,
a plane map with the legs `0, …, e` (`IsDisc`). An edge has two *darts* (half-edges), each the
*partner* of the other, and a vertex is the cyclic list of its darts. Write the list of one vertex,
the *root*, as `w t`, at first with `t` empty, and let `k` be the multiset of the other lists. Take
the map apart at the last dart `d` of `w`. If its partner lies in a list of `k`, *contract* the
edge: the other darts of that list take the place of `d`. If its partner is the first dart of `t`,
delete this small loop. Else move `d` to `t`. A connected disc ends as one vertex, whose list is
that of the legs.

Read backwards, this is the walk round the spanning tree of the contracted edges, and `t` is the
stack of the chords that are open after `w`; the legs are the first stack. States on the darts
are *certified* (`IsCertified`) if `w` is a run between these stacks that skips the subtrees, and
each list of `k` passes a test (`HasEntry`). Each of the three steps carries certified states over
in both directions (`isCertified_closes`, `isCertified_opens`, `isCertified_enters`). So lists with
certified states form a disc (`IsCertified.isDisc_and_notMem`), and a connected disc whose root
has a list that begins with the leg `0` has exactly one certificate
(`IsMapOfGenus.hasUniqueCertificate`). These are used in
`New.Seed.PlaneGraphs.PlanarityCertificate`.

Reference: Mullin, On the enumeration of tree-rooted maps, 1967 (the walk round a tree).
-/

open Classical

namespace PlaneNet

/-! ### Certified states -/

variable {E : Type} {e : ℕ} {ν : Dart (Fin (e + 1) ⊕ E) → ℕ × ℕ} {a d : Dart (Fin (e + 1) ⊕ E)}
  {w x y : List (Dart (Fin (e + 1) ⊕ E))} {k : Multiset (List (Dart (Fin (e + 1) ⊕ E)))}
  {p r : ℕ × ℕ} {t : List (Dart (Fin (e + 1) ⊕ E))}

/-- The states of all darts that a certificate `c` for the darts of inner edges claims. A state is a
face and its age, the time since it was entered. The legs `0, …, e` need no certificate. They are
chords that have been opened one after the other before the walk round the tree, in the order
`e, …, 0`: the outer end `(i, true)` is met in the face `e - i` and leads to the new face
`e - i + 1`, which is the state of the inner end `(i, false)`. -/
def certifiedState (c : Dart E → ℕ × ℕ) : Dart (Fin (e + 1) ⊕ E) → ℕ × ℕ
  | (.inl i, b) => (if b then e - i else e - i + 1, 0)
  | (.inr a, b) => c (a, b)

variable (ν) in
/-- The states `ν` on the legs are the fixed ones, which all certificates give
(`certifiedState`). -/
abbrev HasLegStates : Prop := ∀ i b, ν (.inl i, b) = certifiedState (E := E) 0 (.inl i, b)

/-- The walk starts in the face `e + 1` with the legs on the stack. -/
theorem HasLegStates.isStack (legs : HasLegStates ν) : IsStack ν (e + 1) (legDarts E (e + 1)) :=
  isStack_ofFn fun i => by simp [IsClosing, legs i, certifiedState, Dart.flip]

@[simp] theorem excess_legDarts_inr (a b) :
    excess Dart.flip (.ofList (legDarts E (e + 1))) (.inr a, b) = 0 := by
  simp [excess_flip, legDarts, Dart.flip, -List.ofFn_succ]

variable (ν w k r t) in
/-- The states `ν` pass all tests for the lists `w t` of the root and `k` of the other vertices, up
to the end of `w`, where the walk has the state `r` and the stack `t`. -/
@[mk_iff] structure IsCertified : Prop where
  /-- The legs have their fixed states. -/
  legs : HasLegStates ν
  /-- Reading `w` leads from the first state to `r`; darts on the tree jump over their subtrees. -/
  run : IsRun ν (e + 1, 0) w r
  /-- The list `t` is the stack at the end of `w`. -/
  last : IsStack ν r.1 t
  /-- Each other vertex justifies the jump over it. -/
  entered : ∀ m ∈ k, HasEntry ν m
  /-- The two darts of an inner edge occur equally often. -/
  pair : InnerDartsPairUp ((w ++ t) ::ₘ k)

namespace IsCertified
section
variable (h : IsCertified ν w k r t)
include h

/-- Where the partner of a dart `a` of the lists lies, if it does not close a chord: `a` is a leg,
which has no partner, or the partner lies in `w` or in a list of `k`, and not on the stack. -/
theorem leg_or_flip_mem (mem : a ∈ dartsOf ((w ++ t) ::ₘ k)) (partner : ¬IsClosing ν a.flip) :
    a ∈ legDarts E (e + 1) ∨ a.flip ∈ w ∨ a.flip ∈ dartsOf k := by
  -- The partner of `a` closes no chord, so it is neither on the first stack nor on the last.
  obtain ⟨i | a, b⟩ := a
  · -- On a leg, this makes `a` the inner end.
    cases b
    · exact .inl (List.mem_ofFn.2 ⟨i, rfl⟩)
    · exact absurd (List.mem_ofFn.2 ⟨i, rfl⟩) (h.legs.isStack.notMem partner)
  · -- On an inner edge, the partner occurs as often as `a`, so it lies in `w`, in `t` or in `k`.
    rw [← Multiset.count_pos, ← excess_flip_eq_zero.1 (h.pair a b), Multiset.count_pos] at mem
    exact .inr (by simpa [h.last.notMem partner, -Multiset.mem_bind] using mem)

/-- The lists in `k` lie in subtrees that hang on `w`. So there is a dart `d` of `w`, the one that
leads to the last subtree, such that the time of the state of its partner is at least that of each
dart `a` in `k` and larger than that of the partner of `a`. -/
theorem exists_mem_time_le (ne : k ≠ 0) : ∃ d ∈ w, ∀ a ∈ dartsOf k,
    time (ν a) ≤ time (ν d.flip) ∧ time (ν a.flip) < time (ν d.flip) := by
  -- Take the latest entry `d` of a list in `k`.
  choose! entry mem own late using fun m hm => (h.entered m hm).exists_latest
  obtain ⟨m, hm, latest⟩ := k.exists_max_image (time <| ν <| entry ·) ne
  set d := entry m
  have earlier : ∀ a ∈ dartsOf k, time (ν a) ≤ time (ν d) ∧ time (ν a.flip) < time (ν d) := by
    intro a ha
    obtain ⟨l, hl, there⟩ := Multiset.mem_bind.1 ha
    grw [← latest l hl]
    exact late l hl a there
  -- So the partner of `d` does not lie in `k`. As the edge is no chord, it lies in `w`.
  have near : d ∈ dartsOf k := Multiset.mem_bind.2 ⟨m, hm, mem m hm⟩
  obtain leg | root | far := h.leg_or_flip_mem (mem_dartsOf_cons.2 (.inr near))
    (by grind [earlier d near, d.flip_flip])
  · exact absurd leg (h.legs.isStack.notMem (own m hm))
  · exact ⟨d.flip, root, by rwa [d.flip_flip]⟩
  · simpa [d.flip_flip] using earlier _ far

/-- Both states on an edge that occurs, in `w`, on the stack or in a subtree, have a time at most
that of the state `r` at the end of `w`. -/
theorem time_le (mem : a ∈ dartsOf ((w ++ t) ::ₘ k)) : ∀ b, time (ν (a.1, b)) ≤ time r := by
  suffices time (ν a) ≤ time r ∧ time (ν a.flip) ≤ time r from (Bool.forall_bool' a.2).2 this
  obtain (mem | mem) | mem : (a ∈ w ∨ a ∈ t) ∨ a ∈ dartsOf k := by
    simpa [-Multiset.mem_bind] using mem
  · -- In `w`, this holds for every run.
    exact h.run.time_le mem
  · -- On the stack, the face of `a` is entered after its partner and no later than `r.1`.
    obtain ⟨closing : ν a = (time (ν a.flip) + 1, 0), face : (ν a).1 ≤ r.1⟩ :=
      h.last.isClosing_and_le a mem
    grind
  · -- In `k`, both states come no later than the partner of some dart `c` of `w`.
    obtain ⟨c, root, later⟩ := h.exists_mem_time_le fun eq => by simp [eq] at mem
    grw [← (h.run.time_le root).2]
    exact (later a mem).imp_right le_of_lt

/-- If the partner of `d` has a state later than the state `r` at the end of `w`, the edge of `d`
does not occur in the lists. -/
theorem edge_ne_of_time_lt (late : time r < time (ν d.flip)) :
    ∀ a ∈ dartsOf ((w ++ t) ::ₘ k), a.1 ≠ d.1 :=
  fun _ mem edge => late.not_ge (by simpa only [edge] using! h.time_le mem !d.2)

end

/-- Let the word be `w x`, and let `w` lead to the state `p`. Faces are named by the times at which
they are entered. If the last face `r.1` is entered after the time of `p`, the stack is not empty,
and the partner of its first dart lies in `x` or in `k`. -/
theorem exists_eq_cons_of_time_lt (h : IsCertified ν (w ++ x) k r t) (run : IsRun ν (e + 1, 0) w p)
    (late : time p < r.1) : ∃ a s, t = a :: s ∧ a.flip ∈ dartsOf (x ::ₘ k) := by
  obtain _ | ⟨a, s⟩ := t
  · cases late.trans_eq h.last
  -- The top `a` has the last face. So it is later than the legs and the edges of `w`.
  obtain ⟨closing, face, -⟩ := h.last
  have inner : a ∉ legDarts E (e + 1) := fun leg => late.not_ge <|
    calc r.1 = (ν a).1 := face.symm
      _ ≤ e + 1 := (h.legs.isStack.isClosing_and_le a leg).2
      _ ≤ _ := run.le
  have root : a.flip ∉ w := fun mem => late.not_ge <|
    calc r.1 ≤ time (ν a.flip.flip) := by simp [← face, a.flip_flip]
      _ ≤ _ := (run.time_le mem).2
  have far := h.leg_or_flip_mem (a := a) (by simp) closing.not_flip
  exact ⟨a, s, rfl, by simpa [inner, root, -Multiset.mem_bind] using far⟩

variable (h : IsCertified ν (w ++ [d]) k r t)
include h

/-- If the last dart `d` of the word opens a chord, that is, its partner closes one, then this
partner is on top of the stack. -/
theorem exists_stack_eq_cons (opens : IsClosing ν d.flip) : ∃ s, t = d.flip :: s := by
  obtain ⟨run, -, rfl⟩ := h.run.of_concat (·.not_flip opens)
  have new : time (ν d) < (ν d.flip).1 := by grind [d.flip_flip]
  obtain ⟨b, s, rfl, far⟩ := h.exists_eq_cons_of_time_lt run new
  obtain rfl | far : b.flip = d ∨ b.flip ∈ dartsOf k := by simpa [-Multiset.mem_bind] using far
  · exact ⟨s, by rw [b.flip_flip]⟩
  -- The top `b` has the last state, while the partners of darts in subtrees are earlier.
  have last : ν b.flip.flip = ν d.flip := by grind [h.last, IsStack, b.flip_flip]
  obtain ⟨c, root, later⟩ := h.exists_mem_time_le fun eq => by simp [eq] at far
  exact absurd ((later _ far).2.trans_le (h.run.time_le root).2) (by simp [last])

/-- If the edge of the last dart is no chord, it leads to another vertex. -/
theorem flip_mem_dartsOf (jumps : ¬IsClosing ν d) (skips : ¬IsClosing ν d.flip) :
    d.flip ∈ dartsOf k := by
  obtain leg | near | far := h.leg_or_flip_mem (a := d) (by simp) skips
  · exact absurd leg (h.legs.isStack.notMem jumps)
  · -- Two partners in a run cannot both jump forwards.
    grind [h.run.isClosing_or_lt near, h.run.of_concat jumps, d.flip_flip]
  · exact far

end IsCertified

/-! ### The steps -/

/-- States are certified for the empty word if and only if there is no vertex besides the root, the
stack holds the legs, `r` is the first state, and the legs have their fixed states. -/
theorem isCertified_nil : IsCertified ν [] k r t ↔
    k = 0 ∧ t = legDarts E (e + 1) ∧ r = (e + 1, 0) ∧ HasLegStates ν := by
  refine ⟨fun h => ?_, ?_⟩
  · -- No dart is there to jump over a vertex, or to be the partner of a dart on the stack.
    obtain rfl : k = 0 := by_contra fun ne => by simpa using h.exists_mem_time_le ne
    obtain rfl := isRun_nil.1 h.run
    have legs : t ⊆ legDarts E (e + 1) := fun a mem => by
      simpa using h.leg_or_flip_mem (a := a) (by simpa) (h.last.isClosing_and_le a mem).1.not_flip
    -- So both stacks consist of legs, and the leg `i` is the only one with the face `e - i + 1`.
    have faces : ∀ a ∈ legDarts E (e + 1), ∀ b ∈ legDarts E (e + 1), (ν a).1 = (ν b).1 → a = b := by
      simp only [legDarts, List.forall_mem_ofFn_iff, h.legs _, certifiedState]
      grind
    exact ⟨rfl, h.last.eq_of_face_injective h.legs.isStack fun a mem => faces a (legs mem), rfl,
      h.legs⟩
  · rintro ⟨rfl, rfl, rfl, legs⟩
    exact ⟨legs, .nil, legs.isStack, by simp, by simp [InnerDartsPairUp]⟩

/-- **Closing a chord.** States are certified up to a last dart `d` that closes a chord if and only
if they are certified before it, with `d` on top of the stack, and `r` is the state after this step.
-/
theorem isCertified_closes : IsCertified ν (w ++ [d]) k r t ∧ IsClosing ν d ↔
    ∃ p, IsCertified ν w k p (d :: t) ∧ r = ν d.flip + (0, p.2 + 2) := by
  simp only [isCertified_iff, IsStack, ← w.append_cons]
  constructor
  · rintro ⟨⟨legs, whole, last, others⟩, closes⟩
    obtain ⟨p, run, face, rfl⟩ := (isRun_concat_of_isClosing closes).1 whole
    exact ⟨p, ⟨legs, run, ⟨closes, face, last⟩, others⟩, rfl⟩
  · rintro ⟨p, ⟨legs, run, ⟨closes, face, last⟩, others⟩, rfl⟩
    exact ⟨⟨legs, (isRun_concat_of_isClosing closes).2 ⟨p, run, face, rfl⟩, last, others⟩, closes⟩

/-- **Opening a chord.** Let the partner of the last dart `d` be on top of the stack. States are
certified if and only if they are so without these two darts, up to the state of `d`, and both `r`
and the state of the partner are the new face that `d` leads to. -/
theorem isCertified_opens : IsCertified ν (w ++ [d]) k r (d.flip :: t) ↔
    IsCertified ν w k (ν d) t ∧ ν d.flip = (time (ν d) + 1, 0) ∧ r = ν d.flip := by
  -- The loop does not change the counts.
  simp only [isCertified_iff, IsStack, ← w.append_cons, InnerDartsPairUp, dartsOf_loop,
    excess_cons_cons_flip, IsClosing, d.flip_flip]
  constructor
  · rintro ⟨legs, whole, ⟨new, -, last⟩, others⟩
    obtain ⟨run, -, rfl⟩ := whole.of_concat (by grind)
    exact ⟨⟨legs, run, last, others⟩, new, rfl⟩
  · rintro ⟨⟨legs, run, last, others⟩, new, rfl⟩
    exact ⟨legs, run.append_iff.2 (.jumps (by simp [new, time]) .nil), ⟨new, rfl, last⟩, others⟩

/-- **Entering a vertex.** Let the partner of the last dart `d` lie in another list `x d⁻¹ y`.
States are certified, with no chord on this edge, if and only if the following holds. They are
certified after the edge is contracted, up to some state `p` whose face is entered before `d` is
met. The word `w` leads to the state of `d`. Both `r` and the state of the partner are `p`, older by
two. -/
theorem isCertified_enters : IsCertified ν (w ++ [d]) ((x ++ d.flip :: y) ::ₘ k) r t ∧
    ¬IsClosing ν d ∧ ¬IsClosing ν d.flip ↔ ∃ p, IsCertified ν (w ++ (y ++ x)) k p t ∧
      IsRun ν (e + 1, 0) w (ν d) ∧ ν d.flip = p + (0, 2) ∧ p.1 ≤ time (ν d) ∧ r = ν d.flip := by
  have pairs : InnerDartsPairUp ((w ++ [d] ++ t) ::ₘ (x ++ d.flip :: y) ::ₘ k) ↔
      InnerDartsPairUp ((w ++ (y ++ x) ++ t) ::ₘ k) := by
    simp only [InnerDartsPairUp, ← w.append_cons, dartsOf_contract, excess_cons_cons_flip]
  constructor
  · rintro ⟨h, jumps, skips⟩
    obtain ⟨run, early, rfl⟩ := h.run.of_concat jumps
    obtain ⟨⟨x', c, y', p, eq, inside, exit, old⟩, entered⟩ := Multiset.forall_mem_cons.1 h.entered
    -- The darts besides the entry `c` close chords or come before their partners. So `c` is `d⁻¹`.
    have other : d.flip ∉ y' ++ x' := fun mem => by grind [inside.isClosing_or_lt mem, d.flip_flip]
    rw [List.mem_append, not_or] at other
    obtain ⟨rfl, rfl, rfl⟩ := (List.append_cons_inj_of_notMem other.2 other.1).1 eq.symm
    rw [d.flip_flip] at inside old
    have last : IsStack ν p.1 t := by simpa [exit] using h.last
    exact ⟨p, ⟨h.legs, run.append_iff.2 inside, last, entered, pairs.1 h.pair⟩, run, exit, old, rfl⟩
  · rintro ⟨p, h, run, exit, old, rfl⟩
    have inside : IsRun ν (ν d) (y ++ x) p := run.append_iff.1 h.run
    have entry : HasEntry ν (x ++ d.flip :: y) := ⟨x, _, y, p, rfl, by simp [d.flip_flip, *]⟩
    -- The partner is at least two units of time later than `d`, so neither dart closes a chord.
    have late : time (ν d) + 2 ≤ time (ν d.flip) := by
      simpa [exit, time, ← add_assoc] using inside.le
    exact ⟨⟨h.legs, run.append_iff.2 (.jumps (by lia) .nil), by simpa [exit] using h.last,
      Multiset.forall_mem_cons.2 ⟨entry, h.entered⟩, pairs.2 h.pair⟩, by grind [d.flip_flip]⟩

/-! ### Soundness -/

/-- **Certified states prove planarity.** Lists with certified states form a disc, and no chord on
the stack was opened in a list of `k`. -/
theorem IsCertified.isDisc_and_notMem (h : IsCertified ν w k r t) :
    IsDisc ((w ++ t) ::ₘ k) ∧ ∀ a ∈ t, a.flip ∉ dartsOf k := by
  induction k using Multiset.strongInductionOn generalizing w r t with | _ k fewer
  induction w using List.reverseRecOn generalizing r t with
  | nil =>
    obtain ⟨rfl, rfl, -⟩ := isCertified_nil.1 h
    exact ⟨isDisc_legDarts, by simp⟩
  | append_singleton w d ih => ?_
  rw [← List.append_cons]
  by_cases closes : IsClosing ν d
  · -- Put `d` on the stack. The lists stay as they are.
    obtain ⟨p, before, -⟩ := isCertified_closes.1 ⟨h, closes⟩
    exact (ih before).imp_right fun apart a mem => apart a (.tail _ mem)
  obtain ⟨run, early, -⟩ := h.run.of_concat closes
  by_cases opens : IsClosing ν d.flip
  · -- Delete the loop. Its edge is later than the rest, so it occurs nowhere else.
    obtain ⟨s, rfl⟩ := h.exists_stack_eq_cons opens
    obtain ⟨before, -⟩ := isCertified_opens.1 h
    obtain ⟨planar, apart⟩ := ih before
    have absent := before.edge_ne_of_time_lt early
    exact ⟨isMapOfGenus_loop.2 ⟨planar, absent⟩, List.forall_mem_cons.2
      ⟨fun far => absent _ (mem_dartsOf_cons.2 (.inr far)) rfl, apart⟩⟩
  -- Contract the edge, which is later than the rest too.
  obtain ⟨x, y, k, rfl⟩ := exists_eq_append_cons (h.flip_mem_dartsOf closes opens)
  obtain ⟨p, before, -, exit, old, -⟩ := isCertified_enters.1 ⟨h, closes, opens⟩
  obtain ⟨planar, apart⟩ := fewer k (k.lt_cons_self _) before
  have absent := before.edge_ne_of_time_lt (d := d) (by simp [exit, time])
  refine ⟨isMapOfGenus_contract.2 ⟨planar, absent⟩, fun a mem => ?_⟩
  -- The chords on the stack were opened before the face of `p`, so before the run along `y x`.
  obtain ⟨closing, face⟩ := before.last.isClosing_and_le a mem
  have opened : time (ν a.flip) < time (ν d) := by grind
  have outside : a.flip ∉ y ++ x := fun far => opened.not_ge
    (((run.append_iff.1 before.run).isClosing_or_lt far).resolve_left closing.not_flip).1
  grind [apart a mem, mem_dartsOf_cons]

/-! ### A disc has exactly one certificate -/

/-- If the partner of the last dart lies at another vertex, their edge is no chord. -/
theorem IsCertified.not_isClosing (h : IsCertified ν (w ++ [d]) k r t)
    (far : d.flip ∈ dartsOf k) : ¬IsClosing ν d ∧ ¬IsClosing ν d.flip := by
  refine ⟨fun closes => ?_, fun opens => ?_⟩
  · obtain ⟨p, before, -⟩ := isCertified_closes.1 ⟨h, closes⟩
    exact before.isDisc_and_notMem.2 d (.head _) far
  · obtain ⟨s, rfl⟩ := h.exists_stack_eq_cons opens
    -- The partner would occur twice in a disc.
    obtain ⟨m, hm, there⟩ := Multiset.mem_bind.1 far
    exact (nodup_dartsOf_cons.1 h.isDisc_and_notMem.1.nodup).2.2 _ (by simp) m hm there

variable (w k t) in
/-- The lists `w t` and `k` have exactly one certificate `μ` up to the end of `w`: states are
certified if and only if they agree with `μ` on all edges that occur. The walk ends in the
state `p`, after one unit of time for each leg and for each dart of `w` and `k`. -/
def HasUniqueCertificate : Prop :=
  ∃ μ p, time p = (dartsOf (w ::ₘ k)).card + e + 1 ∧
    ∀ ν r, IsCertified ν w k r t ↔ r = p ∧ AgreeOn (dartsOf ((w ++ t) ::ₘ k)) ν μ

namespace HasUniqueCertificate

/-- The list of the legs has exactly one certificate before the walk, as the states on the legs are
fixed. -/
theorem nil : HasUniqueCertificate [] 0 (legDarts E (e + 1)) :=
  ⟨certifiedState 0, (e + 1, 0), by simp, by
    simp [isCertified_nil, AgreeOn, legDarts, HasLegStates, -List.ofFn_succ]⟩

/-- A unique certificate extends over a dart `d` that leaves the stack, if its partner is neither at
another vertex nor next on the stack. -/
theorem concat_of_closes (h : HasUniqueCertificate w k (d :: t)) (near : d.flip ∉ dartsOf k)
    (top : ¬∃ s, t = d.flip :: s) : HasUniqueCertificate (w ++ [d]) k t := by
  -- The states on the edge of `d` are known. The walk goes on from `p` to `p'`.
  obtain ⟨μ, p, size, unique⟩ := h
  obtain ⟨closing, face, -⟩ := ((unique μ p).2 (by simp [AgreeOn])).last
  let p' := μ d.flip + (0, p.2 + 2)
  have tick : time p' = time p + 1 := by grind [Prod.fst_add, Prod.snd_add]
  refine ⟨μ, p', by simp +arith [tick, size], fun ν r => ?_⟩
  -- The dart neither opens a chord nor jumps over a subtree.
  have closes (h : IsCertified ν (w ++ [d]) k r t) : IsClosing ν d :=
    by_contra fun jumps => near (h.flip_mem_dartsOf jumps (mt h.exists_stack_eq_cons top))
  rw [← List.append_cons]
  calc IsCertified ν (w ++ [d]) k r t
    _ ↔ ∃ p, IsCertified ν w k p (d :: t) ∧ r = ν d.flip + (0, p.2 + 2) := by
        rw [← isCertified_closes, and_iff_left_of_imp closes]
    _ ↔ r = ν d.flip + (0, p.2 + 2) ∧ AgreeOn (dartsOf ((w ++ d :: t) ::ₘ k)) ν μ := by
        simp only [unique, and_assoc, exists_eq_left, and_comm]
    _ ↔ _ := and_congr_left fun same => by rw [show ν d.flip = μ d.flip from same d (by simp) _]

/-- A unique certificate extends over a dart `d` of a further edge that puts its partner on the
stack. -/
theorem concat_of_opens (h : HasUniqueCertificate w k t)
    (absent : ∀ a ∈ dartsOf ((w ++ t) ::ₘ k), a.1 ≠ d.1) :
    HasUniqueCertificate (w ++ [d]) k (d.flip :: t) := by
  -- The edge gets the state `p` at the end of `w` and a new face.
  obtain ⟨μ, p, size, unique⟩ := h
  obtain ⟨μ', agree⟩ := exists_agreeOn_cons_iff absent μ p (time p + 1, 0)
  refine ⟨μ', (time p + 1, 0), by simp +arith [size], fun ν r => ?_⟩
  rw [← List.append_cons, dartsOf_loop, agree]
  -- Without the two darts, uniqueness fixes `ν d = p`, and with it the new face.
  calc
    _ ↔ (ν d = p ∧ AgreeOn _ ν μ) ∧ ν d.flip = (time (ν d) + 1, 0) ∧ r = ν d.flip := by
        rw [isCertified_opens, unique]
    _ ↔ _ := by grind

/-- Let the word `w y x` have a unique certificate, and let `d` be a dart of a new edge. Take `y x`
out as a vertex with the list `x d⁻¹ y`, and put `d` in its place. There is still a unique
certificate, if no dart on the stack has its partner at a vertex besides the root. -/
theorem concat_of_enters (h : HasUniqueCertificate (w ++ (y ++ x)) k t)
    (absent : ∀ a ∈ dartsOf ((w ++ (y ++ x) ++ t) ::ₘ k), a.1 ≠ d.1)
    (fresh : ∀ a ∈ t, a.flip ∉ dartsOf ((x ++ d.flip :: y) ::ₘ k)) :
    HasUniqueCertificate (w ++ [d]) ((x ++ d.flip :: y) ::ₘ k) t := by
  -- The edge gets the state `o` at the end of `w`, and the last state `p` two units of time later.
  obtain ⟨μ, p, size, unique⟩ := h
  have certified := (unique μ p).2 (by simp [AgreeOn])
  obtain ⟨o, run, -⟩ := isRun_append.1 certified.run
  -- The face of `p` is old enough, as the chord on top of the stack was not opened in `y x` or `k`.
  have old : p.1 ≤ time o := not_lt.1 fun late => by
    obtain ⟨a, s, rfl, far⟩ := certified.exists_eq_cons_of_time_lt run late
    grind [fresh a, mem_dartsOf_cons]
  have tick : time (p + (0, 2)) = time p + 2 := (add_assoc ..).symm
  obtain ⟨μ', agree⟩ := exists_agreeOn_cons_iff absent μ o (p + (0, 2))
  refine ⟨μ', p + (0, 2), by simp +arith [tick, size], fun ν r => ?_⟩
  rw [← List.append_cons, dartsOf_contract, agree]
  set D := dartsOf ((w ++ (y ++ x) ++ t) ::ₘ k)
  show _ ↔ r = p + (0, 2) ∧ ν d = o ∧ ν d.flip = p + (0, 2) ∧ AgreeOn D ν μ
  -- States that agree with `μ` lead along `w` to `o`, and to no other state.
  have reaches (same : AgreeOn D ν μ) : IsRun ν (e + 1, 0) w (ν d) ↔ o = ν d := by
    rw [isRun_congr fun a (mem : a ∈ w) => same a (by simp [D, mem]), ← w.append_nil,
      run.append_iff, isRun_nil]
  constructor
  · -- Certified states enter the list along `d`. So they are certified with `y x` in place of `d`.
    intro h
    obtain ⟨p', before, start, exit, -, rfl⟩ := isCertified_enters.1 ⟨h, h.not_isClosing (by simp)⟩
    obtain ⟨rfl, same⟩ : p' = p ∧ AgreeOn D ν μ := (unique ..).1 before
    exact ⟨exit, ((reaches same).1 start).symm, exit, same⟩
  · -- Conversely, the states of `μ` and the two new ones pass the test at the new vertex, by `old`.
    rintro ⟨rfl, rfl, exit, same⟩
    have before : IsCertified ν (w ++ (y ++ x)) k p t := (unique ..).2 ⟨rfl, same⟩
    exact (isCertified_enters.2 ⟨p, before, (reaches same).2 rfl, exit, old, exit.symm⟩).1

/-- A unique certificate has small numbers. There are states (face, age) `c` for the inner darts,
with face plus age (`time`) at most the number of legs and of darts in `w` and `k`, and a last state
`p`, such that the certified states are those that agree with `c` on the edges of the lists. -/
theorem exists_time_le (h : HasUniqueCertificate w k t) :
    ∃ c p, (∀ d, time (c d) ≤ (dartsOf (w ::ₘ k)).card + e + 1) ∧ ∀ ν r, IsCertified ν w k r t ↔
      r = p ∧ AgreeOn (dartsOf ((w ++ t) ::ₘ k)) ν (certifiedState c) := by
  -- On the edges that occur the states are no later than the end `p`. Reset the later ones.
  obtain ⟨μ, p, size, unique⟩ := h
  have certified := (unique μ p).2 (by simp [AgreeOn])
  let c := fun (a, b) => if time (μ (.inr a, b)) ≤ time p then μ (.inr a, b) else (0, 0)
  have small (d) : time (c d) ≤ time p := by grind
  have kept : AgreeOn (dartsOf ((w ++ t) ::ₘ k)) (certifiedState c) μ := by
    rintro ⟨i | a, _⟩ mem b
    · exact (certified.legs i b).symm
    · exact ite_eq_left (certified.time_le mem b)
  refine ⟨c, p, size ▸ small, fun ν r => (unique ν r).trans (and_congr_right' ?_)⟩
  exact forall₂_congr fun a mem => by simp only [kept a mem]

end HasUniqueCertificate

/-- **A connected disc has exactly one certificate.** Let the list of the root be the leg `0`, then
`w` and `t`. Let no partners stand side by side in `t`, and let no edge join `t` to another vertex.
Let the inner darts pair up in no nonempty part of the other vertices. -/
theorem IsMapOfGenus.hasUniqueCertificate (planar : IsDisc (((.inl 0, false) :: w ++ t) ::ₘ k))
    (reduced : FreeGroup.IsReduced t) (fresh : ∀ a ∈ t, a.flip ∉ dartsOf k)
    (connected : ∀ S ≤ k, InnerDartsPairUp S → S = 0) :
    HasUniqueCertificate ((.inl 0, false) :: w) k t := by
  induction k using Multiset.strongInductionOn generalizing w t with | _ k fewer
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    -- No edge joins `t` to `k`, so `k` pairs up by itself. So there is one vertex, and it has no
    -- loops.
    obtain rfl : k = 0 := connected k le_rfl fun a b => by
      have total := congrFun planar.genusLE.excess_eq (.inr a, b)
      rw [excess_legDarts_inr, excess_flip] at total
      simp only [excess_flip, Multiset.cons_bind, Multiset.count_add, Multiset.coe_count] at total ⊢
      grind [fresh (.inr a, b), fresh (.inr a, !b), Dart.flip, Multiset.count_eq_zero,
        List.count_eq_zero]
    have legs : (.inl 0, false) :: t = legDarts E (e + 1) := by
      simp only [IsDisc, legDarts, List.ofFn_succ] at planar ⊢
      rw [planar.eq_of_isReduced (l := t) reduced]
    have start : HasUniqueCertificate [] 0 ((.inl 0, false) :: t) := legs ▸ .nil
    -- The leg `0` leaves the stack first. Its outer end does not occur.
    exact start.concat_of_closes (by simp) fun ⟨s, eq⟩ =>
      planar.flip_notMem (a := (.inl 0, false)) (by simp [legDarts]) (by simp [eq])
  | append_singleton w d ih => ?_
  rw [← List.cons_append, ← List.append_cons] at planar
  by_cases far : d.flip ∈ dartsOf k
  · -- Contract the edge.
    obtain ⟨x, y, k, rfl⟩ := exists_eq_append_cons far
    obtain ⟨smaller, absent⟩ := isMapOfGenus_contract.1 planar
    have before : HasUniqueCertificate ((.inl 0, false) :: w ++ (y ++ x)) k t :=
      fewer k (k.lt_cons_self _) smaller reduced
        (fun a mem near => fresh a mem (mem_dartsOf_cons.2 (.inr near)))
        fun S le => connected S (le.trans (k.le_cons_self _))
    exact before.concat_of_enters absent fresh
  by_cases top : ∃ s, t = d.flip :: s
  · -- Delete the loop.
    obtain ⟨s, rfl⟩ := top
    obtain ⟨smaller, absent⟩ := isMapOfGenus_loop.1 planar
    exact (ih smaller reduced.tail (List.forall_mem_cons.1 fresh).2).concat_of_opens absent
  · -- Put `d` on the stack.
    have longer : FreeGroup.IsReduced (d :: t) := reduced.cons fun b hb edge => by
      obtain rfl | rfl := Dart.eq_or_eq_flip edge.symm
      exacts [rfl, absurd (List.head?_eq_some_iff.1 hb) top]
    exact (ih planar longer (List.forall_mem_cons.2 ⟨far, fresh⟩)).concat_of_closes far top

end PlaneNet

end

/- Original module New.Seed.PlaneGraphs.PlanarityCertificate -/
@[expose] public section

/-!
# A local certificate of planarity

This file has the main theorems of the folder `PlaneGraphs`: short certificates on edges with which
each vertex of a graph can test planarity. Step 1 (Seed) uses them as short names of edges in
`New.Seed.VertexReduction.PatchReplacement`. A *dart* is a half-edge and its *partner* the other
half. A vertex `v` is the cyclic list `M v` of its darts; edges are *legs* `0, …, e` (open edges,
with an inner and an outer end) or inner edges, named by `A`. Lists *form discs* (`FormsDiscs`) if
every graph glued from them is connected and planar with the legs in order. Main results: lists
whose edges are named by certificates and that pass the test form discs (`formsDiscs_of_passes`),
and each disc glued from lists that form discs has exactly one certificate that passes, a small one
(`FormsDiscs.exists_passes_iff`).

Idea. Walk round a spanning tree, from the *root*, the vertex at the leg `0`. An edge outside the
tree is a *chord*: a pair of brackets, and the graph is planar if and only if these are nested. At
the earlier dart of a chord the walk enters a new face, named by the time (the number of darts
passed); the later dart must be met in this face and leads back to the old one (`IsRun`). A *state*
is a face with its *age*, the time since it was entered. The states on the legs are known
(`certifiedState`). A certificate of an inner edge claims the state before its earlier dart, and the
state after this dart or, on an edge of the tree, after its subtree. If all vertices pass, the
claims are true; and no dart repeats, as the time increases. The tree is fixed too: no chord may
stay open at the end of the subtree in which it was opened (`HasEntry`), as in a depth-first search
that reads the lists backwards.

That planarity has such certificates is known; compare Feuilloley, Fraigniaud, Montealegre,
Rapaport, Rémila, Todinca, Compact distributed certification of planar graphs, 2020, and Esperet,
Lévêque, Local certification of graphs on surfaces, 2021. The form here differs: the rotation system
is given, the labels sit on edges, there are legs but no identifiers, lists may repeat, and the
labelling is unique.
-/

open Finset Classical

namespace PlaneNet

variable {A V : Type} {e : ℕ} {c : Dart A → ℕ × ℕ}

/-! ### Certificates and the local test

A *certificate* `c` gives a state (face, age) to each dart of an inner edge. Example: one leg with
the inner end `0`, and two vertices `[0, c', b']` and `[b, c]`, joined by the tree edge `b` and the
chord `c`. The walk passes `0`, `c'`, `c` and then both darts of `b`, with the states `(1, 0)`,
`(0, 2)`, `(3, 0)`, `(0, 4)`, `(0, 6)`. The certificate has `(0, 2)` at `c'`, `(3, 0)` at `c` and at
`b'`, and `(0, 6)` at `b`. -/

variable (c) in
/-- The local test of planarity for certificates `c` at a vertex with the cyclic list `l`: the
states that are claimed for its darts fit together, one after the other (`IsRun`). The outer end of
the leg `0` must not occur. The vertex with its inner end is the root: read from there, it leads
from the state `(e + 1, 0)` back to the face `0`. Any other vertex is read from the dart by which
the walk enters it, and leads from one state on that edge to the other (`HasEntry`). -/
def PassesPlanarityTest (l : List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  (.inl 0, true) ∉ l ∧
    if (.inl 0, false) ∈ l then
      ∃ x y n, l = x ++ (.inl 0, false) :: y ∧
        IsRun (certifiedState c) (e + 1, 0) ((.inl 0, false) :: (y ++ x)) (0, n)
    else HasEntry (certifiedState c) l

variable {M : V → List (Dart (Fin (e + 1) ⊕ A))}
  {k : Multiset (List (Dart (Fin (e + 1) ⊕ A)))}
  {l x y : List (Dart (Fin (e + 1) ⊕ A))} {K : Multiset V}

/-- A list with renamed inner edges passes the test if and only if the list itself does, with the
certificates of the new names. -/
theorem passes_map {A' : Type} {w : A → A'} {c : Dart A' → ℕ × ℕ} :
    PassesPlanarityTest c (l.map (renameEdges w)) ↔ PassesPlanarityTest (c ∘ Prod.map w id) l := by
  -- Renaming keeps the states, the partners and the place of the leg `0`. The test reads nothing
  -- else.
  let f := renameEdges (Λ := Fin (e + 1)) w
  have states : certifiedState (c ∘ Prod.map w id) = certifiedState c ∘ f := by
    ext1 ⟨_ | _, _⟩ <;> rfl
  have comm : f.Semiconj Dart.flip Dart.flip := fun _ => rfl
  have leg (d b) : f d = (.inl 0, b) ↔ d = (.inl 0, b) := by obtain ⟨_ | _, _⟩ := d <;> simp [f]
  -- A splitting of the renamed list comes from a splitting of `l`, at an entry as at the leg `0`.
  have entry : HasEntry (certifiedState c) (l.map f) ↔ HasEntry (certifiedState c ∘ f) l := by
    simp [HasEntry, List.map_eq_append_iff, List.map_eq_cons_iff, ← isRun_map comm, comm _,
      -Prod.exists]
  change PassesPlanarityTest c (l.map f) ↔ _
  simp [PassesPlanarityTest, entry, states, ← isRun_map comm, List.map_eq_append_iff,
    List.map_eq_cons_iff, leg, (leg _ _).2 rfl, -Prod.exists]

/-! ### Discs and certificates -/

/-- Let the darts pair up (`ClosesInside`), and let `l` hold the leg `0`, whose outer end does not
occur. Then all vertices pass the local test of planarity if and only if the states are certified
for the whole walk: `l`, read from the leg `0`, leads to the face `0`, where no chord is open. -/
theorem forall_passes_iff (closes : ClosesInside (l ::ₘ k)) (root : l = x ++ (.inl 0, false) :: y)
    (outer : (.inl 0, true) ∉ dartsOf (l ::ₘ k)) :
    (∀ m ∈ l ::ₘ k, PassesPlanarityTest c m) ↔
      ∃ n, IsCertified (certifiedState c) ((.inl 0, false) :: (y ++ x)) k (0, n) [] := by
  -- The inner end of the leg occurs once. So the other lists take the second branch.
  have once : (dartsOf (l ::ₘ k)).count (.inl 0, false) ≤ 1 := by
    grind [closes.leg, excess_flip, Dart.flip, Multiset.count_eq_zero]
  subst root
  obtain ⟨before, after, alone⟩ :
      (.inl 0, false) ∉ x ∧ (.inl 0, false) ∉ y ∧ (.inl 0, false) ∉ dartsOf k := by
    simpa +arith [List.count_eq_zero, and_assoc, -Multiset.mem_bind] using once
  have others (m) (hm : m ∈ k) : PassesPlanarityTest c m ↔ HasEntry (certifiedState c) m := by
    simp_all [PassesPlanarityTest]
  -- The root splits at the leg in one way only.
  have root : PassesPlanarityTest c (x ++ (.inl 0, false) :: y) ↔
      ∃ n, IsRun (certifiedState c) (e + 1, 0) ((.inl 0, false) :: (y ++ x)) (0, n) := by
    simp_all [PassesPlanarityTest, List.append_cons_inj_of_notMem before after]
  rw [Multiset.forall_mem_cons, forall₂_congr others, root]
  have inner : InnerDartsPairUp (((.inl 0, false) :: (y ++ x) ++ []) ::ₘ k) := by
    simpa only [InnerDartsPairUp, dartsOf_rotate (x := x), List.append_nil] using! closes.inner
  exact ⟨fun ⟨⟨n, run⟩, entered⟩ => ⟨n, fun _ _ => rfl, run, rfl, entered, inner⟩,
    fun ⟨n, h⟩ => ⟨⟨n, h.run⟩, h.entered⟩⟩

/-- **Soundness.** If each list `M v` passes the local test of planarity for certificates `c` of the
inner edges, the lists form discs (`FormsDiscs`). -/
theorem formsDiscs_of_passes (passes : ∀ v, PassesPlanarityTest c (M v)) : FormsDiscs M := by
  intro K closes
  replace passes : ∀ m ∈ K.map M, PassesPlanarityTest c m := by simp [passes]
  -- Some list holds the leg `0`. Else all have entries, and they are certified beside an empty
  -- root.
  have root : (.inl 0, false) ∈ dartsOf (K.map M) := by
    by_contra none
    have entered : ∀ m ∈ K.map M, HasEntry (certifiedState c) m := by
      grind [PassesPlanarityTest, Multiset.mem_bind, Multiset.mem_coe]
    have legs : HasLegStates (e := e) (certifiedState c) := fun _ _ => rfl
    have empty : IsCertified (certifiedState c) [] (K.map M) (e + 1, 0) (legDarts A (e + 1)) :=
      ⟨legs, .nil, legs.isStack, entered, by simpa [InnerDartsPairUp] using closes.inner⟩
    exact closes.ne_zero (isCertified_nil.1 empty).1
  have outer : (.inl 0, true) ∉ dartsOf (K.map M) := by
    simpa using fun v hv => (passes _ (K.mem_map_of_mem M hv)).1
  obtain ⟨x, y, k, eq⟩ := exists_eq_append_cons root
  rw [eq] at closes passes outer ⊢
  obtain ⟨n, certified⟩ := (forall_passes_iff closes rfl outer).1 passes
  exact isMapOfGenus_rotate.2 (by simpa using certified.isDisc_and_notMem.1)

/-- **Existence and uniqueness.** For a disc glued from lists that form discs, there is a
certificate `c₀`, a state (face, age) for each inner dart, such that all lists pass the local test
of planarity exactly for the certificates that agree with `c₀` on the edges that occur. Its states
are small: face plus age (`time`) is at most the number of darts and legs. -/
theorem FormsDiscs.exists_passes_iff (h : FormsDiscs M) (closes : ClosesInside (K.map M)) :
    ∃ c₀ : Dart A → ℕ × ℕ, (∀ d, time (c₀ d) ≤ (dartsOf (K.map M)).card + e + 1) ∧
      ∀ c, (∀ m ∈ K.map M, PassesPlanarityTest c m) ↔
        AgreeOn (dartsOf (K.map M)) (certifiedState c) (certifiedState c₀) := by
  -- Rotate the root to begin with the leg `0`. The other lists `k` are connected to it.
  have disc := h K closes
  obtain ⟨x, y, k, eq⟩ := exists_eq_append_cons (disc.leg_mem 0)
  have connected (S) (part : S ≤ k) (inner : InnerDartsPairUp S) : S = 0 := by
    obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 (eq ▸ disc.nodup)
    have member {l} (mem : l ∈ S) : l ∈ K.map M := by simp [eq, Multiset.mem_of_le part mem]
    have rootless : (.inl 0, false) ∉ dartsOf S := by
      simpa using fun l mem => apart _ (by simp) l (Multiset.mem_of_le part mem)
    exact h.eq_zero (by grind [Multiset.mem_map]) inner rootless
  have outer : (.inl 0, true) ∉ dartsOf (K.map M) :=
    disc.flip_notMem (a := (.inl 0, false)) (by simp [legDarts])
  rw [eq] at closes disc outer ⊢
  -- So there is exactly one certificate `c₀` for the walk, and this ends in the face `0`.
  have walk : HasUniqueCertificate ((.inl 0, false) :: (y ++ x)) k [] :=
    IsMapOfGenus.hasUniqueCertificate (by simpa using isMapOfGenus_rotate.1 disc) .nil (by simp)
      connected
  obtain ⟨c₀, ⟨f, n⟩, small, unique⟩ := walk.exists_time_le
  obtain rfl : f = 0 := ((unique _ _).2 ⟨rfl, fun _ _ _ => rfl⟩).last
  rw [dartsOf_rotate]
  refine ⟨c₀, small, fun c => ?_⟩
  -- The lists pass for `c` if and only if its states are certified for the walk.
  rw [forall_passes_iff closes rfl outer]
  simp [unique, -Multiset.cons_bind]

end PlaneNet

end

/- Original module New.Seed.VertexModels.Defs -/
@[expose] public section

/-!
# Vertex models and their partition functions

This is the first file of the folder `VertexModels`, which sets up the sums that step 1 (Seed)
shrinks. If every functional gives four points the distances of a tree, bounded pieces of plane
graphs can be redrawn as sums of smaller ones (`Uncrossing`). The result is a sum over different
graphs, and the redrawing must be repeated. So the objects are sums over graphs with data on the
edges, in which the graph is chosen along with the data. Read `Defs`, then the changes that keep the
sum, `Grouping` and `Labels`, then `Gluing` (copies joined to a surface). The folder has tools only;
`VertexReduction` and `Diagonalization` use them.

Edges have names in `E` and carry data in `D`. A vertex model `𝒮` has a finite set of possible
vertices, the *sites*, and its partition function is the sum, over the sets of sites that fit
together, of the product of given entries. Example: take `E = Λ ⊕ A` with the open edges
`Λ = {0, 1}` and one inner edge `a`, and the graphs
```
  ──0── u ──a── v ──1──        ──0── w ──1──
```
With all data on the edges, `u`, `v`, `w` give sites with the entries of matrices `A`, `B`, `C`, and
the partition function is `A B + C`. Main results: if the sites *form maps* (`FormsMaps`), a family
that fits together repeats no site (`FormsMaps.nodup`), and its data come from a function on edges
(`HasEdgeData`, `IsConfiguration.exists_edge_data`).

## Glossary of the folder

* *dart* (`Dart E = E × Bool`): a half-edge; *letter*: a dart with a datum.
* *site*: a possible vertex, a list of letters (`VertexModel.lettersAt`). The sites of the
  sample space in `New.Model` are unrelated.
* *leg*: an open edge, named `inl i` among the names `Λ ⊕ A`. Its inner end `(inl i, false)` lies at
  a vertex, its outer end `(inl i, true)` at none. Above, `u` has the darts `(inl 0, false)` and
  `(inr a, false)`, and `v` has `(inr a, true)` and `(inl 1, false)`.
* *port*: a dart `port i` of a given family that serves as boundary (`portLetters`), such as the two
  darts of `u` alone. In `VertexReduction` the ports are the darts that leave a piece of a graph.
* *flipped letter*: the other dart of the edge with the same datum (`flipLetter`).
* letters *pair up* with a multiset `o` of letters, the *boundary condition* (`PairsUp`): once pairs
  of a letter and its flip are cancelled, they are those of `o`.
* *configuration* (`IsConfiguration`): a family of sites whose letters pair up with given data on
  the legs.
* *table*, *value*: a function that gives each site an entry, and the partition function
  (`partitionFunction`).
* *map*: a graph with a cyclic order of the darts at each vertex (a rotation system). The sites
  *form maps* of genus at most `γ` (`FormsMaps`) if each has a dart, and every configuration,
  repeats allowed, has no dart twice and genus at most `γ`. The sites `u`, `v`, `w` form maps.
  With two more sites, the two darts of a new edge with one datum, they do not: this closed pair
  may be added twice.
* *part*, *shape* (`Grouping`): a set of sites that one site replaces; a list of darts without data.
* *label* (`Labels`): extra data on sites and edges that pass a test at each site.
* *node*, *wire* (`Gluing`): the place of a copy of a model; an edge that joins two copies (not the
  identity matrix `TensorClass.wire`).
-/

open Finset
open Fintype (card)

namespace PlaneNet

/-! ### Letters that pair up -/

section Paired
variable {E D : Type}

/-- The flipped letter: the other dart of the same edge, with the same datum. A letter and its flip
are the two halves of an edge with its datum. -/
abbrev flipLetter : Dart E × D → Dart E × D := Prod.map Dart.flip id

/-- Flipping a letter twice gives it back. -/
theorem flipLetter_flipLetter :
    (flipLetter : Dart E × D → _).Involutive := fun l => Prod.ext l.1.flip_flip rfl

end Paired

/-- **Pairing up passes to images.** Let `f` take partners to partners. Let each piece `s` have an
image `π s` that shows the images under `f` of what `s` shows. If the family `m` has the excess of
the boundary `o`, then its image has the excess of the image of `o`. -/
theorem excess_bind_map_eq {α β S T : Type} {σ : α → α} {τ : β → β} {shown : S → Multiset α}
    {shown' : T → Multiset β} {π : S → T} {m : Multiset S} {o : Multiset α} {o'} (f : α → β)
    (comm : f.Semiconj σ τ) (pieces : ∀ s, shown' (π s) = (shown s).map f) (boundary : o.map f = o')
    (h : excess σ (m.bind shown) = excess σ o) :
    excess τ ((m.map π).bind shown') = excess τ o' := by
  simpa only [Multiset.bind_map, pieces, Multiset.map_bind, boundary] using excess_map_eq comm h

/-! ### Finite sums -/

/-- A sum over the elements with a property may be carried along a bijection. -/
theorem _root_.Set.BijOn.sum_filter_eq {S T M : Type} [Fintype S] [Fintype T] [AddCommMonoid M]
    {p : S → Prop} {q : T → Prop} {_ : DecidablePred p} {_ : DecidablePred q} {i : S → T}
    {f : S → M} {g : T → M} (bij : Set.BijOn i {s | p s} {t | q t})
    (eq : ∀ s, p s → f s = g (i s)) : ∑ s with p s, f s = ∑ t with q t, g t := by
  simpa only [← finsum_mem_coe_finset, coe_filter_univ] using finsum_mem_eq_of_bijOn i bij eq

/-! ### Vertex models and their values -/

/-- A vertex model with edge names `E` and data `D`: a finite set of possible vertices, each given
by its half-edges with a datum on each. In contrast to the models of statistical mechanics, a
configuration chooses its graph along with the data. For example, take legs `0`, `1` and an inner
edge `a`, and sites with all data on the edges `0, a`, on `a, 1` and on `0, 1`, with the entries of
matrices `A`, `B` and `C`. A configuration has two vertices or one, and the value is `A B + C`. A
tensor network on a fixed connected graph with a leg is the case where the sites are the vertices
with all choices of data on their darts (`ofShapes`). -/
structure VertexModel (E D : Type) where
  /-- The possible vertices. -/
  Site : Type
  [fintypeSite : Fintype Site]
  /-- The darts at a site in their cyclic order, each with a datum. -/
  lettersAt : Site → List (Dart E × D)

attribute [instance] VertexModel.fintypeSite

section
variable {E D Λ A : Type} [Fintype Λ]

/-- The multiset of the darts `port i`, each with the datum `δ i`. It serves as a boundary
condition. -/
def portLetters (port : Λ → Dart E) (δ : Λ → D) : Multiset (Dart E × D) :=
  univ.1.map fun i => (port i, δ i)

/-- The boundary condition that puts the datum `x i` on the leg `i : Λ`, where edges are legs or
have names in `A`. The dart `(inl i, false)` is the inner end of the leg. -/
abbrev legLetters (x : Λ → D) : Multiset (Dart (Λ ⊕ A) × D) := portLetters (.inl ·, false) x

/-- The letters `l` pair up with the boundary `o`: once pairs of a letter and its flip are
cancelled, `l` and `o` are the same. In numbers: for each letter `c`, the count of `c` less the
count of its flip (`excess`) is the same in `l` as in `o`. For example, let `a`, `a'` be the darts
of an edge. The letters of the sites `[(0, x), (a, η)]` and `[(a', η), (1, y)]` pair up with
`o = {(0, x), (1, y)}`; with different data on `a` and `a'` they do not. The excess takes the place
of a matching of darts since it is additive, so the condition passes to unions and to families of
sites with repeats. Such families arise when labels are dropped or parts are merged, and
`FormsMaps.nodup` then shows that nothing is repeated. -/
abbrev PairsUp (l o : Multiset (Dart E × D)) : Prop := excess flipLetter l = excess flipLetter o

end

namespace VertexModel

variable {E D R : Type} [CommRing R] (𝒮 : VertexModel E D)

/-- All letters at the sites of the family `m`, counted with multiplicity. -/
abbrev lettersOf (m : Multiset 𝒮.Site) : Multiset (Dart E × D) := m.bind (𝒮.lettersAt ·)

/-- The list of darts at a site: its letters without the data. -/
def darts (s : 𝒮.Site) : List (Dart E) := (𝒮.lettersAt s).map Prod.fst

/-- The data at the sites `m` and the data `δ` on the ports are the values of one function `η` of
the edge, as in a tensor network. -/
def HasEdgeData {Λ : Type} (port : Λ → Dart E) (δ : Λ → D) (m : Multiset 𝒮.Site) : Prop :=
  ∃ η : E → D, (∀ s ∈ m, ∀ c ∈ 𝒮.lettersAt s, c.2 = η c.1.1) ∧ ∀ i, η (port i).1 = δ i

variable {𝒮} {m : Multiset 𝒮.Site}

/-- Without the data, the letters of a multiset of sites are its darts. -/
theorem map_fst_lettersOf : (𝒮.lettersOf m).map Prod.fst = dartsOf (m.map 𝒮.darts) := by
  simp [darts, Multiset.map_bind, Multiset.bind_map]

/-- If the letters of each family `φ q` pair up with `o q`, the same holds for the unions. -/
theorem pairsUp_bind {T : Type} {φ : T → Multiset 𝒮.Site} {o}
    (h : ∀ q, PairsUp (𝒮.lettersOf (φ q)) (o q)) (L : Finset T) :
    PairsUp (𝒮.lettersOf (L.1.bind φ)) (L.1.bind o) := by
  rw [lettersOf, Multiset.bind_assoc]
  exact excess_bind_congr h

/-- Let the sites form a map whose unmatched darts are the ports, and let each edge have one datum.
Then no letter (half-edge with datum) occurs twice, and the letters on the ports are those whose
flip does not occur. -/
theorem HasEdgeData.hasBoundary {q} {port : Fin q → Dart E} {δ}
    (data : 𝒮.HasEdgeData port δ m) (map : IsCombinatorialMap (m.map 𝒮.darts) (.ofFn port)) :
    HasBoundary flipLetter (𝒮.lettersOf m) (portLetters port δ) := by
  -- This holds for the darts, and `f` takes them injectively to the letters.
  obtain ⟨η, inside, outside⟩ := data
  let f (d : Dart E) := (d, η d.1)
  have injective : f.Injective := fun _ _ => congrArg Prod.fst
  have restores (c) (hc : c ∈ 𝒮.lettersOf m) : f c.1 = c := by
    obtain ⟨s, hs, mem⟩ := Multiset.mem_bind.1 hc
    simp [f, ← inside s hs c mem]
  have letters : 𝒮.lettersOf m = (dartsOf (m.map 𝒮.darts)).map f := by
    simp [← map_fst_lettersOf, Multiset.map_congr rfl restores]
  have ports : portLetters port δ = .map f (List.ofFn port) := by
    simp [portLetters, f, Function.comp_def, outside]
  rw [letters, ports]
  exact map.map (fun _ => rfl) injective

variable {Λ A : Type} [Fintype Λ] (𝒮 : VertexModel (Λ ⊕ A) D)

/-- The family `m` of sites is a *configuration* with the datum `x i` on the leg `i`: its letters
pair up, but for the inner end of each leg `i` with the datum `x i`. The definition allows repeats,
and closed components away from the legs; if the sites form maps there are none (`FormsMaps.nodup`,
`FormsMaps.eq_zero_of_pairsUp_zero`). -/
def IsConfiguration (x : Λ → D) (m : Multiset 𝒮.Site) : Prop :=
  PairsUp (𝒮.lettersOf m) (legLetters x)

open Classical in
/-- The partition function (value) for the table `t`, which gives each site an entry: the sum, over
the sets of sites that are configurations with the data `x` on the legs, of the product of their
entries. -/
noncomputable def partitionFunction (t : 𝒮.Site → R) (x : Λ → D) : R :=
  ∑ K : Finset 𝒮.Site with 𝒮.IsConfiguration x K.1, ∏ s ∈ K, t s

/-- Every configuration is a graph on a surface of genus at most `γ`. With one leg `0`, a site with
the darts `[0, a, b, a', b']` and one datum on each edge forms maps of genus at most `1`, but not
`0`. Sites with the darts `[0]` and `[a, a']`, and one datum on `a` and `a'`, form no maps, as the
second may be taken twice. -/
structure FormsMaps (γ : ℕ) : Prop where
  /-- Every site has a dart, so a family without repeated darts repeats no site. -/
  ne_nil (s) : 𝒮.darts s ≠ []
  /-- A configuration, repeats allowed, is a map of genus at most `γ`, for some order of the legs.
  -/
  isMap {x m} : 𝒮.IsConfiguration x m → ∃ out, IsMapOfGenus (m.map 𝒮.darts) out γ

variable {𝒮} {x : Λ → D} {m : Multiset 𝒮.Site} (hm : 𝒮.IsConfiguration x m)
include hm

/-- The darts of a configuration pair up, but for the inner end of each leg. -/
theorem IsConfiguration.excess_dartsOf : excess Dart.flip (dartsOf (m.map 𝒮.darts)) =
    excess Dart.flip (univ.1.map (.inl ·, false)) :=
  excess_bind_map_eq Prod.fst (fun _ => rfl) (fun _ => rfl) (Multiset.map_map ..) hm

open Classical in
/-- In a configuration the two darts of an inner edge occur equally often, and the inner end of a
leg once more than the outer end. -/
theorem IsConfiguration.excess_inr_and_inl :
    (∀ a b, excess Dart.flip (dartsOf (m.map 𝒮.darts)) (.inr a, b) = 0) ∧
      ∀ l, excess Dart.flip (dartsOf (m.map 𝒮.darts)) (.inl l, false) = 1 := by
  rw [hm.excess_dartsOf]
  simp [excess_flip, Dart.flip, Multiset.count_map, Multiset.filter_eq]

/-- In a configuration with the data `x` on the legs, some site has the inner dart of the leg `i`
with the datum `x i`. -/
theorem IsConfiguration.exists_mem_lettersAt_leg (i) :
    ∃ s ∈ m, ((.inl i, false), x i) ∈ 𝒮.lettersAt s := by
  simpa [portLetters, Dart.flip] using
    mem_or_mem_of_excess_eq flipLetter_flipLetter hm.symm (a := ((.inl i, false), x i))

/-- **One datum for each edge.** If a configuration has no dart twice, the data at its sites and the
data `x` on the legs are the values of one function `η` of the edge (`HasEdgeData`). There must be
a leg: its datum shows that `D` is nonempty, so that `η` has a value on the unused edges. -/
theorem IsConfiguration.exists_edge_data [Nonempty Λ] (once : (dartsOf (m.map 𝒮.darts)).Nodup) :
    𝒮.HasEdgeData (.inl ·, false) x m := by
  -- The datum of each letter occurs on the first dart of its edge: the flip of a letter on a second
  -- dart lies at a site too, as no second dart is on the boundary.
  have := ‹Nonempty Λ›.map x
  let all := 𝒮.lettersOf m
  have first : ∀ c ∈ all, ((c.1.1, false), c.2) ∈ all
    | ((_, false), _), mem => mem
    | ((_, true), _), mem => (mem_or_mem_of_excess_eq flipLetter_flipLetter hm mem).resolve_right
        (by simp [portLetters])
  -- Let the edge `e` carry the datum of the only letter on its first dart.
  choose! η hη using fun e (h : ∃ a, ((e, false), a) ∈ all) => h
  have once : (all.map Prod.fst).Nodup := map_fst_lettersOf ▸ once
  have data (c) (mem : c ∈ all) : c.2 = η c.1.1 := by
    simpa using Multiset.inj_on_of_nodup_map once _ (first c mem) _ (hη _ ⟨_, first c mem⟩)
  exact ⟨η, fun s hs c mem => data c (Multiset.mem_bind.2 ⟨s, hs, mem⟩),
    fun i => (data _ (Multiset.mem_bind.2 (hm.exists_mem_lettersAt_leg i))).symm⟩

/-! ### Vertex models whose sites form maps -/

namespace FormsMaps
variable {γ : ℕ} (maps : 𝒮.FormsMaps γ)
include maps

/-- If the sites form maps, a configuration has no dart twice. -/
theorem nodup_dartsOf : (dartsOf (m.map 𝒮.darts)).Nodup :=
  (maps.isMap hm).elim fun _ map => map.nodup

/-- If the sites form maps, a configuration has no site twice. -/
theorem nodup : m.Nodup :=
  nodup_of_nodup_dartsOf maps.ne_nil (maps.nodup_dartsOf hm)

/-- If the sites form maps, a configuration `m` has no closed component: a part `m'` of it whose
letters pair up with empty boundary is empty. -/
theorem eq_zero_of_pairsUp_zero {m'} (le : m' ≤ m) (closed : PairsUp (𝒮.lettersOf m') 0) :
    m' = 0 := by
  -- The sum `m' + m` is a configuration too, so it repeats no site.
  have double : 𝒮.IsConfiguration x (m' + m) := by
    rw [IsConfiguration, PairsUp, lettersOf, Multiset.add_bind, map_add, closed, hm, map_zero,
      zero_add]
  obtain ⟨-, -, apart : Disjoint m' m⟩ := Multiset.nodup_add.1 (maps.nodup double)
  exact apart.eq_bot_of_le le

/-- If the sites form maps, a site of a configuration with the data `x` on the legs can only have
the datum `x i` on the leg `i`. -/
theorem eq_of_mem_lettersAt_leg {s i a} (hs : s ∈ m) (mem : ((.inl i, false), a) ∈ 𝒮.lettersAt s) :
    a = x i := by
  have := Nonempty.intro i
  obtain ⟨η, inside, outside⟩ := hm.exists_edge_data (maps.nodup_dartsOf hm)
  exact (inside s hs _ mem).trans (outside i)

end FormsMaps

end VertexModel

section
variable {A D : Type} {e : ℕ} {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D}

/-- A configuration satisfies the counting condition for discs, which counts the leg `0` only. -/
theorem VertexModel.IsConfiguration.closesInside {x m} (hm : 𝒮.IsConfiguration x m) :
    ClosesInside (m.map 𝒮.darts) :=
  closesInside_of_eq_one hm.excess_inr_and_inl.1 (hm.excess_inr_and_inl.2 0)

/-- Sites whose lists of darts form discs form maps of genus zero. -/
theorem FormsDiscs.formsMaps (discs : FormsDiscs 𝒮.darts) : 𝒮.FormsMaps 0 where
  ne_nil := discs.ne_nil
  isMap hm := ⟨_, discs _ hm.closesInside⟩

end

end PlaneNet

end

/- Original module New.Seed.VertexModels.Grouping -/
@[expose] public section
-- Keep the original meaning under the additional ValuedLattice export.
local notation "val" => Finset.val

/-!
# Grouping of sites

This file gives the changes of a vertex model (`VertexModel`) by which step 1 (Seed) passes between
a graph and a coarser one: a piece of a graph is contracted to one vertex, as with block spins, or a
vertex is expanded to a piece. Recall that *sites* are possible vertices, lists of *letters*
(half-edges with data), and that a *configuration* is a set of sites whose letters pair up but for
given data on the legs. The files of `VertexReduction` combine these tools. Grouping and summing
over fibres assume that the sites form maps (`FormsMaps`).

* Grouping, the main result (`FormsMaps.bijOn_parts`). Take some nonempty sets of sites, the
  *parts*, each of which pairs up with a boundary condition of its own, and assume that in a
  configuration covered by parts each site lies in only one part inside it. The covered
  configurations `K`
  correspond to the sets `L` of parts whose boundary conditions pair up. If all configurations are
  covered, then `∑ K, ∏ s ∈ K, t s = ∑ L, ∏ q ∈ L, ∏ s ∈ part q, t s` for each table `t`
  (`FormsMaps.partitionFunction_eq_of_isPartitionedBy`).
* Shapes (`ofShapes`): the coarse model has a site for each list of boundary darts with data.
* Summing over fibres (`FormsMaps.partitionFunction_eq_of_sum_fibre`): a site whose entry is a sum
  splits into one copy for each summand, and letters may be renamed. A site with no summand is
  dropped (`FormsMaps.partitionFunction_eq_of_injective`). In use the entry of a coarse site is the
  sum over the parts with its boundary. In the example `A B + C` of `Defs` the parts are the sets
  `{u, v}` and `{w}`, and the coarse graph is a single vertex.
-/

open Finset Classical

namespace PlaneNet

variable {E D D' R : Type} [CommRing R]

/-- Choosing a point above each `r` in `K` is choosing a set that `π` takes bijectively to `K`. -/
theorem sum_sections {S T M : Type} [Fintype S] [DecidableEq T] [AddCommMonoid M] (π : S → T)
    (K : Finset T) (f : Multiset S → M) :
    ∑ p : ∀ r : K, {s // π s = r}, f (univ.1.map (p · |>.1)) =
      ∑ L : Finset S with L.1.map π = K.1, f L.1 := by
  -- The set is the range of the choice `p`. It lies over `K` and holds the chosen points.
  have inj (p : ∀ r : K, {s // π s = r}) : Function.Injective (p · |>.1) :=
    fun r r' eq => Subtype.ext (by grind)
  let range (p) : Finset S := univ.map ⟨_, inj p⟩
  have lies_over (p) : (range p).1.map π = K.1 := by
    simpa [range, (p _).2, -Multiset.attach_map_val] using K.1.attach_map_val
  have chosen (p r) : (p r).1 ∈ range p := mem_map_of_mem _ (mem_univ r)
  refine sum_nbij range (fun p _ => (mem_filter_univ _).2 (lies_over p))
    (fun p _ p' _ same => funext fun r => ?injective) (fun L hL => ?onto) fun _ _ => rfl
  case injective =>
    -- Both choices above `r` lie in one set over `K`, and `π` is injective on such a set.
    have injOn : Set.InjOn π (range p) := Multiset.inj_on_of_nodup_map (lies_over p ▸ K.nodup)
    exact Subtype.ext (injOn (chosen p r) (same ▸ chosen p' r) (by grind))
  case onto =>
    -- Choose a point of `L` above each `r`. These are as many as the points of `L`, so they are
    -- all.
    have image : L.1.map π = K.1 := (mem_filter.1 hL).2
    have exists_above (r : K) : ∃ s ∈ L, π s = r := Multiset.mem_map.1 (image ▸ r.2)
    choose σ mem above using exists_above
    have card_eq : #L = #K := by simpa using congr(($image).card)
    exact ⟨fun r => ⟨σ r, above r⟩, mem_univ _,
      eq_of_subset_of_card_le (forall_mem_map.2 fun r _ => mem r) (by simp [range, card_eq])⟩

section
variable {S T : Type} (part : T → Finset S) (K : Finset S)

/-- The set `K` is covered by those of the sets `part q` that lie in it. -/
abbrev IsCoveredBy : Prop := ∀ s ∈ K, ∃ q, part q ⊆ K ∧ s ∈ part q

/-- Each element of `K` belongs to exactly one of the sets `part q` that lie in `K`. -/
abbrev IsPartitionedBy : Prop := ∀ s ∈ K, ∃! q, part q ⊆ K ∧ s ∈ part q

end

/-- If each element of `K` belongs to exactly one of the sets `part q` that lie in `K`, then `K` is
the disjoint union of these sets. -/
theorem bind_filter_subset {S T : Type} [Fintype T] {part : T → Finset S} {K : Finset S}
    (once : IsPartitionedBy part K) :
    (univ.filter (part · ⊆ K)).1.bind (part · |>.1) = K.1 := by
  have apart : Set.PairwiseDisjoint (univ.filter (part · ⊆ K)) part := fun q hq q' hq' ne =>
    disjoint_left.2 fun s hs hs' => ne ((once s (by grind)).unique (by grind) (by grind))
  rw [← disjiUnion_val _ _ apart, val_inj]
  grind [ExistsUnique]

namespace VertexModel

section
variable {Λ A : Type} [Fintype Λ] {𝒮 : VertexModel (Λ ⊕ A) D} {γ : ℕ} {x : Λ → D}
  (maps : 𝒮.FormsMaps γ)
include maps

/-- **Grouping.** Let the sites of `𝒮` form maps, and let each *part* `part q` be a nonempty set
of sites that pairs up with the boundary `shown q`, a multiset of letters. Let `𝒦` be the set of the
configurations `K` with the data `x` on the legs that are covered by parts: each site lies in a part
contained in `K` (`IsCoveredBy`). Assume that this part is unique. Then sending `K` to the set of
the parts inside it is a bijection from `𝒦` onto the sets `L` of parts whose boundary conditions
pair up with each other and the legs (`PairsUp`).

For example, take a path of four sites on the edges `0, a, b, c, 1`, and as parts the first two and
the last two, with all data. Their boundaries lie on `0, b` and on `b, 1`, and they pair up if the
data on `b` agree. Uniqueness would fail if single sites were parts as well. -/
theorem FormsMaps.bijOn_parts {T : Type} [Fintype T]
    {part : T → Finset 𝒮.Site} {shown}
    (boundary : ∀ q, PairsUp (𝒮.lettersOf (part q).1) (shown q))
    (ne : ∀ q, (part q).Nonempty) :
    let 𝒦 := {K : Finset 𝒮.Site | 𝒮.IsConfiguration x K.1 ∧ IsCoveredBy part K}
    (∀ K ∈ 𝒦, IsPartitionedBy part K) →
      Set.BijOn (fun K => univ.filter (part · ⊆ K)) 𝒦
        {L | PairsUp (L.1.bind shown) (legLetters x)} := by
  -- The union of some parts pairs up with the union of their boundary conditions.
  have union (L : Finset T) : PairsUp (𝒮.lettersOf (L.1.bind (part · |>.1))) (L.1.bind shown) :=
    pairsUp_bind boundary L
  intro 𝒦 once
  -- The inverse map sends `L` to the union of its parts, a configuration covered by parts.
  have covered (L : Finset T) (hL : PairsUp (L.1.bind shown) (legLetters x)) :
      L.biUnion part ∈ 𝒦 := by
    have paired : 𝒮.IsConfiguration x _ := (union L).trans hL
    exact ⟨by rwa [biUnion_val, (maps.nodup paired).dedup], by grind⟩
  refine Set.InvOn.bijOn ⟨fun K hK => ?left, fun L hL => ?right⟩ (fun K hK => ?maps) covered
  case maps =>
    rw [Set.mem_ofPred, PairsUp, ← union, bind_filter_subset (once K hK)]
    exact hK.1
  case left =>
    -- A covered set is the union of the parts inside it.
    ext s
    simpa using ⟨fun ⟨q, sub, hs⟩ => sub hs, hK.2 s⟩
  case right =>
    -- A part inside the union meets a part in `L`, so it is this part.
    refine Finset.ext fun q => (mem_filter_univ q).trans ⟨fun sub => ?_, subset_biUnion_of_mem _⟩
    obtain ⟨s, hs⟩ := ne q
    obtain ⟨q', hq', hs'⟩ := mem_biUnion.1 (sub hs)
    rwa [(once _ (covered L hL) s (sub hs)).unique ⟨sub, hs⟩ ⟨subset_biUnion_of_mem _ hq', hs'⟩]

/-- **Grouping keeps the value.** Let the sites of `𝒮` form maps, and let each site `q` of a second
model `𝒬` stand for a nonempty set `part q` of sites of `𝒮` that pairs up with the letters of `q`.
Let each configuration of `𝒮` be partitioned by the parts inside it. If `q` gets the product of the
entries in its part, the two models have the same partition function. -/
theorem FormsMaps.partitionFunction_eq_of_isPartitionedBy
    {𝒬 : VertexModel (Λ ⊕ A) D} {part : 𝒬.Site → Finset 𝒮.Site}
    (boundary : ∀ q, PairsUp (𝒮.lettersOf (part q).1) (𝒬.lettersAt q))
    (ne : ∀ q, (part q).Nonempty)
    (once : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → IsPartitionedBy part K) (t : 𝒮.Site → R) :
    𝒮.partitionFunction t x = 𝒬.partitionFunction (∏ s ∈ part ·, t s) x := by
  -- All configurations are covered by parts, so they correspond to those of `𝒬`.
  have bij := maps.bijOn_parts boundary ne fun K hK => once K hK.1
  have covered (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : IsCoveredBy part K :=
    fun s hs => (once K hK s hs).exists
  simp only [and_iff_left_of_imp (covered _)] at bij
  -- A product over `K` is taken part by part.
  refine bij.sum_filter_eq fun K hK => ?_
  rw [prod_eq_multiset_prod K, ← bind_filter_subset (once K hK), Multiset.map_bind,
    Multiset.prod_bind]
  rfl

variable {A' : Type} {𝒯 : VertexModel (Λ ⊕ A') D'} {x' : Λ → D'} (π : 𝒯.Site → 𝒮.Site)
  {f : Dart (Λ ⊕ A) × D → Dart (Λ ⊕ A') × D'}
  (injective : f.Injective) (comm : f.Semiconj flipLetter flipLetter)
  (legs : ∀ i, f ((.inl i, false), x i) = ((.inl i, false), x' i))
  (letters : ∀ u, 𝒯.lettersAt u = (𝒮.lettersAt (π u)).map f) {t : 𝒮.Site → R} {t' : 𝒯.Site → R}
include injective comm legs letters

/-- **Summing over fibres.** Let the sites of `𝒮` form maps. Let each site `u` of `𝒯` lie over a
site `π u` of `𝒮` and have its letters, renamed by `f`. Here `f` is injective, takes flips to
flips, and takes the datum `x i` on the leg `i` to `x' i` on the same leg. Let each site that occurs
in a configuration of `𝒮` have as its entry the sum of the entries over it. Then the partition
function of `𝒯` at `x'` is that of `𝒮` at `x`. So a site may be split into one copy for each
summand of its entry. -/
theorem FormsMaps.partitionFunction_eq_of_sum_fibre [DecidableEq 𝒮.Site]
    (entries : ∀ m, 𝒮.IsConfiguration x m → ∀ s ∈ m, ∑ u with π u = s, t' u = t s) :
    𝒯.partitionFunction t' x' = 𝒮.partitionFunction t x := by
  -- A set `L` is a configuration of `𝒯` if and only if it lies, one to one, over a configuration of
  -- `𝒮`, since a family that pairs up repeats no site.
  let 𝒦 := (univ.filter (𝒮.IsConfiguration x ·.1)).map ⟨val, val_injective⟩
  have above (L : Finset 𝒯.Site) : 𝒯.IsConfiguration x' L.1 ↔ L.1.map π ∈ 𝒦 := by
    trans 𝒮.IsConfiguration x (L.1.map π)
    · simp only [IsConfiguration, PairsUp, ← excess_map_eq_iff comm injective]
      simp [lettersOf, letters, legs, portLetters, Multiset.map_bind, Multiset.bind_map]
    · simpa [𝒦] using ⟨fun paired => ⟨⟨_, maps.nodup paired⟩, paired, rfl⟩, by grind⟩
  -- Multiplying out the entries of `K` gives the sets that lie over it.
  have expand (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) :
      ∏ s ∈ K, t s = ∑ L : Finset 𝒯.Site with L.1.map π = K.1, ∏ u ∈ L, t' u := by
    have fibre (s) (hs : s ∈ K) : t s = ∑ u : {u // π u = s}, t' u :=
      (entries _ hK s hs).symm.trans (sum_subtype _ (by simp) t')
    rw [prod_congr rfl fibre, ← prod_coe_sort K, Fintype.prod_sum]
    simpa only [Multiset.map_map] using! sum_sections π K (·.map t' |>.prod)
  -- Sort the configurations of `𝒯` by the configuration over which they lie.
  simp only [partitionFunction, above, ← sum_fiberwise_eq_sum_filter, 𝒦, sum_map]
  exact sum_congr rfl fun K hK => (expand K (mem_filter.1 hK).2).symm

/-- **Dropping sites.** In the setting of `partitionFunction_eq_of_sum_fibre` let at most one site
of `𝒯` lie over each site of `𝒮`, with the same entry. The partition functions agree if each site
with none over it has the entry zero or lies in no configuration. -/
theorem FormsMaps.partitionFunction_eq_of_injective (hπ : π.Injective) (same : ∀ u, t' u = t (π u))
    (dropped : ∀ m, 𝒮.IsConfiguration x m → ∀ s ∈ m, t s ≠ 0 → s ∈ Set.range π) :
    𝒯.partitionFunction t' x' = 𝒮.partitionFunction t x := by
  refine maps.partitionFunction_eq_of_sum_fibre π injective comm legs letters fun m hm s hs => ?_
  obtain zero | ne := eq_or_ne (t s) 0
  · exact (sum_eq_zero (by simp +contextual [same, zero])).trans zero.symm
  · obtain ⟨u, rfl⟩ := dropped m hm s hs ne
    simp [sum_filter, hπ.eq_iff, same]

end

/-! ### Shapes with all data -/

variable {H : Type} [Fintype H] [Fintype D] {M : H → List (Dart E)}

variable (D M) in
/-- The vertex model of a family of *shapes*, lists of darts `M h`: a site is a shape with any datum
in `D` on each of its darts. If the shapes are the vertices of one connected graph with a leg, this
is a tensor network on it.
In use a shape is the list of darts that leave a contracted piece, and a plane graph
is later put in its place. -/
noncomputable abbrev ofShapes : VertexModel E D where
  Site := Σ h, Fin (M h).length → D
  lettersAt r := .ofFn fun i => ((M r.1).get i, r.2 i)

/-- The darts of a site are those of its shape. -/
@[simp] theorem darts_ofShapes (r) : (ofShapes D M).darts r = M r.1 :=
  List.map_ofFn.trans (List.ofFn_get _)

/-- If the shapes form discs, so do the sites of their vertex model. -/
protected theorem _root_.PlaneNet.FormsDiscs.ofShapes {A : Type} {e : ℕ}
    {M : H → List (Dart (Fin (e + 1) ⊕ A))} (discs : FormsDiscs M) :
    FormsDiscs (ofShapes D M).darts :=
  discs.comp Sigma.fst darts_ofShapes

end VertexModel

end PlaneNet

end

/- Original module New.Seed.PlaneGraphs.Substitution -/
@[expose] public section

/-!
# Plane graphs in place of vertices

This file replaces vertices of any degree by plane graphs of degree at most four, the degree that
step 1 (Seed) needs in order to cut graphs into bounded pieces. A *dart* is a half-edge, its
*partner* the other half, a vertex is the cyclic list of its darts, and a *leg* is an open edge,
with one end outside. A `PlaneGraph` is a connected plane graph with its legs on the rim in order.
For example, two vertices of degree four joined by an edge have six legs and can replace a vertex of
degree six.

Let `M c` be finitely many lists of darts, on legs `0, …, e` and inner edges `A`, that *form discs*
(`FormsDiscs`): every graph glued from them is connected and planar with the legs in order. Put a
plane graph `Γ c` in place of each list, its legs identified with the darts of the list (`graft`).
Main result (`FormsDiscs.substitute`): the lists at the vertices of all `Γ c` form discs. Idea: as
`Γ c` is connected, its vertices occur equally often in a gluing. So this consists of copies of
whole graphs, and as many copies of the lists `M c` form a disc (`FormsDiscs.isDisc_copies`). Hence
no list is copied twice, no dart repeats, and the word of the legs is a product of conjugates of
words `M c`, each a product of conjugates of the words in `Γ c`. The result is applied in
`DegreeReduction` and `PatchReplacement` of `New.Seed.VertexReduction`;
`New.Seed.Uncrossing.PlanarContraction` builds plane graphs, and `New.Seed.VertexModels.Gluing` uses
`graft`.
-/

open Finset Classical
open Fintype (card)

/-- In the multiset of pairs `⟨a, b⟩` with `a` in `s` and `b` in `t a`, multiplicities multiply. -/
theorem Multiset.count_sigma {α : Type} {β : α → Type} [DecidableEq (Sigma β)] [DecidableEq α]
    {a : α} [DecidableEq (β a)] (s : Multiset α) (t : ∀ a, Multiset (β a)) (b : β a) :
    (s.sigma t).count ⟨a, b⟩ = s.count a * (t a).count b := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a' s ih =>
    obtain rfl | ne := eq_or_ne a a'
    · simp [ih, count_map_eq_count' _ _ sigma_mk_injective, add_mul, add_comm]
    · simp [ih, ne, ne.symm]

namespace PlaneNet

variable {E I : Type} {n q : ℕ}

section
variable (port : Fin q → Dart E) (name : I → E)

/-- Lay a graph with `q` legs into a larger one, by renaming its darts: the inner end (`b = false`)
of the leg `i` becomes a given dart `port i`, its outer end (`b = true`) the partner of that dart,
and the inner edge `a` becomes `name a`. -/
def graft : Dart (Fin q ⊕ I) → Dart E
  | (.inl i, b) => (port i).map id (· ^^ b)
  | (.inr a, b) => (name a, b)

/-- The map `graft` takes partners to partners. -/
theorem semiconj_graft : (graft port name).Semiconj Dart.flip Dart.flip := by
  rintro ⟨_ | _, _⟩ <;> simp [graft, Dart.flip, Prod.map]

/-- The map `graft` sends the list of the inner ends of the legs to the list of the `port i`. -/
@[simp] theorem map_graft_legDarts : (legDarts I q).map (graft port name) = .ofFn port := by
  simp [legDarts, graft, Function.comp_def, Prod.map]

/-- On edges, `graft` sends the leg `i` to the edge of `port i` and the inner edge `a` to
`name a`. -/
@[simp] theorem fst_graft (d) : (graft port name d).1 = d.1.elim (port · |>.1) name := by
  obtain ⟨_ | _, _⟩ := d <;> rfl

end

/-- The genus does not rise if each vertex `o c` is replaced by a planar family `P c` with `o c` on
the rim: a factor that is a product of conjugates may be replaced by these. -/
theorem GenusLE.bind {C : Type} {S : Multiset C} {o : C → List (Dart E)} {P out γ}
    (h : GenusLE (S.map o) out γ) (parts : ∀ c, GenusLE (P c) (o c) 0) :
    GenusLE (S.bind P) out γ := by
  intro G _ f odd
  grw [h odd, Multiset.map_map, Multiset.map_bind, Multiset.prod_bind]
  gcongr ?_ * _
  exact Multiset.prod_map_le_prod_map _ _ fun c _ => by simpa using parts c odd

/-! ### Plane graphs -/

variable (q) in
/-- A connected plane graph of degree at most four with `q` legs, which lie on the boundary in their
order. It is given by the list of darts at each vertex, and it serves to replace a vertex of degree
`q` (`substitute`). It is a disc (`IsDisc`: planar, no dart twice) that is also connected and in
which every edge of the type `Edge` occurs. -/
structure PlaneGraph where
  /-- The edges other than the legs. -/
  Edge : Type
  Vertex : Type
  [fintypeEdge : Fintype Edge]
  [fintypeVertex : Fintype Vertex]
  [nonempty : Nonempty Vertex]
  /-- The darts at a vertex in cyclic order. -/
  darts : Vertex → List (Dart (Fin q ⊕ Edge))
  /-- The inner ends of the legs and both darts of the other edges occur once each. -/
  dartsOf_eq :
    dartsOf (univ.1.map darts) = .ofList (legDarts Edge q) + ∑ b, univ.1.map (.inr ·, b)
  /-- Any two vertices are joined by a path of inner edges. -/
  connected (v w) : Relation.ReflTransGen
    (fun v w => ∃ a b, (.inr a, b) ∈ darts v ∧ (.inr a, !b) ∈ darts w) v w
  /-- The graph lies in a disc with the legs on the rim in increasing order: for all values of the
  darts in a group, inverse at partners, the word of the legs is a product of conjugates of the
  words at the vertices. -/
  planar : GenusLE (univ.1.map darts) (legDarts Edge q) 0
  length_le (v) : (darts v).length ≤ 4

attribute [instance] PlaneGraph.fintypeEdge PlaneGraph.fintypeVertex PlaneGraph.nonempty

namespace PlaneGraph
variable (Γ : PlaneGraph q)

/-- Every edge has its dart `false`, for a leg the inner end, at some vertex. -/
theorem exists_mem (a) : ∃ v, (a, false) ∈ Γ.darts v := by
  have all := congr((a, false) ∈ $Γ.dartsOf_eq)
  cases a <;> simpa [legDarts] using all

/-- The graph has at most twice as many inner edges as vertices. -/
theorem card_edge_le : card Γ.Edge ≤ 2 * card Γ.Vertex := by
  have darts := calc q + 2 * card Γ.Edge
    _ = (dartsOf (univ.1.map Γ.darts)).card := by simp [Γ.dartsOf_eq, legDarts, two_mul]
    _ ≤ 4 * card Γ.Vertex := card_dartsOf_le Γ.length_le _
  lia

/-- Laid into a larger graph by `graft`, the graph has the darts `port i` and both darts of each
renamed inner edge. -/
theorem sum_map_graft (port : Fin q → Dart E) (name : Γ.Edge → E) :
    ∑ v, Multiset.ofList ((Γ.darts v).map (graft port name)) =
      .ofList (.ofFn port) + ∑ b, univ.1.map (name ·, b) := by
  -- Apply `graft` to both sides of `dartsOf_eq`.
  simpa [Multiset.map_bind, Multiset.bind_map, graft, Function.comp_def] using!
    congr(Multiset.map (graft port name) $Γ.dartsOf_eq)

end PlaneGraph

/-! ### Substitution

After substitution there are three kinds of edges: the legs and the edges `A`, which are *old*, and
the inner edges of the `Γ c`, which are *new*. If `M c = [d₀, …, d₅]` and `Γ c` has two vertices
joined by an edge `a`, the new lists may be `[d₀, d₁, d₂, a]` and `[a', d₃, d₄, d₅]`. The steps: by
the new darts a family consists of copies of whole graphs (`exists_eq_copies`), by the old ones
the same copies of the `M c` form a disc (`FormsDiscs.isDisc_copies`), and `GenusLE.bind`
carries planarity over. -/

variable {C A : Type} {e : ℕ} {M : C → List (Dart (Fin (e + 1) ⊕ A))}
  (Γ : ∀ c, PlaneGraph (M c).length)

/-- When inner edges `B` are added to those in `A`, this sends a dart on a leg or on an edge in `A`,
an *old* dart, to the same dart of the larger graph. -/
abbrev oldDart {Λ B : Type} : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B) := renameEdges .inl

/-- Different old darts stay different in the larger graph. -/
theorem injective_oldDart {Λ B : Type} : (oldDart : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B)).Injective :=
  (Function.injective_id.sumMap Sum.inl_injective).prodMap Function.injective_id

/-- The renaming of the darts of `Γ c` when `Γ c` replaces a vertex with the list of darts `M c`.
The edges of the result are the legs, the edges `A` and the inner edges of all `Γ c`. The leg `i` of
`Γ c` goes to the `i`-th dart of `M c`, and its inner edge `a` to the edge `⟨c, a⟩`. -/
abbrev placeDart (c : C) :=
  graft (E := Fin (e + 1) ⊕ A ⊕ Σ c, (Γ c).Edge) (oldDart ∘ (M c).get) (.inr <| .inr ⟨c, ·⟩)

/-- Replace each vertex `c`, given by its list of darts `M c`, by the plane graph `Γ c`. The result
has one vertex for each vertex `p` of some `Γ c`, and this is its list: the darts at `p`, renamed by
`placeDart`. -/
abbrev substitute (p : Σ c, (Γ c).Vertex) := ((Γ p.1).darts p.2).map (placeDart Γ p.1)

/-- All vertices of copies of the graphs `Γ c`, one copy for each `c` in `k`. For example, three
copies of two vertices joined by an edge have each vertex three times. -/
abbrev copies (k : Multiset C) : Multiset (Σ c, (Γ c).Vertex) := k.sigma fun _ => univ.1

variable {Γ} {m : Multiset (Σ c, (Γ c).Vertex)} {k : Multiset C}

/-- Copies of the graphs `Γ c` have the darts of the lists `M c` and both darts of each of their
inner edges. -/
theorem dartsOf_copies : dartsOf ((copies Γ k).map (substitute Γ)) =
    (dartsOf (k.map M)).map oldDart + ∑ b, (k.sigma fun _ => univ.1).map (.inr <| .inr ·, b) := by
  -- This holds for one graph. Add up.
  have graph (c) : dartsOf (univ.1.map fun v => substitute Γ ⟨c, v⟩) =
      .ofList ((M c).map oldDart) + ∑ b, univ.1.map fun a => (.inr (.inr ⟨c, a⟩), b) := by
    simp only [dartsOf_univ, substitute, PlaneGraph.sum_map_graft, ← List.map_ofFn, List.ofFn_get]
  calc _ = k.bind fun c => dartsOf (univ.1.map fun v => substitute Γ ⟨c, v⟩) := by
        simp [Multiset.sigma, Multiset.map_bind, Multiset.bind_assoc]
    _ = _ := by
        -- Both kinds of darts add up separately.
        simp [graph, Multiset.sigma, Multiset.map_bind, Multiset.bind_map (m := k)]

/-- Copies of the graphs `Γ c` have the same old darts as the corresponding lists `M c`. -/
theorem count_oldDart_copies (d) :
    (dartsOf ((copies Γ k).map (substitute Γ))).count (oldDart d) =
      (dartsOf (k.map M)).count d := by
  rw [dartsOf_copies, Multiset.count_add, Multiset.count_map_eq_count' _ _ injective_oldDart,
    add_eq_left, Multiset.count_eq_zero]
  obtain ⟨_ | _, _⟩ := d <;> simp [Prod.ext_iff]

variable [Fintype C]

/-- After substitution, a dart of an inner edge `a` of `Γ c` occurs in the lists of a family `m` of
vertices as often as the vertex `v` that holds it occurs in `m`. -/
theorem count_new_dartsOf {c v a b} (mem : (.inr a, b) ∈ (Γ c).darts v) :
    (dartsOf (m.map (substitute Γ))).count (.inr (.inr ⟨c, a⟩), b) = m.count ⟨c, v⟩ := by
  -- In one copy of each graph it occurs once, among the darts of the inner edges.
  let times (p) := (Multiset.ofList (substitute Γ p)).count (.inr (.inr ⟨c, a⟩), b)
  have once : ∑ p, times p = 1 := by
    rw [← Multiset.count_sum', ← dartsOf_univ, show univ.1 = copies Γ univ.1 from rfl,
      dartsOf_copies]
    cases b <;> simp [Multiset.count_map, Prod.ext_iff, Multiset.filter_eq, Multiset.count_sigma]
  -- This occurrence is the one at `v`, so only this vertex counts in `m`.
  have here : times ⟨c, v⟩ ≠ 0 :=
    Multiset.count_ne_zero.2 (List.mem_map_of_mem (f := placeDart Γ c) mem)
  have only (p) : times p ≠ 0 → ⟨c, v⟩ = p ∧ times ⟨c, v⟩ = 1 :=
    sum_le_one_iff.1 once.le _ p (mem_univ _) (mem_univ _) here
  calc _ = (m.map times).sum := by rw [dartsOf, Multiset.bind_map, Multiset.count_bind]
    _ = m.count ⟨c, v⟩ • times ⟨c, v⟩ := Multiset.sum_map_eq_nsmul_single _ (by grind)
    _ = _ := by simp [(only _ here).2]

/-- Let the darts of a finite family `m` of vertices *pair up* (`ClosesInside`): the two darts of
each inner edge occur equally often, and the inner end of the leg `0` at most once more than its
outer end. Then the family consists of copies of whole graphs. -/
theorem exists_eq_copies (closes : ClosesInside (m.map (substitute Γ))) : ∃ k, m = copies Γ k := by
  -- Any two vertices of `Γ c` occur equally often, as this holds for the ends of an edge.
  let times (c) := m.count ⟨c, Classical.arbitrary _⟩
  have same (c v) : m.count ⟨c, v⟩ = times c := by
    refine ((Γ c).connected (Classical.arbitrary _) v).rec rfl fun _ ⟨a, b, hv, hw⟩ eq => ?_
    rw [← eq, ← count_new_dartsOf hv, ← count_new_dartsOf hw]
    exact excess_flip_eq_zero.1 (closes.inner _ b)
  refine ⟨∑ c, times c • {c}, Multiset.ext.2 fun ⟨c, v⟩ => ?_⟩
  simp [Multiset.count_sigma, Multiset.count_sum', Multiset.count_singleton, same]

variable (Γ) (h : FormsDiscs M)
include h

omit [Fintype C] in
/-- A gluing of vertices of the `Γ c` comes from a gluing of the lists `M c`. Let these form discs,
and take copies of the `Γ c` whose darts pair up (`ClosesInside`). With one list `M c` for each copy
of `Γ c` we have a disc: no dart is repeated, and the legs are in order. -/
theorem FormsDiscs.isDisc_copies (closes : ClosesInside ((copies Γ k).map (substitute Γ))) :
    IsDisc (k.map M) := by
  -- The lists have the old darts of the copies, so they pair up too.
  obtain ⟨inner, once, ne⟩ := closes
  refine h k ⟨fun a b => ?_, ?_, fun empty => ne (by simp_all)⟩
  · simpa only [excess_flip, ← count_oldDart_copies (Γ := Γ)] using! inner (.inl a) b
  · simpa only [excess_flip, ← count_oldDart_copies (Γ := Γ)] using! once

/-- **Substitution.** Let the lists `M c` form discs: every graph glued from them is connected and
planar with the legs in order. Then so do the lists at the vertices of connected plane graphs `Γ c`
that are put in their place. -/
protected theorem FormsDiscs.substitute : FormsDiscs (substitute Γ) := by
  intro m closes
  obtain ⟨k, rfl⟩ := exists_eq_copies closes
  have disc := h.isDisc_copies Γ closes
  -- No list occurs twice in that disc. So no new edge is repeated, and no dart, old or new.
  have once : k.Nodup := nodup_of_nodup_dartsOf h.ne_nil disc.nodup
  have edges : (k.sigma fun c => (univ (α := (Γ c).Edge)).1).Nodup :=
    once.sigma fun _ => univ.nodup
  have nodup : (dartsOf ((copies Γ k).map (substitute Γ))).Nodup := by
    simp [dartsOf_copies, Multiset.nodup_add, disc.nodup.map injective_oldDart,
      Multiset.nodup_map_iff_inj_on edges, Multiset.disjoint_map_map, Prod.ext_iff]
  -- The lists `M c` are planar after renaming, and each is the rim of its graph.
  have renamed :
      GenusLE (k.map (M · |>.map oldDart)) (legDarts (A ⊕ Σ c, (Γ c).Edge) (e + 1)) 0 := by
    simpa [legDarts, Function.comp_def] using disc.genusLE.map (f := oldDart) fun _ => rfl
  have rim (c) : GenusLE (univ.1.map fun v => substitute Γ ⟨c, v⟩) ((M c).map oldDart) 0 := by
    simpa only [map_graft_legDarts, ← List.map_ofFn, List.ofFn_get, Multiset.map_map] using!
      (Γ c).planar.map (f := placeDart Γ c) (semiconj_graft _ _)
  refine GenusLE.isDisc ?_ nodup
  simpa only [Multiset.sigma, Multiset.map_bind, Multiset.map_map] using! renamed.bind rim

/-- **Discs stay small.** Let the lists of darts `M c` form discs, and replace each by a plane graph
`Γ c` with at most `n` vertices (`substitute`). A family `m` of vertices of the `Γ c` whose darts
pair up (`ClosesInside`) has at most `n d` members, where `d` is the number of all darts on the legs
and on the old edges `A`. This bounds the numbers in certificates of planarity. -/
theorem FormsDiscs.card_le_of_substitute [Fintype A] (few : ∀ c, card (Γ c).Vertex ≤ n)
    (closes : ClosesInside (m.map (PlaneNet.substitute Γ))) :
    m.card ≤ n * card (Dart (Fin (e + 1) ⊕ A)) := by
  -- Each graph has at most `n` vertices and replaces a list with at least one dart.
  obtain ⟨k, rfl⟩ := exists_eq_copies closes
  have graph (c) : card (Γ c).Vertex ≤ n * (M c).length :=
    (few c).trans (Nat.le_mul_of_pos_right _ (List.length_pos_iff.2 (h.ne_nil _)))
  calc _ = (k.map fun c => card (Γ c).Vertex).sum := by simp
    _ ≤ (k.map fun c => n * (M c).length).sum := Multiset.sum_map_le_sum_map _ _ fun c _ => graph c
    _ ≤ _ := by
        -- The lists `M c` for `c` in `k` form a disc, so their darts are different.
        grw [← card_le_univ ⟨_, (h.isDisc_copies Γ closes).nodup⟩]
        simp [Multiset.sum_map_mul_left, Function.comp_def]

end PlaneNet

end

/- Original module New.Seed.Uncrossing.PlanarContraction -/
@[expose] public section

/-!
# Planar contractions

This is the first file of the folder `Uncrossing`, the part of step 1 (Seed) that uses the
assumption to be refuted: every functional, a rank-like size of tensors (`Tensor.Functional`),
gives four points the distances of a tree. Take a bounded piece of a plane graph with tensors at
its vertices and far fewer *legs* (open edges) than vertices. The folder redraws it, modulo a power
of two and up to small errors, with no more vertices than legs. `VertexReduction` does this to all
pieces of a large graph, which so loses a fixed share of its vertices, and `Diagonalization` shows
that such shrinking cannot always be possible. To redraw a piece, write it as a count on a
multigraph (a *network*) and put the vertices of this multigraph in a row, those
with the legs first. Its edges then cross in general; the assumption removes the crossings, and
without crossings few vertices suffice. Read this file and `Grid` (sums on plane graphs), `Network`
(counts on multigraphs with crossings), `NonCrossing` (no crossings), `ThinCycles` (the assumption
removes one crossing) and `PatchLemma`, which has the main theorem `eventually_isSumOfPlanarCounts`.

Fix a finite set `D` of data and a set `𝓥` of integers, the allowed entries, and regard an
integer function `F` of `q` data as a tensor with `q` indices. This file defines when `F` is the
contraction of tensors on a plane graph (`IsPlanarContraction`; the graphs are the `PlaneGraph`s of
`PlaneGraphs.Substitution`), and gives the two rules that build such graphs: a single vertex
(`IsPlanarContraction.single`) and one more vertex on neighbouring legs
(`IsPlanarContraction.step`). In the theory of holographic algorithms such a graph with tables is a
*planar gate*, its legs are the dangling edges and `F` is its *signature* (Valiant 2004; Cai, Chen,
Complexity Dichotomies for Counting Problems, 2017, ch. 1); here the degrees are at most four and
the entries are restricted.

## Glossary of the folder

Three kinds of object occur: a network is the input of the patch lemma, planar counts are its
output, and the object that shrinks is a *disc model* (`DiscModel`, in `VertexReduction.Defs`), a
sum over many plane graphs.

* *datum*: an element of the finite set `D`, the content of an edge.
* *dart*: a half-edge (`Dart`); *leg*: an open edge, which carries an index of `F`; *table*: the
  tensor at a vertex.
* *planar contraction* (`IsPlanarContraction`): the sum, over data on the inner edges of one
  plane graph, of the product of the entries at the vertices.
* *planar count* (`IsPlanarCount`, in `Grid`): a planar contraction with entries `0` and `1`.
* *strand*, *grid* (`Grid`): a path that carries one datum; strands any two of which cross at a
  vertex.
* *party*, *chord* (`Network`), *bundle* (`PatchLemma`): a vertex and an edge, which carries one
  bit, of a multigraph that need not be planar; many parallel chords.
* *network* (`IsNetwork`, in `Network`): the number of ways to put bits on the chords that pass a
  test at each party, as a function of one input for each party.
* *thin cycle* (`thinCycles n`, in `ThinCycles`): a multigraph on the sides of a square with equally
  many chords on opposite sides and at most `n` on two adjacent sides together.
* *sum of planar counts* (`IsSumOfPlanarCounts`, in `PatchLemma`): modulo a power of two, a short
  sum of powers of `-2` times planar counts; a *main term* has no more vertices than legs, and an
  *error term* has the coefficient `1` or `-2`.
-/

open Finset Classical

namespace PlaneNet

variable {D : Type} [Fintype D] {𝓥 : Set ℤ} {n q i j j' k : ℕ} {F G : List D → ℤ}

/-- The *signature* of `Γ`, a connected plane graph with `q` legs (`PlaneGraph`): the contraction of
the tables `T v` at its vertices. Given the data `x` on the legs, sum over all data `η` on the inner
edges the product of the entries at the vertices. `Γ.darts v` lists the darts at `v` in cyclic
order. A dart is an edge, either a leg `inl i` or an inner edge `inr a`, with a choice of an end,
and `(·.1.elim x η)` reads the datum `x i` or `η a` on this edge. For two vertices `u`, `v` on the
legs `0`, `1` and one inner edge between them the signature is the matrix product
`∑ η, T u [x 0, η] * T v [η, x 1]`. -/
noncomputable def PlaneGraph.signature {R : Type} [CommRing R] (Γ : PlaneGraph q)
    (T : Γ.Vertex → List D → R) (x : Fin q → D) : R :=
  ∑ η : Γ.Edge → D, ∏ v, T v ((Γ.darts v).map (·.1.elim x η))

/-- Multiplying the table at each vertex `v` by `c v` multiplies the contraction by their
product. -/
theorem PlaneGraph.signature_smul {R : Type} [CommRing R] (Γ : PlaneGraph q)
    (T : Γ.Vertex → List D → ℤ) (c : Γ.Vertex → R) (x) :
    Γ.signature (fun v l => T v l • c v) x = Γ.signature T x • ∏ v, c v := by
  simp [signature, prod_smul, sum_smul, -zsmul_eq_mul]

variable (𝓥 n q) in
/-- `IsPlanarContraction 𝓥 n q F` says that the function `F` of `q` data is the contraction
(`PlaneGraph.signature`) of tables with integer entries in `𝓥` on a connected plane graph with `q`
legs (open edges), in their order on the rim, and at most `n` vertices of degree at most four. For
example, a product of two matrices is a planar contraction with two vertices and two legs. With
`𝓥 = .univ` all entries are allowed. In `VertexReduction` such graphs take the place of larger
pieces. -/
def IsPlanarContraction (F : (Fin q → D) → ℤ) : Prop :=
  ∃ (Γ : PlaneGraph q) (T : Γ.Vertex → List D → ℤ),
    Fintype.card Γ.Vertex ≤ n ∧ (∀ v l, T v l ∈ 𝓥) ∧ F = Γ.signature T

/-! ### Building planar contractions

The rules insert and delete data, so they are stated for functions `F` of lists. The tensor with
`q` indices that such a function gives is `F ∘ .ofFn`. -/

namespace PlaneGraph
variable {I : Type}

/-- The renaming of the darts of a graph with `i + j + k` legs and the inner edges `I` when a vertex
with `j'` new legs is joined to its `j` middle legs (`addVertex`). The middle legs become inner
edges `inr (inl a)`. The first `i` and the last `k` legs stay the first and last legs, now of
`i + j' + k`, and the inner edge `a` is called `inr (inr a)`. -/
abbrev joinDart : Dart (Fin (i + j + k) ⊕ I) → Dart (Fin (i + j' + k) ⊕ Fin j ⊕ I) :=
  graft (Fin.append
    (Fin.append (.inl <| .castAdd k <| .castAdd j' ·, false) (.inr <| .inl ·, false))
    (.inl <| .natAdd _ ·, false)) (.inr <| .inr ·)

/-- **Adding a vertex.** Join a new vertex `none` to `j ≥ 1` neighbouring legs of `Γ`, which become
inner edges, and give it `j'` new legs in their place. Its list of darts is the ends of these inner
edges backwards, then the new legs; so the order round the vertex fits that of the legs. The first
`i` and the last `k` legs are kept, and the old vertices keep their darts, renamed by `joinDart`.
By `hj` the graph stays connected and the new vertex has degree at most four. -/
abbrev addVertex (Γ : PlaneGraph (i + j + k)) (hj : j ≠ 0 ∧ j + j' ≤ 4) :
    PlaneGraph (i + j' + k) where
  Edge := Fin j ⊕ Γ.Edge
  Vertex := Option Γ.Vertex
  darts := Option.elim'
    -- The new vertex: its ends of the new inner edges backwards, then the new legs.
    ((List.ofFn fun a : Fin j => (.inr (.inl a), true)).reverse ++
      List.ofFn fun a : Fin j' => (.inl (.castAdd k (.natAdd i a)), false))
    -- The old vertices.
    fun v => (Γ.darts v).map joinDart
  dartsOf_eq := by
    -- Both sides have the three blocks of legs and both darts of the new and of the old edges.
    rw [dartsOf_univ, Fintype.sum_option, ← univ_disjSum_univ]
    simp only [Option.elim', Γ.sum_map_graft, List.ofFn_fin_append]
    simp only [legDarts, List.ofFn_add, ← Multiset.coe_add]
    simp [Multiset.disjSum, Function.comp_def, Fin.castAdd, -univ_disjSum_univ, -Multiset.coe_add]
    abel
  connected v w := by
    -- Any new edge `a` joins the new vertex to an old one, `u`.
    let a : Fin j := ⟨0, by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, (.inl (.castAdd k (.natAdd i a)), false) ∈ Γ.darts u :=
      Γ.exists_mem _
    have edge : (.inr (.inl a), false) ∈ (Γ.darts u).map (joinDart (j' := j')) :=
      List.mem_map.2 ⟨_, hu, by simp [graft]⟩
    -- So we go from `v` to `u` and on to `w`, once the old vertices are joined to each other.
    suffices old : ∀ v' w', Relation.ReflTransGen _ (some v') (some w') from .trans (b := some u)
      (v.rec (.single ⟨_, true, by simp, edge⟩) (old · u))
      (w.rec (.single ⟨_, false, edge, by simp⟩) (old u))
    refine fun v' w' => .lift some (fun _ _ ⟨c, side, hv, hw⟩ => ?_) v' w' (Γ.connected v' w')
    exact ⟨.inr c, side, List.mem_map_of_mem hv, List.mem_map_of_mem hw⟩
  planar G _ f odd := by
    -- The old boundary word is `x w y`, the new one is `x m y`, and the new vertex reads `w⁻¹ m`.
    let word {r} (d : Fin r → _) := ((List.ofFn (d ·, false)).map f).prod
    let x := word (.inl <| .castAdd k <| .castAdd j' ·)
    let m := word (.inl <| .castAdd k <| .natAdd i ·)
    let y := word (.inl <| .natAdd _ ·)
    let w := word (.inr <| .inl ·)
    have old : conjClass (x * w * y) ≤ ∏ v, conjClass ((Γ.darts v).map (f ∘ joinDart)).prod := by
      simpa [List.ofFn_fin_append, ← mul_assoc, -List.map_ofFn] using!
        Γ.planar.map (f := joinDart) (semiconj_graft _ _) odd
    calc _ = conjClass (x * w * (w⁻¹ * m) * y) := by
          simp [legDarts, List.ofFn_add, mul_assoc, -List.map_ofFn]
          rfl
      _ ≤ _ := by
          grw [conjClass_insert_le, old, mul_comm]
          simp [w, m, word, List.prod_inv_reverse, ← odd.eq, Dart.flip, Function.comp_def]
  length_le := by simp [Option.forall, Γ.length_le, hj]

end PlaneGraph

namespace IsPlanarContraction

/-- A planar contraction stays one if more vertices are allowed. -/
theorem mono {F : (Fin q → D) → ℤ} (h : IsPlanarContraction 𝓥 n q F) (le : n ≤ k) :
    IsPlanarContraction 𝓥 k q F :=
  h.imp fun _ => .imp fun _ => .imp_left (·.trans le)

/-- If all entries are allowed, a multiple of a planar contraction is one: scale one table. -/
theorem const_mul {F : (Fin q → D) → ℤ} (h : IsPlanarContraction .univ n q F) (μ : ℤ) :
    IsPlanarContraction .univ n q (μ * F ·) := by
  obtain ⟨Γ, T, few, -, rfl⟩ := h
  obtain ⟨u⟩ := Γ.nonempty
  refine ⟨Γ, fun v l => T v l • if v = u then μ else 1, few, by simp, funext fun x => ?_⟩
  rw [Γ.signature_smul]
  simp [mul_comm]

/-- **One vertex.** A tensor with at most four indices and entries in `𝓥` is a planar contraction
with a single vertex. -/
theorem single (short : q ≤ 4) (mem : ∀ l, F l ∈ 𝓥) :
    IsPlanarContraction 𝓥 1 q (F ∘ .ofFn) := by
  let Γ : PlaneGraph q :=
    { Edge := Empty, Vertex := Unit, darts _ := legDarts _ q
      dartsOf_eq := by simp
      connected _ _ := .refl
      planar := by simp [GenusLE]
      length_le := by simpa [legDarts] }
  exact ⟨Γ, fun _ => F, by simp [Γ], fun _ => mem,
    by simp [Γ, funext_iff, PlaneGraph.signature, legDarts, Function.comp_def]⟩

/-- **One more vertex.** Let `F` read the list `x ++ l ++ z`, where `x` has `i` data, `l` has `j`
and `z` has `k`. Join a new vertex with the table `T` to the `j` legs of `l` and give it `j'` new
legs with the data `m`, where `1 ≤ j` (the graph stays connected) and `j + j' ≤ 4`. Here
`j = 2` and `j' = 1`:
```
  x    m    z
  |    |    |
  |   [T]   |
  |   | |   |     the two edges below T carry l
  [    F    ]
```
The function `G (x ++ m ++ z) = ∑ l, T m l * F (x ++ l ++ z)` is a planar contraction with one more
vertex. For `j = j' = 1` this applies the matrix `T` to one index. -/
theorem step {T : List D → List D → ℤ} (h : IsPlanarContraction 𝓥 n (i + j + k) (F ∘ .ofFn))
    (hj : j ≠ 0 ∧ j + j' ≤ 4) (hT : ∀ m l, T m l ∈ 𝓥)
    (eq : ∀ x m z, x.length = i → m.length = j' → z.length = k →
      G (x ++ m ++ z) = ∑ l : Fin j → D, T m (.ofFn l) * F (x ++ .ofFn l ++ z)) :
    IsPlanarContraction 𝓥 (n + 1) (i + j' + k) (G ∘ .ofFn) := by
  -- The new vertex `none` reads the new edges backwards and then its legs.
  obtain ⟨Γ, T₀, few, mem, value⟩ := h
  replace value (y) : F (.ofFn y) = Γ.signature T₀ y := congrFun value y
  let Γ' : PlaneGraph (i + j' + k) := Γ.addVertex hj
  let T' : Γ'.Vertex → List D → ℤ := Option.elim' (fun s => T (s.drop j) (s.take j).reverse) T₀
  refine ⟨Γ', T', by simpa [Γ'], Option.rec (fun _ => hT _ _) mem, funext fun y => ?_⟩
  obtain ⟨x, m, z, rfl⟩ : ∃ x m z, y = Fin.append (Fin.append x m) z :=
    ⟨_, _, _, by rw [Fin.append_castAdd_natAdd, Fin.append_castAdd_natAdd]⟩
  -- Put data `l` on the new edges and `η` on the old ones. The old legs show `x`, `l` and `z`.
  let letter (l : Fin j → D) (η : Γ.Edge → D) (d : Dart (_ ⊕ Fin j ⊕ Γ.Edge)) : D :=
    d.1.elim (Fin.append (Fin.append x m) z) (Sum.elim l η)
  have seen (l η) : ∀ d,
      letter l η (PlaneGraph.joinDart d) = d.1.elim (Fin.append (Fin.append x l) z) η := by
    simp [letter, Fin.forall_fin_add]
  calc G (.ofFn _) = ∑ l, T (.ofFn m) (.ofFn l) * F (.ofFn (Fin.append (Fin.append x l) z)) := by
        simp only [List.ofFn_fin_append]
        exact eq _ _ _ List.length_ofFn List.length_ofFn List.length_ofFn
    _ = ∑ l, ∑ η, ∏ v, T' v ((Γ'.darts v).map (letter l η)) := by
        simp only [value, PlaneGraph.signature, mul_sum, Γ', T', Fintype.prod_option, Option.elim',
          List.map_map, Function.comp_def, seen]
        simp [letter, Function.comp_def, -List.ofFn_succ]
    _ = Γ'.signature T' _ := by
        -- A pair `(l, η)` puts data on all inner edges of the new graph.
        rw [← Fintype.sum_prod_type']
        exact sum_bijective _ (Equiv.sumArrowEquivProdArrow ..).symm.bijective (by simp)
          fun _ _ => rfl

end IsPlanarContraction

end PlaneNet

end

/- Original module New.Seed.VertexReduction.DegreeReduction -/
@[expose] public section

/-!
# Reduction to degree four

This file replaces the vertices of high degree in a vertex model on plane graphs by plane graphs of
degree at most four, without changing the partition function. In a reduction step of step 1 (Seed)
the patches have been contracted to single vertices, and their tensors written as sums of planar
contractions; this file returns to degree four, so that the next step can start.

Entries lie in a commutative ring `R` and data on edges in a finite set `D`. The vertices to be
replaced are *shapes*, lists `M h` of darts (half-edges) whose gluings are discs (`FormsDiscs`);
`ofShapes` is the model whose sites are shapes with any data on their darts. The tensor at `h` is a
sum over `ν` of contractions (`PlaneGraph.signature`) on plane graphs `Γ c`, `c = (h, ν)`, of degree
at most four. Each `Γ c` replaces its own copy of the shape `h` (`substitute`): it keeps the *old*
darts of `M h` as its legs, and its inner edges get new names.
For example, `[d₀, d₁, d₂, d₃, d₄]` becomes `[d₀, d₁, d₂, a]` and `[a', d₃, d₄]`, where `a, a'` are
the darts of a new edge. Main result: `FormsDiscs.partitionFunction_substitute`, for
`PatchReplacement`. Idea: a configuration of the new model consists of whole graphs `Γ c`, as these
are connected, with one datum on each edge (`isPartitionedBy_graphSites`); group the sites of
each (`VertexModels.Grouping`).
-/

open Finset Classical
open Fintype (card)

namespace PlaneNet

open VertexModel

variable {R A D H : Type} [CommRing R] [Fintype D] {q e : ℕ}

/-- Take the model with a single shape, the list `legDarts Empty (q + 1)` of all `q + 1` legs with
no inner edges. Its partition function at `x` is the entry of the site with the data `x`. With this
shape `FormsDiscs.partitionFunction_substitute` turns a sum of planar contractions into a vertex
model. Only `Diagonalization.NodeSurface` uses this. -/
theorem partitionFunction_legDarts (t : _ → R) (x) :
    (ofShapes D fun _ : Unit => legDarts Empty (q + 1)).partitionFunction t x =
      t ⟨(), x ∘ .cast List.length_ofFn⟩ := by
  -- A site has one letter on the inner end of each leg. The site `r` has the data `x`.
  let 𝒯 := ofShapes D fun _ : Unit => legDarts Empty (q + 1)
  let r : 𝒯.Site := ⟨(), x ∘ .cast List.length_ofFn⟩
  have letters : 𝒯.lettersOf {r} = legLetters x := by
    rw [lettersOf, Multiset.singleton_bind, legLetters, portLetters, Fin.univ_val_map]
    refine congrArg _ (List.ext_getElem ?_ ?_) <;> simp [𝒯, r, legDarts, -List.ofFn_succ]
  -- The data of a site in a configuration are those on the legs, so `{r}` is the only one.
  have only (K : Finset _) : 𝒯.IsConfiguration x K.1 ↔ K = {r} := by
    refine ⟨fun hK => ?_, fun eq => by simp [eq, IsConfiguration, letters]⟩
    have same : ∀ s ∈ K, s = r := fun ⟨_, δ⟩ hs => congrArg (Sigma.mk ()) <| funext fun i =>
      formsDiscs_legDarts.ofShapes.formsMaps.eq_of_mem_lettersAt_leg hK hs
        (List.mem_ofFn.2 ⟨i, Prod.ext (List.get_ofFn ..) rfl⟩)
    obtain ⟨s, hs, -⟩ := hK.exists_mem_lettersAt_leg 0
    exact eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨s, hs⟩, same⟩
  show 𝒯.partitionFunction t x = t r
  simp [partitionFunction, only, filter_eq']

/-! ### The sites of one graph

The summands at the shape `h` are numbered by `ν : T h`, and each pair `c = (h, ν)` has a plane
graph `Γ c`. A vertex of the new model is a pair `p = ⟨c, v⟩` with `v` a vertex of `Γ c`, and
`substitute Γ p` is its list of darts: the leg `i` of `Γ c` is renamed to the dart `i` of `M h`
(`oldDart`), and the inner edge `a` to `⟨c, a⟩`. -/

variable [Fintype H] {M : H → List (Dart (Fin (e + 1) ⊕ A))} {T : H → Type} [∀ h, Fintype (T h)]
  {Γ : ∀ c : Sigma T, PlaneGraph (M c.1).length}

/- The vertex model of degree at most four that arises when copies of the lists `M h` are replaced
by the graphs `Γ (h, ν)`: a site is a vertex of some `Γ c` with any data on its darts. -/
local notation "𝒮" => ofShapes D (PlaneNet.substitute Γ)

section
variable {c : Sigma T} (y : Fin (M c.1).length ⊕ (Γ c).Edge → D)

/-- Put the datum `y a` on each edge `a` of `Γ c`, legs included. The site at the vertex `v` is the
pair `⟨c, v⟩` with the data of the edges at `v`, in the order of its darts. -/
def graphSite : (Γ c).Vertex ↪ Σ p, Fin (substitute Γ p).length → D where
  toFun v := ⟨⟨c, v⟩, fun i => y (((Γ c).darts v).get (i.cast (List.length_map _))).1⟩
  inj' _ _ eq := by simpa using congr($eq.1)

/-- The letters of the site at `v` are the placed darts at `v` with the data of their edges. -/
theorem lettersAt_graphSite (v) :
    (𝒮).lettersAt (graphSite y v) = ((Γ c).darts v).map fun d => (placeDart Γ c d, y d.1) :=
  List.ext_getElem (by simp [graphSite, DFunLike.coe]) (by simp [graphSite, DFunLike.coe])

/-- The data of the site at `v` are those that `y` gives to the edges at `v`. -/
theorem ofFn_graphSite (v) : .ofFn (graphSite y v).2 = ((Γ c).darts v).map (y ·.1) := by
  simpa [Function.comp_def] using congr($(lettersAt_graphSite y v).map Prod.snd)

end

variable (D Γ) in
/-- The vertex model in which each graph `Γ (h, ν)` is contracted to one vertex. A site is such a
graph with data on all its edges: the list `M h` with data on its darts (a site of `ofShapes D M`),
the number `ν`, and data on the inner edges. Its letters are the darts of `M h` with their data. The
proof of `FormsDiscs.partitionFunction_substitute` passes through this model: its sites stand for
sets of sites of degree at most four (`graphSites`), and forgetting `ν` and the inner data leads to
`ofShapes D M`. -/
noncomputable abbrev wholeGraphs : VertexModel (Fin (e + 1) ⊕ A ⊕ Σ c, (Γ c).Edge) D where
  Site := Σ r : (ofShapes D M).Site, Σ ν, (Γ ⟨r.1, ν⟩).Edge → D
  lettersAt q := ((ofShapes D M).lettersAt q.1).map (.map oldDart id)

/-- The sites of degree at most four at all vertices of a graph `Γ (h, ν)` with the data `δ` on its
legs and `η` on its inner edges. These sets are the *parts* that `wholeGraphs` contracts. -/
noncomputable abbrev graphSites : (wholeGraphs D Γ).Site → Finset (𝒮).Site :=
  fun ⟨⟨_, δ⟩, _, η⟩ => univ.map (graphSite (Sum.elim δ η))

/-- At the vertices of a graph with data on its edges, the two darts of each inner edge carry the
same datum. So they cancel, and the darts of the legs with their data remain (`PairsUp`). -/
theorem pairsUp_graphSites (q) :
    PairsUp ((𝒮).lettersOf (graphSites q).1) ((wholeGraphs D Γ).lettersAt q) := by
  -- The darts of `Γ c` close with its legs. Place them and add the data `y`.
  obtain ⟨⟨h, δ⟩, ν, η⟩ := q
  let c : Sigma T := ⟨h, ν⟩
  let y := Sum.elim δ η
  let letter (d) := (placeDart Γ c d, y d.1)
  have flip_letter : Function.Semiconj letter Dart.flip flipLetter :=
    fun d => Prod.ext (semiconj_graft _ _ d) rfl
  have legs : (legDarts (Γ c).Edge (M c.1).length).map letter =
      (wholeGraphs D Γ).lettersAt ⟨⟨h, δ⟩, ν, η⟩ := by
    simp [legDarts, letter, y, c, graft, Function.comp_def, Prod.map, renameEdges, oldDart]
  have sites (v) : (𝒮).lettersAt (graphSite y v) = ((Γ c).darts v).map letter :=
    lettersAt_graphSite y v
  have closes : excess Dart.flip (dartsOf (univ.1.map (Γ c).darts)) =
      excess Dart.flip (.ofList (legDarts ..)) := (Γ c).planar.excess_eq
  rw [dartsOf, Multiset.bind_map] at closes
  exact excess_bind_map_eq letter flip_letter (congrArg _ <| sites ·) (congrArg _ legs) closes

/-- Let every configuration be a graph without repeated darts (`FormsMaps`), so that a
configuration `K` for the data `x` on the legs has one datum on each edge. Then each site of
`K` lies in just one whole graph with data on its edges (`graphSites`) that `K` contains. -/
theorem isPartitionedBy_graphSites {x} (maps : (𝒮).FormsMaps 0) (K : Finset _)
    (hK : (𝒮).IsConfiguration x K.1) : IsPartitionedBy graphSites K := by
  rintro ⟨⟨c, v⟩, l⟩ hs
  -- The data in `K` are the values of a function `η` of the edge.
  obtain ⟨η, hη, -⟩ := hK.exists_edge_data (maps.nodup_dartsOf hK)
  let y (a) := η (placeDart Γ c (a, false)).1
  have data {w l} (hs : ⟨⟨c, w⟩, l⟩ ∈ K) : graphSite y w = ⟨⟨c, w⟩, l⟩ :=
    congrArg (Sigma.mk _) <| funext fun i => by
      have shown := hη _ hs _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      simpa [y] using! shown.symm
  -- The vertices of the sites in `K` make up whole graphs. With `v`, all vertices of `Γ c` occur.
  obtain ⟨k, eq⟩ : ∃ k, K.1.map (·.1) = copies Γ k := exists_eq_copies <| by
    simpa only [Multiset.map_map, funext darts_ofShapes] using! hK.closesInside
  have whole (w) : graphSite y w ∈ K := by
    have occurs : ⟨c, w⟩ ∈ K.1.map (·.1) := by
      simpa [eq] using Multiset.mem_map_of_mem (·.1) hs
    obtain ⟨⟨p, l⟩, mem, rfl : p = ⟨c, w⟩⟩ := Multiset.mem_map.1 occurs
    exact data mem ▸ mem
  -- So `Γ c` with the data `y`, split into those on legs and on inner edges, is a part inside `K`.
  refine ⟨⟨⟨_, y ∘ .inl⟩, _, y ∘ .inr⟩, by simpa [subset_iff, whole] using ⟨v, data hs⟩, ?_⟩
  -- Another part with the given site has the same graph `Γ c`, with data `δ` on the legs and `ζ`
  -- inside. It suffices that these together, `y'`, are `y`.
  rintro ⟨⟨h, δ⟩, ν, ζ⟩ ⟨inside, mem⟩
  obtain ⟨_, -, ⟨⟩⟩ := mem_map.1 mem
  let c : Sigma T := ⟨h, ν⟩
  let y' := Sum.elim δ ζ
  suffices same : y' = y by simp [← same, y']
  -- The datum of an edge `a` is shown by the site of `K` at a vertex `w` on it, so it is that of
  -- `η`.
  ext a
  obtain ⟨w, hw⟩ := (Γ c).exists_mem a
  have shown : (placeDart Γ c (a, false), y' a) ∈ (𝒮).lettersAt (graphSite y' w) :=
    lettersAt_graphSite y' w ▸ List.mem_map_of_mem hw
  show y' a = η (placeDart Γ c (a, false)).1
  exact hη _ (inside (mem_map_of_mem _ (mem_univ w))) _ shown

/-! ### Reduction to degree four -/

/-- **Reduction to degree four.** Let all graphs glued from the shapes `M h` be discs
(`FormsDiscs`). Let `T h` number the summands of the tensor at `h`, so that `Sigma T` is the set of
pairs `c = (h, ν)`. Let the summand `c` be the contraction of the tensors `table c v` at the
vertices `v` of the plane graph `Γ c`. A site `r` of the old model is a shape `h` with data `δ`, and
its entry is the sum over `ν` of these contractions at `δ`. A site `s` of the new model is a vertex
`v` of some `Γ c` with data `δ` and has the entry `table c v δ`. The two models have the same
partition function for all data `x` on the legs. The new sites have degree at most four by the
definition of `PlaneGraph`, and they form discs by `FormsDiscs.substitute`. -/
theorem FormsDiscs.partitionFunction_substitute (discs : FormsDiscs M)
    (table : ∀ c, (Γ c).Vertex → List D → R) (x) :
    (𝒮).partitionFunction (fun s => table s.1.1 s.1.2 (.ofFn s.2)) x =
      (ofShapes D M).partitionFunction (fun r => ∑ ν, (Γ ⟨r.1, ν⟩).signature (table _) r.2) x := by
  -- Group the sites of the new model into whole graphs, the sites of `𝒬`.
  let 𝒯 := ofShapes D M
  let 𝒬 := wholeGraphs D Γ
  let entry (s : (𝒮).Site) := table s.1.1 s.1.2 (.ofFn s.2)
  have maps : (𝒮).FormsMaps 0 :=
    ((discs.comp Sigma.fst fun _ => rfl).substitute Γ).ofShapes.formsMaps
  let product (q : 𝒬.Site) := ∏ s ∈ graphSites q, entry s
  -- The whole graphs over a site `⟨h, δ⟩` of `𝒯` add up to its tensor.
  have sum_eq (h δ) := calc ∑ q with q.1 = ⟨h, δ⟩, product q
    _ = ∑ ν, ∑ η, product ⟨⟨h, δ⟩, ν, η⟩ := by
      rw [sum_filter, Fintype.sum_sigma, Fintype.sum_eq_single ⟨h, δ⟩] <;>
        simp +contextual [Fintype.sum_sigma]
    _ = ∑ ν, (Γ ⟨h, ν⟩).signature (table _) δ := by
      simp only [product, prod_map, entry, ofFn_graphSite]
      rfl
  calc (𝒮).partitionFunction entry x
    _ = 𝒬.partitionFunction product x :=
      maps.partitionFunction_eq_of_isPartitionedBy pairsUp_graphSites
        (fun _ => univ_nonempty.map) (isPartitionedBy_graphSites maps) entry
    _ = 𝒯.partitionFunction (fun r => ∑ ν, (Γ ⟨r.1, ν⟩).signature (table _) r.2) x :=
      -- By definition `q` has the letters of `q.1`, with the darts renamed by `oldDart`, which
      -- respects flips and legs.
      discs.ofShapes.formsMaps.partitionFunction_eq_of_sum_fibre Sigma.fst (f := .map oldDart id)
        (injective_oldDart.prodMap Function.injective_id) (comm := fun _ => rfl)
        (legs := fun _ => rfl) (letters := fun _ => rfl) (entries := fun _ _ r _ => sum_eq r.1 r.2)

end PlaneNet

end

/- Original module Lib.Circuit.Defs -/
@[expose] public section

/-!
# Circuits: short lists

The folder `Lib.Circuit` supplies the computing for step 1 of the proof (Seed), which ends in a
diagonal argument: a ring of Boolean circuits evaluates a weighted count of graphs that describes
it. Data are written as bit strings (`Code`), on which circuits compute (`Basic`). A computation
is checked by constraints on pairs of variables (`Compile`, the main theorem), which can then be
drawn in the plane. `Logic`, `Arithmetic` and `FirstOrder` build circuits for given tests; `Local`,
`Shellsort`, `Sort` and `NextFit` spread tests over a ring of processors. Read the files in this
order; `Cost` is a tactic only.

This file defines a list padded to a fixed length (`places`), and by it counts the lists of bounded
length (`ShortList`), such as the half-edges at a vertex of degree at most four.
-/

open Finset

namespace Circuit

section ShortList
open Fintype (card)
variable {α β : Type} {Q : ℕ}

/-- Lists of at most `Q` values; the bound on the length gives them a binary code
(`Lib.Circuit.Code`). If `Q` is left out it is four: such lists hold the half-edges, with their
data, at a vertex of degree at most four. -/
abbrev ShortList (α : Type) (Q := 4) := {l : List α // l.length ≤ Q}

variable (Q) in
/-- The first `Q` entries of a list, padded with `none` if the list is shorter: `places 4 [a, b]` is
the array `(some a, some b, none, none)`. -/
abbrev places (l : List α) (i : Fin Q) : Option α := l[i.1]?

/-- A list of length at most `Q` is determined by its padding to `Q` places. -/
theorem places_injective : (fun l : ShortList α Q => places Q l.1).Injective :=
  fun l l' eq => Subtype.ext <|
    List.ext_getElem?' fun i hi => congrFun eq ⟨i, hi.trans_le (max_le l.2 l'.2)⟩

noncomputable instance [Fintype α] : Fintype (ShortList α Q) := .ofInjective _ places_injective

/-- There are at most `(card α + 1) ^ Q` lists of at most `Q` values in `α`. -/
theorem card_subtype_length_le [Fintype α] : card (ShortList α Q) ≤ (card α + 1) ^ Q := by
  simpa using Fintype.card_le_of_injective _ (places_injective (α := α))

theorem ShortList.length_le (x : ShortList α Q) : x.1.length ≤ Q := x.2

/-- The image of a short list under a map. -/
def ShortList.map (f : α → β) (l : ShortList α) : ShortList β := ⟨l.1.map f, by simpa using l.2⟩

end ShortList

end Circuit

end

/- Original module New.Seed.VertexModels.Labels -/
@[expose] public section

/-!
# Labelled vertex models

This file adds labels to a vertex model (`VertexModel`) so that a global structure on its graphs can
be tested locally, as a distance from a root is tested by comparing neighbours. Step 1 (the seed)
uses this twice: for a division into bounded pieces (`VertexReduction.Patches`) and for a
certificate of planarity (`VertexReduction.PatchReplacement`).

An edge is a *leg* (open edge) in `Λ` or has a name in `A`, and the data lie in `D`. Give sites
labels in `X` and edges labels in `L` (`VertexModel.labelled`). Edge labels are part of the data, so
both ends of an edge agree. If there is at least one leg and the sites have degree at most four and
form maps, then the configurations of the labelled model with one fixed label on the legs
(`labelledLegs`) are the configurations of the given model
with any labels on their sites and inner edges (`IsConfiguration.map_labelling`,
`exists_map_labelling_eq`). Main result (`FormsMaps.bijOn_labelling`): if each configuration has
exactly one labelling that passes a test `Θ`, then adding it is a bijection onto the labelled
configurations that pass.
-/

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {Λ A D L X : Type}

/-- The label of an edge: `w a` for the inner edge named `a`, and one arbitrary fixed label for each
leg (open edge). -/
noncomputable abbrev label [Nonempty L] (w : A → L) : Λ ⊕ A → L :=
  Sum.elim (fun _ => Classical.arbitrary L) w

/-- The data on the legs of a labelled model: the leg `i` has the datum `x i` and the fixed label
that `label` gives to all legs. -/
noncomputable abbrev labelledLegs [Nonempty L] (x : Λ → D) : Λ → D × L :=
  (x ·, Classical.arbitrary L)

namespace VertexModel

/-! ### Labelled models -/

variable (𝒮 : VertexModel (Λ ⊕ A) D)

variable (X L) in
/-- A labelled site: a site of `𝒮` of degree at most four, with a label in `X` on itself and labels
in `L` on its darts. These are the sites of the labelled model `labelled`. -/
@[ext] structure LabelledSite where
  /-- The underlying site of `𝒮`. -/
  site : 𝒮.Site
  /-- The label on the site itself, as opposed to those on its edges. -/
  siteLabel : X
  /-- The darts of the site, at most four (`ShortList`), each with a datum and a label. -/
  letters : ShortList (Dart (Λ ⊕ A) × D × L)
  /-- Dropping the labels gives the letters of the underlying site. -/
  lettersAt_eq : 𝒮.lettersAt site = letters.1.map (.map id Prod.fst)

open LabelledSite

variable {𝒮} in
/-- A labelled site is determined by its site and its labels. -/
theorem LabelledSite.eq_of_labels_eq {u u' : 𝒮.LabelledSite L X} (site : u.site = u'.site)
    (own : u.siteLabel = u'.siteLabel)
    (edges : u.letters.map (·.2.2) = u'.letters.map (·.2.2)) : u = u' := by
  -- The site tells the darts and the data of the letters, place by place.
  have data : 𝒮.lettersAt u.site = 𝒮.lettersAt u'.site := congrArg _ site
  rw [u.lettersAt_eq, u'.lettersAt_eq] at data
  refine LabelledSite.ext site own (Subtype.ext ?_)
  simp_all [ShortList.map, List.ext_getElem_iff, Prod.ext_iff]

section
variable [Fintype L] [Fintype X]

noncomputable instance : Fintype (𝒮.LabelledSite L X) :=
  .ofInjective (fun u => (u.site, u.siteLabel, u.letters.map (·.2.2))) fun _ _ eq =>
    eq_of_labels_eq congr($eq.1) congr($eq.2.1) congr($eq.2.2)

variable (X L) in
/-- The labelled model: the vertex model whose sites are the labelled sites. It has the edges of
`𝒮`, and the label of an edge is the second component of its datum in `D × L`, so in a
configuration both ends of an edge have the same label. -/
noncomputable abbrev labelled : VertexModel (Λ ⊕ A) (D × L) where
  Site := 𝒮.LabelledSite L X
  lettersAt u := u.letters

variable {𝒮}

/-- A labelled site has the darts of the underlying site. -/
theorem darts_labelled (u : (𝒮.labelled L X).Site) : darts _ u = 𝒮.darts u.site := by
  simp [darts, u.lettersAt_eq]

variable [Fintype Λ]

/-- Without its labels, a configuration of the labelled model is a configuration of `𝒮`. -/
theorem IsConfiguration.map_site {x m} (hm : (𝒮.labelled L X).IsConfiguration x m) :
    𝒮.IsConfiguration (Prod.fst ∘ x) (m.map site) :=
  excess_bind_map_eq (.map id Prod.fst) (fun _ => rfl) (fun u => congrArg _ u.lettersAt_eq)
    (Multiset.map_map ..) hm

/-- If the sites form maps, so do the labelled sites. -/
theorem FormsMaps.labelled {γ : ℕ} (maps : 𝒮.FormsMaps γ) : (𝒮.labelled L X).FormsMaps γ where
  ne_nil u := darts_labelled u ▸ maps.ne_nil u.site
  isMap hm := by simpa [darts_labelled] using maps.isMap hm.map_site

end

/-! ### Labellings of a set of sites -/

variable [Nonempty L] {𝒮} {x : Λ → D} {K : Finset 𝒮.Site}

section
variable (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (y : K → X) (w : A → L)

/-- Labelling a set `K` of sites of degree at most four: the site `v` gets the label `y v`, and the
inner edge `a` gets the label `w a` at both ends. -/
noncomputable def labelling : K ↪ 𝒮.LabelledSite L X where
  toFun v :=
    { site := v
      siteLabel := y v
      letters := .map (fun (d, a) => (d, a, label w d.1)) ⟨_, deg v⟩
      lettersAt_eq := by simp [ShortList.map, Function.comp_def] }
  inj' _ _ eq := Subtype.ext congr($(eq).site)

theorem map_site_labelling : (univ.map (labelling deg y w)).1.map site = K.1 :=
  (Multiset.map_map ..).trans K.1.attach_map_val

variable {w} in
/-- Only the labels of the edges that occur in `K` matter. -/
theorem labelling_congr {w' : A → L} (same : ∀ (v : K) a b, (.inr a, b) ∈ 𝒮.darts v → w a = w' a) :
    labelling deg y w = labelling deg y w' := by
  ext1 v
  refine LabelledSite.ext rfl rfl (Subtype.ext (List.map_congr_left ?_))
  rintro ⟨⟨i | a, b⟩, _⟩ mem
  · rfl
  · simp [same v a b (List.mem_map_of_mem mem)]

end

variable [Fintype Λ] [Fintype L] [Fintype X] (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)

/-- A configuration with any labels is a configuration of the labelled model. -/
theorem IsConfiguration.map_labelling (hK : 𝒮.IsConfiguration x K.1) (y : K → X) (w : A → L) :
    (𝒮.labelled L X).IsConfiguration (labelledLegs x) (univ.map (labelling deg y w)).1 := by
  -- Adding the labels to the letters commutes with flipping them.
  rw [IsConfiguration, PairsUp, lettersOf, ← Multiset.attach_bind_coe] at hK
  exact excess_bind_map_eq (fun (d, a) => (d, a, label w d.1)) (fun _ => rfl) (fun _ => rfl)
    (Multiset.map_map ..) hK

variable [Nonempty Λ] {γ : ℕ} (maps : 𝒮.FormsMaps γ)
include maps

/-- If there is at least one leg and the sites have degree at most four and form maps, then each
configuration of the labelled model with the fixed label on the legs (`labelledLegs`) is a
configuration `K` of `𝒮` with some labels `y` on its sites and `w` on the inner edges. -/
theorem exists_map_labelling_eq {J : Finset _}
    (hJ : (𝒮.labelled L X).IsConfiguration (labelledLegs x) J.1) :
    ∃ K : Finset _, 𝒮.IsConfiguration x K.1 ∧ ∃ (y : K → X) (w : A → L),
      univ.map (labelling deg y w) = J := by
  -- Without the labels the sites of `J` form a configuration `K`, with one member `g v` over `v`.
  have paired : 𝒮.IsConfiguration x (J.1.map site) := hJ.map_site
  let K : Finset 𝒮.Site := ⟨_, maps.nodup paired⟩
  choose g mem hg using fun v : K => Multiset.mem_map.1 v.2
  -- The data `η` depend on the edges only, and the labels are their second components.
  obtain ⟨η, inside, outside⟩ := hJ.exists_edge_data (maps.labelled.nodup_dartsOf hJ)
  let w (a) := (η (.inr a)).2
  have labels : ∀ e, label w e = (η e).2 := by simp [w, outside]
  have data (v) : ∀ c ∈ (g v).letters.1, c.2 = η c.1.1 := inside (g v) (mem v)
  -- So `g v` is the site `v` with the label `w a` on each inner edge `a`.
  have same (v) : g v = labelling deg (siteLabel ∘ g) w v :=
    eq_of_labels_eq (hg v) rfl <| by
      simp +contextual [labelling, ShortList.map, ← hg, lettersAt_eq, labels, ← data v]
  have subset : univ.map (labelling deg (siteLabel ∘ g) w) ⊆ J :=
    forall_mem_map.2 fun v _ => same v ▸ mem v
  exact ⟨K, paired, _, w, eq_of_subset_of_card_le subset (by simp [K])⟩

/-- **Labelling.** Let `𝒮` have at least one leg, let its sites have degree at most four and form
maps, and let `Θ` be a test on sets of labelled sites. Suppose that each configuration `K` has
exactly one labelling that passes, the one with the labels `y K` and `w K`. Then adding these labels
is a bijection from the configurations of `𝒮` onto the configurations of the labelled model that
pass and have the fixed label on the legs (`labelledLegs`). -/
theorem FormsMaps.bijOn_labelling {Θ : _ → Prop} {y : ∀ K : Finset 𝒮.Site, K → X}
    {w : Finset 𝒮.Site → A → L}
    (passes : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → Θ (univ.map (labelling deg (y K) (w K))))
    (unique : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → ∀ y' w',
      Θ (univ.map (labelling deg y' w')) → labelling deg y' w' = labelling deg (y K) (w K)) :
    Set.BijOn (fun K => univ.map (labelling deg (y K) (w K))) {K | 𝒮.IsConfiguration x K.1}
      {J | (𝒮.labelled L X).IsConfiguration (labelledLegs x) J.1 ∧ Θ J} := by
  refine ⟨fun K hK => ?maps, fun K _ K' _ same => ?injective, fun J ⟨hJ, valid⟩ => ?onto⟩
  case maps => exact ⟨IsConfiguration.map_labelling deg hK .., passes K hK⟩
  case injective => simpa only [map_site_labelling, val_inj] using congr($(same).1.map site)
  case onto =>
    obtain ⟨K, hK, y', w', rfl⟩ := exists_map_labelling_eq deg maps hJ
    exact ⟨K, hK, by rw [unique K hK y' w' valid]⟩

end VertexModel

end PlaneNet

end

/- Original module New.Seed.VertexReduction.Weight -/
@[expose] public section

/-!
# Weights modulo one

This file sets up the ring of entries of vertex models and its evaluation in `ℝ / ℤ`. Step 1 (Seed)
writes a number as a sum over graphs of powers of `-1/2`, shrinks the graphs while it drops terms
that are integers or tiny, and reaches a number near itself plus `1/2` modulo one. Extra variables
keep the accounts. A *weight* is a real Laurent polynomial (`Weight c`); its exponents
are *counters*, which add up over the sites of a graph, and *caps* in `ℕ` bound them from above.
The *reading* (`Weight.read`) adds modulo one the coefficients at exponents within the caps.
A *term* is `(-2) ^ (-q)` times a monomial with first exponent `q`. If `q + χ ≥ 2 n` at each site,
for a second exponent `χ`, the *credit*, then the cap `n V` on both ignores all graphs with more
than `V` sites. To reduce vertices is to lower `V` at a small error.

A reduction step cuts the graph into bounded pieces (*patches*) and redraws them by the patch lemma;
the head of `VertexReduction.Defs` has the idea, with numbers. Let a patch have `ℓ` *ports* (darts
that leave it) and the entry `f / (-2) ^ q`, with an integer `f`. It is written as a sum of parts
`(-2) ^ (j - q) * g / (-2) ^ p` (`VertexReduction.PatchReplacement`). Three new counters are put in
front of the old ones, so that the exponents are `q', χ', π, q, χ, …`. They get one cap, and `h` is
the price of a new vertex. The main result is the second row.

| counter      | a patch adds  | the cap drops                             |
|--------------|---------------|-------------------------------------------|
| `π`, ports   | `h ℓ`         | nothing (`DiscModel.read_patchValue_eq`)  |
| `χ'`, credit | `h ℓ - q + j` | integers (`read_cons_of_mem_twoAdic`)     |
| `q'`, halves | `q - j + p`   | tiny terms (`VertexReduction.Truncation`) |
-/

open Finset AddMonoidAlgebra
open Matrix (vecCons vecTail)

namespace PlaneNet

/-- The integer exponent vector of a Laurent monomial in `c` variables. Its entries are called
counters, as they add up when monomials are multiplied. -/
abbrev Exponent (c : ℕ) := Fin c → ℤ

/-- A weight: a real Laurent polynomial in `c` variables. Weights are the entries of tables of
vertex models; the variables count quantities over the sites of a configuration. -/
abbrev Weight (c : ℕ) := AddMonoidAlgebra ℝ (Exponent c)

variable {c m X : ℕ} {q a : ℤ} {τ : Exponent c} {cap : Fin c → ℕ}

variable (q τ) in
/-- The monomial with the exponents `τ` and the coefficient `1 / (-2) ^ q`; here `q` need not be one
of the exponents. As `q` varies, its integer multiples are the monomials with dyadic rational
coefficients. The base is `-2` since every integer, of either sign, is a sum of different powers
of `-2`. -/
noncomputable def dyadic : Weight c := single τ ((-2) ^ (-q))

/-- A term: the monomial with the exponents `τ` and the coefficient `1 / (-2) ^ q`, where `q` is the
first exponent. -/
noncomputable abbrev term (τ : Exponent (c + 1)) : Weight (c + 1) := dyadic (τ 0) τ

/-- In a product of two dyadic monomials the powers of `-1/2` and the exponents add. -/
theorem dyadic_mul {q' τ'} : dyadic q τ * dyadic q' τ' = dyadic (q + q') (τ + τ') := by
  simp [dyadic, zpow_add₀, -neg_add_rev, neg_add]

/-- A product of terms is the term with the sum of the exponents. -/
theorem prod_term {J : Type} (s : Finset J) (τ : J → Exponent (c + 1)) :
    ∏ j ∈ s, term (τ j) = term (∑ j ∈ s, τ j) := by
  induction s using Finset.cons_induction with
  | empty => simp [dyadic, one_def]
  | cons => simp only [prod_cons, sum_cons, term, dyadic_mul, Pi.add_apply, *]

/-- A factor `(-2) ^ m` cancels against the denominator. -/
theorem neg_two_pow_mul_smul_dyadic : ((-2) ^ m * a) • dyadic q τ = a • dyadic (q - m) τ := by
  simp [dyadic, zpow_sub₀, div_eq_mul_inv, mul_assoc, mul_left_comm]

/-- The vectors between `-X` and `X` are those whose entries have absolute value at most `X`. -/
theorem Exponent.mem_Icc : τ ∈ Icc (-X : Exponent c) X ↔ ∀ i, |τ i| ≤ X := by
  simp [Pi.le_def, abs_le, forall_and]

instance : Nonempty (Icc (-X : Exponent c) X) := ⟨0, by simp⟩

/-- There are `(2 X + 1) ^ c` exponent vectors with entries of absolute value at most `X`. -/
theorem Exponent.card_Icc : #(Icc (-X : Exponent c) X) = (2 * X + 1) ^ c := by
  simp [Pi.card_Icc]
  congr
  omega

namespace Weight

/-! ### Reading modulo one -/

variable (cap) in
/-- The reading with the caps (upper bounds) `cap`: the sum modulo one of the coefficients of the
monomials none of whose exponents exceeds its cap. In one variable with the cap `1`,
`3 - X / 2 + X ^ 2 / 4` reads `1 / 2`. -/
noncomputable def read : Weight c →+ UnitAddCircle :=
  .mk' (·.coeff.sum fun τ x => if ∀ i, τ i ≤ cap i then (x : UnitAddCircle) else 0)
    (by simp [Finsupp.sum_add_index', ite_add_zero])

/-- The ring homomorphism that puts the first variable equal to `1`, that is, drops the first
counter. -/
noncomputable def forget : Weight (c + 1) →+* Weight c :=
  mapDomainRingHom ℝ (.mk' (· ∘ .succ) fun _ _ => rfl)

/-- A monomial reads as its coefficient if it is within the caps, and as zero otherwise. -/
@[simp] theorem read_dyadic : read cap (dyadic q τ) =
    if ∀ i, τ i ≤ cap i then (((-2) ^ (-q) : ℝ) : UnitAddCircle) else 0 := by
  simp [read, dyadic]

/-- Dropping the first counter leaves the coefficient unchanged. -/
@[simp] theorem forget_dyadic {τ : Exponent (c + 1)} :
    forget (dyadic q τ) = dyadic q (vecTail τ) :=
  mapDomain_single

/-- A power of `-2` with an exponent `a ≥ 0` is an integer, so it vanishes in `ℝ / ℤ`. -/
theorem coe_neg_two_zpow_eq_zero (ha : 0 ≤ a) : (((-2) ^ a : ℝ) : UnitAddCircle) = 0 := by
  lift a to ℕ using ha
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨(-2) ^ a, by simp⟩

/-- A cap on the first exponent of a monomial changes nothing if, within the other caps, this
exponent is within its cap. -/
theorem read_cons_dyadic {τ : Exponent (c + 1)} (kept : (∀ i, vecTail τ i ≤ cap i) → τ 0 ≤ m) :
    read (vecCons m cap) (dyadic q τ) = read cap (dyadic q (vecTail τ)) := by
  have within : (∀ i, τ i ≤ vecCons m cap i) ↔ ∀ i, vecTail τ i ≤ cap i :=
    Fin.forall_fin_succ.trans (and_iff_right_of_imp kept)
  simp only [read_dyadic, within]

/-- If `I * m ≤ V`, the caps `V` keep a product of `I` terms with the exponents `a j ≤ m` and `m`,
so it reads as its coefficient. This shows that the caps of `DiscModel.valueModOne` drop nothing
before the vertices are reduced. -/
theorem read_prod_term {I V : ℕ} {a : Fin I → ℕ} (ha : ∀ j, a j ≤ m) (hV : I * m ≤ V) :
    read ![V, V] (∏ j, term ![a j, m]) = (∏ j, ((-2) ^ a j)⁻¹ : ℝ) := by
  have halves : ∑ j, a j ≤ V := by grw [ha, Fin.sum_const, smul_eq_mul, hV]
  zify at hV
  simp [prod_term, halves, hV, prod_pow_eq_pow_sum, ← Nat.cast_sum]

/-! ### New counters

A patch with `ℓ` ports has an entry `f / (-2) ^ q` times a monomial, with an integer `f`. Let each
port bring a fixed amount to a new exponent `π` (`portTerm`), and write the entry as a fraction with
the denominator `(-2) ^ π`. When the patch is redrawn, `f` becomes a sum of integer digits times
powers `(-2) ^ j`. The numerator of such a part has `χ = π - q + j` factors `2`, which a further
exponent, the new credit, records (`twoAdic`). -/

/-- The term with the exponents `τ`, times the power `m` of a new first variable. This variable
counts the ports (darts that leave a patch) when a plane graph is divided into patches. -/
noncomputable abbrev portTerm (m : ℕ) (τ : Exponent (c + 1)) : Weight (c + 2) :=
  dyadic (τ 0) (vecCons m τ)

/-- In a product of terms with a count of ports, the counts and the exponents add. -/
theorem prod_portTerm {J : Type} (s : Finset J) (m : J → ℕ) (τ : J → Exponent (c + 1)) :
    ∏ j ∈ s, portTerm (m j) (τ j) = portTerm (∑ j ∈ s, m j) (∑ j ∈ s, τ j) := by
  induction s using Finset.cons_induction with
  | empty => simp [dyadic, one_def]
  | cons => simp [portTerm, dyadic_mul, *]

/-- Weights with the first exponents `χ, π` (`τ 0, τ 1`) whose coefficients are multiples of
`2 ^ (χ - π)`: the subring generated by the monomials `dyadic (π - χ) τ`. Read a coefficient as a
fraction with the denominator `(-2) ^ π` whose numerator has at least `χ` factors `2`; it is an
integer if `χ ≥ π`. -/
noncomputable def twoAdic : Subring (Weight (c + 2)) :=
  .closure (.range fun τ => dyadic (τ 1 - τ 0) τ)

/-- **Dropping integers.** Let the coefficients of `w` at the first exponents `χ, π` be multiples of
`2 ^ (χ - π)` (`twoAdic`). If `χ` gets the same cap `cap 0` as `π`, this drops monomials with
integer coefficients only, which vanish modulo one. So the reading (`read`) is that of `w` with the
first variable put to `1`. -/
theorem read_cons_of_mem_twoAdic {cap : Fin (c + 1) → ℕ} {w} (mem : w ∈ twoAdic) :
    read (vecCons (cap 0) cap) w = read cap (forget w) := by
  -- Both sides are additive in `w`, so check this on products of generators. These are generators.
  refine AddMonoidHom.eqOn_closure (g := (read _).comp forget.toAddMonoidHom)
    (fun x product => ?_) (Subring.mem_closure_iff.1 mem)
  obtain ⟨τ, rfl⟩ : ∃ τ : Exponent _, dyadic (τ 1 - τ 0) τ = x := by
    induction product using Submonoid.closure_induction with
    | mem _ generator => exact generator
    | one => exact ⟨0, by simp [dyadic, one_def]⟩
    | mul _ _ _ _ left right =>
      obtain ⟨⟨τ, rfl⟩, τ', rfl⟩ := left, right
      exact ⟨τ + τ', by simp [dyadic_mul, add_sub_add_comm]⟩
  change read _ (dyadic _ τ) = read _ (forget (dyadic _ τ))
  rw [forget_dyadic]
  obtain low | high := le_total (τ 0) (τ 1)
  · -- Within the cap on `π` we have `χ ≤ π ≤ cap 0`.
    exact read_cons_dyadic fun within => low.trans (within 0)
  · -- The coefficient is an integer.
    simp [coe_neg_two_zpow_eq_zero (sub_nonneg.2 high)]

end Weight

end PlaneNet

end

/- Original module Lib.Circuit.Code -/
@[expose] public section

/-!
# Binary codes of finite data

This file fixes how finite data are written as bit strings, so that the circuits of step 1 (Seed)
can read and write them (`Lib.Circuit.Basic`). A *code* on a type `α` (`HasCode`, the main object)
writes each value as a string of `size α` bits, its *codeword*. Being a codeword must be a
conjunction of conditions on two bits each (`IsCheckedOnPairs`). So constraints on pairs of
variables, the form to which `Lib.Circuit.Compile` reduces all circuits, can say that guessed bits
spell a value.

A bit has length `1` and a number below `2 ^ n` length `n`. Lengths add for pairs, a function
`J → α` has `card J * size α` bits, and an optional value has one bit more than the value. Optional
values, disjoint unions and lists of bounded length (`ShortList`) are coded as subsets of such
types (`HasCode.comap`). A codeword may be filled up with zeros to a given length (`paddedCode`),
and the order `codeOrder` of the codewords serves to sort any coded data. The file begins with
arrays `J → Option α`, whose places may be empty; such an array stands for the multiset of its
entries (`items`), which is how circuits handle multisets.

Reference: Jeavons, Cohen, Cooper, Constraints, consistency and closure, Artificial Intelligence
101, 1998 (decomposable relations).
-/

open Finset
open Fintype (card)

theorem Multiset.map_finsetSum {α β J : Type} (f : α → β) (m : J → Multiset α) (s : Finset J) :
    (∑ j ∈ s, m j).map f = ∑ j ∈ s, (m j).map f :=
  map_sum (mapAddMonoidHom f) ..

namespace Circuit

variable {α β J K : Type} [Fintype J] [Fintype K] {n Q : ℕ}

/-! ### Arrays and lists -/

section Items
variable (x : J → Option α)

/-- The multiset of the entries of an array `x` whose places `j` may be empty (`x j = none`), with
multiplicities: the array `(some a, none, some a)` has the items `{a, a}`. -/
def items : Multiset α := univ.1.filterMap x

@[simp] theorem mem_items {a} : a ∈ items x ↔ ∃ j, x j = some a := by
  simp [items]

/-- The sum of `f` over the entries of an array is the sum over all places, an empty place
contributing `0`. -/
theorem sum_map_items {M : Type} [AddCommMonoid M] (f : α → M) :
    ((items x).map f).sum = ∑ j, (x j).elim 0 f := by
  rw [items, Multiset.filterMap_eq_bind, Multiset.map_bind, Multiset.sum_bind]
  refine sum_congr rfl fun j _ => ?_
  cases x j <;> simp

/-- The multiset of entries is the sum of the singletons at the nonempty places. -/
theorem items_eq_sum : items x = ∑ j, (x j).elim 0 ({·}) := by
  rw [← sum_map_items, Multiset.sum_map_singleton]

/-- An array has at most as many entries as places. -/
theorem card_items_le : (items x).card ≤ card J := by
  grw [items, ← coe_toList, Multiset.filterMap_coe, Multiset.coe_card, List.length_filterMap_le]
  simp

/-! Each operation on multisets below is an operation on arrays. The tactic `first_order` rewrites
with these equations, so that circuits meet no multisets but those of the form `items x`. -/

theorem singleton_eq_items (a : α) : {a} = items fun _ : Fin 1 => some a := by
  simp [items_eq_sum]

theorem map_univ_eq_items (f : J → α) : univ.1.map f = items fun j => some (f j) :=
  (congrFun (Multiset.filterMap_eq_map f) _).symm

/-- For the sum of the entries, add over the places. -/
theorem sum_items [AddCommMonoid α] : (items x).sum = ∑ j, (x j).elim 0 id := by
  rw [← sum_map_items, Multiset.map_id]

theorem map_items (f : α → β) : (items x).map f = items fun j => (x j).map f :=
  Multiset.map_filterMap ..

/-- A filter empties the places whose entries fail the test. -/
theorem filter_items (r : α → Prop) {_ : DecidablePred r} :
    (items x).filter r = items fun j => (x j).elim none fun a => if r a then some a else none := by
  rw [items, items, Multiset.filter_filterMap]
  congr with j : 1
  cases x j <;> simp [Option.filter]

/-- For a sum, put two arrays side by side. -/
theorem items_add_items (y : K → Option α) : items x + items y = items (Sum.elim x y) := by
  simp [items_eq_sum]

/-- For a multiple, repeat the array. -/
theorem nsmul_items (n : ℕ) : n • items x = items fun p : Fin n × J => x p.2 := by
  simp [items_eq_sum, Fintype.sum_prod_type]

/-- For a case distinction, put two arrays side by side and empty the one that does not apply. -/
theorem optionElim_items (o : Option β) (y : β → K → Option α) :
    o.elim (items x) (items <| y ·) =
      items (Sum.elim (fun j => o.elim (x j) fun _ => none) fun k => o.elim none (y · k)) := by
  cases o <;> simp [items_eq_sum]

/-- For a sum over the entries, replace each entry `a` by the array `f a`, and each empty place by
an empty array. -/
theorem bind_items (f : α → K → Option β) :
    (items x).bind (items <| f ·) = items fun p : J × K => (x p.1).elim none (f · p.2) := by
  rw [Multiset.bind, Multiset.join, sum_map_items, items_eq_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  cases h : x j <;> simp [h, items_eq_sum]

end Items

/-- The entries of a list of length at most `Q`, padded to `Q` places, are the elements of the
list. -/
theorem items_places {l : List α} (le : l.length ≤ Q) : items (places Q l) = l := by
  induction l generalizing Q with
  | nil => simp [items_eq_sum]
  | cons a l ih =>
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    rw [← Multiset.cons_coe, ← ih (Nat.le_of_succ_le_succ le)]
    simp [items_eq_sum, Fin.sum_univ_succ, places]

theorem ShortList.coe_eq_items (l : ShortList α Q) : l.1 = items fun i : Fin Q => l.1[i.1]? :=
  (items_places l.length_le).symm

/-- That a short list increases is a condition on pairs of places. -/
theorem ShortList.pairwise_iff (l : ShortList α Q) {r : α → α → Prop} :
    l.1.Pairwise r ↔ ∀ p q : Fin Q, p < q → ∀ u ∈ l.1[p.1]?, ∀ v ∈ l.1[q.1]?, r u v := by
  simp +contextual [List.pairwise_iff_getElem, Fin.forall_iff, List.getElem?_eq_some_iff]
  grind [l.length_le]

/-- An array whose empty places come last is a padded list. -/
theorem exists_places_eq {y : Fin Q → Option α}
    (last : ∀ p q, q ≤ p → (y p).isSome → (y q).isSome) :
    ∃ l : ShortList α Q, places Q l.1 = y := by
  -- If `n` places are filled, these are the first `n`. List their entries.
  let n := #{j | (y j).isSome}
  have filled {j : Fin Q} : j < n ↔ (y j).isSome := Fin.lt_card_filter_univ_iff_apply_of_imp _ last
  have le : n ≤ Q := by simpa using card_le_univ {j | (y j).isSome}
  refine ⟨⟨.ofFn fun i => (y (i.castLE le)).get (filled.1 i.2), by simpa⟩, funext fun j => ?_⟩
  simp +contextual [List.getElem?_ofFn, filled]

/-! ### Codes -/

/-- Let each *variable* `var u` be a function of a state `y`. The variables are *checked on pairs*
if values `η u`, any two of which occur together in some state, all occur in one state. In other
words, the families of values that occur are the solutions of constraints on pairs of variables. -/
def IsCheckedOnPairs {ι Y D : Type} (var : ι → Y → D) : Prop :=
  ∀ η : ι → D, (∀ u v, ∃ y, η u = var u y ∧ η v = var v y) →
    ∃ y, ∀ u, η u = var u y

/-- A binary code on a nonempty type `α`: an injective map to the bit strings indexed by a fixed
finite type, whose image, the set of *codewords*, is defined by conditions on pairs of bits. The
numbers below `7` in binary are not an example: any two bits of `111` occur together in one of
`110`, `101`, `011`, but `111` is no codeword. So numbers are coded only below a power of two. -/
class HasCode (α : Type) where
  /-- The positions of the bits. -/
  BitIndex : Type
  [fintypeBitIndex : Fintype BitIndex]
  [nonempty : Nonempty α]
  /-- The bits of a value. -/
  code : α → BitIndex → Bool
  code_injective : code.Injective
  /-- A string is a codeword if any two of its bits occur together in a codeword. -/
  isCheckedOnPairs_code : IsCheckedOnPairs fun p a => code a p

attribute [instance_reducible, instance] HasCode.fintypeBitIndex
attribute [instance low] HasCode.nonempty
export HasCode (BitIndex code code_injective isCheckedOnPairs_code)

/-- The number of bits in the code of a value of `α`. -/
def size (α : Type) [HasCode α] : ℕ := card (BitIndex α)

/-- The code on `α` that writes `a` as the codeword of `f a`. The hypothesis `onto` says that the
image of `f` is itself cut out by conditions on two bits: it contains each `b` whose codeword
agrees, at any two positions, with that of some element of the image. See `Option α` below. -/
abbrev HasCode.comap [HasCode β] [Nonempty α] (f : α → β) (injective : f.Injective)
    (onto : ∀ b, (∀ p q, ∃ a, code b p = code (f a) p ∧ code b q = code (f a) q) → ∃ a, f a = b) :
    HasCode α where
  BitIndex := BitIndex β
  code := code ∘ f
  code_injective := code_injective.comp injective
  isCheckedOnPairs_code u pairs := by
    obtain ⟨b, hb⟩ := isCheckedOnPairs_code u fun p q => (pairs p q).imp' f fun _ => id
    obtain ⟨a, rfl⟩ := onto b (by simpa [hb] using pairs)
    exact ⟨a, hb⟩

instance : HasCode Bool where
  BitIndex := Unit
  code w _ := w
  code_injective _ _ eq := congrFun eq ()
  isCheckedOnPairs_code u _ := ⟨u (), fun _ => rfl⟩

noncomputable instance : HasCode Prop :=
  .comap _ Equiv.propEquivBool.injective fun b _ => Equiv.surjective _ b

variable [HasCode α] [HasCode β]

instance : HasCode (α × β) where
  BitIndex := BitIndex α ⊕ BitIndex β
  code x := Sum.elim (code x.1) (code x.2)
  code_injective := by simp [Function.Injective, Sum.elim_eq_iff, code_injective.eq_iff]
  isCheckedOnPairs_code u pairs := by
    obtain ⟨a, ha⟩ : ∃ a, ∀ p, u (.inl p) = code a p :=
      isCheckedOnPairs_code _ fun p q => (pairs (.inl p) (.inl q)).imp' Prod.fst fun _ => id
    obtain ⟨b, hb⟩ : ∃ b, ∀ p, u (.inr p) = code b p :=
      isCheckedOnPairs_code _ fun p q => (pairs (.inr p) (.inr q)).imp' Prod.snd fun _ => id
    exact ⟨(a, b), Sum.rec ha hb⟩

instance : HasCode (J → α) where
  BitIndex := J × BitIndex α
  code x p := code (x p.1) p.2
  code_injective _ _ eq := funext fun j => code_injective (funext (congrFun eq ⟨j, ·⟩))
  isCheckedOnPairs_code u pairs := by
    have part (j) : ∃ a, ∀ p, u (j, p) = code a p :=
      isCheckedOnPairs_code _ fun p q => (pairs (j, p) (j, q)).elim fun x bits => ⟨x j, bits⟩
    choose x hx using part
    exact ⟨x, fun p => hx p.1 p.2⟩

@[simp] theorem card_bitIndex : card (BitIndex α) = size α := rfl
@[simp] theorem size_bool : size Bool = 1 := rfl
@[simp] theorem size_prop : size Prop = 1 := rfl
@[simp] theorem size_prod : size (α × β) = size α + size β := Fintype.card_sum
@[simp] theorem size_pi : size (J → α) = card J * size α := Fintype.card_prod ..

/-- Data with a code are finite. -/
noncomputable instance (priority := low) : Fintype α :=
  @Fintype.ofFinite α (.of_injective code code_injective)

/-- An optional value is coded by a bit that says whether it is present, then by the value or a
fixed value `c`. The conditions on two bits are those of `α` and: if the first bit is `0`, then
the bit at `p` is that of `c`. For `Option Bool` the codewords are `0c`, `10` and `11`. -/
noncomputable instance : HasCode (Option α) :=
  .comap (fun o => (o.isSome, o.getD (Classical.arbitrary α)))
    (by rintro (_ | _) (_ | _) <;> simp) <| by
    rintro ⟨_ | _, a⟩ pairs
    · -- Together with the first bit `0`, each bit occurs in the code of `none` only.
      refine ⟨none, Prod.ext rfl (code_injective (funext fun p => ?_))⟩
      obtain ⟨_ | _, ⟨⟩, bit⟩ := pairs (.inl ()) (.inr p)
      exact bit.symm
    · exact ⟨a, rfl⟩

/-- An element of a disjoint union is coded as two optional values, exactly one of them present. -/
noncomputable instance : HasCode (α ⊕ β) :=
  .comap (fun x => (x.getLeft?, x.getRight?)) (by rintro (_ | _) (_ | _) <;> simp) <| by
    -- Look at the two bits that say which values are present.
    rintro ⟨a, b⟩ pairs
    obtain ⟨e, left : a.isSome = e.getLeft?.isSome, right : b.isSome = e.getRight?.isSome⟩ :=
      pairs (.inl (.inl ())) (.inr (.inl ()))
    cases a <;> cases b <;> cases e <;> simp_all

/-- A number below a power of two is coded by its binary digits. -/
instance : HasCode (Fin (2 ^ n)) where
  BitIndex := Fin n
  code a i := a.1.testBit i
  code_injective a b eq := by
    simpa [Nat.ofBits_testBit, Nat.mod_eq_of_lt, Fin.val_inj] using congrArg Nat.ofBits eq
  isCheckedOnPairs_code u _ := ⟨Fin.ofBits u, by simp⟩

instance {α : Type} : Nonempty (ShortList α Q) := ⟨[], by simp⟩

/-- A list of at most `Q` values is coded as `Q` optional values, its entries coming first. -/
noncomputable instance : HasCode (ShortList α Q) :=
  .comap _ places_injective fun y pairs => exists_places_eq fun i j _ => by
    -- The empty places of `y` come last, as any two places are filled or empty as in some such
    -- list.
    obtain ⟨l, hi, hj⟩ : ∃ l : ShortList α Q,
        (y i).isSome = l.1[i.1]?.isSome ∧ (y j).isSome = l.1[j.1]?.isSome :=
      pairs (i, .inl ()) (j, .inl ())
    simp only [hi, hj, isSome_getElem?]
    omega

/-- Strings of `n` bits. -/
abbrev Bits (n : ℕ) := Fin n → Bool

variable (n) in
/-- The codeword of `a` as a string of `n` bits: its bits in a fixed order, followed by zeros. It is
meant for `size α ≤ n`; a longer codeword is cut off. -/
noncomputable def paddedCode (a : α) : Bits n := fun i =>
  if h : i < size α then code a ((Fintype.equivFinOfCardEq card_bitIndex).symm ⟨i, h⟩) else false

/-- A value is determined by its padded codeword, if there is room for all bits. -/
theorem paddedCode_injective (fits : size α ≤ n) : (paddedCode n : α → _).Injective :=
  fun a b eq => code_injective <| funext fun p => by
    simpa [paddedCode] using congrFun eq ((Fintype.equivFinOfCardEq card_bitIndex p).castLE fits)

variable (α) in
/-- The order of the codewords, read as binary numbers. It gives every coded type an order that
circuits can decide, for sorting (`Lib.Circuit.Sort`). -/
noncomputable abbrev codeOrder : LinearOrder α :=
  .lift' (fun a => Fin.ofBits (paddedCode (size α) a)) fun _ _ eq =>
    paddedCode_injective le_rfl (funext fun i => by simpa using congr(($eq).1.testBit i))

/-- The codewords are strictly and totally ordered. -/
instance (priority := low) : IsStrictTotalOrder α (codeOrder α).lt :=
  letI := codeOrder α
  inferInstance

@[simp] theorem size_option : size (Option α) = 1 + size α := size_prod (α := Bool)
@[simp] theorem size_sum : size (α ⊕ β) = size (Option α) + size (Option β) := size_prod
@[simp] theorem size_fin_two_pow : size (Fin (2 ^ n)) = n := Fintype.card_fin n

@[simp] theorem size_shortList : size (ShortList α Q) = Q * size (Option α) :=
  size_pi.trans (by rw [Fintype.card_fin])

attribute [irreducible] size

end Circuit

end

/- Original module New.Seed.VertexReduction.Defs -/
@[expose] public section

/-!
# Disc models and vertex reduction

This file opens the folder `VertexReduction`, one half of step 1 (Seed). If every
functional induces a tree metric, products of partition functions over plane graphs can be
approximated modulo one by such products with far fewer vertices. The statement is
`ReducesVertices`, at the end of this file, and the main theorem is `eventually_reducesVertices_mul`
in `Main`. A *reduction step* cuts the graphs into bounded pieces (`Patches`), reads each piece as a
network (`PatchNetwork`), replaces it by the patch lemma (`DegreeReduction`, `PatchReplacement`) and
drops the tiny terms (`Truncation`); read in this order, after `Weight` (the ring of entries, read
modulo one).

*Why modulo one.* An entry is `(-2) ^ (-q)` times a Laurent monomial (`term`) whose exponents keep
accounts, and a value adds in `ℝ / ℤ` the coefficients at exponents within given *caps*
(`Weight.read`). The patch lemma is a congruence `μ f ≡ u + d` modulo `2 ^ b` for each multiple of
the count `f` of a piece, with `u` on few vertices and a small error `d`. Take `μ = 2 ^ (b - q)` and
divide by `2 ^ b`: the unknown multiple of `2 ^ b` becomes an integer and the error tiny, so
`f / 2 ^ q` is near `u / 2 ^ b` modulo one. Thus `4 * 5 ≡ 3 + 1` modulo `16` gives
`5 / 4 ≡ 3 / 16 + 1 / 16`.

*Many pieces.* Congruences modulo one cannot be multiplied: `5 / 2 ≡ 3 / 2 ≡ 1 / 2`, but
`15 / 4 ≢ 1 / 4`. So each count is first expanded exactly, `f = ∑ (-2) ^ j z j`, where a *digit*
`z j` is an integer and also a sum of dyadic multiples of counts on few vertices and of tiny
errors, as the congruences
for the places `j` and `j + 1` show (`IsPlanarCount.exists_digits`). Multiply out. A choice of one
digit for each piece gives `(-2) ^ (∑ j - ∑ q)` times an integer, which may be dropped if
`∑ j ≥ ∑ q`. With `5 = 1 + 4` and `3 = 1 - 2 + 4` the places `(0, 0)` and `(0, 1)` remain, and
`15 / 4 ≡ 1 / 4 - 2 / 4`. In what remains `∑ j - ∑ q` is bounded, so a product with many errors,
and so with many vertices, is tiny. An exponent, the *credit*, keeps this account: a piece adds
`j - q` to it and a fixed price for each *port* (a half-edge that leaves the piece), and its cap is
at least the price of all ports. `Weight` has a table of the exponents.
The base is `-2` as every integer is a sum of different powers of `-2`.

*Why this is absurd.* One step divides the number of vertices by any fixed `g` and multiplies the
*size*, the bit length of names of edges, by `16`. So `l` steps with `g = 16 ^ C` multiply the size
by `z = 16 ^ l` and divide the vertices by `z ^ C`, which removes any fixed polynomial overhead. An
evaluator of models has such an overhead only, and so two evaluators can be made to evaluate each
other's reductions. The folder `Diagonalization` carries this out.

## Glossary

* *weight*, *counter*, *term*, *cap*, *reading* (`Weight`): see the head of that file.
* *disc model* (`DiscModel`): a vertex model whose configurations are connected plane graphs of
  degree at most four, with the legs (open edges) on the rim in their order. Its *sites* are the
  possible vertices, and a configuration has one site for each vertex of its graph.
* *value with `V` sites* (`DiscModel.valueModOne`): a product of values of copies modulo one, with
  caps proportional to `V`. Products of more than `V` entries do not count, nor do some others.
* *patch*, *port* (`Patches`): a connected piece of bounded size; a dart that leaves it.
* *gain* (`Patches`): a power of two `G` such that a graph with `i` vertices has at most `8 i / G`
  ports besides its legs.
-/

open Finset Circuit
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

/-- The constant string of length `n + 1` given by one bit. The data on edges are strings, and a leg
carries a single bit in this form. -/
def constantString {n : ℕ} : Bool ↪ Bits (n + 1) := ⟨fun b _ => b, fun _ _ eq => congrFun eq 0⟩

/-- A disc model of size `t`: a vertex model whose configurations are connected plane graphs of
degree at most four, with `e + 1` legs on the rim in their order. The entries are terms (`term`)
with `c + 2` exponents (`Exponent`). The first, `q`, is the power of `-1 / 2` in the coefficient.
With the second, the *credit* `χ`, it has `q + χ ≥ 2 t ^ 4`: a site is paid for by a small
coefficient or by credit, so that caps on both bound the number of sites in a product. The size is a
bit length: names of edges and exponents have `t` bits, while data have `t ^ 4 + 1` bits, room for
many names and exponent vectors. The numerals are room: a reduction step writes old names, data and
labels into the new data, and the growth from `t` to `16 t` makes space (`PatchReplacement` has the
budget). What matters is that data are polynomial in `t` and that a step costs a constant factor in
`t`. The number `c` counts the exponents besides `q, χ`. For example,
take `t ≥ 18`, two legs, and for each bit a site that puts it on both, with `(q, χ) = (1, 2 t ^ 4)`.
The value is this term, with the coefficient `-1 / 2`, on equal bits and `0` otherwise. In use the
first disc model, before any reduction step, is a circuit drawn on a planar grid. -/
structure DiscModel (e t c : ℕ) where
  /-- The names of the inner edges, those that are not legs. -/
  Name : Type
  [fintypeName : Fintype Name]
  /-- The sites and their letters. -/
  vertexModel : VertexModel (Fin (e + 1) ⊕ Name) (Bits (t ^ 4 + 1))
  /-- The exponents of the entry of a site. -/
  exponent : vertexModel.Site → Exponent (c + 2)
  /-- Exponents have at most `t` bits. -/
  abs_le (s i) : |exponent s i| ≤ (2 ^ t : ℕ)
  /-- A site costs at least `2 t ^ 4` factors `1 / 2`, less its credit, the second exponent. -/
  cost_le (s) : 2 * t ^ 4 ≤ exponent s 0 + exponent s 1
  /-- Nonempty families of sites whose inner darts pair up, with the leg `0` at most once, are
  discs. -/
  formsDiscs : FormsDiscs vertexModel.darts
  /-- A site has degree at most four. -/
  length_le (s) : (vertexModel.lettersAt s).length ≤ 4
  /-- There are at most `2 ^ t` legs and names together. -/
  card_edge : e + 1 + card Name ≤ 2 ^ t
  /-- There are so few sites that a datum has room for the numbers of four of them. -/
  card_site : card vertexModel.Site ≤ 2 ^ (t ^ 4 / 4)

attribute [instance] DiscModel.fintypeName

namespace DiscModel

variable {c e t : ℕ} (𝒟 : DiscModel e t c)

/-- The table of entries for the partition function: a site gets the term with its exponents. -/
noncomputable abbrev table (s : 𝒟.vertexModel.Site) : Weight (c + 2) := term (𝒟.exponent s)

open Classical in
/-- The configurations with the bits `x` on the legs: the sets of sites whose letters pair up. -/
noncomputable abbrev configurations (x : Bits (e + 1)) : Finset (Finset 𝒟.vertexModel.Site) :=
  {K | 𝒟.vertexModel.IsConfiguration (constantString ∘ x) K.1}

/-- The value of a disc model, a Laurent polynomial (`Weight`): the sum, over the configurations
with the bits `x` on the legs, of the product of the entries of their sites. -/
noncomputable abbrev value (x : Bits (e + 1)) :=
  𝒟.vertexModel.partitionFunction 𝒟.table (constantString ∘ x)

/-- In a product of entries the first two exponents add up to at least `2 t ^ 4` for each factor. -/
theorem mul_card_le_sum_exponent {J : Type} (K : Finset J) (site : J → 𝒟.vertexModel.Site) :
    2 * t ^ 4 * #K ≤ (∑ j ∈ K, 𝒟.exponent (site j)) 0 + (∑ j ∈ K, 𝒟.exponent (site j)) 1 := by
  grw [Finset.sum_apply, Finset.sum_apply, ← sum_add_distrib, ← 𝒟.cost_le]
  simp [mul_comm]

open Classical in
/-- The product of the values of copies of `𝒟` has one term for each family of configurations. -/
theorem prod_value {I : ℕ} (x : Fin I → Bits (e + 1)) :
    ∏ i, 𝒟.value (x i) = ∑ K ∈ Fintype.piFinset (𝒟.configurations <| x ·),
      term (∑ s ∈ univ.sigma K, 𝒟.exponent s.2) := by
  simp only [VertexModel.partitionFunction, prod_univ_sum, prod_term, sum_sigma]

variable (t) in
/-- The caps that allow `V` sites: `t ^ 4 V` for the first two exponents, and `cap` for the
others. -/
abbrev caps (V : ℕ) (cap : Fin c → ℕ) : Fin (c + 2) → ℕ :=
  vecCons (t ^ 4 * V) (vecCons (t ^ 4 * V) cap)

/-- Within the caps that allow `V` sites, a product of entries has at most `V` factors. -/
theorem card_le_of_le_caps {J : Type} {K : Finset J} {site : J → 𝒟.vertexModel.Site} {V cap}
    (ht : 0 < t) (within : ∀ i, (∑ j ∈ K, 𝒟.exponent (site j)) i ≤ caps t V cap i) :
    #K ≤ V := by
  have costs : (2 * t ^ 4 * #K : ℤ) ≤ 2 * t ^ 4 * V := by
    grw [𝒟.mul_card_le_sum_exponent K site, within 0, within 1]
    simp [two_mul, add_mul]
  exact Int.ofNat_le.1 (le_of_mul_le_mul_left costs (by positivity))

/-- The *value with `V` sites*: the product of the values of `I` copies of `𝒟`, at the bits `x i` on
their legs, read modulo one (`Weight.read`). There are `c + 2` exponents, and a monomial counts if
none exceeds its cap: `t ^ 4 V` for `q` and for `χ`, and `cap` for the `c` others. So `V` is a
budget: graphs with more than `V` vertices in all do not count (`card_le_of_le_caps`), and smaller
ones count only within the caps. As a site is numbered by `t ^ 4 / 4` bits, the cap on `q` drops
little (`Truncation`). In the example at `DiscModel`, two copies at equal bits have two sites and
the exponents `(2, 4 t ^ 4)`; the product reads `1 / 4` for `V ≥ 4` and `0` for `V ≤ 3`. -/
noncomputable def valueModOne (cap : Fin c → ℕ) (V : ℕ) {I : ℕ} (x : Fin I → Bits (e + 1)) :
    UnitAddCircle :=
  Weight.read (caps t V cap) (∏ i, 𝒟.value (x i))

end DiscModel

/-- **Vertex reduction.** Disc models of size `t₀` can be replaced, modulo one and up to a small
error, by disc models of size `t` with `g` times fewer vertices. For every `V` there are `c < t` and
caps `cap` with the following property. Let `𝒟₀` have the size `t₀`, `e + 1` legs and only the two
exponents `q, χ` (so the empty family `![]` of further caps), take `I` copies, and let `V` exceed
four times the number `I (e + 1)` of all their legs. Then some `𝒟` of size `t`, with `c` exponents
besides `q, χ`, has for all bits `x` on the legs

`‖value of 𝒟 with V sites - value of 𝒟₀ with g V sites‖ ≤ 2 ^ (-V)`,

where the norm is the distance to the nearest integer (`DiscModel.valueModOne`).

The caps come before `𝒟₀`, so that one evaluator, fixed in advance, serves all models. The copies
will be the circuits of the processors (*nodes*) in `Diagonalization`, so `V ≥ 2 ^ (t ^ 4)`,
and one `𝒟` replaces all of them. It is not computed from `𝒟₀`, only shown to exist, so an evaluator
has to be given the table of its sites. The condition on `V` leaves room for the legs, which count
as ports in each step. It also makes the error so small that a sum over all bits on the legs stays
small (`NodeSurface`). The assumption on functionals gives `ReducesVertices (g ^ l) t (16 ^ l * t)`
for every `g ≥ 2`, all large `t` and all `l` (`reducesVertices_of_not_hasNonTreeFunctional`). For
some `g` this is false (`exists_not_reducesVertices`); the head of this file says why. -/
def ReducesVertices (g t₀ t : ℕ) : Prop :=
  -- For each number `V` of sites there are caps on `c` further exponents such that
  ∀ V : ℕ, ∃ c < t, ∃ cap : Fin c → ℕ,
    -- for `I` copies of a model with `e + 1` legs, less than `V / 4` legs in all,
    ∀ (I : ℕ) {e : ℕ} (𝒟₀ : DiscModel e t₀ 0), 4 * (I * (e + 1)) < V →
      -- some model has nearly the same value at all bits `x i` on the legs of the copies `i`.
      ∃ 𝒟 : DiscModel e t c, ∀ x : Fin I → Bits (e + 1),
        ‖𝒟.valueModOne cap V x - 𝒟₀.valueModOne ![] (g * V) x‖ ≤ (2 ^ V)⁻¹

end PlaneNet

end

/- Original module Lib.Combinatorics.SurfaceMap.EdgeBound -/
@[expose] public section

/-!
# A linear bound for the number of edges of a map of small genus

This file shows that a graph on a surface of small genus has few edges, as
`Lib.Combinatorics.SurfaceMap.Division` needs. Let `M` be a map, given by a cyclic list of *darts*
(half-edges) at each vertex, of genus at most `γ` (`IsMapOfGenus`). Among any `n` vertices at most
`12 (n + γ)` ordered pairs of different ones are joined by an edge (`IsMapOfGenus.card_le`).
The layer cake formula turns this into a bound with weights (`IsMapOfGenus.sum_min_le`).

The proof keeps only the edges between different ones of the `n` vertices. It works in the free
group on the edges, where `1` is then a product of conjugates of the words at
the vertices and of `γ` commutators. Colour each dart by its vertex, and let `φ g` be the number of
changes of colour along the reduced word of `g⁻¹`, less that for `g` (`countingQuasimorphism`). Then
`φ` is a quasimorphism (`IsQuasimorphism`), additive up to a bounded error. So its values on the
words at the `n` vertices add up to `O(n + γ)`, and its value at a vertex is at least the number of
neighbours less one.

Reference: Brooks, Some remarks on bounded cohomology, 1981 (counting quasimorphisms; here for a set
of two-letter words); Bavard, Longueur stable des commutateurs, 1991; Calegari, scl, 2009, ch. 2;
Mohar, Thomassen, Graphs on Surfaces, 2001 (a sharper bound on edges, by Euler's formula).
-/

open Finset commutatorElement

namespace PlaneNet

variable {E V C : Type} {M : V → List (Dart E)} {out : List (Dart E)} {γ : ℕ}

/-! ### Quasimorphisms -/

/-- An antisymmetric quasimorphism of defect at most `D`: an odd function on a group that is
additive up to `D`. The bound `φ (g h) ≤ φ g + φ h + D` follows from the two fields by inversion. -/
structure IsQuasimorphism {G : Type} [Group G] (φ : G → ℤ) (D : ℤ) : Prop where
  add_le : ∀ g h, φ g + φ h ≤ φ (g * h) + D
  inv : ∀ g, φ g⁻¹ = -φ g

/-- **Quasimorphisms bound the genus** (the estimate behind the easy half of Bavard's duality). If
`g` is a product of conjugates of the `r i` for `i ∈ s` and of `γ` commutators, then the values
`φ (r i)` add up to at most `φ g + (3 #s + 4 γ) D`. -/
theorem IsQuasimorphism.sum_le {G ι : Type} [Group G] {φ : G → ℤ} {D : ℤ}
    (hφ : IsQuasimorphism φ D) {s : Finset ι} {r : ι → G} {g : G}
    (hg : g ∈ ((∏ i ∈ s, conjClass (r i)) * commutators G ^ γ).1) :
    ∑ i ∈ s, φ (r i) ≤ φ g + (3 * #s + 4 * γ) * D := by
  -- Conjugation changes `φ` by at most `2 D`, as the values at `a` and `a⁻¹` cancel. A commutator
  -- is a conjugate of `b` times `b⁻¹`. Splitting off a factor costs another `D`.
  have conj (a b) : φ b ≤ φ (a * b * a⁻¹) + 2 * D := by
    linear_combination hφ.add_le a b + hφ.add_le (a * b) a⁻¹ - hφ.inv a
  have commutator (a b : G) : 0 ≤ φ ⁅a, b⁆ + 3 * D := by
    rw [commutatorElement_def]
    linear_combination conj a b + hφ.add_le (a * b * a⁻¹) b⁻¹ - hφ.inv b
  have handles (n : ℕ) : ∀ c ∈ (commutators G ^ n).1, 0 ≤ φ c + 4 * n * D := by
    induction n with
    | zero =>
      rintro _ rfl
      grind [hφ.inv 1, inv_one]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      rintro _ ⟨c, hc, _, ⟨a, b, rfl⟩, rfl⟩
      linear_combination ih c hc + commutator a b + hφ.add_le c ⁅a, b⁆
  induction s using cons_induction generalizing g with
  | empty => simpa using handles γ g (by simpa using hg)
  | cons i s hi ih =>
    rw [prod_cons, mul_assoc] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    obtain ⟨a, rfl⟩ := isConj_iff.1 hx
    rw [sum_cons, card_cons, Nat.cast_succ]
    linear_combination conj a (r i) + ih hy + hφ.add_le (a * r i * a⁻¹) y

/-! ### Changes of colour along reduced words -/

section Changes
open FreeGroup
variable [DecidableEq C]

/-- The number of places at which consecutive entries of a list differ. For example, the list
`[a, a, b, a]` with `a ≠ b` has two changes. -/
def changes : List C → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + changes (b :: l)
  | _ => 0

/-- The concatenation of two lists has as many changes as the two lists together, or one more. -/
theorem changes_append (l m : List C) :
    changes l + changes m ≤ changes (l ++ m) ∧ changes (l ++ m) ≤ changes l + changes m + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [changes]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> cases m <;> grind [changes]

/-- The number of distinct entries of a list is at most its number of changes plus one. -/
theorem card_toFinset_le_changes (l : List C) : #l.toFinset ≤ changes l + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [List.toFinset_cons, card_insert_le a (b :: l).toFinset]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> simp_all

theorem changes_eq_zero {l : List C} {a} (same : ∀ b ∈ l, b = a) : changes l = 0 := by
  fun_induction changes l <;> simp_all

/-- Let the words `l⁻¹` and `m` be reduced. What remains of `l⁻¹ m` after cancelling the longest
common beginning `y` of `l` and `m` is reduced. -/
theorem exists_cancel {l m : List (Dart E)} (hl : IsReduced (invRev l)) (hm : IsReduced m) :
    ∃ x y z, l = y ++ x ∧ m = y ++ z ∧ IsReduced (invRev x ++ z) := by
  induction l generalizing m with
  | nil => exact ⟨[], [], m, rfl, rfl, hm⟩
  | cons a l ih =>
    by_cases same : a ∈ m.head?
    · -- Both words begin with `a`.
      obtain ⟨m, rfl⟩ := List.head?_eq_some_iff.1 same
      obtain ⟨x, y, z, rfl, rfl, reduced⟩ :=
        ih (hl.infix ⟨[], _, invRev_cons.symm⟩) (hm.infix (List.suffix_cons ..).isInfix)
      exact ⟨x, a :: y, z, rfl, rfl, reduced⟩
    · -- Nothing cancels at the junction.
      exact ⟨_, [], m, rfl, rfl, List.isChain_append.2 ⟨hl, hm, by simp [invRev]; grind⟩⟩

variable (colour : Dart E → C)

/-- The *counting quasimorphism* of a colouring of the letters (darts): the number of changes of
colour along the inverse of a word, less that along the word. On reduced words it is a quasimorphism
of the kind introduced by Brooks, used to count the neighbours of a vertex. It need not vanish,
since a dart and its partner (the inverse letter) may have different colours. For example, colour
darts by their vertices. If three darts at one vertex lead to `u`, `u`, `v` in this order, with
`u ≠ v`, then their word has no change and its inverse has one, so the value is `1`. -/
def countingQuasimorphism (l : List (Dart E)) : ℤ :=
  changes ((invRev l).map colour) - changes (l.map colour)

/-- **Brooks' counting function is a quasimorphism**: its value on the reduced word of an element
of a free group is odd and additive up to `3`. -/
theorem isQuasimorphism_countingQuasimorphism [DecidableEq E] :
    IsQuasimorphism (fun g : FreeGroup E => countingQuasimorphism colour g.toWord) 3 := by
  -- On words the function is odd, and it is additive up to one at a junction.
  let ψ := countingQuasimorphism colour
  have odd (l) : ψ (invRev l) = -ψ l := by simp [ψ, countingQuasimorphism]
  have junction (l m) : ψ l + ψ m ≤ ψ (l ++ m) + 1 ∧ ψ (l ++ m) ≤ ψ l + ψ m + 1 := by
    have forwards := changes_append (l.map colour) (m.map colour)
    have backwards := changes_append ((invRev m).map colour) ((invRev l).map colour)
    simp only [ψ, countingQuasimorphism, invRev_append, List.map_append]
    lia
  refine ⟨inv_surjective.forall.2 fun g h => ?_, fun g => by simpa only [toWord_inv] using odd _⟩
  -- For a product `g⁻¹ h` write `g = y x` and `h = y z` with `x⁻¹ z` reduced: three junctions.
  obtain ⟨x, y, z, hg, hh, reduced⟩ :=
    exists_cancel (l := g.toWord) (by simp [← toWord_inv, isReduced_toWord]) h.isReduced_toWord
  have product : (g⁻¹ * h).toWord = invRev x ++ z := by
    rw [← reduced.reduce_eq, ← toWord_mk, ← g.mk_toWord, ← h.mk_toWord, hg, hh]
    simp [← mul_mk, ← inv_mk, mul_assoc]
  rw [toWord_inv, hg, hh, product, invRev_append]
  linear_combination
    (junction (invRev x) (invRev y)).2 + (junction y z).2 + (junction (invRev x) z).1 + odd y

/-- If all darts of a word have one colour, then the number of colours of their partners is at most
the value of the counting quasimorphism on the word plus one. -/
theorem card_colours_le_countingQuasimorphism {l : List (Dart E)} {own : C}
    (same : ∀ d ∈ l, colour d = own) :
    #(l.map (colour ·.flip)).toFinset ≤ countingQuasimorphism colour l + 1 := by
  -- The word has no change, and its inverse lists the partners.
  have partners := card_toFinset_le_changes ((invRev l).map colour)
  rw [countingQuasimorphism, changes_eq_zero (l := l.map colour) (List.forall_mem_map.2 same)]
  simpa [invRev, Function.comp_def, Dart.flip, ← Nat.cast_le (α := ℤ)] using partners

end Changes

/-! ### Pairs of neighbours -/

open Classical FreeGroup in
/-- **Few pairs of neighbours.** Let the map `M` have genus at most `γ`; loops and multiple edges
are allowed. Then at most `12 (#U + γ)` ordered pairs of different vertices in a set `U` are joined
by an edge. Here `12 = 4 * 3` is the cost of a commutator in `IsQuasimorphism.sum_le`; a vertex
costs less. Euler's formula would give `6` for a vertex. -/
theorem IsMapOfGenus.card_le [Fintype V] [Nonempty V] (hγ : IsMapOfGenus (univ.1.map M) out γ)
    (U : Finset V) :
    #{p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ IsAdjacent M p.1 p.2} ≤ 12 * (#U + γ) := by
  -- Keep only the edges between two different vertices in `U`. The words `W v` remain.
  have once := hγ.nodup
  have apart := eq_of_nodup_dartsOf once
  let Kept (d : Dart E) := ∃ v ∈ U, ∃ u ∈ U, v ≠ u ∧ d ∈ M v ∧ d.flip ∈ M u
  have closed (d) : Kept d → Kept d.flip := by grind [d.flip_flip]
  let W (v) := (M v).filter Kept
  have legs : out.filter Kept = [] := List.filter_eq_nil_iff.2 fun d leg kept => by
    obtain ⟨v, hv, u, hu, ne, here, there⟩ := of_decide_eq_true kept
    exact hγ.flip_notMem leg (by simpa using ⟨u, there⟩)
  have empty (v) (hv : v ∉ U) : W v = [] := List.filter_eq_nil_iff.2 (by grind)
  -- The genus is at most `γ` for these words too, and only those at `U` are not empty.
  have null : 1 ≤ (∏ v ∈ U, conjClass (FreeGroup.mk (W v))) * commutators _ ^ γ := by
    rw [prod_subset U.subset_univ (by simp +contextual [empty, ← one_eq_mk])]
    simpa only [Multiset.map_map, Function.comp, legs, ← one_eq_mk, conjClass_one] using!
      (hγ.filter closed).genusLE.conjClass_mk_le
  -- Colour a dart by its vertex. Each neighbour in `U` is the colour of a partner.
  let φ := countingQuasimorphism (vertexOf M)
  let near (v) := {u ∈ U | v ≠ u ∧ IsAdjacent M v u}
  have seen (v) (hv : v ∈ U) : near v ⊆ ((W v).map (vertexOf M ·.flip)).toFinset := fun u hu => by
    obtain ⟨hu, ne, d, here, there⟩ := mem_filter.1 hu
    have kept : Kept d := ⟨v, hv, u, hu, ne, here, there⟩
    simpa [W, -Prod.exists] using ⟨d, ⟨here, kept⟩, vertexOf_eq once there⟩
  have few (v) (hv : v ∈ U) : #(near v) ≤ φ (W v) + 1 := by
    grw [seen v hv]
    exact card_colours_le_countingQuasimorphism _ fun _ hd => vertexOf_eq once
      (List.mem_of_mem_filter hd)
  -- A kept dart and its partner lie at different vertices. So the words are reduced, and the genus
  -- bounds the sum of the values of the counting quasimorphism on them.
  have loopless (v) : ∀ d ∈ W v, d.flip ∉ W v := by grind
  have reduced (v) : reduce (W v) = W v := (isReduced_of_flip_notMem (loopless v)).reduce_eq
  have total : ∑ v ∈ U, φ (W v) ≤ (3 * #U + 4 * γ) * 3 := by
    simpa [reduced, φ, countingQuasimorphism] using
      (isQuasimorphism_countingQuasimorphism (vertexOf M)).sum_le (null rfl)
  zify
  calc _ = ∑ v ∈ U, (#(near v) : ℤ) := by simp only [near, card_filter, sum_product, Nat.cast_sum]
    _ ≤ ∑ v ∈ U, φ (W v) + #U := by simpa [sum_add_distrib] using sum_le_sum few
    _ ≤ _ := by linarith [total]

/-- The layer cake formula: a sum of natural numbers `f x ≤ B` is the sum over `t < B` of the number
of `x` with `t < f x`. -/
theorem sum_eq_sum_card_lt {α : Type} {S : Finset α} {f : α → ℕ} {B : ℕ} (le : ∀ x, f x ≤ B) :
    ∑ x ∈ S, f x = ∑ t ∈ range B, #{x ∈ S | t < f x} := by
  -- Count the pairs `(x, t)` with `t < f x` in two ways.
  have below (x) : {t ∈ range B | t < f x} = range (f x) := by grind
  simpa [bipartiteAbove, below] using!
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := range B) (f · > ·)

open Classical in
/-- **Few pairs of neighbours, with weights** (compare Chiba, Nishizeki, Arboricity and subgraph
listing algorithms, 1985, Lemma 2). Let the map `M` have genus at most `γ`, and give its vertices
weights `w v ≤ B`. Then the smaller of the two weights, summed over the ordered pairs of different
neighbours, is at most `12 (∑ v, w v + γ B)`. -/
theorem IsMapOfGenus.sum_min_le [Fintype V] [Nonempty V] {w : V → ℕ} {B : ℕ}
    (hγ : IsMapOfGenus (univ.1.map M) out γ) (hB : ∀ v, w v ≤ B) :
    ∑ p : V × V with p.1 ≠ p.2 ∧ IsAdjacent M p.1 p.2, min (w p.1) (w p.2) ≤
      12 * (∑ v, w v + γ * B) := by
  -- For each `t < B` count the pairs of neighbours among the vertices of weight above `t`.
  rw [sum_eq_sum_card_lt hB, sum_eq_sum_card_lt fun _ => inf_le_of_left_le (hB _)]
  calc _ ≤ ∑ t ∈ range B, 12 * (#{v | t < w v} + γ) :=
        sum_le_sum fun t _ => (card_le_card (by grind)).trans (hγ.card_le _)
    _ = _ := by simp [sum_add_distrib, ← mul_sum, mul_comm B]

end PlaneNet

end

/- Original module Lib.Combinatorics.SurfaceMap.Division -/
@[expose] public section

/-!
# Dividing a map of small genus into bounded connected clusters

This file has the main theorem of the folder, used in step 1 (Seed) to cut a graph into bounded
patches (`New.Seed.VertexReduction.Patches`). Let the map `M` (a rotation system) have degrees at
most four and genus at most `γ`, let its vertices have distinct names in a finite linear order `N`,
and let `G = 2 ^ g`. The vertices divide into connected clusters (`hasConnectedClusters_cluster`) of
mass at most `B = 4 (G + 1) 49 ^ (192 g)`, and at most `(8 #V + γ B) / G` darts lead from one
cluster to another (`card_cut_le`). These darts form the *cut*. The *mass* of a cluster is `4` for
each vertex and `G` for each of its darts in the cut.

Clusters start as single vertices and merge in stages (`cluster`). A neighbour is *heavy* if `48 G`
times the number of edges to it exceeds the own mass. At an even stage go through the names
downwards: a cluster joins the heavy neighbour of largest name that has not itself moved, if this
name is larger than its own. Odd stages use the opposite order. A move takes a share of the cut
inside. Of two clusters that stay in two successive stages each had its turn to join the other, so
few edges run between such pairs (`IsMapOfGenus.mul_dartCount_le`), and two stages shrink the cut by
the factor `95 / 96`, up to an additive term (`card_cut_add_two_le`). The last part shows that a
patch can verify the division from labels (`eq_clusterLabel`).

Reference: Czygrinow, Hańćkowiak, Wawrzyniak, Fast distributed approximations in planar graphs,
2008, as told in Chang, Efficient distributed decomposition and routing algorithms in minor-free
networks, 2023, §4.1, Lemma 4.2. Two passes in opposite orders: as in a known proof of the theorem
of Chvátal, Lovász, Every directed graph has a semi-kernel, 1974.
-/

open Finset Classical
open Fintype (card)

namespace PlaneNet

variable {E V N : Type} [Fintype V] [Nonempty V] [LinearOrder N] {G k s : ℕ}

variable (s) in
/-- The order of names at the stage `s`: the given one if `s` is even, and the opposite one if `s`
is odd. A cluster can only join one whose name comes later. -/
def Precedes (x y : N) : Prop := if Even s then x < y else y < x

/-- Recursion from the last name backwards is possible at every stage. -/
theorem wellFounded_precedes [Finite N] : WellFounded fun y x : N => Precedes s x y := by
  unfold Precedes
  split_ifs
  · exact wellFounded_gt
  · exact wellFounded_lt

/-! ### The joining rule

A cluster stays if its next name is its present name; otherwise it moves. -/

section Rule
variable {Ok Ok' : N → Prop} {x n n' : N}

variable (s Ok x n) in
/-- The joining rule: the next name `n` of a cluster is the last, in the order of the stage `s`,
among its own name `x` and the names `Ok` of the clusters that it may join. -/
@[mk_iff] structure IsNextName : Prop where
  /-- The next name is one of these names. -/
  mem : n = x ∨ Ok n
  /-- None of these names comes later. -/
  last (m) : m = x ∨ Ok m → ¬Precedes s n m

/-- Only one name satisfies the joining rule, and it depends only on the names that come later. -/
theorem IsNextName.iff_eq (h : IsNextName s Ok x n)
    (later : ∀ m, Precedes s x m → (Ok' m ↔ Ok m)) : IsNextName s Ok' x n' ↔ n' = n := by
  simp only [isNextName_iff, forall_eq_or_imp] at h ⊢
  grind [Precedes]

variable (s Ok x) in
/-- Finitely many names have a last one, so the joining rule has a solution. -/
theorem exists_isNextName [Finite N] : ∃ n, IsNextName s Ok x n := by
  obtain ⟨n, mem, last⟩ := (wellFounded_precedes (s := s)).has_min {m | m = x ∨ Ok m} ⟨x, .inl rfl⟩
  exact ⟨n, mem, last⟩

end Rule

/-! ### Darts between vertices -/

/-- The darts that occur together with their partners, that is, all darts of `M` but the legs. -/
noncomputable def innerDarts (M : V → List (Dart E)) : Finset (Dart E) :=
  {d ∈ (dartsOf (univ.1.map M)).toFinset | d.flip ∈ dartsOf (univ.1.map M)}

theorem mem_innerDarts {M : V → List (Dart E)} {d} :
    d ∈ innerDarts M ↔ d ∈ M (vertexOf M d) ∧ d.flip ∈ M (vertexOf M d.flip) := by
  have occurs (d) : (∃ v, d ∈ M v) ↔ d ∈ M (vertexOf M d) := ⟨epsilon_spec, fun h => ⟨_, h⟩⟩
  simp [innerDarts, occurs]

/-! ### One stage

The vertex `v` of the map `M` lies in the cluster with the name `a v`; the letters `m`, `n` are
names of clusters, and `τ d` is the vertex of the dart `d`. The cut is the set of darts that lead to
another cluster. The mass bounds both what must stay small in a cluster, its size, and what it can
remove from the cut. -/

section Stage
open Function
variable (G s) (M : V → List (Dart E)) (a : V → N)

local notation "τ" => vertexOf M

/-- The number of darts from a cluster `m` to a cluster `n` with `R m n`. In `(· = n ∧ · ≠ n)` the
first dot is the cluster of the dart and the second that of its partner: this counts the darts that
leave `n`. -/
noncomputable def dartCount (R : N → N → Prop) [DecidableRel R] : ℕ :=
  #{d ∈ innerDarts M | R (a (τ d)) (a (τ d.flip))}

local notation "count" => dartCount M a

/-- The number of darts from the cluster `m` to the cluster `n`. For `m ≠ n` this is the number of
edges between them. -/
noncomputable abbrev edgeCount (m n : N) : ℕ := count (· = m ∧ · = n)

/-- The size of the cut: the number of darts that lead from one cluster to another. -/
noncomputable abbrev cutCount : ℕ := count (· ≠ ·)

/-- The mass of the cluster `n`: four times the number of its vertices, plus `G` times the number of
its darts that lead to another cluster. -/
noncomputable def clusterMass (n : N) : ℕ := 4 * #{v | a v = n} + G * count (· = n ∧ · ≠ n)

local notation "mass" => clusterMass G M a

/-- The cluster `n` is a heavy neighbour of `m`: the number of darts from `m` to `n` exceeds the
mass of `m` over `48 * G`. The numeral is four times the `12` in
`IsMapOfGenus.mul_dartCount_le`; see `card_cut_add_two_le`. -/
def IsHeavy (m n : N) : Prop := mass m < 48 * G * edgeCount M a m n

section
variable {G M a}

/-- Some dart leads from a cluster to each of its heavy neighbours. -/
theorem IsHeavy.exists_dart {m n} (heavy : IsHeavy G M a m n) :
    ∃ d ∈ innerDarts M, a (τ d) = m ∧ a (τ d.flip) = n :=
  filter_nonempty_iff.1 (card_ne_zero.1 (right_ne_zero_of_mul heavy.ne_zero))

/-- More than `1 / 48` of the darts that leave a cluster lead to any given heavy neighbour. -/
theorem IsHeavy.dartCount_lt {m n} (heavy : IsHeavy G M a m n) :
    count (· = m ∧ · ≠ m) < 48 * edgeCount M a m n :=
  Nat.lt_of_mul_lt_mul_left (a := G) (by grind [IsHeavy, clusterMass])

/-- The darts from the clusters in `K` can be counted cluster by cluster. -/
theorem sum_dartCount (K : Finset N) (R : N → N → Prop) [DecidableRel R] :
    ∑ m ∈ K, count (· = m ∧ R m ·) = count fun m n => m ∈ K ∧ R m n := by
  simp only [dartCount, card_filter, ite_and, sum_comm (s := K), sum_ite_eq]

/-- The total mass of the clusters in `K` is four times the number of their vertices plus `G` times
the number of their darts in the cut. -/
theorem sum_clusterMass (K : Finset N) :
    ∑ n ∈ K, mass n = 4 * #{v | a v ∈ K} + G * count fun m n => m ∈ K ∧ n ≠ m := by
  simp only [clusterMass, sum_add_distrib, ← mul_sum, sum_dartCount K fun m n => n ≠ m,
    sum_card_fiberwise_eq_card_filter]

omit [LinearOrder N] in
/-- Exchanging the two clusters does not change the count, as each dart has a partner. -/
theorem dartCount_swap (R) [DecidableRel R] : count (swap R) = count R :=
  card_bijective _ (Involutive.bijective Dart.flip_flip) fun d => by
    simp [mem_innerDarts, d.flip_flip, and_comm]

theorem edgeCount_comm (m n) : edgeCount M a m n = edgeCount M a n m := by
  simpa only [dartCount, swap, and_comm] using dartCount_swap (· = n ∧ · = m)

omit [LinearOrder N] in
/-- If all degrees are at most four, there are at most four darts for each vertex of the clusters
with a property `P`; here `R m n` implies `P m`. -/
theorem dartCount_le (deg : ∀ v, (M v).length ≤ 4) (P) [DecidablePred P] {R} [DecidableRel R]
    (near : ∀ m n, R m n → P m) : count R ≤ 4 * #{v | P (a v)} := by
  refine card_le_mul_card_image_of_maps_to (f := τ) (by grind) 4 fun v _ =>
    (card_le_card ?_).trans ((M v).toFinset_card_le.trans (deg v))
  grind [mem_innerDarts, List.mem_toFinset]

/-- **Light edges are few.** Let the map `M` have genus at most `γ`, let the clusters be
connected, and give the cluster `n` a weight `w n ≤ B`. For different clusters `m` and `n` with
the property `P`, let `r` times the number of edges between them be at most the weight of `m`. Then
`r` times the number of all darts between such clusters is at most `12 (∑ n, w n + γ B)`. -/
theorem IsMapOfGenus.mul_dartCount_le [Fintype N] {out} {γ B r : ℕ}
    (hγ : IsMapOfGenus (univ.1.map M) out γ) (connected : HasConnectedClusters M a)
    {w : N → ℕ} (hB : ∀ n, w n ≤ B) {P : N → Prop} [DecidablePred P]
    (light : ∀ m n, m ≠ n → P m → P n → r * edgeCount M a m n ≤ w m) :
    r * count (fun m n => m ≠ n ∧ P m ∧ P n) ≤ 12 * (∑ n, w n + γ * B) := by
  -- Merge the vertices of the cluster `n` into one, whose list `o n` has all their darts.
  have : Nonempty N := .map a ‹_›
  choose o darts merges using connected.exists_merged
  have parts : univ.1.map M = univ.1.bind fun n => (univ.filter (a · = n)).1.map M := by
    simp only [← Multiset.bind_singleton]
    exact (sum_fiberwise univ a _).symm
  have genus : IsMapOfGenus (univ.1.map o) out γ := .contract merges (parts ▸ hγ)
  -- A dart with a partner makes the clusters of its two ends neighbours.
  have mem {d} (hd : d ∈ M (τ d)) : d ∈ Multiset.ofList (o (a (τ d))) := by
    simpa [darts] using ⟨_, rfl, hd⟩
  have joined {d} (hd : d ∈ innerDarts M) : IsAdjacent o (a (τ d)) (a (τ d.flip)) :=
    ⟨d, (mem_innerDarts.1 hd).imp mem mem⟩
  -- For different neighbours with `P`, `r` times the number of edges is at most either weight.
  let T : Finset (N × N) := {q | (q.1 ≠ q.2 ∧ IsAdjacent o q.1 q.2) ∧ P q.1 ∧ P q.2}
  have le (q) (hq : q ∈ T) : r * edgeCount M a q.1 q.2 ≤ min (w q.1) (w q.2) := by
    obtain ⟨-, ⟨ne, -⟩, hm, hn⟩ := mem_filter.1 hq
    refine le_min (light _ _ ne hm hn) ?_
    simpa only [edgeCount_comm q.1] using light _ _ ne.symm hn hm
  calc _ = ∑ q ∈ T, r * edgeCount M a q.1 q.2 := by
        -- Sort the darts by the pair of their clusters.
        simp only [← mul_sum, dartCount, ← Prod.mk_inj, Prod.mk.eta,
          sum_card_fiberwise_eq_card_filter]
        exact congr(r * #$(filter_congr fun d hd => by simp [T, joined hd]))
    _ ≤ ∑ q ∈ T, min (w q.1) (w q.2) := sum_le_sum le
    _ ≤ _ := (sum_le_sum_of_subset (by grind)).trans (genus.sum_min_le hB)

end

variable [Fintype N]

/-- The name of a cluster after the stage `s`: the last, in the order `Precedes s`, among its own
and those of the neighbours that share many edges with it (`IsHeavy`) and keep their names. Only
names after its own matter, so this is a recursion from the last name backwards. -/
noncomputable def nextName : N → N := (wellFounded_precedes (s := s)).fix fun n next =>
  (exists_isNextName s (fun m => ∃ later, next m later = m ∧ IsHeavy G M a n m) n).choose

variable {G s M a}

local notation "next" => nextName G s M a

/-- The next name of a cluster is the last among its own and those of the heavy neighbours that
stay. Neighbours that come earlier make no difference. -/
theorem isNextName_nextName (n) :
    IsNextName s (fun m => next m = m ∧ IsHeavy G M a n m) n (next n) := by
  -- The recursion solves the rule for the neighbours that come later; `iff_eq` needs only these.
  let Later (m) := ∃ _ : Precedes s n m, next m = m ∧ IsHeavy G M a n m
  have unfolded : next n = (exists_isNextName s Later n).choose := WellFounded.fix_eq ..
  have rule : IsNextName s Later n (next n) := unfolded ▸ (exists_isNextName s Later n).choose_spec
  refine (rule.iff_eq fun m later => ?_).2 rfl
  simp only [Later, later, exists_const]

/-- A cluster that moves joins a heavy neighbour that stays. -/
theorem isHeavy_nextName {n} (moves : next n ≠ n) :
    next (next n) = next n ∧ IsHeavy G M a n (next n) :=
  (isNextName_nextName n).mem.resolve_left moves

/-- If the clusters `m` and `n` both stay and `n` comes later, then `48 * G` times the number of
darts from `m` to `n` is at most the mass of `m`. -/
theorem mul_dartCount_le_clusterMass {m n} (later : Precedes s m n) (stay : next m = m)
    (stay' : next n = n) : 48 * G * edgeCount M a m n ≤ mass m :=
  not_lt.1 fun heavy => (isNextName_nextName m).last n (.inr ⟨stay', heavy⟩) (by rwa [stay])

/-- In one stage the mass of a cluster grows by a factor of at most `49`. The numeral is `1 + 48`:
the clusters that join `n` have in total at most `48` times its mass. -/
theorem clusterMass_next_le (n : N) : clusterMass G M (next ∘ a) n ≤ 49 * mass n := by
  -- Let the clusters `K` join `n`. The partners of the darts along which they do so leave `n`.
  let K : Finset N := {m | m ≠ n ∧ next m = n}
  have joining := calc ∑ m ∈ K, mass m
    _ ≤ ∑ m ∈ K, 48 * G * edgeCount M a m n := sum_le_sum fun m hm => by
        obtain ⟨-, ne, rfl⟩ := mem_filter.1 hm
        exact (isHeavy_nextName ne.symm).2.le
    _ = 48 * G * count (· ∈ K ∧ · = n) := by rw [← mul_sum, sum_dartCount K fun _ m => m = n]
    _ ≤ 48 * G * count (swap (· = n ∧ · ≠ n)) := Nat.mul_le_mul_left _ (card_le_card (by grind))
    _ = 48 * G * count (· = n ∧ · ≠ n) := by rw [dartCount_swap]
  -- A dart that leaves the new cluster leaves its old cluster too.
  calc clusterMass G M (next ∘ a) n
      ≤ 4 * #{v | a v ∈ insert n K} + G * count fun m m' => m ∈ insert n K ∧ m' ≠ m := by
        unfold clusterMass
        gcongr 4 * ?_ + G * ?_ <;> exact card_le_card (by grind)
    _ = mass n + ∑ m ∈ K, mass m := by rw [← sum_clusterMass, sum_insert (by simp [K])]
    _ ≤ 49 * mass n := by
        grw [joining, clusterMass]
        lia

/-- A stage removes from the cut at least `1 / 48` of the darts between two different clusters of
which at least one moves. -/
theorem card_cut_next_le : 48 * cutCount M (next ∘ a) +
    count (fun m n => m ≠ n ∧ (next m ≠ m ∨ next n ≠ n)) ≤ 48 * cutCount M a := by
  let K : Finset N := {m | next m ≠ m}
  let Moves (m n) := m ∈ K ∧ n ≠ m
  let Joins (m n) := m ∈ K ∧ n = next m
  have cover : count (fun m n => m ≠ n ∧ (next m ≠ m ∨ next n ≠ n)) ≤
      count Moves + count (swap Moves) :=
    (card_le_card (by grind)).trans (card_union_le ..)
  -- A cluster moves only to one that stays, so an edge along which it moves is not cut afterwards.
  have stays (n) : next n ≠ n → next (next n) = next n := (isHeavy_nextName · |>.1)
  have merged : cutCount M (next ∘ a) + (count Joins + count (swap Joins)) ≤ cutCount M a := by
    simp only [dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun p _ => by grind
  have moving : count Moves ≤ 48 * count Joins := by
    rw [← sum_dartCount, ← sum_dartCount, mul_sum]
    exact sum_le_sum fun m hm => (isHeavy_nextName (mem_filter.1 hm).2).2.dartCount_lt.le
  rw [dartCount_swap Moves] at cover
  rw [dartCount_swap Joins] at merged
  linear_combination cover + 48 * merged + 2 * moving

end Stage

/-! ### Clusters of a map

Here `c s v` is the name of the cluster of the vertex `v` after `s` stages. -/

section Map
variable [Fintype N] {M : V → List (Dart E)} {name : V → N}
  (named : name.Injective) (deg : ∀ v, (M v).length ≤ 4)

variable (G M name) in
/-- The name of the cluster of a vertex after `s` stages. At stage `0` each vertex is a cluster with
its own name, and each further stage applies the joining rule (`nextName`). Take a path of three
vertices with the names `0`, `1`, `2` and `G = 1`, where all neighbours are heavy. First `2` stays,
`1` joins `2`, and `0` stays because `1` moves. Then, in the opposite order, `2` joins `0`. -/
noncomputable def cluster : ℕ → V → N
  | 0 => name
  | s + 1 => nextName G s M (cluster s) ∘ cluster s

local notation "c" => cluster G M name
local notation "τ" => vertexOf M

/-- Two vertices in one cluster are in one cluster at all later stages. -/
theorem cluster_eq_of_le {t u v} (le : s ≤ t) (same : c s u = c s v) : c t u = c t v := by
  induction t, le using Nat.le_induction with
  | base => exact same
  | succ t _ ih => exact congrArg (nextName G t M _) ih

include named

/-- **Clusters are connected.** Let the vertices have distinct names (`named`), so that the first
clusters are single vertices. Then the clusters after any number `s` of merging stages are
connected, as a cluster joins another along an edge. -/
theorem hasConnectedClusters_cluster : HasConnectedClusters M (c s) := by
  induction s with
  | zero => exact fun u v same => named same ▸ .refl
  | succ s ih =>
    let next := nextName G s M (c s)
    let Inner x y := c (s + 1) x = c (s + 1) y ∧ IsAdjacent M x y
    have : Std.Symm Inner := ⟨fun _ _ => .imp .symm .symm⟩
    have old {u v} (same : c s u = c s v) : Relation.ReflTransGen Inner u v :=
      .mono (fun _ _ => .imp_left (congrArg next)) u v (ih u v same)
    -- Each vertex is joined to the old cluster that bears its new name.
    have reach (u) : ∃ w, c s w = c (s + 1) u ∧ Relation.ReflTransGen Inner u w := by
      obtain stays | moves := eq_or_ne (next (c s u)) (c s u)
      · exact ⟨u, stays.symm, .refl⟩
      -- The cluster moves along a dart `d`. Both `d` and its partner lie inside the new cluster.
      obtain ⟨stays, heavy⟩ := isHeavy_nextName moves
      obtain ⟨d, mem, near, far⟩ := heavy.exists_dart
      have inner : c (s + 1) (τ d) = c (s + 1) (τ d.flip) := by simp [cluster, near, far, stays]
      exact ⟨τ d.flip, far, (old near.symm).tail ⟨inner, d, mem_innerDarts.1 mem⟩⟩
    intro u v same
    obtain ⟨w, hw, there⟩ := reach u
    obtain ⟨w', hw', back⟩ := reach v
    exact (there.trans (old (by rw [hw, hw', same]))).trans (symm back)

/-- **Two stages shrink the cut.** In a map of genus at most `γ`, let `cut s`
be the number of darts between different clusters of stage `s`. If `B` bounds the masses of the
clusters up to the stage `s + 1`, then `96 G cut (s + 2) ≤ 95 G cut s + 4 #V + γ B`. -/
theorem card_cut_add_two_le {out} {γ B : ℕ} (hγ : IsMapOfGenus (univ.1.map M) out γ)
    (hB : ∀ t ≤ s + 1, ∀ n, clusterMass G M (c t) n ≤ B) :
    96 * (G * cutCount M (c (s + 2))) ≤
      95 * (G * cutCount M (c s)) + (4 * card V + γ * B) := by
  -- Let `kept` darts join clusters that stay in both stages. The other darts of the cut have an end
  -- that moves, and a stage removes a share of those: `48 cut (s + 2) ≤ 47 cut s + kept`. By the
  -- genus, `48 G kept ≤ 12 (8 #V + 2 G cut s + 2 γ B)`.
  let cut (t) := cutCount M (c t)
  let mass (t) := clusterMass G M (c t)
  let next (t) := nextName G t M (c t)
  let moved (t) := dartCount M (c t) fun m n => m ≠ n ∧ (next t m ≠ m ∨ next t n ≠ n)
  have shrinks (t) : 48 * cut (t + 1) + moved t ≤ 48 * cut t := card_cut_next_le
  let Stays (n) := next s n = n ∧ next (s + 1) n = n
  let kept := dartCount M (c s) fun m n => m ≠ n ∧ Stays m ∧ Stays n
  have step (v) : c (s + 1) v = next s (c s v) := rfl
  have cover : cut s ≤ moved s + moved (s + 1) + kept := by
    -- If no end of a cut edge moves at once, it is still cut, and an end moves next or both stay.
    simp only [cut, moved, kept, dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun d _ => by grind only
  -- Of two clusters that stay, `n` comes after `m` at one of the stages, yet `m` does not join it.
  have light (m n) (ne : m ≠ n) (hm : Stays m) (hn : Stays n) :
      48 * G * edgeCount M (c s) m n ≤ mass s m + mass (s + 1) m := by
    obtain first | second : Precedes s m n ∨ Precedes (s + 1) m n := by
      grind [Precedes, Nat.even_add_one]
    · exact le_add_right (mul_dartCount_le_clusterMass first hm.1 hn.1)
    · have more : edgeCount M (c s) m n ≤ edgeCount M (c (s + 1)) m n :=
        card_le_card (by grind)
      grw [more]
      exact le_add_left (mul_dartCount_le_clusterMass second hm.2 hn.2)
  have sparse : 48 * G * kept ≤ 12 * (∑ n, (mass s n + mass (s + 1) n) + γ * (B + B)) :=
    hγ.mul_dartCount_le (hasConnectedClusters_cluster named)
      (fun n => add_le_add (hB s s.le_succ n) (hB _ le_rfl n)) light
  have total (t) : ∑ n, mass t n = 4 * card V + G * cut t := by
    simp [mass, cut, sum_clusterMass, dartCount, eq_comm]
  have smaller : cut (s + 1) ≤ cut s := by grind only [shrinks s]
  have masses : ∑ n, (mass s n + mass (s + 1) n) ≤ 2 * (4 * card V + G * cut s) := by
    grw [sum_add_distrib, total, total, smaller, two_mul]
  have few : 2 * (G * kept) ≤ 4 * card V + G * cut s + γ * B := by lia
  calc 96 * (G * cut (s + 2))
      ≤ 94 * (G * cut s) + 2 * (G * kept) := by
        linear_combination 2 * G * (shrinks s + shrinks (s + 1) + cover)
    _ ≤ 95 * (G * cut s) + (4 * card V + γ * B) := by linear_combination few

include deg

/-- If all degrees are at most four, every cluster of stage `s` has mass at most
`4 (G + 1) 49 ^ s`. -/
theorem clusterMass_le (s n) : clusterMass G M (c s) n ≤ 4 * (G + 1) * 49 ^ s := by
  induction s with
  | zero =>
    -- A first cluster is one vertex, so it has at most four darts.
    have single : #{v | name v = n} ≤ 1 := card_le_one.2 (by grind [named.eq_iff])
    have cut : dartCount M name (· = n ∧ · ≠ n) ≤ 4 * #{v | name v = n} :=
      dartCount_le deg (· = n) fun _ _ => And.left
    grw [cluster, clusterMass, cut, single]
    lia
  | succ s ih =>
    apply (clusterMass_next_le n).trans
    linear_combination 49 * ih

/-- **Few darts leave their last cluster.** Let a map of genus at most `γ` have degrees at most
four, and let its vertices have distinct names. Merge them in `s = 192 g` stages. Then `G = 2 ^ g`
times the number of darts between different clusters of stage `s` is at most `8 #V + γ B`, where
`B = 4 (G + 1) 49 ^ s` bounds the masses. As `(96 / 95) ^ 96 ≥ 2`, `96` pairs of stages suffice to
halve the main term, whence `192 g`. -/
theorem card_cut_le {out} {γ g : ℕ} (hγ : IsMapOfGenus (univ.1.map M) out γ) (hG : G = 2 ^ g) :
    G * cutCount M (c (192 * g)) ≤ 8 * card V + γ * (4 * (G + 1) * 49 ^ (192 * g)) := by
  -- After `i` pairs of stages, `G` times the cut exceeds `4 #V + γ B` by `x i`. This excess is at
  -- most `4 G #V` at the start, and it falls like the powers of `q = 95 / 96`.
  set B := 4 * (G + 1) * 49 ^ (192 * g)
  let cut (i) := cutCount M (c (2 * i))
  let x (i) : ℝ := G * cut i - (4 * card V + γ * B)
  let q : ℝ := 1 - 1 / (96 : ℕ)
  have nonneg : 0 ≤ q := by norm_num [q]
  have gain : q ^ (96 * g) ≤ (1 / 2) ^ g := by
    have half : q ^ 96 ≤ 1 / 2 :=
      (Real.one_sub_div_pow_le_exp_neg (by simp)).trans Real.exp_neg_one_lt_half.le
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg nonneg _) half g
  have decay (i) (hi : i < 96 * g) : x (i + 1) ≤ q * x i := by
    have step : 96 * (G * cut (i + 1)) ≤ 95 * (G * cut i) + (4 * card V + γ * B) :=
      card_cut_add_two_le named hγ fun t ht n => by
        grw [clusterMass_le named deg, show t ≤ 192 * g by lia]
    rify at step
    linear_combination step / 96
  have start : x 0 ≤ 2 ^ g * (4 * card V) := by
    have darts : cut 0 ≤ 4 * card V := by
      simpa using dartCount_le deg (fun _ => True) (by simp)
    calc x 0 ≤ G * cut 0 := sub_le_self _ (by positivity)
      _ ≤ _ := mod_cast Nat.mul_le_mul hG.le darts
  have last : x (96 * g) ≤ 4 * card V :=
    calc _ ≤ q ^ (96 * g) * x 0 := le_geom nonneg _ decay
      _ ≤ (1 / 2) ^ g * (2 ^ g * (4 * card V)) := by grw [start, gain]
      _ = _ := by simp
  rw [show 192 * g = 2 * (96 * g) by ring]
  rify
  linear_combination last

end Map

/-! ### Labels

The division will be guessed and then verified by tests that see only some vertices and the labels
across their edges, and only the true division may pass. So label each vertex by the names of its
clusters at the stages `0, …, k`; in the example at `cluster` the vertex `1` has the label
`(1, 2, 0)`. Local rules single out these labels (`eq_clusterLabel`) and, with them, the last
clusters (`obeysClusterRules_clusterLabel_iff`), if no dart is repeated (`once`). The rules are
stated for multisets of labels, without a map, as this is all that a test sees. For `s : Fin k`,
`s.castSucc` and `s.succ` are the stages `s` and `s + 1`. -/

/-- A label of a vertex: a name in `N` for each of the stages `0, …, k`. It is meant to record the
clusters that contain the vertex (`clusterLabel`). -/
abbrev ClusterLabel (N : Type) (k : ℕ) := Fin (k + 1) → N

section
variable (G) (Λ : Multiset (ClusterLabel N k)) (Q : Multiset (ClusterLabel N k × ClusterLabel N k))

/-- The condition for a merger, in terms of labels. Let `Λ` list the labels of some vertices, among
them those of the cluster with the name `x` at the stage `s`, and let `Q` list for each of their
darts the labels at its near and far end. Some far end has the name `m` at the stages `s` and
`s + 1`, so this cluster stays; and `48 * G` times the number of darts from `x` to `m` exceeds the
mass of `x`, so it is a heavy neighbour (`IsHeavy`). -/
def MayJoin (s : Fin k) (x m : N) : Prop :=
  let F := (Q.filter (·.1 s.castSucc = x)).map Prod.snd
  (∃ q ∈ Q.filter fun q => q.2 s.succ = q.2 s.castSucc, q.2 s.castSucc = m) ∧
    4 * (Λ.filter (· s.castSucc = x)).card + G * (F.filter (· s.castSucc ≠ x)).card <
      48 * G * (F.filter (· s.castSucc = m)).card

/-- Local rules that single out the labels which record the clusters of a map (`clusterLabel`). They
concern a family of vertices, meant to be a cluster of the last stage `k`. The multiset `Λ` lists
their labels, and `Q` lists for each of their darts the labels at its near and far end. -/
@[mk_iff] structure ObeysClusterRules : Prop where
  /-- A neighbour with the same name at some stage belongs to the family. -/
  closed : ∀ q ∈ Q, ∀ s, q.2 s = q.1 s → q.2 ∈ Λ
  /-- The members take their next name by the joining rule. -/
  isNextName : ∀ x ∈ Λ, ∀ s : Fin k,
    IsNextName s (MayJoin G Λ Q s (x s.castSucc)) (x s.castSucc) (x s.succ)
  /-- All members have the same last name. -/
  last_eq : ∀ x ∈ Λ, ∀ y ∈ Λ, x (.last k) = y (.last k)

end

variable {M : V → List (Dart E)} {name : V → N} {lab : V → ClusterLabel N k} {S : Finset V}

local notation "τ" => vertexOf M

variable (M S lab) in
/-- For each dart at a vertex in `S` that is not a leg, the labels at its near and far end. -/
noncomputable def dartLabels :=
  {d ∈ innerDarts M | τ d ∈ S}.1.map fun d => (lab (τ d), lab (τ d.flip))

variable (G M S lab) in
/-- The set `S` of vertices of the map `M` passes the test for a last cluster of the merging with
the gain `G` (`ObeysClusterRules`). The test reads the labels `lab` of the members and of the two
ends of their darts. -/
abbrev ObeysClusterRulesOn : Prop := ObeysClusterRules G (S.1.map lab) (dartLabels M lab S)

variable [Fintype N]

/-- **The joining rule can be read from labels.** Let the labels `lab` give the cluster `a v` of
each vertex `v` at the stage `s` (`names`), and the true name after this stage (`nextName`) for the
clusters that come later than the cluster `n` (`later`). Let the set `S` contain the vertices of `n`
(`whole`). Then the joining rule, read from the labels on `S` and on its darts (`MayJoin`), allows
exactly one next name for `n`, the true one. -/
theorem isNextName_mayJoin_iff {s : Fin k} {a : V → N} (names : ∀ v, lab v s.castSucc = a v) {n n'}
    (whole : ∀ u, a u = n → u ∈ S)
    (later : ∀ u, Precedes s n (a u) → lab u s.succ = nextName G s M a (a u)) :
    IsNextName s (MayJoin G (S.1.map lab) (dartLabels M lab S) s n) n n' ↔
      n' = nextName G s M a n := by
  -- The set `S` shows all vertices and darts of `n`. So counting labels is counting these, and the
  -- inequality in `MayJoin` says that `m` is heavy.
  have size : ((S.1.map lab).filter (· s.castSucc = n)).card = #{v | a v = n} := by
    rw [← show S.filter (a · = n) = univ.filter (a · = n) by grind]
    simp [Multiset.filter_map, card_def, names]
  have counts (P : N → Prop) [DecidablePred P] :
      ((((dartLabels M lab S).filter (·.1 s.castSucc = n)).map Prod.snd).filter
        (P <| · s.castSucc)).card = dartCount M a (· = n ∧ P ·) := by
    simp only [dartLabels, Multiset.filter_map, Multiset.card_map, ← filter_val, ← card_def,
      Function.comp_def, names]
    exact congrArg _ (by grind)
  refine (isNextName_nextName n).iff_eq fun m after => ?_
  rw [MayJoin, size, counts (· ≠ n), counts (· = m)]
  refine and_congr_left fun heavy : IsHeavy G M a n m => ?_
  -- Each vertex `u` of `m` keeps its name in its label if and only if `m` stays.
  have keeps (u) (own : a u = m) : lab u s.succ = lab u s.castSucc ↔ nextName G s M a m = m := by
    rw [later u (by rwa [own]), names, own]
  simp only [dartLabels, Multiset.mem_filter, Multiset.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨d, -, rfl⟩, same⟩, own⟩
    exact (keeps _ ((names _).symm.trans own)).1 same
  · -- One of them is seen at the far end of a dart `d` of `n`.
    intro stays
    obtain ⟨d, inner, near, far⟩ := heavy.exists_dart
    have seen : d ∈ {d ∈ innerDarts M | τ d ∈ S} := mem_filter.2 ⟨inner, whole _ near⟩
    exact ⟨_, ⟨⟨d, seen, rfl⟩, (keeps _ far).2 stays⟩, (names _).trans far⟩

omit [Fintype N] in
/-- Let different vertices have different labels, and group the vertices in clusters by the names in
their labels at the stage `s`. If these clusters are connected, a set of vertices that obeys the
local rules (`ObeysClusterRulesOn`) is a union of them. -/
theorem ObeysClusterRulesOn.mem_of_eq (h : ObeysClusterRulesOn G M lab S)
    (once : (dartsOf (univ.1.map M)).Nodup) (different : lab.Injective) {s}
    (connected : HasConnectedClusters M (lab · s)) {v} (hv : v ∈ S) (u) (same : lab u s = lab v s) :
    u ∈ S := by
  -- Follow a path inside the cluster that starts at `v`. Across an edge from a member `u` to a
  -- vertex `w`, the set sees the label of `w`. It is that of a member.
  induction connected v u same.symm with
  | refl => exact hv
  | @tail u w _ edge ih =>
    obtain ⟨inner, d, near, far⟩ := edge
    obtain rfl : τ d = u := vertexOf_eq once near
    obtain rfl : τ d.flip = w := vertexOf_eq once far
    have seen : d ∈ {d ∈ innerDarts M | τ d ∈ S} :=
      mem_filter.2 ⟨mem_innerDarts.2 ⟨near, far⟩, ih (inner.trans same)⟩
    have member : lab (τ d.flip) ∈ S.1.map lab :=
      h.closed _ (Multiset.mem_map_of_mem _ seen) s inner.symm
    exact (Multiset.mem_map_of_injective different).1 member

local notation "c" => cluster G M name

variable (G k M name) in
/-- The label that records, for each stage, the name of the cluster of a vertex. -/
noncomputable def clusterLabel (v : V) : ClusterLabel N k := fun s => c s v

variable (once : (dartsOf (univ.1.map M)).Nodup) (named : name.Injective)
include once named

/-- **The local rules recognise the last clusters.** Label each vertex by the names of its clusters
at the stages `0, …, k`. Then a set `S` with the vertex `v` obeys the rules if and only if it is the
cluster of `v` at the stage `k`. -/
theorem obeysClusterRules_clusterLabel_iff {v} (hv : v ∈ S) :
    ObeysClusterRulesOn G M (clusterLabel G k M name) S ↔ ∀ u, u ∈ S ↔ c k u = c k v := by
  constructor
  · -- The members have one last name, and `S` is a union of last clusters.
    intro h u
    have same (hu : u ∈ S) : c k u = c k v :=
      h.last_eq _ (Multiset.mem_map_of_mem _ hu) _ (Multiset.mem_map_of_mem _ hv)
    have whole : c k u = c k v → u ∈ S :=
      h.mem_of_eq once (fun _ _ eq => named (congrFun eq 0)) (s := .last k)
        (hasConnectedClusters_cluster named) hv u
    exact ⟨same, whole⟩
  intro mem
  -- Clusters are never split, so `S` is a union of clusters at every stage.
  have earlier {w} (hw : w ∈ S) (s : Fin (k + 1)) : ∀ u, c s u = c s w → u ∈ S :=
    fun u same => (mem u).2 ((cluster_eq_of_le s.is_le same).trans ((mem w).1 hw))
  -- So a neighbour with the same name lies in `S`, and the rule, read from these labels on `S`, has
  -- the true next name as its solution.
  exact
    { closed := Multiset.forall_mem_map_iff.2 fun d hd s same =>
        Multiset.mem_map_of_mem _ (earlier (mem_filter.1 hd).2 s _ same)
      isNextName := Multiset.forall_mem_map_iff.2 fun w hw s =>
        (isNextName_mayJoin_iff (a := c s) (names := fun _ => rfl)
          (whole := earlier hw s.castSucc) (later := fun _ _ => rfl)).2 rfl
      last_eq := Multiset.forall_mem_map_iff.2 fun u hu => Multiset.forall_mem_map_iff.2
        fun w hw => ((mem u).1 hu).trans ((mem w).1 hw).symm }

/-- **Uniqueness of the labels.** Let labels give each vertex its own name at stage `0`, and let
each vertex lie in some set that obeys the local rules. Then they are the labels `clusterLabel` that
record the clusters. -/
theorem eq_clusterLabel (first : ∀ v, lab v 0 = name v)
    (h : ∀ v, ∃ S : Finset V, v ∈ S ∧ ObeysClusterRulesOn G M lab S) :
    lab = clusterLabel G k M name := by
  -- The names at a stage fix the next names, from the last name backwards.
  have different : lab.Injective := fun u v same => named (by rw [← first, same, first])
  suffices ∀ s v, lab v s = c s v from funext₂ fun v s => this s v
  intro s
  induction s using Fin.induction with
  | zero => exact first
  | succ s names =>
    have connected : HasConnectedClusters M (lab · s.castSucc) := by
      simpa only [names] using hasConnectedClusters_cluster named
    intro v
    induction v using (InvImage.wf (c s) (wellFounded_precedes (s := s))).induction with | _ v later
    -- The set `S` holds the whole cluster of `v`, so the stated names obey the rule for it.
    obtain ⟨S, hv, obeys⟩ := h v
    have whole := obeys.mem_of_eq once different connected hv
    have stated := obeys.isNextName _ (Multiset.mem_map_of_mem _ hv) s
    simp only [names] at whole stated
    exact (isNextName_mayJoin_iff names whole later).1 stated

end PlaneNet

end

/- Original module New.Seed.VertexReduction.Patches -/
@[expose] public section

/-!
# Dividing a vertex model into patches

This file is the first part of a reduction step in step 1 (Seed): the graphs of a vertex model
(`VertexModel`) are cut into connected pieces of bounded size with few edges between them, as in
planar separator theorems, and each piece is contracted to one vertex. Edges are open (*legs*,
`inl i` with `i` in `Λ`) or inner (`inr a` with `a` in `A`), with data in `D`. A *dart* (half-edge)
is a pair of an edge and a bit that names the end, so `d.1.isRight` says that `d` is inner, and
`d.flip` is its partner. A *map* is a graph given by the cyclic list of darts at each vertex.

`Lib.Combinatorics.SurfaceMap.Division` merges vertices into named clusters, here in `192 g` stages
for the *gain* `G = 2 ^ g` (this `g` is not the factor in `ReducesVertices`). At an even stage a
cluster takes the largest name, at an odd stage the least, among its own and those of the neighbours
that keep their name and share many edges with it for its size. The last clusters are the *patches*,
and the darts that leave a patch, legs included, are its *ports*. A patch has at most `massBound g`
darts, and a plane graph with `n` vertices of degree at most four has at most `8 n / 2 ^ g` ports
besides its legs. To count each graph once, the division must be unique and locally checkable. So
each vertex gets a *label*, the names of its clusters at all stages; on a path with the names
`0, 1, 2` the labels begin `(0, 0, 0)`, `(1, 2, 0)`, `(2, 2, 0)`.

The names, in `N`, are given with the sites. They have to tell the darts of a site, so that the
vertices of a graph have different names, and they may tell more, such as the entry of the site.

Main results: only the true labelling can pass the local test
(`labelling_eq_labelledBy_clusterLabel`), and its patches do (`exists_patch`); configurations
correspond to sets of patches whose ports match (`VertexModel.exists_bijOn_patches`, also for
`Diagonalization.PatchEvaluation`); and the value of a disc model (`DiscModel`) can be computed
patch by patch, with a new exponent that counts ports (`DiscModel.exists_patchValue_eq`).
-/

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {Λ A D N V : Type} [Fintype V] {g : ℕ}

/-! ### Contracting maps in a disc

This lemma serves `formsDiscs_ports`, near the end. The legs are `0, …, e`, and the
*boundary list* of a map holds its darts without a partner. -/

section
variable {C : Type} {e : ℕ}

/-- **Contraction keeps discs.** Let all graphs glued from the lists `M h` be discs (`FormsDiscs`).
For each `c` let the lists `M h` for `h` in `site c` form a nonempty map that may be replaced by one
vertex with its boundary list `o c` (`ContractsTo`; for two vertices with the lists `x a y` and
`a' z`, where `a, a'` are the darts of an edge, the list is `x z y`). Then all graphs glued from the
lists `o c` are discs too. -/
theorem FormsDiscs.contract {H : Type} {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M)
    {site : C → Multiset H} (ne : ∀ c, site c ≠ 0) {o}
    (contracts : ∀ c, ContractsTo ((site c).map M) (o c)) : FormsDiscs o := by
  intro S closes
  -- Each part has the excess of its boundary list. So the members of all parts of a family form a
  -- disc, which contracts to the family.
  have same : excess Dart.flip (dartsOf ((S.bind site).map M)) =
      excess Dart.flip (dartsOf (S.map o)) := by
    rw [Multiset.map_bind, dartsOf, Multiset.bind_assoc, dartsOf, Multiset.bind_map]
    exact excess_bind_congr fun c => (contracts c).excess_eq Dart.flip_flip
  have empty {S : Multiset C} : S.bind site = 0 ↔ S = 0 := by
    induction S using Multiset.induction <;> simp [ne]
  have disc := h (S.bind site) <| by
    simpa only [closesInside_iff, InnerDartsPairUp, same, Ne, Multiset.map_eq_zero, empty]
      using closes
  rw [Multiset.map_bind] at disc
  exact disc.contract fun c => (contracts c).replaces

end

/-! ### Labelled vertices and patches

A vertex is a list of darts. A *labelled vertex* has labels on itself and its darts, a *site* has
data on its darts, and a *labelled site* has both: `vertex` drops its data and `site` its labels. In
the text a patch is a last cluster of a graph. Two conditions recognise one from its labelled
vertices alone:

* `IsPatch`, *the test for patches*: there is a member, and the labels obey the rules of merging,
  among them one last name;
* `VertexModel.Patch`: besides, it is small, contracts to one vertex and can be built from sites of
  a given model.

The *true* labels of a graph are those that record its clusters (`clusterLabel`). -/

variable (g) in
/-- A bound for the number of darts (half-edges) of a patch, a piece of a divided map. The mass of a
cluster is `4` for each vertex plus `2 ^ g` for each dart that leads to another cluster. It is at
most `4 (2 ^ g + 1)` for one vertex, and grows by a factor of at most `49` in each of the `192 g`
stages of merging (`clusterMass_le`). -/
def massBound : ℕ := 4 * (2 ^ g + 1) * 49 ^ (192 * g)

variable (N g) in
/-- The label of a vertex: for each of the stages `0, …, 192 g` of merging vertices into clusters,
the name of the cluster that contains it. At stage `0` this is the name of the vertex. Two stages
shrink the number of edges between clusters by the factor `95 / 96`, up to an additive term
(`card_cut_add_two_le`), and `(96 / 95) ^ 96 ≥ 2`, so `192` stages halve it. -/
abbrev VertexLabel := ClusterLabel N (192 * g)

variable (N g) in
/-- The label of an edge: the labels of the two vertices at its ends. For a dart `d` of the edge,
the entry `d.2` belongs to the vertex of `d` and the entry `d.flip.2` to the other one. -/
abbrev EndLabels := Bool → VertexLabel N g

variable (Λ A N g) in
/-- A vertex of a divided map: its label and its darts, at most four, each with the labels at the
two ends of its edge. From these a vertex knows the clusters of its neighbours. -/
abbrev LabelledVertex := VertexLabel N g × ShortList (Dart (Λ ⊕ A) × EndLabels N g)

/-- The list of darts of a labelled vertex, with the labels of the edges dropped. -/
abbrev LabelledVertex.darts (v : LabelledVertex Λ A N g) := v.2.val.map Prod.fst

/-- The labels that the inner edges at `v` record for their ends at `v` and for their other ends. In
a labelled map these are the labels of `v` and of its neighbours (`isPatch_labelledBy_iff`). -/
def LabelledVertex.dartLabels (v : LabelledVertex Λ A N g) :=
  ((Multiset.ofList v.2.val).filter (·.1.1.isRight)).map fun (d, c) => (c d.2, c d.flip.2)

variable [LinearOrder N]

/-- According to the labels the family `ν` is one cluster of the last stage of merging (a *patch*).
The test reads only the labels; inside a map with the true labels the sets of vertices that pass it
are exactly the patches. -/
@[mk_iff] structure IsPatch (ν : Multiset (LabelledVertex Λ A N g)) : Prop where
  /-- There is a member. -/
  card_pos : 0 < ν.card
  /-- Each inner edge at a member records the label of the member for its end there. -/
  valid : ∀ v ∈ ν, ∀ q ∈ v.dartLabels, q.1 = v.1
  /-- The names follow the rules of the clustering, with the labels of the neighbours read off the
  edges: a neighbour with the same name at some stage is a member, the members with one name at a
  stage have the next name that the joining rule `IsNextName` gives their cluster, and all members
  have the same last name. -/
  obeys : ObeysClusterRules (2 ^ g) (ν.map Prod.fst) (ν.bind (·.dartLabels))

variable {γ : ℕ}

/-- Let the map `M` (a list of darts at each vertex) repeat no dart, and let its darts without a
partner be the inner ends of the legs. Then a dart at `v` has a partner if and only if its edge is
not a leg. -/
theorem mem_innerDarts_iff [Fintype Λ] [Nonempty V] {M : V → List (Dart (Λ ⊕ A))}
    (map : HasBoundary Dart.flip (dartsOf (univ.1.map M)) (univ.1.map (.inl ·, false))) {v d} :
    d ∈ innerDarts M ∧ vertexOf M d = v ↔ d ∈ M v ∧ d.1.isRight := by
  -- The darts without a partner are the inner ends of the legs, so the outer ends do not occur.
  have unpaired (d) : (∃ u, d ∈ M u) ∧ (¬∃ u, d.flip ∈ M u) ↔ d.1.isLeft ∧ d.2 = false := by
    have legs := map.mem_out d
    obtain ⟨_ | _, _ | _⟩ := d <;> simpa using legs.symm
  have partner (hd : d ∈ M v) : (∃ u, d.flip ∈ M u) ↔ d.1.isRight := by
    grind [unpaired d, unpaired d.flip, d.flip_flip, Dart.flip]
  grind [mem_innerDarts, vertexOf_eq map.nodup]

/-! ### Patches of a vertex model -/

namespace VertexModel

open LabelledSite Matrix

variable [Fintype N] {𝒮 : VertexModel (Λ ⊕ A) D} {x : Λ → D}

variable (𝒮 N g) in
/-- The vertex model `𝒮` with cluster labels added (`VertexModel.labelled`): a site is a site of `𝒮`
of degree at most four with names for the stages `1, …, 192 g` and end labels on its edges. -/
noncomputable abbrev clusterLabelled := 𝒮.labelled (EndLabels N g) (Fin (192 * g) → N)

variable (name : 𝒮.Site → N)

/-- The labelled vertex of a labelled site `u` keeps its darts and labels and drops the data. Its
own label starts with the name that `name` gives to the underlying site. -/
def LabelledSite.vertex (u : (𝒮.clusterLabelled N g).Site) : LabelledVertex Λ A N g :=
  (vecCons (name u.site) u.siteLabel, u.letters.map (.map id Prod.snd))

omit [LinearOrder N] in
/-- In a labelling a site sees, on each dart of an inner edge, the labels that the edge has for this
end and for the other. -/
theorem dartLabels_vertex_labelling [Nonempty N] {K : Finset 𝒮.Site} (deg y w v) :
    (vertex (g := g) name (labelling (K := K) deg y w v)).dartLabels =
      ((Multiset.ofList (𝒮.darts v)).filter (·.1.isRight)).map fun d =>
        (label w d.1 d.2, label w d.1 d.flip.2) := by
  simp [LabelledVertex.dartLabels, vertex, labelling, ShortList.map, darts, List.filter_map,
    Function.comp_def]

omit [LinearOrder N] in
/-- A labelled site has the darts of its labelled vertex. -/
theorem LabelledSite.darts_vertex (u : (𝒮.clusterLabelled N g).Site) :
    (vertex name u).darts = darts _ u := by
  simp [darts, LabelledVertex.darts, vertex, ShortList.map]

variable (g) in
/-- The small sets of labelled vertices that may be pieces of a graph of `𝒮` and be contracted. -/
@[ext] structure Patch where
  /-- The members. -/
  vertices : Finset (LabelledVertex Λ A N g)
  /-- Their labels say that they form one cluster after the last stage of merging. -/
  isPatch : IsPatch vertices.1
  /-- There are at most `massBound g / 4` members. -/
  four_mul_card_le : 4 * #vertices ≤ massBound g
  /-- They form a map that one vertex may replace, as every connected map does. -/
  contracts : ∃ o, ContractsTo (vertices.1.map (·.darts)) o
  /-- The members are the vertices of labelled sites. -/
  filled : ∃ S : Multiset _, S.map (vertex name) = vertices.1

variable {name}

noncomputable instance [Fintype Λ] [Fintype A] : Fintype (Patch g name) :=
  .ofInjective (·.vertices) fun _ _ => Patch.ext

namespace Patch
variable (P : Patch g name)

/-- The darts of a patch whose partners are not in it, listed in an order in which one vertex with
this list may replace the patch (`Patch.contractsTo`). -/
noncomputable def ports : List (Dart (Λ ⊕ A)) := P.contracts.choose

/-- A patch contracts to the list of its ports. -/
theorem contractsTo : ContractsTo (P.vertices.1.map (·.darts)) P.ports := P.contracts.choose_spec

/-- A patch has at most `massBound g` vertices. -/
theorem card_le : #P.vertices ≤ massBound g := by grind [P.four_mul_card_le]

/-- A patch has at most `massBound g` ports. -/
theorem length_le : P.ports.length ≤ massBound g := by
  grw [← Multiset.coe_card, P.contractsTo.le, card_dartsOf_le (by simp)]
  exact P.four_mul_card_le

end Patch

/-- The configurations of a patch `P` with the data `δ` on its ports: the sets of labelled sites,
one at each vertex of `P`, such that each edge has one datum, given by `δ` on the ports. -/
abbrev PatchConfiguration (P : Patch g name) (δ) := {S : Finset (𝒮.clusterLabelled N g).Site //
  S.1.map (vertex name) = P.vertices.1 ∧ HasEdgeData _ P.ports.get δ S.1}

noncomputable instance (P : Patch g name) (δ) : Fintype (PatchConfiguration P δ) := inferInstance

/-- In a configuration of a patch no letter (dart with its datum and labels) occurs twice, and the
letters without a partner are those on the ports. -/
theorem PatchConfiguration.hasBoundary {P : Patch g name} {δ} (S : PatchConfiguration P δ) :
    HasBoundary flipLetter (lettersOf _ S.val.1) (portLetters P.ports.get δ) := by
  -- The sites have the darts of the patch, a map with the ports as its boundary list.
  obtain ⟨S, fills, data⟩ := S
  refine data.hasBoundary ?_
  simpa only [← fills, Multiset.map_map, Function.comp_def, darts_vertex, List.ofFn_get] using!
    P.contractsTo.toIsCombinatorialMap

variable (name) in
/-- A stock of pieces into which the graphs of `𝒮` are cut. A piece, or *part*, is a set `part q` of
labelled sites whose labels claim that it is one last cluster, and `shown q` holds the letters on
the half-edges that leave it. A *letter* is a dart with its datum and labels, and its flip is the
partner with the same. In the plain case the parts are the configurations of patches
(`PatchConfiguration`); more are allowed, as `Diagonalization.PatchEvaluation` does not test
connectedness. -/
structure IsPatchFamily {T : Type} (part : T → Finset (𝒮.clusterLabelled N g).Site)
    (shown : T → Multiset (Dart (Λ ⊕ A) × D × EndLabels N g)) : Prop where
  /-- The parts are different. -/
  injective : part.Injective
  /-- Each part passes the test for patches. -/
  isPatch (q) : IsPatch ((part q).1.map (vertex name))
  /-- A part has no letter twice, and it shows the letters whose flips it lacks. -/
  hasBoundary (q) : HasBoundary flipLetter (lettersOf _ (part q).1) (shown q)
  /-- Each configuration of a patch is a part. -/
  mem_range (P : Patch g name) (δ) (S : PatchConfiguration P δ) : S.1 ∈ Set.range part

section
variable {T : Type} {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
  (parts : IsPatchFamily name part shown) (q : T)
include parts

/-- The letters of a part pair up, but for those that it shows. -/
theorem IsPatchFamily.pairsUp : PairsUp (lettersOf _ (part q).1) (shown q) :=
  (parts.hasBoundary q).excess_eq flipLetter_flipLetter

/-- A part has a member, as it passes the test for patches. -/
theorem IsPatchFamily.nonempty : (part q).Nonempty :=
  card_pos.1 ((parts.isPatch q).card_pos.trans_eq (Multiset.card_map ..))

/-- Let the sites form maps, and let the letters that the parts in `L` show pair up but for those on
the legs. Then each of these parts shows a letter. -/
theorem IsPatchFamily.card_pos [Fintype Λ] (maps : 𝒮.FormsMaps γ) {L : Finset T} {y}
    (paired : PairsUp (L.1.bind shown) (legLetters y)) (hq : q ∈ L) : 0 < (shown q).card := by
  -- Otherwise it is a closed component of the union of all, so it is empty.
  refine Multiset.card_pos.2 fun portless => (parts.nonempty q).ne_empty (val_eq_zero.1 ?_)
  have union : IsConfiguration _ y (L.1.bind (part · |>.1)) :=
    (pairsUp_bind parts.pairsUp L).trans paired
  exact maps.labelled.eq_zero_of_pairsUp_zero union (Multiset.le_bind _ hq)
    (by simpa only [portless] using parts.pairsUp q)

end

variable (g name) in
/-- The plain stock of pieces (`IsPatchFamily`). A site `r` of `𝒯` is a patch with data on its
ports, the half-edges that leave it. The pieces are the ways to choose labelled sites at the
vertices of the patch that fit these data (`PatchConfiguration`), and a piece shows the ports with
the data. -/
theorem isPatchFamily_patchConfiguration [Fintype Λ] [Fintype A] [Fintype D] :
    let 𝒯 := ofShapes (D × EndLabels N g) fun P : Patch g name => P.ports
    IsPatchFamily name (fun q : Σ r : 𝒯.Site, PatchConfiguration r.1 r.2 => q.2.val)
      (𝒯.lettersAt ·.1) where
  injective := by
    -- The sites tell the patch, which consists of their vertices.
    rintro ⟨⟨P, δ⟩, S, hS⟩ ⟨⟨P', δ'⟩, S', vertices, η, inside, outside⟩ (rfl : S = S')
    obtain rfl : P = P' := Patch.ext (val_injective (hS.1.symm.trans vertices))
    -- They tell the data too, as the letter on a port lies at one of them.
    obtain rfl : δ = δ' := funext fun i => by
      obtain ⟨u, hu, mem⟩ : ∃ u ∈ S, (P.ports.get i, δ i) ∈ u.letters.1 :=
        Multiset.mem_bind.1 <| Multiset.mem_of_le (PatchConfiguration.hasBoundary ⟨S, hS⟩).le
          (Multiset.mem_map_of_mem _ (mem_univ_val i))
      exact (inside u hu _ mem).trans (outside i)
    rfl
  isPatch := fun ⟨⟨P, _⟩, _, vertices, _⟩ => (congrArg IsPatch vertices).mpr P.isPatch
  hasBoundary q := by simpa only [portLetters, Fin.univ_val_map] using! q.2.hasBoundary
  mem_range P δ S := ⟨⟨⟨P, δ⟩, S⟩, rfl⟩

/-! ### The true labels of one graph

Let the sites form maps of genus at most `γ` (`maps`). Take a configuration `K` (`hK`) whose sites
have the lists of darts `M` and different names (`names`). Let `τ d` be the site at
which the dart `d` lies, and merge the sites into clusters. Then `lab v` is the label that records
the clusters of `v`, `c v` is the name of its last cluster, and `ι v` is the site `v` with these
*true* labels. -/

section Graph
variable [Fintype Λ] [Nonempty N] {K : Finset 𝒮.Site} [Nonempty K]
  (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)

local notation "M" => fun v : K => darts 𝒮 v
local notation "τ" => vertexOf M
local notation "lab" => clusterLabel (2 ^ g) (192 * g) M fun v => name v
local notation "c" => cluster (2 ^ g) M (fun v => name v) (192 * g)

/-- The labelling of the sites `K` in which the site `v` has the label `ℓ v`, and each edge records
the labels of its two ends. -/
noncomputable def labelledBy (ℓ : K → VertexLabel N g) : K ↪ (𝒮.clusterLabelled N g).Site :=
  labelling deg (vecTail ∘ ℓ) fun a b => ℓ (τ (.inr a, b))

local notation "ι" => labelledBy deg lab

variable (g name) in
/-- The sites of `K` that lie in one cluster with `v` after the last stage of merging (`cluster`),
each with the labels that record the clusters of it and of its neighbours. These sets are the
patches. -/
noncomputable abbrev lastCluster (v : K) : Finset (𝒮.clusterLabelled N g).Site :=
  (univ.filter (c · = c v)).map ι

variable (maps : 𝒮.FormsMaps γ) (hK : 𝒮.IsConfiguration x K.1)
include maps hK

omit [Nonempty K] in
/-- A configuration has no dart twice, and its darts without a partner are the inner ends of the
legs. -/
theorem FormsMaps.hasBoundary :
    HasBoundary Dart.flip (dartsOf (univ.1.map M)) (univ.1.map (.inl ·, false)) :=
  K.1.attach_map_val' 𝒮.darts ▸ .of_excess_eq Dart.flip_flip (maps.nodup_dartsOf hK)
    hK.excess_dartsOf (by simp [Dart.flip])

/-- Let each label `ℓ v` have the name of `v` at stage `0`, and let each edge record the labels of
its ends. The test `IsPatch` reads the labels of the neighbours off the edges, and
`ObeysClusterRulesOn` reads them at the neighbours in the map. For a set of sites with a member `v`
the two agree. -/
theorem isPatch_labelledBy_iff {ℓ : K → VertexLabel N g} (start : ∀ v, ℓ v 0 = name v)
    {S : Finset K} {v} (hv : v ∈ S) : IsPatch (S.1.map (vertex name ∘ labelledBy deg ℓ)) ↔
      ObeysClusterRulesOn (2 ^ g) M ℓ S := by
  -- The vertex at `v` has the label `ℓ v`. The darts at `v` that have a partner are those not on a
  -- leg, and on each of them the vertex sees the labels at both ends.
  have map := maps.hasBoundary hK
  let m := vertex name ∘ labelledBy deg ℓ
  let inner (v) := {d ∈ innerDarts M | τ d = v}.1
  have own (v) : (m v).1 = ℓ v := (congrArg (vecCons · _) (start v).symm).trans (cons_head_tail _)
  have distinct (v) : (Multiset.ofList (M v)).Nodup :=
    (Multiset.nodup_bind.1 map.nodup).1 _ (Multiset.mem_map_of_mem _ (mem_univ v))
  have darts (v) : inner v = (Multiset.ofList (M v)).filter (·.1.isRight) :=
    ((nodup _).ext ((distinct v).filter _)).2 fun d => by
      simp [mem_innerDarts_iff map]
  have ends (v) : (m v).dartLabels = (inner v).map fun d => (ℓ (τ d), ℓ (τ d.flip)) := by
    rw [darts]
    refine (dartLabels_vertex_labelling name deg _ _ v).trans (Multiset.map_congr rfl ?_)
    rintro ⟨_ | a, b⟩ hd
    · simp at hd
    · rfl
  -- So there is a member, the edges record the labels of the members, and the rules read the labels
  -- of the members and of the darts at `S`.
  have nonempty : 0 < (S.1.map m).card := by simpa [card_pos] using ⟨v, hv⟩
  have valid : ∀ u ∈ S.1.map m, ∀ q ∈ u.dartLabels, q.1 = u.1 := by
    simp only [Multiset.forall_mem_map_iff, ends, own]
    exact fun v _ d hd => congrArg ℓ (mem_filter.1 hd).2
  have labels : (S.1.map m).map Prod.fst = S.1.map ℓ := by
    simp only [Multiset.map_map, ← own, Function.comp]
  have sorted : S.1.bind inner = {d ∈ innerDarts M | τ d ∈ S}.1 :=
    congrArg val (disjiUnion_filter_eq (innerDarts M) S τ)
  have seen : (S.1.map m).bind (·.dartLabels) = dartLabels M ℓ S := by
    simp only [Multiset.bind_map, ends, ← Multiset.map_bind, sorted, dartLabels]
    congr!
  rw [isPatch_iff, and_iff_right nonempty, and_iff_right valid, labels, seen]

variable (names : Function.Injective fun v : K => name v)
include names

/-- Give the sites the labels that record their clusters at all stages of merging. Then a set `S` of
these labelled sites with the site `v` passes the test `IsPatch` if and only if it is the cluster of
`v` after the last stage. -/
theorem isPatch_iff_eq_cluster {S v} (sub : S ⊆ univ.map ι) (hv : ι v ∈ S) :
    IsPatch (S.1.map (vertex name)) ↔ S = lastCluster g name deg v := by
  -- Read the test in the map, where the rules recognise the last clusters.
  obtain ⟨S, -, rfl⟩ := subset_map_iff.1 sub
  have own : v ∈ S := by simpa using hv
  rw [map_inj, map_val, Multiset.map_map, isPatch_labelledBy_iff deg maps hK (fun _ => rfl) own,
    obeysClusterRules_clusterLabel_iff (maps.hasBoundary hK).nodup names own]
  simp [Finset.ext_iff]

variable (g) in
/-- Give the sites the labels that record their clusters. Then the labelled vertices of the last
cluster of a site `v` form a `Patch`: there are at most `massBound g / 4`, one vertex may replace
them (`ContractsTo`), and they pass the test `IsPatch`. -/
theorem exists_patch (v : K) :
    ∃ P : Patch g name, (lastCluster g name deg v).1.map (vertex name) = P.vertices.1 := by
  -- Let `P` be the last cluster of `v` with its labels.
  let m := vertex name ∘ ι
  have injective : m.Injective := fun u u' eq => names congr(($eq).1 0)
  let P := (univ.filter (c · = c v)).map ⟨m, injective⟩
  -- The members have the darts of the cluster, which contracts.
  have contracts : ∃ o, ContractsTo (P.1.map (·.darts)) o := by
    simpa [P, m, darts_vertex, darts_labelled] using!
      (hasConnectedClusters_cluster names).exists_contractsTo (maps.hasBoundary hK).nodup (c v)
  have vertices : (lastCluster g name deg v).1.map (vertex name) = P.1 := Multiset.map_map ..
  have patch : IsPatch P.1 := vertices ▸ (isPatch_iff_eq_cluster deg maps hK names
    (map_subset_map.2 (subset_univ _)) (v := v) (by simp)).2 rfl
  -- They are few, as each counts `4` in the mass of the cluster.
  have small := calc 4 * #P
    _ ≤ clusterMass (2 ^ g) M c (c v) := le_add_right (by rw [card_map])
    _ ≤ massBound g := clusterMass_le names (by simp [VertexModel.darts, deg]) ..
  exact ⟨⟨P, patch, small, contracts, _, vertices⟩, vertices⟩

/-! Now take a family of parts. -/

variable {T : Type} {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
  (parts : IsPatchFamily name part shown)
include parts

/-- **The local test singles out the true labels.** Give the sites and edges of the graph any labels
`y` and `w`. If each labelled site lies in a part (`IsPatchFamily`) made of these labelled sites,
then the labels are the true ones, which record the clusters: the labelling is `ι`. -/
theorem labelling_eq_labelledBy_clusterLabel {y w}
    (covered : IsCoveredBy part (univ.map (labelling deg y w))) : labelling deg y w = ι := by
  -- Each site `v` lies in a set `S` that passes the test, the set of the sites of a part.
  have map := maps.hasBoundary hK
  have cover (v) : ∃ S : Finset K, v ∈ S ∧ IsPatch (S.1.map (vertex name ∘ labelling deg y w)) := by
    obtain ⟨q, sub, mem⟩ := covered _ (mem_map_of_mem _ (mem_univ v))
    obtain ⟨S, -, eq : part q = S.map (labelling deg y w)⟩ := subset_map_iff.1 sub
    exact ⟨S, by simpa [eq] using mem, by simpa [eq] using parts.isPatch q⟩
  -- Each dart records the label `ℓ v` of its site `v`, so each edge records those of its ends.
  let ℓ (v : K) : VertexLabel N g := vecCons (name v) (y v)
  have records (v a b) (dart : (.inr a, b) ∈ M v) : w a b = ℓ v := by
    obtain ⟨S, mem, passes⟩ := cover v
    have valid : ∀ p ∈ (vertex name (labelling deg y w v)).dartLabels, p.1 = ℓ v :=
      passes.valid _ (Multiset.mem_map_of_mem _ mem)
    rw [dartLabels_vertex_labelling, Multiset.forall_mem_map_iff] at valid
    exact valid (.inr a, b) (Multiset.mem_filter.2 ⟨dart, rfl⟩)
  have ends : labelling deg y w = labelledBy deg ℓ := labelling_congr deg y fun v a b dart => by
    obtain ⟨near, far⟩ := mem_innerDarts.1 ((mem_innerDarts_iff map).2 ⟨dart, rfl⟩).1
    ext1 b'
    obtain rfl | rfl := Bool.eq_or_eq_not b' b
    exacts [records _ _ _ near, records _ _ _ far]
  rw [ends] at cover ⊢
  -- The sets `S` obey the rules in the map, so the labels `ℓ` are the true ones.
  have labels : ℓ = lab := eq_clusterLabel map.nodup names (fun _ => rfl) fun v => by
    obtain ⟨S, mem, passes⟩ := cover v
    exact ⟨S, mem, (isPatch_labelledBy_iff deg maps hK (fun _ => rfl) mem).1 passes⟩
  rw [labels]

/-- Give the sites the labels that record their clusters. Then each labelled site lies in exactly
one part (`IsPatchFamily`) inside the graph. -/
theorem isPartitionedBy_clusterLabel [Nonempty Λ] : IsPartitionedBy part (univ.map ι) := by
  -- The last cluster `S` of a site is a configuration of a patch for the data on its ports.
  refine forall_mem_map.2 fun v _ => ?_
  obtain ⟨P, vertices⟩ := exists_patch g deg maps hK names v
  have paired : IsConfiguration _ (labelledLegs x) (univ.map ι).1 := hK.map_labelling deg ..
  obtain ⟨η, inside, -⟩ := paired.exists_edge_data (maps.labelled.nodup_dartsOf paired)
  let S := lastCluster g name deg v
  have fits : HasEdgeData _ P.ports.get (fun i => η (P.ports.get i).1) S.1 :=
    ⟨η, fun u hu => inside u (map_subset_map.2 (subset_univ _) hu), fun _ => rfl⟩
  obtain ⟨q, eq⟩ : S ∈ Set.range part := parts.mem_range P _ ⟨S, vertices, fits⟩
  -- So it is a part. Each part with `v` inside the graph passes the test, so it is this cluster.
  refine ⟨q, by simp [eq, S], fun q' ⟨sub, mem⟩ => parts.injective ?_⟩
  rw [eq, (isPatch_iff_eq_cluster deg maps hK names sub mem).1 (parts.isPatch q')]

/-- **Ports lie on legs or between clusters.** Give the sites the labels that record their
clusters. Take a part inside this graph, and a port `z` of it: a half-edge, with its datum and
labels, whose other half is not in the part. Then `z` lies on a leg (an open edge of the graph), or
its edge joins two different last clusters. -/
theorem mem_legs_or_cluster_ne {q z} (sub : part q ⊆ univ.map ι) (hz : z ∈ shown q) :
    (∃ i, (.inl i, false) = z.1) ∨ z.1 ∈ innerDarts M ∧ c (τ z.1) ≠ c (τ z.1.flip) := by
  -- The letter `z` lies at a vertex `v` of the part, and its flip does not lie in the part.
  obtain ⟨⟨_, hv, near⟩, alone⟩ : (∃ u ∈ part q, z ∈ u.letters.1) ∧
      ∀ u ∈ part q, flipLetter z ∉ u.letters.1 := by
    simpa [(parts.hasBoundary q).mem_out] using hz
  obtain ⟨v, -, rfl⟩ := mem_map.1 (sub hv)
  -- In the whole graph the letters pair up. So `z` is on a leg, or its flip lies at a vertex `u`.
  have paired : IsConfiguration _ (labelledLegs x) (univ.map ι).1 := hK.map_labelling deg ..
  obtain ⟨u, far⟩ | leg :
      (∃ u, flipLetter z ∈ (ι u).letters.1) ∨ z ∈ legLetters (labelledLegs x) := by
    simpa [-Subtype.exists, -univ_eq_attach] using mem_or_mem_of_excess_eq flipLetter_flipLetter
      paired (Multiset.mem_bind.2 ⟨ι v, sub hv, near⟩)
  case inr => exact .inl ((Multiset.mem_map.1 leg).imp fun _ h => congrArg Prod.fst h.2)
  have here : z.1 ∈ 𝒮.darts v := darts_labelled (ι v) ▸ List.mem_map_of_mem near
  have there : z.1.flip ∈ 𝒮.darts u := darts_labelled (ι u) ▸ List.mem_map_of_mem far
  -- The part is the last cluster of `v` and lacks `u`.
  have whole : part q = lastCluster g name deg v :=
    (isPatch_iff_eq_cluster deg maps hK names sub hv).1 (parts.isPatch q)
  have apart : c v ≠ c u := fun same => alone (ι u) (by simp [whole, same]) far
  have once := (maps.hasBoundary hK).nodup
  rw [mem_innerDarts, vertexOf_eq once here, vertexOf_eq once there]
  exact .inr ⟨⟨here, there⟩, apart⟩

/-- **Ports are few.** Give the sites the labels that record their clusters for the gain `2 ^ g`.
Let `shown q` hold the ports of the part `q`, its half-edges whose other halves are not in it. For
the parts inside the graph these number at most `card Λ + (8 #K + γ massBound g) / 2 ^ g` in all;
the first term counts the open edges of the graph, and the second bounds the half-edges between
clusters (`card_cut_le`). -/
theorem mul_sum_card_ports_le [Nonempty Λ] [Fintype T] : 2 ^ g * ∑ q with part q ⊆ univ.map ι,
    (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
  -- These letters are among the letters of the graph, so their darts are different.
  let L : Finset T := {q | part q ⊆ univ.map ι}
  have among : L.1.bind shown ≤ lettersOf _ (univ.map ι).1 := by
    rw [← bind_filter_subset (isPartitionedBy_clusterLabel deg maps hK names parts), lettersOf,
      Multiset.bind_assoc]
    exact sum_le_sum fun q _ => (parts.hasBoundary q).le
  let darts := (L.1.bind shown).map Prod.fst
  have distinct : darts.Nodup := Multiset.nodup_of_le (Multiset.map_le_map among) <| by
    rw [map_fst_lettersOf]
    exact maps.labelled.nodup_dartsOf (hK.map_labelling deg ..)
  -- They lie on legs or between clusters.
  let legs : Multiset (Dart (Λ ⊕ A)) := univ.1.map (.inl ·, false)
  let cut := {d ∈ innerDarts M | c (τ d) ≠ c (τ d.flip)}
  have le : darts ≤ legs + cut.1 := by
    refine (Multiset.le_iff_subset distinct).2 (Multiset.forall_mem_map_iff.2 fun z hz => ?_)
    obtain ⟨q, hq, port⟩ := Multiset.mem_bind.1 hz
    simpa [legs, cut] using mem_legs_or_cluster_ne deg maps hK names parts (mem_filter.1 hq).2 port
  have few : 2 ^ g * #cut ≤ 8 * #K + γ * massBound g := by
    obtain ⟨out, hγ⟩ := maps.isMap hK
    rw [← K.1.attach_map_val' 𝒮.darts] at hγ
    rw [← Fintype.card_coe K]
    exact card_cut_le names (by simp [VertexModel.darts, deg]) hγ rfl
  calc _ = 2 ^ g * darts.card := by simp [darts, L]
    _ ≤ 2 ^ g * (legs + cut.1).card := by grw [le]
    _ = 2 ^ g * (card Λ + #cut) := by simp [legs]
    _ ≤ _ := by linear_combination few

end Graph

/-! ### Graphs as sets of patches -/

/-- **Graphs as sets of patches.** Each graph of `𝒮` is cut in one way into small pieces, with few
edges between them. Let the graphs have the open edges `Λ`, genus at most `γ` and degrees at most
four, and let the name in `N` of a site tell its darts (`named`). Take a stock of pieces `part q`
for the division with the gain `2 ^ g`, where `shown q` holds the half-edges, with their data and
labels, that leave the piece (`IsPatchFamily`). Then the configurations `K` of `𝒮` correspond to the
sets `L` of pieces whose half-edges `shown q` match, but for those on the open edges (`PairsUp`).
The pieces for `K` consist of the sites of `K`, so a sum of values `τ s` over `K` may be taken piece
by piece. At most `card Λ + (8 #K + γ massBound g) / 2 ^ g` half-edges leave them in all. -/
theorem exists_bijOn_patches [Fintype Λ] [Nonempty Λ] [Nonempty N]
    (maps : 𝒮.FormsMaps γ) (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)
    (named : 𝒮.darts.FactorsThrough name) (x) {T : Type}
    {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
    (parts : IsPatchFamily name part shown) {R : Type} [AddCommMonoid R] (τ : 𝒮.Site → R) :
    let 𝒦 := {K : Finset _ | 𝒮.IsConfiguration x K.1}
    ∃ patches, Set.BijOn patches 𝒦
        {L : Finset T | PairsUp (L.1.bind shown) (legLetters (labelledLegs x))} ∧
      ∀ K ∈ 𝒦, ∑ q ∈ patches K, ∑ u ∈ part q, τ u.site = ∑ s ∈ K, τ s ∧
        2 ^ g * ∑ q ∈ patches K, (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
  intro 𝒦
  have := Fintype.ofInjective part parts.injective
  -- A configuration `K` has one labelling that is covered by parts. These parts do not meet, and
  -- they have few ports.
  have divided (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : ∃ (y : K → _) (w : _),
      let J := univ.map (labelling deg y w)
      (∀ y' w', IsCoveredBy part (univ.map (labelling deg y' w')) →
        labelling deg y' w' = labelling deg y w) ∧ IsPartitionedBy part J ∧
      2 ^ g * ∑ q with part q ⊆ J, (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
    -- It is not empty, and its sites have different names, as they have different darts.
    have : Nonempty K :=
      (hK.exists_mem_lettersAt_leg (Classical.arbitrary Λ)).elim fun s h => ⟨s, h.1⟩
    have names : Function.Injective fun v : K => name v := fun u v same => by
      obtain ⟨d, mem⟩ := List.exists_mem_of_ne_nil _ (maps.ne_nil u)
      exact eq_of_nodup_dartsOf (maps.hasBoundary hK).nodup u v d mem (by rwa [← named same])
    -- Take the true labels.
    exact ⟨_, _, fun _ _ => labelling_eq_labelledBy_clusterLabel deg maps hK names parts,
      isPartitionedBy_clusterLabel deg maps hK names parts,
      mul_sum_card_ports_le deg maps hK names parts⟩
  -- Add these labels, and group the labelled sites into parts. Both steps are bijections.
  choose! y w unique once few using divided
  let lift (K) := univ.map (labelling deg (y K) (w K))
  let 𝒥 := {J : Finset _ | IsConfiguration _ (labelledLegs x) J.1 ∧ IsCoveredBy part J}
  have labelled : Set.BijOn lift 𝒦 𝒥 :=
    maps.bijOn_labelling deg (fun K hK u hu => (once K hK u hu).exists) unique
  have grouped : Set.BijOn (fun J => univ.filter (part · ⊆ J)) 𝒥
      {L | PairsUp (L.1.bind shown) (legLetters (labelledLegs x))} :=
    maps.labelled.bijOn_parts parts.pairsUp parts.nonempty (labelled.forall.2 once)
  refine ⟨fun K => {q | part q ⊆ lift K}, grouped.comp labelled, fun K hK => ⟨?_, few K hK⟩⟩
  -- The parts inside `lift K` make up `lift K`, which lies over `K`.
  rw [sum_eq_multiset_sum K, ← map_site_labelling deg (y K) (w K), ← bind_filter_subset (once K hK)]
  simp [Multiset.map_bind, Multiset.sum_bind, lift]

variable {e : ℕ} {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} {name : 𝒮.Site → N}

/-- If the lists of darts of `𝒮` form discs, so do the lists of ports of its patches. -/
theorem formsDiscs_ports (discs : FormsDiscs 𝒮.darts) :
    FormsDiscs fun P : Patch g name => P.ports := by
  -- Patches contract, and their vertices have the darts of sites.
  choose S fills using Patch.filled (g := g) (name := name)
  let sites (P) : Multiset 𝒮.Site := (S P).map site
  have nonempty (P) : 0 < (sites P).card := by simpa [sites, ← fills] using P.isPatch.card_pos
  have same (P) : (sites P).map 𝒮.darts = P.vertices.1.map (·.darts) := by
    simp [sites, ← fills, darts_vertex, darts_labelled]
  exact discs.contract (fun P => Multiset.card_pos.1 (nonempty P)) fun P => same P ▸ P.contractsTo

end VertexModel

/-! ### The patches of a disc model -/

open Weight VertexModel LabelledSite

variable {e t c : ℕ} (𝒟 : DiscModel e t c)

/-- The names of the vertices of a disc model: what a patch must know of a site, namely its darts
and the exponents of its entry. -/
abbrev DiscModel.VertexName :=
  ShortList (Dart (Fin (e + 1) ⊕ 𝒟.Name)) × Icc (-(2 ^ t : ℕ) : Exponent (c + 2)) (2 ^ t : ℕ)

/-- The rule for merging clusters reads an order of their names. Here any order serves. -/
noncomputable instance : LinearOrder 𝒟.VertexName := WellOrderingRel.isWellOrder.linearOrder

/-- The name of a site: its darts and the exponents of its entry. -/
def DiscModel.vertexName (s : 𝒟.vertexModel.Site) : 𝒟.VertexName :=
  (⟨𝒟.vertexModel.darts s, by simp [darts, 𝒟.length_le]⟩,
    ⟨_, Exponent.mem_Icc.2 (𝒟.abs_le s)⟩)

variable (g) (h : ℕ)

/-- The value of `𝒟` at the bits `x` on the legs, computed patch by patch, for the division with the
gain `2 ^ g`. Contract each patch to a vertex, so that a site is a patch `P` with data `δ`: a datum,
and the labels of the two end vertices, on each of its `ℓ` ports. The label of a vertex starts with
its name, which tells the exponents of the entry of a site there. So all configurations of the patch
have the same product of entries, the term whose exponents are the sum of these. The entry of
`(P, δ)` is the number of configurations with the data `δ`, times this term, times the power `h ℓ`
of a new variable, to which each port adds `h` (`portTerm`). For two vertices of degree two joined
by an edge, the number counts the pairs of sites that agree on the datum of this edge and have the
data `δ` on the other two. -/
noncomputable abbrev DiscModel.patchValue (x : Bits (e + 1)) : Weight (c + 3) :=
  (ofShapes (Bits (t ^ 4 + 1) × EndLabels 𝒟.VertexName g)
      fun P : Patch g 𝒟.vertexName => P.ports).partitionFunction
    (fun ⟨P, δ⟩ => (card (PatchConfiguration P δ) : ℤ) •
      portTerm (h * P.ports.length) (∑ v ∈ P.vertices, (v.1 0).2))
    (labelledLegs (constantString ∘ x))

/-- **Division into patches.** The value of a disc model computed patch by patch is its value with
the exponent `h * cut K` in front of the term of each configuration `K`, for some `cut` with
`cut K ≤ 8 #K / 2 ^ g + e + 1`. In the proof it is the number of ports in the division of `K`. -/
theorem DiscModel.exists_patchValue_eq (x : Bits (e + 1)) : ∃ cut : Finset 𝒟.vertexModel.Site → ℕ,
    (∀ K ∈ 𝒟.configurations x, 2 ^ g * cut K ≤ 8 * #K + 2 ^ g * (e + 1)) ∧
      𝒟.patchValue g h x =
        ∑ K ∈ 𝒟.configurations x, portTerm (h * cut K) (∑ s ∈ K, 𝒟.exponent s) := by
  -- A site of `𝒯` is a patch with data on its ports, and a site of `𝒬` adds a configuration of it.
  let name := 𝒟.vertexName
  let 𝒯 := ofShapes (Bits (t ^ 4 + 1) × EndLabels 𝒟.VertexName g) fun P : Patch g name => P.ports
  let 𝒬 : VertexModel _ _ :=
    { Site := Σ r : 𝒯.Site, PatchConfiguration r.1 r.2, lettersAt q := 𝒯.lettersAt q.1 }
  let ports (r : 𝒯.Site) := r.1.ports.length
  let data : _ → Bits (t ^ 4 + 1) := constantString ∘ x
  -- The name of a site tells its darts. So the configurations `K` correspond to those of `𝒬`. The
  -- patches of `K` have the exponents of `K` in all, and few ports.
  have named : 𝒟.vertexModel.darts.FactorsThrough name := fun _ _ same => congr($same.1)
  obtain ⟨patches, bij, facts⟩ := exists_bijOn_patches 𝒟.formsDiscs.formsMaps 𝒟.length_le named
    data (isPatchFamily_patchConfiguration g name) 𝒟.exponent
  choose exponents few using fun K (hK : K ∈ 𝒟.configurations x) => facts K (mem_filter.1 hK).2
  refine ⟨fun K => ∑ q ∈ patches K, ports q.1, by simpa [ports] using few, ?_⟩
  -- The exponents of a site can be read from the name of its vertex. So the entry at `r` is the sum
  -- of the entries of the sites of `𝒬` over it.
  let entry (q : 𝒬.Site) := portTerm (h * ports q.1) (∑ u ∈ q.2.val, 𝒟.exponent u.site)
  have entry_eq (r s) : entry ⟨r, s⟩ = portTerm (h * ports r) (∑ v ∈ r.1.vertices, (v.1 0).2) := by
    rw [sum_eq_multiset_sum r.1.vertices, ← s.prop.1, Multiset.map_map]
    rfl
  have fibre (r) : ∑ q with q.1 = r, entry q = (card (PatchConfiguration r.1 r.2) : ℤ) •
      portTerm (h * ports r) (∑ v ∈ r.1.vertices, (v.1 0).2) := by
    simp [𝒬, sum_filter, Fintype.sum_sigma (ι := 𝒯.Site), entry_eq]
  -- Multiply out these sums, and collect the factors of the patches of `K`.
  have maps : 𝒯.FormsMaps 0 := (formsDiscs_ports 𝒟.formsDiscs).ofShapes.formsMaps
  calc _ = 𝒬.partitionFunction entry (labelledLegs data) := .symm <|
        maps.partitionFunction_eq_of_sum_fibre Sigma.fst Function.injective_id (fun _ => rfl)
          (legs := fun _ => rfl) (letters := by simp [𝒬]) fun _ _ r _ => fibre r
    _ = ∑ K ∈ 𝒟.configurations x, ∏ q ∈ patches K, entry q :=
        .symm (bij.sum_filter_eq fun _ _ => rfl)
    _ = _ := sum_congr rfl fun K hK => by rw [prod_portTerm, ← mul_sum, exponents K hK]

end PlaneNet

end

/- Original module Lib.Circuit.Basic -/
@[expose] public section

/-!
# Boolean circuits

This file defines the circuits of step 1 (Seed). Data are written as bit strings (`HasCode`). A
*gate* is a look-up table: it reads a string of `ℓ + 8` bits, each an input bit, a constant or an
output of an earlier gate, and puts out any functions of this string (`Computes`). The `8` bits
suffice for the connectives, and a large `ℓ` serves to look up a row of a table. The *size* of a
circuit is the number of its gates (`HasCircuitOfSize`); sizes add up under composition and pairing.

Levels take the place of "polynomial size". A map has a circuit *of level* `s` (`HasCircuitOfLevel`;
it is *easy*) if at most `σ s` gates compute the bits of its value from those of its argument. Here
`σ` is an increasing sequence with `(σ s) ^ 2 ≤ σ (s + 1)` (`GrowthScale`), so adding or multiplying
two numbers of gates costs one level. In step 1, `σ s = B ^ τ s` for a fixed scale `τ` and a
large base `B`; a fixed level then means a size polynomial in `B`.

Copying bits costs no level (`copy`), and a map on at most `ℓ + 8` bits has a circuit of every level
(`table`). Composites, pairs, families of `σ s` maps and loops of `σ s` rounds cost one level each
(`comp`, `prodMk`, `pi`, `foldr`). `Lib.Circuit.Logic` builds on these rules, and
`Lib.Circuit.Compile` turns a circuit into a system of constraints.

Reference: Arora, Barak, Computational Complexity, 2009, §6.1.
-/

open Finset Classical
open Fintype (card)

namespace Circuit

variable {α β γ J : Type} [HasCode α] [HasCode β] [HasCode γ] {ℓ n : ℕ}

/-! ### Gates -/

/-- The gates `G` compute the bit `u x` from the code of the input `x`. A gate is recorded as the
map `w` that sends `x` to the string of `n` bits that the gate reads. No wiring is recorded: the
induction supplies it, and excludes cycles, since a gate can be used only once its bits are
computed. All functions of the string count as outputs of one gate; this is harmless, as
`Lib.Circuit.Compile` spends one variable on the string and none on the outputs.

For example, on inputs `x = (a, b, c)` of three bits the gates `x ↦ (a, b)` and `x ↦ (a ∧ b, c)`
compute `(a ∧ b) ∨ c`. The first puts out `a ∧ b`, and the second the disjunction of its two
bits. -/
inductive Computes (G : Finset (α → Bits n)) : (α → Bool) → Prop
  /-- Constants are given. -/
  | const (b : Bool) : Computes G fun _ => b
  /-- The bits of the input are given. -/
  | input (p : BitIndex α) : Computes G fun x => code x p
  /-- A gate whose bits are computed puts out every function `F` of them. -/
  | gate {w : α → Bits n} (mem : w ∈ G) (reads : ∀ i, Computes G fun x => w x i)
      (F : Bits n → Bool) : Computes G fun x => F (w x)

/-- **Substitution.** Let the gates `F` read the code of `g x` in place of their own input. If these
gates lie in `K`, and `K` computes the bits of `g x`, then `K` computes all that `F` does. -/
theorem Computes.comp {F : Finset (β → Bits n)} {K : Finset (α → Bits n)} {g : α → β} {u}
    (hu : Computes F u) (inputs : ∀ p, Computes K fun x => code (g x) p)
    (gates : ∀ w ∈ F, w ∘ g ∈ K) : Computes K fun x => u (g x) := by
  induction hu with
  | const b => exact .const b
  | input p => exact inputs p
  | gate mem _ Φ ih => exact .gate (gates _ mem) ih Φ

theorem Computes.mono {G H : Finset (α → Bits n)} {u : α → Bool} (hu : Computes G u)
    (sub : G ⊆ H) : Computes H u :=
  hu.comp (g := id) .input sub

/-- Each bit of a padded codeword is an input bit or a constant. -/
theorem Computes.paddedCode {G : Finset (α → Bits n)} {m} (i) :
    Computes G fun x => paddedCode m x i := by
  unfold Circuit.paddedCode
  split_ifs
  · exact .input _
  · exact .const false

/-! ### The size of a circuit -/

variable (n) in
/-- The map `g` has a circuit of size `m`: at most `m` gates, which read `n` bits each, compute all
bits of the code of `g x`. -/
def HasCircuitOfSize (m : ℕ) (g : α → β) : Prop :=
  ∃ G : Finset (α → Bits n), #G ≤ m ∧ ∀ p, Computes G fun x => code (g x) p

namespace HasCircuitOfSize

variable {k m : ℕ}

theorem mono {g : α → β} (h : HasCircuitOfSize n k g) (le : k ≤ m) : HasCircuitOfSize n m g :=
  h.imp fun _ => .imp_left le.trans'

/-- **Sizes add up under composition.** The gates of `f` read the output of the gates of `g` in
place of their own input. -/
theorem comp {f : β → γ} {g : α → β} (hf : HasCircuitOfSize n k f) (hg : HasCircuitOfSize n m g) :
    HasCircuitOfSize n (k + m) fun x => f (g x) := by
  obtain ⟨F, F_le, hF⟩ := hf
  obtain ⟨G, G_le, hG⟩ := hg
  refine ⟨F.image (· ∘ g) ∪ G, by grw [card_union_le, card_image_le, F_le, G_le], fun p => ?_⟩
  exact (hF p).comp (fun q => (hG q).mono subset_union_right)
    fun _ mem => mem_union_left _ (mem_image_of_mem _ mem)

/-- Sizes add up under pairing. -/
theorem prodMk {f : γ → α} {g : γ → β} (hf : HasCircuitOfSize n k f) (hg : HasCircuitOfSize n m g) :
    HasCircuitOfSize n (k + m) fun x => (f x, g x) := by
  obtain ⟨F, F_le, hF⟩ := hf
  obtain ⟨G, G_le, hG⟩ := hg
  refine ⟨F ∪ G, by grw [card_union_le, F_le, G_le], ?_⟩
  rintro (p | p)
  · exact (hF p).mono subset_union_left
  · exact (hG p).mono subset_union_right

end HasCircuitOfSize

/-! ### Maps with a circuit of a given level -/

variable [Fintype J] {σ : GrowthScale} {s : ℕ}

variable (ℓ σ s) in
/-- The map `g` has a circuit *of level* `s`: a circuit of size `σ s` whose gates read `ℓ + 8` bits
each. The `8` bits suffice for the connectives of `Lib.Circuit.Logic`, whatever `ℓ` is; a large `ℓ`
lets a gate look up a row of a table with `2 ^ ℓ` rows. If the `σ s` are powers of a parameter, a
fixed level means polynomial size. -/
@[fun_prop] def HasCircuitOfLevel (g : α → β) : Prop := HasCircuitOfSize (ℓ + 8) (σ s) g

namespace HasCircuitOfLevel

/-- A circuit of level `s` is one of every higher level. -/
theorem mono {g : α → β} (h : HasCircuitOfLevel ℓ σ s g) ⦃t⦄ (le : s ≤ t) :
    HasCircuitOfLevel ℓ σ t g :=
  HasCircuitOfSize.mono h (σ.mono le)

theorem congr {f g : α → β} (h : HasCircuitOfLevel ℓ σ s g)
    (e : ∀ x, f x = g x) : HasCircuitOfLevel ℓ σ s f := by rwa [funext e]

@[fun_prop] theorem id : HasCircuitOfLevel ℓ σ s fun x : α => x := ⟨∅, by simp, .input⟩

@[fun_prop] theorem const (b : β) : HasCircuitOfLevel ℓ σ s fun _ : α => b :=
  ⟨∅, by simp, fun _ => .const _⟩

/-- Filling up a codeword with zeros has a circuit of every level; the proof uses no gate. -/
@[fun_prop] theorem paddedCode : HasCircuitOfLevel ℓ σ s (paddedCode n : α → _) :=
  ⟨∅, by simp, fun p => .paddedCode p.1⟩

/-- The composite of two maps with circuits of level `s` has a circuit of level `s + 1`. -/
@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) : HasCircuitOfLevel ℓ σ (s + 1) fun x => f (g x) :=
  (HasCircuitOfSize.comp hf hg).mono (σ.add_le le_rfl le_rfl)

/-- A circuit may ignore a part of its input at no cost. -/
theorem comp_fst {f : α → γ} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun z : α × β => f z.1 :=
  HasCircuitOfSize.comp (m := 0) h ⟨∅, le_rfl, fun p => .input (α := α × β) (Sum.inl p)⟩

/-- The pair of two maps with circuits of level `s` has a circuit of level `s + 1`. -/
@[fun_prop] theorem prodMk {f : γ → α} {g : γ → β} (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) : HasCircuitOfLevel ℓ σ (s + 1) fun x => (f x, g x) :=
  (HasCircuitOfSize.prodMk hf hg).mono (σ.add_le le_rfl le_rfl)

/-- If `f` has a circuit of level `s` and each bit `p` of the code of `g x` is the bit `r p` of the
code of `f x`, then `g` has a circuit of level `s`. -/
theorem copy {f : γ → α} {g : γ → β} (h : HasCircuitOfLevel ℓ σ s f) (r : BitIndex β → BitIndex α)
    (hr : ∀ x p, code (f x) (r p) = code (g x) p := by exact fun _ _ => rfl) :
    HasCircuitOfLevel ℓ σ s g := by
  obtain ⟨G, few, computes⟩ := h
  exact ⟨G, few, fun p => by simpa only [hr] using computes (r p)⟩

@[fun_prop] theorem fst {f : γ → α × β} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun x => (f x).1 := h.copy .inl

@[fun_prop] theorem snd {f : γ → α × β} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun x => (f x).2 := h.copy .inr

@[fun_prop] theorem apply (j : J) : HasCircuitOfLevel ℓ σ s fun x : J → α => x j := id.copy (j, ·)

/-- A family of at most `σ s` maps, each with a circuit of level `s`, has a circuit of level
`s + 1`. -/
@[fun_prop] theorem pi {f : γ → J → α} (h : ∀ j, HasCircuitOfLevel ℓ σ s fun x => f x j)
    (few : card J ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) fun x j => f x j := by
  choose G G_le hG using h
  refine ⟨univ.biUnion G, ?_, fun (j, p) => (hG j p).mono (subset_biUnion_of_mem G (mem_univ j))⟩
  exact (card_biUnion_le_card_mul _ _ _ fun j _ => G_le j).trans (σ.mul_le few le_rfl)

/-- If the code of `g x` has at most `σ s` bits, each with a circuit of level `s`, then `g` has a
circuit of level `s + 1`. -/
theorem of_bits {g : α → β} (h : ∀ p, HasCircuitOfLevel ℓ σ s fun x => code (g x) p)
    (short : size β ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) g :=
  (pi h (by simpa)).copy (·, ())

omit [Fintype J] in
/-- **Loops.** Let a value, at first the constant `a`, be updated once for each of at most `σ s`
indices `j`, from its old value and the input `x`, by circuits of level `s`. Then the last value has
a circuit of level `s + 1`. -/
theorem foldr {f : γ → J → α → α} (h : ∀ j, HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 j z.2)
    (a : α) (l : List J) (short : l.length ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 1) fun x => l.foldr (f x) a := by
  have steps (l : List J) :
      HasCircuitOfSize (ℓ + 8) (l.length * σ s) fun x => l.foldr (f x) a := by
    induction l with
    | nil => exact ⟨∅, by simp, fun p => .const (code a p)⟩
    | cons j l ih =>
      -- The gates of the step `j` read the input, which takes no gate, and the old value.
      have input : HasCircuitOfSize (ℓ + 8) 0 fun x : γ => x := ⟨∅, le_rfl, .input⟩
      exact (HasCircuitOfSize.comp (h j) (input.prodMk ih)).mono (by simp [add_mul, add_comm])
  exact (steps l).mono (σ.mul_le short le_rfl)

/-- **Tables.** Every map on codes of at most `ℓ + 8` bits has a circuit of every level. The proof
uses one gate, which reads the padded codeword. -/
theorem table (g : α → β) (few : size α ≤ ℓ + 8 := by simp; try omega) :
    HasCircuitOfLevel ℓ σ s g := by
  obtain ⟨F, rfl⟩ := (paddedCode_injective few).surjective_comp_right g
  exact ⟨{Circuit.paddedCode _}, σ.one_le s,
    fun p => .gate (mem_singleton_self _) .paddedCode fun w => code (F w) p⟩

end HasCircuitOfLevel

end Circuit

end

/- Original module Lib.Circuit.Compile -/
@[expose] public section

/-!
# Checking a computation by constraints on pairs

This file has the main theorem on circuits for step 1 (Seed), the core of Tseitin's encoding. Let
the inputs of a circuit have a code defined by conditions on pairs of bits (`HasCode`). Take
variables that hold bits of the input, computed bits, and the string that each gate reads. Give each
variable a value, such that any two values occur together for some input. Going through the circuit,
we see that all values then occur for one input (`isCheckedOnPairs_of_computes`). So the inputs that
a circuit accepts correspond to the solutions of a small system of constraints on pairs of
variables, and `New.Seed.Uncrossing.Grid` draws their number as a planar grid.

Reference: Tseitin, On the complexity of derivation in propositional calculus, 1968; for variables
that stand for gates, Dechter, Pearl, Tree clustering for constraint networks, 1989 (dual graph);
for constraints on pairs, Montanari, Networks of constraints, Information Sciences 7, 1974.
-/

namespace Circuit

variable {α : Type} [HasCode α] {n : ℕ}

/-- **A computation is checked on pairs.** Let the code of the inputs be checked on pairs
(`HasCode`), and let the *variables* `var ν` be functions of the input whose bits the gates `G`
compute. Let every input bit be a bit of some variable, and let every gate whose bits are computed
be a variable. Then values of the variables, any two of which occur together for some input, all
occur for one input. -/
theorem isCheckedOnPairs_of_computes {V : Type} {G : Finset (α → Bits n)} {var : V → α → Bits n}
    (computed : ∀ ν i, Computes G fun y => var ν y i)
    (inputs : ∀ q, ∃ ν i, ∀ y, var ν y i = code y q)
    (gates : ∀ w ∈ G, (∀ i, Computes G fun y => w y i) → ∃ ν, var ν = w) :
    IsCheckedOnPairs var := by
  -- The values of the input bits form the code of an input `y`, as any two of them fit.
  intro η pairs
  choose holder place holder_eq using inputs
  obtain ⟨y, code_y⟩ : ∃ y : α, ∀ q, η (holder q) (place q) = code y q :=
    isCheckedOnPairs_code _ fun q q' => (pairs (holder q) (holder q')).imp (by grind)
  -- The values obey every dependence of a bit of one variable on another variable, since the two
  -- values occur together for some input.
  have follows {ν i} (μ) (F : Bits n → Bool) (holds : ∀ z, var ν z i = F (var μ z)) :
      η ν i = F (η μ) := by grind [pairs ν μ]
  -- Along the circuit, each computed bit `u` has its value at `y` in every variable that holds it.
  have right {u} (hu : Computes G u) {ν i} (holds : ∀ z, var ν z i = u z) : η ν i = u y := by
    induction hu generalizing ν i with
    | const b => exact follows ν (fun _ => b) holds
    | input q => rw [follows (holder q) (· (place q)) (by grind), code_y]
    | gate mem reads F ih =>
      obtain ⟨gate, rfl⟩ := gates _ mem reads
      have string : η gate = var gate y := funext fun j => ih j fun _ => rfl
      rw [follows gate F holds, string]
  exact ⟨y, fun ν => funext fun i => right (computed ν i) fun _ => rfl⟩

end Circuit

end

/- Original module New.Seed.Uncrossing.Grid -/
@[expose] public section

/-!
# Grids

In step 1 (Seed) this file is the crude way to draw a count in the plane, before its vertices are
reduced: a count that is checked on pairs of variables is a sum on a plane graph of quadratic size.
Fix a finite set `D` of data. A *planar count* (`IsPlanarCount n q`) is a contraction of tensors
with entries `0` and `1` on a plane graph with `q` *legs* (open edges) and at most `n` vertices of
degree at most four.

Main result (`isPlanarCount_of_pairs`): let `w` hidden variables determine a state, such that values
are those of a state if any two of them are (`IsCheckedOnPairs` in `Lib.Circuit.Code`). Take `q ≥ 1`
inputs and a test for each input and each variable. Then the number of states that pass is a planar
count with `(q + w + 1) ^ 2` vertices. Idea: each datum runs along a *strand* (a path that carries
it), a new strand meets all earlier ones (`IsPlanarCountOn.insert_strand`), and the vertex where two
meet tests the pair (`IsPlanarCountOn.forall_pairs`). A hidden strand ends in one more vertex
instead of a leg, and `(q + w) ^ 2 + w ≤ (q + w + 1) ^ 2`. This is the known removal of crossings by
crossover gadgets (compare Lichtenstein, Planar formulae and their uses, 1982); with data as edge
values a crossover is a single vertex. The result serves networks (`Network`) and, by Tseitin's
encoding, circuits (`isPlanarCount_of_hasCircuitOfLevel`, used in `Diagonalization.NodeSurface`).
-/

open Finset Classical
open Fintype (card)

namespace PlaneNet

open Circuit

variable {D : Type} [Fintype D] {n q : ℕ} {F : List D → ℤ}

/-- `IsPlanarCount n q F`: the function `F` of `q` data in `D` is a planar contraction
(`IsPlanarContraction`) with at most `n` vertices and entries `0` and `1`. So it counts the
ways to put data on the inner edges that pass a test at each vertex. An example is the number of
proper edge colourings of a connected plane graph of degree at most four with given colours on the
legs. -/
abbrev IsPlanarCount := IsPlanarContraction (D := D) {0, 1}

/-- Summing a planar count over its last `p` data costs `p` more vertices: each of these legs
ends in a vertex of degree one that accepts every datum. -/
theorem IsPlanarCount.sum_append {p : ℕ} (h : IsPlanarCount n (q + p) (F ∘ .ofFn)) :
    IsPlanarCount (n + p) q ((fun x => ∑ s : Fin p → D, F (x ++ .ofFn s)) ∘ .ofFn) := by
  induction p generalizing q with
  | zero => simpa using h
  | succ p ih =>
    -- Sum over the last `p` data, and end one more leg in a vertex that accepts every datum.
    rw [show q + (p + 1) = q + 1 + p by omega] at h
    refine (ih h).step (j' := 0) (k := 0) (T := fun _ _ => 1) (by omega) (by simp) ?_
    simp +contextual [← (Fin.consEquiv fun _ => D).sum_comp, Fintype.sum_prod_type]

/-! ### Grids -/

variable {ι : Type} {X L Z us : List ι} {Φ : (ι → D) → ℤ} {u v : ι}

variable (n us Φ) in
/-- A planar count whose legs have names: the legs carry, in their order, the values `η u` of the
variables `u` in the list `us`, and the count, with at most `n` vertices, is `Φ η`. For example, one
vertex on the legs `[u, v]` tests whether `η u = η v`. -/
def IsPlanarCountOn : Prop :=
  ∃ F : List D → ℤ, IsPlanarCount n us.length (F ∘ .ofFn) ∧ ∀ η, Φ η = F (us.map η)

namespace IsPlanarCountOn

/-- A new vertex can test two variables `u`, `v` on neighbouring legs. Either the strand of `u` (a
path that carries its value) starts on that of `v`, or the two strands cross. With the legs on top:
```
  u   v       u   v
   \ /         \ /
    o           X
    |          / \
    v         v   u
```
So if the legs `L` below are `[v]` or `[v, u]`, one more vertex turns them into `[u, v]` and puts
the count to zero unless `p` holds for the values of `u` and `v`. -/
theorem test_pair (h : IsPlanarCountOn n (X ++ L ++ Z) Φ) (hL : L = [v] ∨ L = [v, u])
    (p : D → D → Prop) :
    IsPlanarCountOn (n + 1) (X ++ [u, v] ++ Z) fun η => if p (η u) (η v) then Φ η else 0 := by
  -- Join a vertex with the table `T` to the legs `L`: it tests the data `m` on the new legs and
  -- passes them on in reverse order. The new count is `G`.
  obtain ⟨F, count, value⟩ := h
  let T (m l : List D) : ℤ := if l = m.reverse.take L.length ∧ m.Pairwise p then 1 else 0
  let i := X.length
  let G (s : List D) := ∑ l : Fin L.length → D,
    T ((s.drop i).take 2) (.ofFn l) * F (s.take i ++ .ofFn l ++ (s.drop i).drop 2)
  have cut {x m z : List D} (hx : x.length = i) (hm : m.length = 2) :
      G (x ++ m ++ z) = ∑ l : Fin L.length → D, T m (.ofFn l) * F (x ++ .ofFn l ++ z) := by
    simp [G, ← hx, ← hm, -List.drop_drop]
  refine ⟨G, ?_, fun η => ?_⟩
  · -- By `cut`, this is the sum of `IsPlanarContraction.step`. The vertex has degree at most four.
    rw [List.length_append, List.length_append] at count ⊢
    exact count.step (T := T) (by grind) (fun _ _ => by unfold T; split_ifs <;> simp)
      fun _ _ _ hx hm _ => cut hx hm
  · -- The data on the new legs in reverse order begin with the values on `L`; only these pass.
    have passes (l : Fin L.length → D) : T [η u, η v] (.ofFn l) =
        if l = η ∘ L.get ∧ p (η u) (η v) then 1 else 0 := by
      obtain rfl | rfl := hL <;> simp [T, funext_iff, Fin.forall_fin_succ]
    have old : .ofFn (η ∘ L.get) = L.map η := by rw [← List.map_ofFn, List.ofFn_get]
    rw [List.map_append, List.map_append, cut (by simp [i]) rfl]
    simp [passes, ite_and, old, value]

/-- A strand for a further variable `u` starts on the last of the strands `Z` and runs to the left
across the others. It tests `r v` where it meets `v`. For `X = [a]` and `Z = [b, c]`:
```
     a    u    b    c
     │    └────X────o
     │         │    │
  [         Φ         ]
```
-/
theorem insert_strand (h : IsPlanarCountOn n (X ++ Z) Φ) (ne : Z ≠ []) (u : ι)
    (r : ι → D → D → Prop) : IsPlanarCountOn (n + Z.length) (X ++ u :: Z)
      fun η => if ∀ v ∈ Z, r v (η u) (η v) then Φ η else 0 := by
  induction Z, ne using List.recNeNil generalizing X with
  | singleton v =>
    -- The new strand starts on the last one.
    simpa using test_pair (u := u) (Z := []) (by simpa using h) (.inl rfl) (r v)
  | cons v Z _ ih =>
    -- It has come as far as the right of `v`, and crosses it.
    have near := ih (X := X ++ [v]) (by simpa)
    rw [show X ++ [v] ++ u :: Z = X ++ [v, u] ++ Z by simp] at near
    simpa [← ite_and] using! near.test_pair (.inr rfl) (r v)

/-- **A grid.** Take `m ≥ 1` variables and a constraint `r u v` on the values of each pair of them.
The indicator that all constraints hold is a planar count with at most `m ^ 2` vertices: there is a
strand for each variable, and any two of them meet once. -/
theorem forall_pairs (ne : us ≠ []) (r : ι → ι → D → D → Prop) : IsPlanarCountOn (us.length ^ 2) us
    fun η => if ∀ u ∈ us, ∀ v ∈ us, r u v (η u) (η v) then 1 else 0 := by
  induction us, ne using List.recNeNil with
  | singleton u =>
    -- One vertex tests a single variable.
    exact ⟨fun s => if ∀ a ∈ s, r u u a a then 1 else 0, .single (by simp) (by grind), by simp⟩
  | cons u us ne grid =>
    -- The strand of `u` meets the others, with the tests in which `u` takes part. Each meeting
    -- also tests `u` with itself, and there is at least one (`ne`).
    obtain ⟨F, count, value⟩ :=
      insert_strand (X := []) grid ne u fun v a b => r u u a a ∧ r u v a b ∧ r v u b a
    exact ⟨F, count.mono (by simp; lia), by grind [List.head_mem ne]⟩

end IsPlanarCountOn

/-- **Counts checked on pairs are planar.** Take `q ≥ 1` inputs `x i` and hidden variables indexed
by `W`, all with values in `D`. Each hidden variable `w` is a function `var w` of a state. Together
they tell the states apart, and values belong to a state if any two of them do (`IsCheckedOnPairs`).
Then the number of states that pass a test for each input and each hidden variable is a planar count
(`IsPlanarCount`) with `(q + card W + 1) ^ 2` vertices: at most `(q + card W) ^ 2` test the pairs,
and one more for each hidden variable sums over its value. -/
theorem isPlanarCount_of_pairs {W Y : Type} [Fintype W] [Fintype Y] (hq : 0 < q) {var : W → Y → D}
    (injective : Function.Injective fun y w => var w y) (glue : IsCheckedOnPairs var)
    (test : Fin q → W → D → D → Prop) :
    IsPlanarCount ((q + card W + 1) ^ 2) q fun x => #{y | ∀ i w, test i w (x i) (var w y)} := by
  -- These states correspond to the values `s` of the hidden variables that pass the tests and of
  -- which any two occur together in a state.
  let r : Fin q ⊕ W → Fin q ⊕ W → D → D → Prop
    | .inl i, .inr w => test i w
    | .inr v, .inr w => fun a b => ∃ y, a = var v y ∧ b = var w y
    | _, .inl _ => ⊤
  have solutions (x : Fin q → D) : #{y | ∀ i w, test i w (x i) (var w y)} =
      #{s : W → D | ∀ u v, r u v (u.elim x s) (v.elim x s)} := by
    refine card_bij (fun y _ w => var w y) ?solves (fun _ _ _ _ eq => injective eq) ?onto <;>
      simp only [mem_filter_univ]
    case solves => simpa +contextual [r] using fun y _ _ _ => ⟨y, rfl, rfl⟩
    case onto =>
      intro s solves
      obtain ⟨y, values⟩ := glue s fun v w => solves (.inr v) (.inr w)
      obtain rfl : s = (var · y) := funext values
      exact ⟨y, fun i w => solves (.inl i) (.inr w), rfl⟩
  -- Give each variable a strand, the inputs first, and sum over the data on the last strands.
  let number := (Fintype.equivFin W).symm
  let us : List (Fin q ⊕ W) := .ofFn .inl ++ .ofFn (.inr ∘ number)
  obtain ⟨F, grid, tests⟩ := IsPlanarCountOn.forall_pairs (us := us) (by simp [us, hq.ne']) r
  rw [show us.length = q + card W by simp [us]] at grid
  convert grid.sum_append.mono (k := (q + card W + 1) ^ 2) (by lia) using 2 with x
  rw [solutions, natCast_card_filter]
  refine Fintype.sum_bijective _ number.bijective.comp_right _ _ fun s => ?_
  -- For each value `s` of the hidden variables, the grid tests the constraints on all pairs.
  have all (u) : u ∈ us := by cases u <;> simp [us, ← number.eq_symm_apply]
  have values : us.map (Sum.elim x s) = .ofFn x ++ .ofFn (s ∘ number) := by
    simp [us, Function.comp_def]
  simpa [values, all] using tests (Sum.elim x s)

/-- **Tseitin's encoding.** Let a circuit with at most `σ s` gates, each reading `ℓ + 8` bits
(`HasCircuitOfLevel`), find from a witness `ω` the `q ≥ 1` bits `shown ω` and decide a property
`p ω`. Then the number of `ω` with `p ω` that show given bits is a planar count (`IsPlanarCount`)
with at most `(q + w + 1) ^ 2` vertices. Here `w = size Ω + (q + 1) + σ s` bounds the number of
hidden variables: the `size Ω` bits of `ω`, the `q` shown bits, the verdict `p ω` and the gates.
Data are strings of `ℓ + 8` bits, so that one holds what a gate reads, and a bit `b` is written as
the constant string `fun _ => b`. -/
theorem isPlanarCount_of_hasCircuitOfLevel {Ω : Type} [HasCode Ω] {ℓ s : ℕ}
    {σ : GrowthScale} {shown : Ω → Bits q} {p : Ω → Prop} (hq : 0 < q)
    (h : HasCircuitOfLevel ℓ σ s fun ω => (shown ω, p ω)) :
    IsPlanarCount ((q + (size Ω + (q + 1) + σ s) + 1) ^ 2) q fun x : Fin q → Bits (ℓ + 8) =>
      #{ω | (fun i _ => shown ω i) = x ∧ p ω} := by
  -- The hidden variables are the bits of the witness and of the output, and the gates whose bits
  -- are computed.
  obtain ⟨G, few, finds⟩ := h
  let A := BitIndex (Ω × Bits q × Prop) ⊕ {w ∈ G | ∀ i, Computes G fun ω => w ω i}
  let var : A → Ω → Bits (ℓ + 8)
    | .inl b => fun ω _ => code (ω, shown ω, p ω) b
    | .inr w => w
  have count : card A ≤ size Ω + (q + 1) + σ s := by
    grw [Fintype.card_sum, Fintype.card_coe, card_filter_le, few]
    simp
  let bit (b) : A := .inl (.inl b)
  -- The leg `i` must agree with the shown bit `i`, and the verdict must be true.
  let output (b) : A := .inl (.inr b)
  let test (i w) (a d : Bits (ℓ + 8)) :=
    (w = output (.inl (i, ())) → d = a) ∧ (w = output (.inr ()) → d 0)
  have passes (x ω) : (fun i _ => shown ω i) = x ∧ p ω ↔ ∀ i w, test i w (x i) (var w ω) := by
    have := Fin.pos_iff_nonempty.1 hq
    simp only [test, forall_and, forall_eq, forall_const]
    exact and_congr funext_iff decide_eq_true_iff.symm
  simp only [passes]
  convert (isPlanarCount_of_pairs hq ?injective ?glue test).mono (by grw [count])
  case injective =>
    -- The bits of the witness are among the variables.
    exact fun ω ω' eq => code_injective (funext fun b => congr($eq (bit b) 0))
  case glue =>
    refine isCheckedOnPairs_of_computes (G := G) ?computed ?inputs ?gates
    case computed =>
      rintro ((b | b) | ⟨w, hw⟩) j
      · exact .input b
      · exact finds b
      · exact (mem_filter.1 hw).2 j
    case inputs => exact fun b => ⟨bit b, 0, fun _ => rfl⟩
    case gates => exact fun w mem reads => ⟨.inr ⟨w, mem_filter.2 ⟨mem, reads⟩⟩, rfl⟩

end PlaneNet

end

/- Original module New.Seed.Uncrossing.Network -/
@[expose] public section

/-!
# Networks of parties and chords

This file defines the input of the patch lemma of step 1 (Seed), which redraws such an input as a
sum of counts on small plane graphs (`PatchLemma`). Take a multigraph that need not be planar. Its
vertices `v : V` are called *parties* and its edges *chords*. Each chord carries a bit, and each
party has a test that reads its input `x v` and the bits on its chords. A *network* (`IsNetwork`) is
the tensor whose entry `T x` counts the ways to put bits on the chords that pass all tests. For
example, let two parties be joined by `n` chords, and let each accept if the bits spell its input;
then `T` is the identity matrix on strings of `n` bits.

The reason for this class: networks are the tensors that 0–1 matrices at the parties make of
`wires m`, the product of one 2×2 identity matrix along each chord (`mem_images_wires_iff`), and
the duality for functionals (`New.Seed.Tensor`) speaks of just these images. Main results: a part of
a network among a few parties may be exchanged for another (`IsNetwork.exists_exchange`), which is
how a crossing is removed; and a network on `P` parties with at most `n` chords at each, read as a
function of `q ≥ 1` data of at least `n` bits, is a planar count on a grid
(`IsSmallNetwork.isPlanarCount`). `NonCrossing`, `ThinCycles`, `PatchLemma` and
`VertexReduction.PatchNetwork` use the file.
-/

open Finset Classical Tensor TensorClass
open Fintype (card)

namespace PlaneNet

open Circuit (IsCheckedOnPairs)

variable {K V V' D E X X' S : Type} [CommRing K] {w : ℕ} {m m' : Multiset (Sym2 V)}

/-! ### Multigraphs -/

/-- The image of a multigraph, given as a multiset of unordered pairs, under a map `f` of the
parties: `f` is applied to both ends of every chord. -/
abbrev mapEnds (f : V → V') : Multiset (Sym2 V) →+ Multiset (Sym2 V') :=
  Multiset.mapAddMonoidHom (.map f)

variable [DecidableEq V] {ends : E → Sym2 V}

/-- The ends of a chord of `m`. Parallel chords are different elements of the type `m`. -/
def endsOf (m : Multiset (Sym2 V)) (e : m) : Sym2 V := e

theorem sum_endsOf (m : Multiset (Sym2 V)) : ∑ e, {endsOf m e} = m :=
  (congrArg Multiset.sum (m.map_univ ({·}))).trans m.sum_map_singleton

/-- The chords of `m` number those of its image under a map of the parties. -/
theorem sum_map_endsOf (f : V → V') (m : Multiset (Sym2 V)) :
    ∑ e, {(endsOf m e).map f} = mapEnds f m := by
  simpa using congr(mapEnds f $(sum_endsOf m))

/-- The number of chords of a multigraph that end at `v`; a loop counts once. -/
def degree (v : V) : Multiset (Sym2 V) →+ ℕ := Multiset.countPAddMonoidHom (v ∈ ·)

@[simp] theorem degree_singleton (v : V) (e) : degree v {e} = if v ∈ e then 1 else 0 := by
  simp [degree, ← Multiset.cons_zero, Multiset.countP_cons]

/-- What the party `v` sees of bits `z` on the chords `e`, which have the ends `ends e`: the bits on
its own chords are kept and the others are put to `false`. -/
def bitsAt (ends : E → Sym2 V) (v : V) (z : E → Bool) (e : E) : Bool := v ∈ ends e && z e

/-- The views `see v z` of the parties `v` *code* their bits: two choices `z` of bits on the chords
look the same to a party if and only if they agree on its chords. The bits themselves (`bitsAt`) are
an example, and numbers below `2 ^ w` serve at a party with `w` chords (`exists_state`). -/
abbrev CodesBits (ends : E → Sym2 V) (see : V → (E → Bool) → S) : Prop :=
  ∀ v z z', see v z = see v z' ↔ ∀ e, v ∈ ends e → z e = z' e

theorem codesBits_bitsAt : CodesBits ends (bitsAt ends) := by
  simp only [CodesBits, funext_iff, bitsAt]
  grind

omit [DecidableEq V] in
/-- The codes at all parties tell the bits, as each chord is seen by its first end. -/
theorem CodesBits.injective {see : V → (E → Bool) → S} (codes : CodesBits ends see) :
    Function.Injective fun z v => see v z :=
  fun _ _ eq => funext fun e => (codes ..).1 (congrFun eq _) e (Sym2.out_fst_mem _)

omit [DecidableEq V] in
/-- **Gluing.** Codes of the bits at the parties are checked on pairs: give each party a view; if
the views of any two parties come from one choice of bits, then all views come from one choice. -/
theorem CodesBits.isCheckedOnPairs {see : V → (E → Bool) → S} (codes : CodesBits ends see) :
    IsCheckedOnPairs see := by
  -- The view at `v` is that of some bits `z v`. Take each bit from the first end of its chord; the
  -- other end sees the same bit.
  intro view pairs
  choose z (own : ∀ v, view v = see v (z v)) _ using fun v => pairs v v
  simp only [own, codes] at pairs ⊢
  refine ⟨fun e => z (ends e).out.1 e, fun v e mem => ?_⟩
  obtain ⟨y, first, other⟩ := pairs (ends e).out.1 v
  exact (other e mem).trans (first e (Sym2.out_fst_mem _)).symm

/-- The bits at a party of degree at most `w` can be coded by a *state* in any set with `2 ^ w` or
more elements: two choices of bits give the same state if and only if they agree on its chords. -/
theorem exists_state [Fintype S] (hS : 2 ^ w ≤ card S) {v : V} (few : degree v m ≤ w) :
    ∃ state : (m → Bool) → S, ∀ z z', state z = state z' ↔ ∀ e, v ∈ endsOf m e → z e = z' e := by
  -- There are at most `2 ^ w` choices of bits on the chords at `v`.
  obtain ⟨code⟩ : Nonempty (({e // v ∈ endsOf m e} → Bool) ↪ S) :=
    Function.Embedding.nonempty_of_card_le <| by
      grw [← hS, ← few, ← congrArg (degree v) (sum_endsOf m)]
      simp [Fintype.card_subtype]
  exact ⟨fun z => code (z ·), by simp [funext_iff]⟩

/-! ### Networks -/

variable [Fintype V] [Fintype E] {Z : Type} [Fintype Z] {see : V → Z → S} {T : (V → X) → ℤ}

/-- The number of samples `z` such that each party `v` accepts its input `x v` together with
`see v z`, its view of the sample. In a network the samples are the choices of bits on the chords,
and a party sees the bits on its own chords (`bitsAt`) or a code of them. -/
noncomputable def acceptedCount (see : V → Z → S) (test : V → X → S → Prop) (x : V → X) : ℤ :=
  #{z | ∀ v, test v (x v) (see v z)}

variable (m T) in
/-- The tensor `T`, with one index in `X` for each party, is a network on the multigraph `m`: for
some tests at the parties, `T x` is the number of ways to put bits on the chords that all of them
accept. For example, `n` chords between two parties can test that two strings of `n` bits are
equal. -/
def IsNetwork : Prop := ∃ test, acceptedCount (bitsAt (endsOf m)) test = T

/-- An entry of a network is at most the number of all ways to put bits on the chords. -/
theorem IsNetwork.abs_le (h : IsNetwork m T) (x) : |T x| ≤ 2 ^ m.card := by
  obtain ⟨test, rfl⟩ := h
  simpa [acceptedCount] using mod_cast (card_le_univ _).trans_eq (by simp)

/-- Each party may apply a function to its input first. -/
theorem IsNetwork.comp (h : IsNetwork m T) (f : V → X' → X) :
    IsNetwork m fun x => T fun v => f v (x v) := by
  obtain ⟨test, rfl⟩ := h
  exact ⟨fun v a => test v (f v a), rfl⟩

/-- Tests of the inputs alone form a network on any multigraph. -/
theorem isNetwork_ite (p : V → X → Prop) :
    IsNetwork m fun x => if ∀ v, p v (x v) then 1 else 0 := by
  -- Each party also checks that its bits are `false`, so at most one choice of bits passes.
  refine ⟨fun v a y => p v a ∧ y = bitsAt (endsOf m) v ⊥, funext fun x => ?_⟩
  have only_false (z) : (∀ v, bitsAt (endsOf m) v z = bitsAt (endsOf m) v ⊥) ↔ z = ⊥ :=
    funext_iff.symm.trans codesBits_bitsAt.injective.eq_iff
  -- The choice `⊥` passes if all inputs do, and none passes otherwise.
  split_ifs with accepted <;> simp [acceptedCount, forall_and, only_false, filter_eq', accepted]

/-! ### Networks as images of wires

In `Lib.AsymptoticSpectrum.Tensor` a tensor is given by a finite set of *samples* with weights and,
for each party, a partition of the samples (`Partitions`), which says what the party *knows* of a
sample. The parts at `v` are the values of the index at `v`, and an entry is the total weight of an
intersection of parts. For a *wire* from `u` to `v` the samples are the two bits, of weight `1`; the
parts at `u` and `v` are `{false}` and `{true}`, and the other parties have one part. The entry at
`{b}`, `{b'}` is `1` if `b = b'` and `0` otherwise: the 2×2 identity matrix. `classOf κ μ` is the
tensor with the partitions `κ` and the weights `μ` in the monoid `TensorClass`, where the Kronecker
product is written as a sum. -/

/-- The partitions given by what each party sees of a sample: at `v`, two samples `s, t` lie in the
same part if `view v s = view v t`. -/
abbrev knowing {Y : V → Type} (view : ∀ v, S → Y v) : Partitions V S := fun v => .ker (view v)

variable (K) in
/-- The tensor of a multigraph: the Kronecker product, written as a sum, of one 2×2 identity matrix
(`wire`) for each chord, with its two indices at the ends. -/
noncomputable def wires : Multiset (Sym2 V) →+ TensorClass K V :=
  Multiset.sumAddMonoidHom.comp
    (Multiset.mapAddMonoidHom (Sym2.lift ⟨(wire K · ·), wire_comm⟩))

omit [DecidableEq V] [Fintype V] in
@[simp] theorem wires_singleton (u v : V) : wires K {s(u, v)} = wire K u v := by simp [wires]

omit [DecidableEq V] in
/-- Let `ends` number the chords of `m`, and let `see v z` tell exactly the bits that the choice
`z` puts on the chords at `v` (`CodesBits`). Then the product of one 2×2 identity matrix along each
chord (`wires`) is the tensor (`classOf`) whose index at `v` is a value of `see v` (`knowing`) and
whose entry counts, with the weight `1` each, the `z` that give these values at all parties. -/
theorem CodesBits.wires_eq [DecidableEq E] {see : V → (E → Bool) → S} (codes : CodesBits ends see)
    (hm : ∑ e, {ends e} = m) : wires K m = classOf (knowing see) 1 := by
  -- The ends of a chord know its bit, and the other parties know nothing of it.
  let bit (e : Sym2 V) : Partitions V Bool := .push ⊥ ((↑) : {v // v ∈ e} → V)
  have chord : ∀ e, wires K {e} = classOf (bit e) 1 := Sym2.ind fun u v =>
    (wires_singleton u v).trans (classOf_congr (.refl _) (by simp) (by simp [bit]))
  have knows (e v b b') : bit e v b b' ↔ (v ∈ e → b = b') := Partitions.push_val_apply
  -- So in the product a party knows the bits on its chords.
  have all : knowing see = .pi fun e => bit (ends e) :=
    Partitions.ext (by simp only [Setoid.ker_def, codes, Partitions.pi_apply, knows, implies_true])
  calc wires K m = ∑ e, classOf (bit (ends e)) 1 := by simp [← hm, chord]
    _ = classOf (knowing see) 1 := by simp [← classOf_pi, all, Pi.one_def]

/-- **Passing a bit round a ring.** Join the party `c i` to `c (i + 1)` by a chord, for `i` modulo
`n + 1`, so the last to the first. Take the unit tensor `e₀ ⊗ ⋯ ⊗ e₀ + e₁ ⊗ ⋯ ⊗ e₁` (`ghz Bool`)
with its index `i` at the party `c i` (`push c`). It is simulated (`≤`) by the tensor of the chords:
whatever arises from it by merging parties and 0–1 matrices at them also arises from `wires`. -/
theorem push_ghz_le_wires {n : ℕ} (c : Fin (n + 1) → V) :
    push c (ghz Bool) ≤ wires K (∑ i, {s(c i, c (i + 1))}) := by
  -- Keep the samples with the same bit on all chords. The party `c i` sees it on the chord `i`.
  rw [codesBits_bitsAt.wires_eq rfl]
  refine IsSimulatedBy.of_injective (h := fun b _ => b) Function.const_injective (by simp)
    (fun z _ near => ?onto) fun _ b _ b' _ same => ?known
  case known =>
    exact Partitions.push_apply.2 fun i eq => (codesBits_bitsAt ..).1 same i (by simp [eq])
  -- The party `c (i + 1)` checks that the chords `i` and `i + 1` have the same bit.
  have next (i : Fin n) : z i.castSucc = z i.succ := by
    obtain ⟨_, ⟨b, -, rfl⟩, seen⟩ := near (c i.succ)
    calc z i.castSucc = b := (codesBits_bitsAt ..).1 seen _ (by simp)
      _ = z i.succ := ((codesBits_bitsAt ..).1 seen _ (by simp)).symm
  exact ⟨z 0, funext (Fin.induction rfl fun i same => same.trans (next i))⟩

omit [DecidableEq V] in
/-- **Images are counts.** Take the tensor with samples `z` of weight `1` in a commutative ring `K`,
of which the party `v` knows `see v z`. An array `R` with indices `a` arises from it by a 0–1 matrix
`P v` at each party, with the row `row v a`, if and only if `R a` is the number of samples that pass
some tests, mapped to `K`. Both say that `R a = ∑ z, ∏ v, P v (row v a) (see v z)`. -/
theorem mem_images_iff_exists_test {A : Type} {row : V → A → X} {R : A → K} :
    R ∈ (classOf (knowing see) 1).images (knowing row) ↔
      ∃ test, (fun a => ↑(acceptedCount see test (row · a))) = R := by
  -- An image counts the samples in a box (`IsBox`, one 0–1 matrix for each party) of pairs (index,
  -- sample), and the boxes are the sets cut out by tests.
  have boxes (B) : ((knowing row).prod (knowing see)).IsBox B ↔
      ∃ test : V → X → S → Prop, {p | ∀ v, test v (row v p.1) (see v p.2)} = B := by
    constructor
    · exact fun box => ⟨fun v a s => ∃ p ∈ B, a = row v p.1 ∧ s = see v p.2,
        Set.Subset.antisymm box fun p mem _ => ⟨p, mem, rfl, rfl⟩⟩
    · rintro ⟨test, rfl⟩ p near v
      obtain ⟨p', accepted, input, view⟩ := near v
      convert accepted v using 1
  have count (test : V → X → S → Prop) :
      fibreSum {p : A × Z | ∀ v, test v (row v p.1) (see v p.2)} (1 : Z → K) =
        fun a => ↑(acceptedCount see test (row · a)) := by
    simp [funext_iff, acceptedCount]
  simp [images_classOf, Tensor.images, boxes, count]

/-- **Networks are images of wires.** The images of the tensor of `m` over a commutative ring are
the networks on `m`, mapped to that ring. They are indexed by a set `A`, and `row v a` is the input
of the party `v` for the index `a`. -/
theorem mem_images_wires_iff {A : Type} {row : V → A → X} {R : A → K} :
    R ∈ (wires K m).images (knowing row) ↔
      ∃ T, IsNetwork m T ∧ (fun a => ↑(T (row · a))) = R := by
  simp [codesBits_bitsAt.wires_eq (sum_endsOf m), mem_images_iff_exists_test, IsNetwork]

/-- Over the integers the networks are the images indexed by the families of inputs. -/
theorem isNetwork_iff_mem_images :
    IsNetwork m T ↔ T ∈ (wires ℤ m).images (knowing Function.eval) := by
  simp [mem_images_wires_iff]

/-- **Networks as counts.** Only the tensor of `m` matters: the chords may be numbered in any way,
and the parties may see codes in place of bits. -/
theorem isNetwork_iff {see : V → (E → Bool) → S} (codes : CodesBits ends see)
    (hm : ∑ e, {ends e} = m) : IsNetwork m T ↔ ∃ test, acceptedCount see test = T := by
  simp [isNetwork_iff_mem_images, codes.wires_eq hm, mem_images_iff_exists_test]

/-- **Counts below wires are networks.** Let the tensor with the samples `z`, of weight `1`, of
which the party `v` knows `see v z`, lie below the tensor of `m`. Then the number of samples that
pass a test at each party is a network on `m`. -/
theorem isNetwork_acceptedCount (le : classOf (knowing see) 1 ≤ wires ℤ m) (test) :
    IsNetwork m (acceptedCount see test : (V → X) → ℤ) := by
  -- The order compares images after any merging of parties; here none are merged.
  let τ : Partitions V (V → X) := knowing Function.eval
  have subset : (classOf (knowing see) 1).images τ ⊆ (wires ℤ m).images τ := by simpa using le id τ
  exact isNetwork_iff_mem_images.2 (subset (mem_images_iff_exists_test.2 ⟨test, rfl⟩))

/-! ### Exchanging a part of a network -/

/-- **Bits as inputs.** Let `see v z` code the bits at the party `v` of the choice `z` of bits on
`m'`. The networks on `m + m'` are the sums, over `z`, of the networks on `m` in which each party
reads its code besides its input. -/
theorem isNetwork_add_iff {see : V → _ → S} (codes : CodesBits (endsOf m') see) :
    IsNetwork (m + m') T ↔ ∃ U, IsNetwork m U ∧
      (fun x => ∑ z, U fun v => (x v, see v z)) = T := by
  -- The images of a Kronecker product are the sums over `z` of the images of the first factor on
  -- pairs `(x, z)` (`images_add`). Of such a pair the party `v` knows `x v` and `see v z`.
  have pairs : (knowing Function.eval).prod (knowing see) =
      knowing fun v (p : (V → X) × _) => (p.1 v, see v p.2) :=
    Partitions.ext (by simp [Setoid.ker_def])
  rw [isNetwork_iff_mem_images, map_add, codes.wires_eq (sum_endsOf m'), images_add, pairs]
  simp [mem_images_wires_iff]

variable [Fintype V'] [DecidableEq V'] {c : V' → V} {m₀ : Multiset (Sym2 V')}

/-- **Parties without chords** only test their inputs. Place the parties `i` of a multigraph `m₀`
at different parties `c i` of `V`. The networks on the result are the products of a test at each of
the other parties and a network on `m₀`. -/
theorem isNetwork_mapEnds_iff (hc : c.Injective) : IsNetwork (mapEnds c m₀) T ↔
    ∃ (outer : V → X → Prop) (U : _), IsNetwork m₀ U ∧
      (fun x => if ∀ v ∉ Set.range c, outer v (x v) then U (x ∘ c) else 0) = T := by
  -- The party `c i` sees the bits of `i`, and the other parties see none.
  let ends (e) := (endsOf m₀ e).map c
  have inside (i z) : bitsAt ends (c i) z = bitsAt (endsOf m₀) i z := by
    simp [funext_iff, bitsAt, ends, hc.eq_iff]
  have outside (v) (hv : v ∉ Set.range c) (z) : bitsAt ends v z = ⊥ := by
    simp_all [funext_iff, bitsAt, ends]
  have factor (test : V → X → _ → Prop) : acceptedCount (bitsAt ends) test = fun x =>
      if ∀ v ∉ Set.range c, test v (x v) ⊥ then
        acceptedCount (bitsAt (endsOf m₀)) (test ∘ c) (x ∘ c) else 0 := by
    ext x
    split_ifs with accepted
    · exact congrArg Nat.cast (congrArg card (filter_congr fun z _ => by grind))
    · simpa [acceptedCount] using by grind
  rw [isNetwork_iff (ends := ends) codesBits_bitsAt (sum_map_endsOf c m₀)]
  constructor
  · rintro ⟨test, rfl⟩
    exact ⟨(test · · ⊥), _, ⟨_, rfl⟩, (factor test).symm⟩
  · rintro ⟨outer, _, ⟨inner, rfl⟩, rfl⟩
    refine ⟨Function.extend c inner fun v a _ => outer v a, ?_⟩
    simp +contextual [factor, Function.extend_comp hc, Function.extend_apply']

/-- **Exchanging a part.** A part `m₀` of a multigraph can be cut out, and any other part `m₁` on
the same parties plugged in. In `PatchLemma` these parties are the four corners of a square, `m₀`
lies on the two crossing diagonals and `m₁` on the sides.

Let `T` be a network on a multigraph that consists of `m₀`, placed at different parties `c i`, and
of a rest `m` with degrees at most `w`. Then `T = Φ U` for an additive map `Φ` and a network `U` on
`m₀` in which each party reads an input and a number below `2 ^ w`. Moreover `Φ` takes each network
on any `m₁` to a network on the multigraph with `m₁` in place of `m₀`. So a linear identity between
networks on the parties `i` passes to the whole. In the proof the party `i` reads the input of `c i`
and a code of the bits at `c i` on `m`, and `Φ Y x` is the sum, over the bits `z` on `m` that the
parties other than the `c i` accept, of `Y` at the pairs given by `x` and `z`. -/
theorem IsNetwork.exists_exchange (few : ∀ v, degree v m ≤ w) (hc : c.Injective)
    (h : IsNetwork (mapEnds c m₀ + m) T) :
    ∃ (Φ : ((V' → X × Fin (2 ^ w)) → ℤ) →+ (V → X) → ℤ) (U : _), IsNetwork m₀ U ∧ T = Φ U ∧
      ∀ m₁ Y, IsNetwork m₁ Y → IsNetwork (mapEnds c m₁ + m) (Φ Y) := by
  -- Move the states for the bits `z` on `m` into the input, and split off the tests of the other
  -- parties. Both steps can be undone for another network `Y`.
  choose state (coded : CodesBits (endsOf m) state) using
    fun v => exists_state (Fintype.card_fin _).ge (few v)
  obtain ⟨_, placed, rfl⟩ := (isNetwork_add_iff coded).1 h
  obtain ⟨outer, U, network, rfl⟩ := (isNetwork_mapEnds_iff hc).1 placed
  let Φ (Y : (V' → X × Fin (2 ^ w)) → ℤ) (x : V → X) := ∑ z,
    if ∀ v ∉ Set.range c, outer v (x v, state v z) then Y fun i => (x (c i), state (c i) z) else 0
  have additive (Y Y') : Φ (Y + Y') = Φ Y + Φ Y' := by
    simp [Φ, funext_iff, ite_add_zero, sum_add_distrib]
  exact ⟨.mk' Φ additive, U, network, rfl, fun m₁ Y other => (isNetwork_add_iff coded).2
    ⟨_, (isNetwork_mapEnds_iff hc).2 ⟨outer, Y, other, rfl⟩, rfl⟩⟩

/-! ### Networks with legs -/

/-- The inputs of the parties `0, …, P - 1` that `q` data `x` give: the party `v` gets `x v` if
`v < q`, and `none` otherwise. These are the data on the legs (open edges) of the planar
contractions with which the network is compared. -/
abbrev legInputs (P : ℕ) {q : ℕ} (x : Fin q → D) (v : Fin P) : Option D := (List.ofFn x)[v.1]?

/-- `F` is a network of bounded size, read as a function of `q` data: there are `P` parties, where
`1 ≤ q ≤ P`, and at most `n` chords end at each. The first `q` parties read one datum each and the
others read none (`legInputs`). This is the input of the patch lemma, where `P` is fixed, `n`
is large and data have at least `n` bits, so that one datum holds the bits at a party. -/
def IsSmallNetwork (P n q : ℕ) (F : (Fin q → D) → ℤ) : Prop :=
  q ∈ Set.Ioc 0 P ∧ ∃ m, (∀ v, degree v m ≤ n) ∧ ∃ T, IsNetwork m T ∧ F = T ∘ legInputs P

/-- **Networks on a grid.** Take a network (`IsSmallNetwork`) on a multigraph with `P` vertices
(parties) and at most `n` edges (chords) at each, as a function of `q ≥ 1` data from a set with at
least `2 ^ n` elements. It is a planar count (`IsPlanarCount`) with `(2 P + 1) ^ 2` vertices: there
is one variable for each datum and one for the bits at each party, at most `2 P` in all. -/
theorem IsSmallNetwork.isPlanarCount [Fintype D] {P n q : ℕ}
    {F : (Fin q → D) → ℤ} (h : IsSmallNetwork P n q F) (hD : 2 ^ n ≤ card D) :
    IsPlanarCount ((2 * P + 1) ^ 2) q F := by
  -- The hidden variables are the parties, which hold codes `var v z` of their bits.
  obtain ⟨⟨hq, q_le⟩, m, few, _, network, rfl⟩ := h
  choose var (codes : CodesBits (endsOf m) var) using fun v => exists_state hD (few v)
  obtain ⟨test, rfl⟩ := (isNetwork_iff codes (sum_endsOf m)).1 network
  -- The test of the party `v` reads its bits and its leg, if it has one.
  let test' (i : Fin q) (v : Fin P) (a d : D) :=
    if leg : v < q then i = ⟨v, leg⟩ → test v a d else test v none d
  have passes (x z v) : test v (legInputs P x v) (var v z) ↔ ∀ i, test' i v (x i) (var v z) := by
    have := Fin.pos_iff_nonempty.1 hq
    by_cases leg : v < q <;> simp [test', leg]
  simp only [acceptedCount, Function.comp_def, passes, forall_comm (α := Fin P)]
  convert (isPlanarCount_of_pairs hq codes.injective codes.isCheckedOnPairs test').mono ?_
  grw [Fintype.card_fin, q_le, two_mul]

end PlaneNet


end

/- Original module New.Seed.VertexReduction.PatchNetwork -/
@[expose] public section

/-!
# The configurations of a patch are counted by a network

This file prepares the input of the patch lemma in a reduction step of step 1 (Seed). That lemma
(`Uncrossing.PatchLemma`) writes a small *network*, modulo a power of two, as a short sum of
multiples of counts on plane graphs. A
network (`IsNetwork`) is the number of ways to put bits on the edges (*chords*) of a multigraph so
that each of its vertices (*parties*) accepts its input and the bits at it.

Main result (`VertexModel.Patch.isSmallNetwork`, for `PatchReplacement`): the number of
configurations of a patch (a bounded piece of a graph, see `Patches`), as a function of the data on
its ports (the darts that leave it), is a network. A configuration is a choice of a site (darts with
data) at each vertex such that any two agree on their common edges and the ports have the given data
(`hasEdgeData_iff_pairwise`). Idea: the data are too long to send along chords, but the choices are
short. So each pair of vertices gets a party, which learns the two choices and compares their data;
a choice is passed round a ring through the parties that read it (`exists_isNetwork_of_readers`). In
this way any system of constraints on pairs of short variables is a network
(`isSmallNetwork_card_solutions`).
-/

open Finset Circuit Classical Tensor TensorClass
open Fintype (card)

namespace PlaneNet

variable {V D : Type} [Fintype V] {q n : ℕ}

section
variable [DecidableEq V] {Y : V → Type} [∀ v, Fintype (Y v)]

/-- **Short variables can be sent to their readers along few chords.** Let each variable `v` take at
most `2 ^ l` values `y v`. Let each party `u` read the variables in `reads u`, and let each variable
be read by some party. Give each party a test of its input and of the values that it reads. Then
the number of families `y` that pass all tests is a network on a multigraph in which a party has at
most `2 l` chords for each variable that it reads. -/
theorem exists_isNetwork_of_readers {U X : Type} [Fintype U] [DecidableEq U] {l : ℕ}
    (values : ∀ v, card (Y v) ≤ 2 ^ l) {reads : U → Finset V} (read : ∀ v, ∃ u, v ∈ reads u)
    {test : U → X → (∀ v, Y v) → Prop} (depends : ∀ u a, DependsOn (test u a) (reads u)) :
    ∃ m, (∀ u, degree u m ≤ #(reads u) * (l * 2)) ∧
      IsNetwork m fun x => #{y | ∀ u, test u (x u) y} := by
  -- Put the readers `c v 0, …, c v (n v)` of a variable `v` on a ring. Each has two chords.
  have listed (v) : ∃ (n : ℕ) (c : Fin (n + 1) ↪ U), ∀ u, (∃ i, c i = u) ↔ v ∈ reads u := by
    obtain ⟨n, eq⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 (nonempty_subtype.2 (read v)))
    let c := (Fintype.equivFinOfCardEq eq).symm
    exact ⟨n, c.asEmbedding, Set.ext_iff.1 c.asEmbedding_range⟩
  choose n c readers using listed
  let ring (v) : Multiset (Sym2 U) := ∑ i, {s(c v i, c v (i + 1))}
  have two (u v) : degree u (ring v) ≤ if v ∈ reads u then 2 else 0 := by
    simp only [ring, map_sum, degree_singleton, ← card_filter, ← readers]
    split_ifs with reader
    · -- The reader number `i` lies on the chords `i` and `i - 1`.
      obtain ⟨i, rfl⟩ := reader
      exact (card_le_card fun j => by simp [eq_sub_iff_add_eq, @eq_comm _ i]).trans
        (card_le_two (a := i) (b := i - 1))
    · simp
      grind
  -- The value of `v`, known to its readers, has `l` bits, so `l` copies of the ring carry it.
  let κ (v) : Partitions U (Y v) := .push ⊥ (c v)
  have carried (v) := calc classOf (κ v) (1 : Y v → ℤ)
    _ ≤ l • push (c v) (ghz Bool) := push_ghz_le_nsmul _ (values v)
    _ ≤ wires ℤ (l • ring v) := by grw [push_ghz_le_wires, map_nsmul]
  refine ⟨∑ v, l • ring v, fun u => ?_, ?_⟩
  · -- A party stands on the rings of the variables that it reads.
    simp only [map_sum, map_nsmul]
    grw [two]
    simp
  · -- All these rings together carry the values of all variables, each known to its readers. From
    -- these a party finds the set of the inputs that it accepts, which serves as its view.
    let accepted (u y) := {a | test u a y}
    have knows : Partitions.pi κ ≤ knowing accepted := fun u y y' same =>
      Set.ext fun a => (depends u a (by simpa [κ, ← readers] using same)).to_iff
    refine isNetwork_acceptedCount (see := accepted) ?_ fun _ a s => a ∈ s
    calc classOf (knowing accepted) 1 ≤ classOf (.pi κ) 1 := (IsSimulatedBy.of_le knows).classOf_le
      _ = ∑ v, classOf (κ v) 1 := by simp [← classOf_pi, Pi.one_def]
      _ ≤ wires ℤ (∑ v, l • ring v) := by grw [carried, map_sum]

/-- **Constraints on pairs of short variables form a network.** Let each variable `v` take at most
`2 ^ (n / 4)` values `y v`. Given `q ≥ 1` data `x i`, call `y` a solution if any two values
satisfy the relation `Agree`, and each `x i` satisfies the relation `Fits` with the value of one
variable, `owner i`. Let `q + card V ^ 2 ≤ P`. Then the number of solutions, as a function of `x`,
is a network (`IsSmallNetwork`): it counts the bits on a multigraph with `P` parties and at most `n`
chords at each that pass a test at each party, where the test of the party `i < q` also reads
`x i`. -/
theorem isSmallNetwork_card_solutions {P : ℕ} (values : ∀ v, card (Y v) ≤ 2 ^ (n / 4)) (hq : 0 < q)
    (hP : q + card V ^ 2 ≤ P) (Agree : ∀ v w, Y v → Y w → Prop) (owner : Fin q → V)
    (Fits : ∀ i, D → Y (owner i) → Prop) :
    IsSmallNetwork P n q fun x =>
      #{y : ∀ v, Y v | (∀ v w, Agree v w (y v) (y w)) ∧ ∀ i, Fits i (x i) (y (owner i))} := by
  -- The party `i < q` reads the variable `owner i`. The other `k` parties run through all pairs.
  obtain ⟨k, rfl⟩ := exists_add_of_le (le_of_add_le_left hP)
  have : Nonempty V := ⟨owner ⟨0, hq⟩⟩
  obtain ⟨pair, onto⟩ : ∃ f : Fin k → V × V, f.Surjective := Function.exists_surjective_iff.2
    ⟨inferInstance, Function.Embedding.nonempty_of_card_le (by simpa [sq] using hP)⟩
  let reads : Fin (q + k) → Finset V := Fin.append ({owner ·}) fun u => {(pair u).1, (pair u).2}
  have two : ∀ u, #(reads u) ≤ 2 := Fin.addCases (by simp [reads]) (by simp [reads, card_le_two])
  have read (v) : ∃ u, v ∈ reads u :=
    (onto (v, v)).elim fun u eq => ⟨.natAdd q u, by simp [reads, eq]⟩
  -- The party `i` checks its datum, and each other party compares its two values.
  let test : Fin (q + k) → Option D → (∀ v, Y v) → Prop := Fin.append
    (fun i a y => ∃ δ ∈ a, Fits i δ (y (owner i)))
    fun u _ y => Agree _ _ (y (pair u).1) (y (pair u).2)
  have depends : ∀ u a, DependsOn (test u a) (reads u) := by
    simp +contextual [Fin.forall_fin_add, test, reads, DependsOn]
  obtain ⟨m, few, network⟩ := exists_isNetwork_of_readers values read depends
  -- At the inputs given by the data `x`, these tests are the stated constraints.
  refine ⟨⟨hq, le_self_add⟩, m, fun u => by grw [few, two]; omega, _, network, funext fun x => ?_⟩
  simp only [← Prod.forall', onto.forall]
  simp [Fin.forall_fin_add, test, and_comm]

end

namespace VertexModel

/-- **One datum for each edge is a condition on pairs.** At each vertex `v` take a *site*, a list
`lettersAt (site v)` of darts (half-edges) with a datum in `D` on each. Let the dart `port i` lie at
the vertex `owner i`. Then the edges can be given data that all sites show, with `δ i` on the edge
of `port i` (`HasEdgeData`), if and only if any two sites show the same data on their common edges,
and the site at `owner i` shows `δ i` on `port i`. -/
theorem hasEdgeData_iff_pairwise [Nonempty D] {E : Type} {𝒮 : VertexModel E D}
    {site : V → 𝒮.Site} {port : Fin q → Dart E} {owner : Fin q → V} {δ : Fin q → D}
    (shows : ∀ i, port i ∈ 𝒮.darts (site (owner i))) : 𝒮.HasEdgeData port δ (univ.1.map site) ↔
      (∀ v w, ∀ c ∈ 𝒮.lettersAt (site v), ∀ c' ∈ 𝒮.lettersAt (site w),
        c.1.1 = c'.1.1 → c.2 = c'.2) ∧ ∀ i, (port i, δ i) ∈ 𝒮.lettersAt (site (owner i)) := by
  simp only [HasEdgeData, Multiset.forall_mem_map_iff, mem_univ_val, forall_const]
  constructor
  · rintro ⟨η, inside, outside⟩
    refine ⟨by grind, fun i => ?_⟩
    obtain ⟨c, mem, eq⟩ := List.mem_map.1 (shows i)
    rwa [← outside, ← eq, ← inside _ c mem]
  · -- Give each edge the datum of some letter on it. All others agree with this one.
    rintro ⟨agree, fits⟩
    choose! η shown using fun e (h : ∃ a v b, ((e, b), a) ∈ 𝒮.lettersAt (site v)) => h
    have inside (v c) (mem : c ∈ 𝒮.lettersAt (site v)) : c.2 = η c.1.1 := by
      obtain ⟨w, b, mem'⟩ := shown c.1.1 ⟨c.2, v, c.1.2, mem⟩
      exact agree v w c mem _ mem' rfl
    exact ⟨η, inside, fun i => (inside _ _ (fits i)).symm⟩

variable {Λ A N : Type} {g : ℕ} [Fintype N] [LinearOrder N] {𝒮 : VertexModel (Λ ⊕ A) D}
  {name : 𝒮.Site → N}

local notation "B" => massBound g

/-- **The configurations of a patch are counted by a network.** Let the model have at most
`2 ^ (n / 4)` sites (possible vertices). Take a patch `P` with at least one port; it has at most
`B = massBound g` vertices and ports. Given data `δ` on the ports, count the ways to choose a
labelled site at each vertex so that each edge has one datum (`PatchConfiguration`). This function
of `δ` is a network (`IsSmallNetwork`) on a multigraph of degree at most `n` with `B + B ^ 2`
parties, enough for the ports and the pairs of vertices. -/
theorem Patch.isSmallNetwork [Nonempty N] [Nonempty D] (P : Patch g name)
    (sites : card 𝒮.Site ≤ 2 ^ (n / 4)) (ports : 0 < P.ports.length) :
    IsSmallNetwork (B + B ^ 2) n P.ports.length fun δ => card (PatchConfiguration P δ) := by
  -- The choices at a vertex `v` are the labelled sites with this vertex. They have the same labels,
  -- so their sites tell them apart, and they are few.
  let Y (v : P.vertices) := {u // LabelledSite.vertex name u = v.1}
  have few (v) : card (Y v) ≤ card 𝒮.Site := by
    refine Fintype.card_le_of_injective (·.1.site) fun ⟨u, hu⟩ ⟨u', hu'⟩ same => Subtype.ext ?_
    obtain ⟨own, edges⟩ := Prod.ext_iff.1 (hu.trans hu'.symm)
    have labels : u.letters.map (·.2.2) = u'.letters.map (·.2.2) := by
      simpa [LabelledSite.vertex, ShortList.map] using! congr(($edges).1.map Prod.snd)
    exact LabelledSite.eq_of_labels_eq same (congrArg Fin.tail own) labels
  have parties : P.ports.length + Fintype.card P.vertices ^ 2 ≤ B + B ^ 2 := by
    grw [Fintype.card_coe, P.card_le, P.length_le]
  -- A port is a dart of some vertex, its owner, so of all choices there.
  have shows (i) : ∃ v, ∀ u : Y v, P.ports.get i ∈ darts _ u.1 := by
    obtain ⟨v, hv, mem⟩ : ∃ v ∈ P.vertices, P.ports.get i ∈ v.darts := by
      simpa only [Multiset.bind_map, Multiset.mem_bind, Multiset.mem_coe] using!
        ((P.contractsTo.mem_out _).1 (List.get_mem _ i)).1
    exact ⟨⟨v, hv⟩, fun u => by rwa [← LabelledSite.darts_vertex name u.1, u.2]⟩
  choose owner shows using shows
  -- A configuration is a choice `y` at each vertex with one datum on each edge. This says that any
  -- two choices agree on their common edges, and the data `δ` fit the choices at the owners.
  let Agree (v w) (u : Y v) (u' : Y w) :=
    ∀ c ∈ u.1.letters.1, ∀ c' ∈ u'.1.letters.1, c.1.1 = c'.1.1 → c.2 = c'.2
  let Fits (i δ) (u : Y (owner i)) := (P.ports.get i, δ) ∈ u.1.letters.1
  have count (δ) := calc card (PatchConfiguration P δ)
    _ = #{y : ∀ v, Y v | HasEdgeData _ P.ports.get δ (univ.1.map (y · |>.1))} := by
        rw [Fintype.card_subtype, ← filter_filter, card_filter, card_filter]
        convert! (sum_sections (LabelledSite.vertex name) _
          fun m => if HasEdgeData _ P.ports.get δ m then 1 else 0).symm
    _ = #{y : ∀ v, Y v | (∀ v w, Agree v w (y v) (y w)) ∧ ∀ i, Fits i (δ i) (y (owner i))} :=
        congrArg _ (filter_congr fun y _ => hasEdgeData_iff_pairwise fun i => shows i (y _))
  simp only [count]
  convert! isSmallNetwork_card_solutions (fun v => (few v).trans sites) ports parties Agree owner
    Fits

end VertexModel

end PlaneNet

end

/- Original module Lib.Circuit.Cost -/
@[expose] public section

/-!
# Bounding an expression by a power of two

This file is automation for the size estimates of step 1 (Seed) and may be skipped. It provides the
tactic `log_bound`, which proves `e ≤ 2 ^ j` for an expression `e` in natural numbers
built from sums, products and powers. It bounds each subexpression by a power of two: exponents add
under products and are multiplied under powers, and a sum has one more than the larger exponent. It
then compares the resulting exponent with `j` by linear arithmetic. For example, with a hypothesis
`a ≤ 2 ^ i` it proves `a * a + a ≤ 2 ^ (2 * i + 1)`. It is used in `New.Seed.Uncrossing.PatchLemma`,
`New.Seed.VertexReduction.PatchReplacement` and `New.Seed.Diagonalization`.
-/

namespace Cost
variable {a b i j : ℕ}

theorem le_two_pow_of_exponent_le (h : a ≤ 2 ^ i) (e : i ≤ j) : a ≤ 2 ^ j :=
  h.trans (Nat.pow_le_pow_right two_pos e)

theorem add_le_two_pow_max_add_one (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) :
    a + b ≤ 2 ^ (max i j + 1) := by
  grw [le_two_pow_of_exponent_le h (le_max_left i j),
    le_two_pow_of_exponent_le h' (le_max_right i j), pow_succ, mul_two]

/-- If `a ≤ 2 ^ i` and `b ≤ 2 ^ j`, then `a * b ≤ 2 ^ (i + j)`. -/
theorem log_mul (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) : a * b ≤ 2 ^ (i + j) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add ..).symm

/-- If `a ≤ 2 ^ i`, then `a ^ j ≤ 2 ^ (i * j)`. -/
theorem log_pow (h : a ≤ 2 ^ i) : a ^ j ≤ 2 ^ (i * j) :=
  (Nat.pow_le_pow_left h j).trans_eq (pow_mul ..).symm

/-- Bounds `e` by `2 ^ i` for an exponent `i` that is found on the way. -/
syntax "log_step" : tactic
macro_rules | `(tactic| log_step) => `(tactic| with_reducible first
  | exact le_rfl | assumption
  | (apply add_le_two_pow_max_add_one; log_step; log_step)
  | (apply log_mul; log_step; log_step)
  | (apply log_pow; log_step)
  | exact Nat.lt_two_pow_self.le)

/-- Proves `e ≤ 2 ^ j` by recursion on `e`, comparing exponents by linear integer
arithmetic (`lia`). A part `a` of `e` that is not split further is a power of two, or is bounded by
a hypothesis `a ≤ 2 ^ i`, or else by the crude `a ≤ 2 ^ a`, which also serves for numerals. -/
macro "log_bound" : tactic => `(tactic| (
  try simp only [← pow_add, ← pow_mul, one_mul, mul_one]
  with_reducible apply le_two_pow_of_exponent_le
  log_step
  lia))

end Cost

end

/- Original module Lib.Group.IndexBound -/
@[expose] public section

/-!
# Upper bounds for the index of a subgroup

This file gives elementary ways to show that a subgroup has finite index and to bound the index
explicitly. For subgroups `H`, `K` of a group `G`, the number `H.relIndex K` is the index of `H ∩ K`
in `K`, and is `0` if that is infinite. So `H.relIndex K ∈ Set.Icc 1 a` says that the index is
finite and at most `a`.

If each fibre of a map from `G` to a finite set `X` lies in one coset of `H`, then the index is at
most `|X|` (`index_mem_Icc_of_fibers`); for a relative index apply this to `H.subgroupOf K`.
Such bounds multiply along a chain of subgroups (`relIndex_mem_Icc_trans`), and pass to overgroups,
preimages and intersections. The results are used mainly for arithmetic groups and Galois groups.
-/

namespace Subgroup

variable {G X : Type*} [Group G] {H K : Subgroup G}

/-- If each fibre of a map from `G` to a finite set `X` lies in one left coset of `H`, then the
index of `H` is finite and at most `|X|`. -/
@[to_additive /-- A map to a finite set whose fibres lie in cosets bounds the index. -/]
theorem index_mem_Icc_of_fibers [Finite X] (f : G → X)
    (mem : ∀ a b, f a = f b → b⁻¹ * a ∈ H) : H.index ∈ Set.Icc 1 (Nat.card X) := by
  have injective : Function.Injective fun q : G ⧸ H ↦ f q.out := fun p q eq ↦ by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (mem _ _ eq.symm)
  have := Finite.of_injective _ injective
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective _ injective⟩

/-- If a map on `G` has its values in a set of at most `c` elements and each fibre lies in one left
coset of `H`, then the index of `H` is finite and at most `c`. -/
theorem index_mem_Icc_of_mem_finset {Y : Type*} {T : Finset Y} {c : ℕ} (card_le : T.card ≤ c)
    {f : G → Y} (values : ∀ a, f a ∈ T) (mem : ∀ a b, f a = f b → b⁻¹ * a ∈ H) :
    H.index ∈ Set.Icc 1 c :=
  Set.Icc_subset_Icc_right ((Nat.card_eq_finsetCard T).trans_le card_le) <|
    index_mem_Icc_of_fibers (fun a ↦ ⟨f a, values a⟩) fun a b same ↦ mem a b congr($same.1)

/-- If `H` has finite index at most `a` in `K`, and `K` has finite index at most `b` in `L`, then
`H` has finite index at most `a b` in `L`. No inclusions between the subgroups are needed. -/
@[to_additive]
theorem relIndex_mem_Icc_trans {L : Subgroup G} {a b : ℕ}
    (inner : H.relIndex K ∈ Set.Icc 1 a) (outer : K.relIndex L ∈ Set.Icc 1 b) :
    H.relIndex L ∈ Set.Icc 1 (a * b) := by
  have ne : H.relIndex K ≠ 0 := Nat.one_le_iff_ne_zero.1 inner.1
  have ne' : K.relIndex L ≠ 0 := Nat.one_le_iff_ne_zero.1 outer.1
  have finite := relIndex_ne_zero_trans ne ne'
  refine ⟨Nat.pos_of_ne_zero finite, ?_⟩
  grw [relIndex_le_of_le_left (inf_le_left (b := K)) (relIndex_inf_ne_zero finite ne'),
    ← relIndex_inf_mul_relIndex, relIndex_le_of_le_right inf_le_left ne, inner.2, outer.2]

/-- A subgroup that contains one of finite index at most `a` has finite index at most `a`. -/
theorem index_mem_Icc_of_le {a : ℕ} (le : H ≤ K) (hH : H.index ∈ Set.Icc 1 a) :
    K.index ∈ Set.Icc 1 a :=
  ⟨Nat.pos_of_dvd_of_pos (index_dvd_of_le le) hH.1,
    (Nat.le_of_dvd hH.1 (index_dvd_of_le le)).trans hH.2⟩

/-- If `H` and the range of `f` have finite indices at most `a` and `b`, then `f H` has finite index
at most `a b`. -/
theorem index_map_mem_Icc {G' : Type*} [Group G'] {f : G →* G'} {a b : ℕ}
    (hH : H.index ∈ Set.Icc 1 a)
    (hf : f.range.index ∈ Set.Icc 1 b) : (H.map f).index ∈ Set.Icc 1 (a * b) :=
  have ⟨pos, le⟩ := index_mem_Icc_of_le (le_sup_left (b := f.ker)) hH
  H.index_map f ▸ ⟨Nat.mul_pos pos hf.1, Nat.mul_le_mul le hf.2⟩

/-- The preimage of a subgroup of finite index at most `a` has finite index at most `a`. -/
theorem index_comap_mem_Icc {G' : Type*} [Group G'] (f : G' →* G) {a : ℕ}
    (hH : H.index ∈ Set.Icc 1 a) :
    (H.comap f).index ∈ Set.Icc 1 a := by
  simpa [index_comap] using relIndex_mem_Icc_trans (K := ⊤) (L := f.range) (b := 1)
    (by simpa) (by simp)

/-- The intersection of subgroups of finite indices at most `a` and `b` has finite index at most
`a b`. -/
theorem index_inf_mem_Icc {a b : ℕ} (hH : H.index ∈ Set.Icc 1 a) (hK : K.index ∈ Set.Icc 1 b) :
    (H ⊓ K).index ∈ Set.Icc 1 (a * b) :=
  ⟨Nat.pos_of_ne_zero (index_inf_ne_zero (Nat.ne_zero_of_lt hH.1) (Nat.ne_zero_of_lt hK.1)),
    index_inf_le.trans (Nat.mul_le_mul hH.2 hK.2)⟩

end Subgroup

end

/- Original module Lib.Group.AbelianIndex -/
@[expose] public section

/-!
# Indices of subgroups of abelian groups

This file computes and bounds indices of subgroups of abelian groups. We write `[V : P]` for
`P.relIndex V`, the index of `P ∩ V` in `V`; it is `0` if the index is infinite.

Let `n ≠ 0`. A finitely generated group of rank `r` has `n ^ r` times as many classes modulo `n` as
points killed by `n` (`AddSubgroup.index_range_nsmul_eq_mul`; for a quotient `A / H` see
`AddSubgroup.index_sup_range_nsmul_eq_mul`). A torsion-free group of rank at most `r`, finitely
generated or not, has at most `n ^ r` classes modulo `n` (`AddSubgroup.index_range_nsmul_mem_Icc`),
because finitely many classes always come from a free subgroup.
A subgroup that contains `x` whenever it contains `n x` has the same number of points killed by `n`
as the whole group, and its classes modulo `n` may be taken in either group. The results are used in
class field theory and to count points of small height (`Lib.Height.Regulator`).
-/

namespace AddSubgroup

/-! ### Classes modulo `n` -/

/-- In a torsion-free abelian group of rank at most `r`, finitely generated or not, the multiples of
`n ≠ 0` have finite index, at most `n ^ r`. -/
theorem index_range_nsmul_mem_Icc {M : Type*} [AddCommGroup M] [Module.IsTorsionFree ℤ M] {r n : ℕ}
    (rank_le : Module.rank ℤ M ≤ r) (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := M) n).range.index ∈ Set.Icc 1 (n ^ r) := by
  -- Finitely many classes come from a free subgroup `L`.
  set nM := (nsmulAddMonoidHom (α := M) n).range
  have card_le (s : Finset (M ⧸ nM)) : s.card ≤ n ^ r := by
    let L := Submodule.span ℤ (Quotient.out '' (s : Set (M ⧸ nM)))
    have : Module.Finite ℤ L := .span_of_finite ℤ (s.finite_toSet.image _)
    let nL := (nsmulAddMonoidHom (α := L) n).range
    have index_eq : nL.index = n ^ Module.finrank ℤ L := AddSubgroup.index_range_nsmul L n
    have : nL.FiniteIndex := ⟨index_eq ▸ pow_ne_zero _ hn⟩
    let φ := QuotientAddGroup.map nL nM L.subtype.toAddMonoidHom fun _ ⟨z, eq⟩ ↦ ⟨z, congr($eq.1)⟩
    have subset : ↑s ⊆ Set.range φ := fun x hx ↦
      ⟨(⟨x.out, Submodule.subset_span ⟨x, hx, rfl⟩⟩ : L), x.out_eq'⟩
    calc s.card ≤ (Set.range φ).ncard := by simpa using Set.ncard_le_ncard subset
      _ ≤ nL.index := Finite.card_range_le φ
      _ ≤ n ^ r := index_eq.trans_le <| Nat.pow_le_pow_right hn.bot_lt
        (Module.finrank_le_of_rank_le (L.rank_le.trans rank_le))
  have := fintypeOfFinsetCardLe (n ^ r) card_le
  exact ⟨Nat.card_pos, Nat.card_eq_fintype_card.trans_le (card_le .univ)⟩

/-- The classes of `A / H` modulo `n` are the classes of `A` modulo `H` and `n`. -/
theorem index_range_nsmul_quotient {A : Type*} [AddCommGroup A] (H : AddSubgroup A) (n : ℕ) :
    (nsmulAddMonoidHom (α := A ⧸ H) n).range.index = (H ⊔ (nsmulAddMonoidHom n).range).index := by
  have image : (nsmulAddMonoidHom (α := A ⧸ H) n).range =
      (nsmulAddMonoidHom n).range.map (QuotientAddGroup.mk' H) :=
    AddSubgroup.ext (by simp [QuotientAddGroup.mk_surjective.exists])
  rw [← index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective H), image,
    QuotientAddGroup.comap_map_mk']

section Saturated

variable {A : Type*} [AddCommGroup A] {T : AddSubgroup A} {n : ℕ}
  (saturated : T.comap (nsmulAddMonoidHom n) = T)
include saturated

/-- If `n x ∈ T` implies `x ∈ T`, then the classes of `T` modulo `n A` are those modulo `n T`. -/
theorem relIndex_range_nsmul_of_comap_eq :
    (nsmulAddMonoidHom n).range.relIndex T = (nsmulAddMonoidHom (α := T) n).range.index := by
  rw [← inf_relIndex_right, ← map_comap_eq, saturated, relIndex,
    addSubgroupOf_map_nsmulAddMonoidHom_eq_range]

/-- If `n x ∈ T` implies `x ∈ T`, then `T` and `A` have the same number of points killed by `n`
(counted by `Nat.card`, so `0` if there are infinitely many). -/
theorem card_ker_nsmul_of_comap_eq :
    Nat.card (nsmulAddMonoidHom (α := T) n).ker = Nat.card (nsmulAddMonoidHom (α := A) n).ker :=
  Nat.card_congr <| (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff).trans
    (addSubgroupOfEquivOfLe ((T.ker_le_comap _).trans saturated.le)).toEquiv

end Saturated

/-- On a finitely generated abelian group of rank `r` the cokernel of the multiplication by `n ≠ 0`
is `n ^ r` times as large as its kernel. -/
theorem index_range_nsmul_eq_mul (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] {n : ℕ}
    (hn : n ≠ 0) : (nsmulAddMonoidHom (α := A) n).range.index =
      n ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α := A) n).ker := by
  -- Count in the free group `A / T`, and in the finite torsion group `T`.
  set ν := nsmulAddMonoidHom (α := A) n
  let T := (Submodule.torsion ℤ A).toAddSubgroup
  have : Finite T :=
    Module.finite_of_fg_torsion (Submodule.torsion ℤ A) Submodule.torsion_isTorsion
  have free : (T ⊔ ν.range).index = n ^ Module.finrank ℤ A := by
    rw [← index_range_nsmul_quotient, ← finrank_quotient_eq_of_le_torsion le_rfl]
    exact index_range_nsmul (A ⧸ Submodule.torsion ℤ A) n
  have saturated : T.comap ν = T := AddSubgroup.ext fun x => by
    simp [T, ν, Submodule.torsion_int, AddCommGroup.mem_torsion, hn]
  have finite : ν.range.relIndex T = Nat.card ν.ker := by
    rw [relIndex_range_nsmul_of_comap_eq saturated, index_range,
      card_ker_nsmul_of_comap_eq saturated]
  rw [← relIndex_mul_index (le_sup_right (a := T)), relIndex_sup_right, finite, free, mul_comm]

/-- Let `A / H` be finitely generated of rank `r`, and `n ≠ 0`. Then `A` has `n ^ r` times as many
classes modulo `H` and `n` as there are classes modulo `H` of solutions of `n x ∈ H`. -/
theorem index_sup_range_nsmul_eq_mul {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    [Module.Finite ℤ (A ⧸ H)] {n : ℕ} (hn : n ≠ 0) : (H ⊔ (nsmulAddMonoidHom n).range).index =
      n ^ Module.finrank ℤ (A ⧸ H) * H.relIndex (H.comap (nsmulAddMonoidHom n)) := by
  have roots : (nsmulAddMonoidHom n).ker.comap (QuotientAddGroup.mk' H) =
      H.comap (nsmulAddMonoidHom n) := AddSubgroup.ext fun x => QuotientAddGroup.eq_zero_iff (n • x)
  rw [← index_range_nsmul_quotient, index_range_nsmul_eq_mul _ hn,
    ← map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective H) (AddMonoidHom.ker _),
    roots, ← relIndex_ker, QuotientAddGroup.ker_mk']

end AddSubgroup

/-! ### Maps with a finite kernel -/

/-- An abelian group that maps with a finite kernel to a finitely generated group is finitely
generated, of at most the same rank. -/
theorem LinearMap.finite_and_finrank_le_of_finite_ker {A D : Type*} [AddCommGroup A]
    [AddCommGroup D] [Module.Finite ℤ D] (f : A →ₗ[ℤ] D) [Finite f.ker] :
    Module.Finite ℤ A ∧ Module.finrank ℤ A ≤ Module.finrank ℤ D := by
  have : Module.Finite ℤ A := .of_exact (f := f.ker.subtype)
    (by rw [exact_iff, ker_rangeRestrict, Submodule.range_subtype]) f.surjective_rangeRestrict
  have zero : Module.finrank ℤ f.ker = 0 := Module.finrank_eq_zero_iff_isTorsion.2
    (isAddTorsion_iff_isTorsion_int.1 isAddTorsion_of_finite)
  refine ⟨this, ?_⟩
  rw [← f.finrank_range_add_finrank_ker, zero]
  exact f.range.finrank_le

end

/- Original module Lib.GeometryOfNumbers.Minkowski -/
@[expose] public section

/-!
# Minkowski's theorem for linear and quadratic forms

This file proves Minkowski's theorem on linear forms and bounds the first and the last successive
minimum of a quadratic form. Here `A` is a real `n × n` matrix. If `0 < |det A| < R ^ n`, then `A x`
has sup norm less than `R` for some nonzero `x ∈ ℤ ^ n` (`Matrix.exists_ne_zero_norm_mulVec_lt`).
Hence a positive semidefinite form that is at least `n R` on the nonzero integer vectors has
determinant at least `R ^ n` (Hermite's inequality, `Matrix.PosSemidef.one_le_pow_mul_det`).

The inequality has two consequences. A form and its inverse cannot both be large on the nonzero
integer vectors (`Matrix.PosDef.exists_dotProduct_eq_one_inv_lt`, used in
`Lib.GeometryOfNumbers.Transference`). And if a form is at least `1 / c` on the nonzero integer
vectors, and `C > c`, then those at which it is at most `(C n) ^ n det A / c` generate a subgroup of
finite index (`Matrix.PosSemidef.finite_quotient_span_setOf_mul_dotProduct_le`, used in
`Lib.Height.Regulator`). Otherwise they lie in a hyperplane, and shrinking the form in the
orthogonal direction makes the determinant too small for Hermite's inequality.

Reference: Minkowski, Geometrie der Zahlen, 1896; Cassels, An Introduction to the Geometry of
Numbers, 1959.
-/

open Finset Module

/-- A nonzero integer vector is a nonzero multiple of a primitive vector `m`, one with `m · u = 1`
for some integer vector `u`. -/
theorem Int.exists_eq_smul_dotProduct_eq_one {ι : Type*} [Fintype ι] {a : ι → ℤ} (ne : a ≠ 0) :
    ∃ d ≠ (0 : ℤ), ∃ m u : ι → ℤ, a = d • m ∧ m ⬝ᵥ u = 1 := by
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨m, eq, one⟩ := Finset.univ.extract_gcd a Finset.univ_nonempty
  obtain ⟨u, hu⟩ := Finset.univ.gcd_eq_sum_mul m
  exact ⟨_, by simpa [Finset.gcd_eq_zero_iff, funext_iff] using ne, m, u, funext (eq · (by simp)),
    hu.symm.trans one⟩

open Matrix MeasureTheory Submodule in
/-- **Minkowski's theorem on linear forms.** If a real `n × n` matrix has `0 < |det A| < R ^ n` with
`R > 0`, then for some nonzero integer vector `x` all entries of `A x` are less than `R` in absolute
value. -/
theorem Matrix.exists_ne_zero_norm_mulVec_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (ne : A.det ≠ 0) {R : ℝ} (hR : 0 < R) (lt : |A.det| < R ^ Fintype.card ι) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ ‖A *ᵥ (↑) ∘ x‖ < R := by
  -- Apply the convex body theorem to the preimage of the cube of half side `R`.
  let b := Pi.basisFun ℝ ι
  have volume_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (ι → ℝ) <
      volume (A.toLin' ⁻¹' Metric.ball 0 R) := by
    rw [Measure.addHaar_preimage_linearMap _ (by simpa), ZSpan.fundamentalDomain_pi_basisFun,
      Real.volume_pi_Ico, Real.volume_pi_ball _ hR, ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.lt_ofReal_iff_toReal_lt (by simp)]
    simpa [mul_pow, lt_inv_mul_iff₀, ne, mul_comm (2 ^ _ : ℝ)] using lt
  have : Countable (span ℤ (.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (.range b)))
  obtain ⟨⟨y, mem⟩, y_ne, small⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (by simp [mulVec_neg])
    ((convex_ball 0 R).linear_preimage _) volume_lt
  choose x hx using (b.mem_span_iff_repr_mem ℤ y).1 mem
  obtain rfl : (↑) ∘ x = y := funext hx
  exact ⟨x, fun zero ↦ y_ne (by simp [zero]), mem_ball_zero_iff.1 small⟩

namespace Matrix

open Submodule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ}

open Topology in
open scoped MatrixOrder in
/-- **Hermite's inequality**, with the constant `n` from the theorem on linear forms. A positive
semidefinite form in `n > 0` variables that is at least `1 / c` at every nonzero integer vector has
determinant at least `1 / (c n) ^ n`. -/
theorem PosSemidef.one_le_pow_mul_det [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    1 ≤ (c * Fintype.card ι) ^ Fintype.card ι * A.det := by
  -- Otherwise `det A < R ^ n` for `R = 1 / (c n)`. Write `A + ε = Mᵀ M` for a small `ε`. Then
  -- `‖M x‖ < √R` at an integer vector `x ≠ 0`.
  by_contra! lt
  let R := (c * Fintype.card ι)⁻¹
  have hR : 0 < R := by positivity
  rw [← lt_inv_mul_iff₀ (by positivity), mul_one, ← inv_pow] at lt
  have near : ∀ᶠ ε in 𝓝 (0 : ℝ), (A + ε • 1).det < R ^ Fintype.card ι :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨ε, ε_pos, lt⟩ := near.exists_gt
  have scalar : (ε • 1 : Matrix ι ι ℝ).PosDef := .smul .one ε_pos
  have posDef : (A + ε • 1).PosDef := .posSemidef_add hA scalar
  obtain ⟨M, hM : A + ε • 1 = Mᵀ * M⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 posDef.posSemidef.nonneg
  have det_lt : |M.det| < √R ^ Fintype.card ι :=
    abs_lt_of_sq_lt_sq (by simpa [hM, ← sq, pow_right_comm _ _ 2, hR.le] using lt) (by positivity)
  obtain ⟨x, ne, small⟩ : ∃ x : ι → ℤ, x ≠ 0 ∧ ‖M *ᵥ (↑) ∘ x‖ < √R :=
    exists_ne_zero_norm_mulVec_lt (by simpa [hM] using posDef.det_pos.ne') (by positivity) det_lt
  set y := M *ᵥ (↑) ∘ x
  refine (long x ne).not_gt ((lt_div_iff₀' hc).1 ?_)
  calc _ ≤ (↑) ∘ x ⬝ᵥ (A + ε • 1) *ᵥ (↑) ∘ x := by
        simpa [add_mulVec] using scalar.posSemidef.dotProduct_mulVec_nonneg ((↑) ∘ x)
    _ = y ⬝ᵥ y := by rw [hM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    _ ≤ Fintype.card ι * ‖y‖ ^ 2 := dotProduct_self_le_card_mul_norm_sq y
    _ < Fintype.card ι * √R ^ 2 := by gcongr
    _ = _ := by simp [R, hc.le, field]

omit [DecidableEq ι] in
/-- A positive semidefinite form is at least as large at a nonzero integer vector `y` as at some
primitive vector `x`, one with `x · u = 1` for an integer vector `u`. -/
theorem PosSemidef.exists_dotProduct_eq_one_le (hA : A.PosSemidef) {y : ι → ℤ} (ne : y ≠ 0) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x ≤ (↑) ∘ y ⬝ᵥ A *ᵥ (↑) ∘ y := by
  -- Write `y = d x` with `x` primitive. The value at `y` is `d²` times that at `x`.
  obtain ⟨d, d_ne, x, u, rfl, one⟩ := Int.exists_eq_smul_dotProduct_eq_one ne
  have one_le : (1 : ℝ) ≤ d * d := mod_cast Int.add_one_le_of_lt (mul_self_pos.2 d_ne)
  have cast_eq : ((↑) ∘ (d • x) : ι → ℝ) = (d : ℝ) • (↑) ∘ x := funext (by simp)
  refine ⟨x, u, one, ?_⟩
  simpa [cast_eq, mulVec_smul, mul_assoc, -zsmul_eq_mul] using
    le_mul_of_one_le_left (hA.dotProduct_mulVec_nonneg ((↑) ∘ x)) one_le

/-- A positive semidefinite form that is at least `1 / c` at every nonzero integer vector is
definite. -/
theorem PosSemidef.posDef_of_one_le_mul [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) : A.PosDef :=
  hA.posDef_iff_det_ne_zero.2 <|
    right_ne_zero_of_mul (one_pos.trans_le (hA.one_le_pow_mul_det hc long)).ne'

/-- **Transference for the first minima.** Let a positive definite form in `n > 0` variables be at
least `1 / c` at every nonzero integer vector, and let `c c' n² < 1`. Then the inverse form is less
than `1 / c'` at some integer vector `x` that is primitive: `x · u = 1` for an integer vector
`u`. -/
theorem PosDef.exists_dotProduct_eq_one_inv_lt [Nonempty ι] (hA : A.PosDef) (hc : 0 < c) {c' : ℝ}
    (hc' : 0 < c') (lt : c * Fintype.card ι * (c' * Fintype.card ι) < 1)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ c' * ((↑) ∘ x ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ x) < 1 := by
  -- Hermite's inequality cannot hold for both forms, as their determinants are inverse.
  have inverse := hA.inv.posSemidef
  obtain ⟨y, ne, short⟩ : ∃ y : ι → ℤ, y ≠ 0 ∧ c' * ((↑) ∘ y ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ y) < 1 := by
    by_contra! inverse_long
    refine (pow_lt_one₀ (by positivity) lt (Fintype.card_ne_zero (α := ι))).not_ge ?_
    set n := Fintype.card ι
    calc 1 ≤ (c * n) ^ n * A.det * ((c' * n) ^ n * A⁻¹.det) :=
          one_le_mul_of_one_le_of_one_le (hA.posSemidef.one_le_pow_mul_det hc long)
            (inverse.one_le_pow_mul_det hc' inverse_long)
      _ = (c * n * (c' * n)) ^ n := by simp [mul_mul_mul_comm _ A.det, ← mul_pow, hA.det_pos.ne']
  -- Pass to a primitive vector.
  obtain ⟨x, u, one, le⟩ := inverse.exists_dotProduct_eq_one_le ne
  exact ⟨x, u, one, by grw [le, short]⟩

/-- **A bound for the last successive minimum** (Minkowski). Let the positive semidefinite form `A`
in `n` variables be at least `1 / c` at every nonzero integer vector, and let `C > c`. Then the
vectors at which `c A` is at most `(C n) ^ n det A` generate a subgroup of finite index in
`ℤ ^ n`. -/
theorem PosSemidef.finite_quotient_span_setOf_mul_dotProduct_le (hA : A.PosSemidef) {C : ℝ}
    (hc : 0 < c) (hC : c < C) (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    Finite ((ι → ℤ) ⧸ span ℤ {x : ι → ℤ | c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) ≤
      (C * Fintype.card ι) ^ Fintype.card ι * A.det}) := by
  -- Otherwise their group `L` lies in the hyperplane orthogonal to a real vector `v ≠ 0`.
  set T := (C * Fintype.card ι) ^ Fintype.card ι * A.det
  set L := span ℤ {x : ι → ℤ | c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) ≤ T}
  refine L.finiteQuotient_iff.2 (L.finrank_le.eq_of_not_lt fun rank_lt ↦ ?_)
  let products : (ι → ℝ) →ₗ[ℝ] L →ₗ[ℤ] ℝ := .lcomp ℝ ℝ L.subtype ∘ₗ Fintype.bilinearCombination ℤ ℝ
  obtain ⟨v, zero, ne⟩ := exists_mem_ne_zero_of_ne_bot <| products.ker_ne_bot_of_finrank_lt
    (by simpa [finrank_linearMap] using rank_lt)
  have orthogonal (x : L) : (↑) ∘ x.1 ⬝ᵥ v = 0 := by
    simpa [products, Fintype.linearCombination_apply, dotProduct] using congr($zero x)
  -- By Hermite's inequality `A` is definite and `T > 1`.
  have : Nonempty ι := (Function.ne_iff.1 ne).nonempty
  have posDef : A.PosDef := hA.posDef_of_one_le_mul hc long
  have hT : (c * Fintype.card ι) ^ Fintype.card ι * A.det < T :=
    mul_lt_mul_of_pos_right (by gcongr) posDef.det_pos
  have one_lt : 1 < T := (hA.one_le_pow_mul_det hc long).trans_lt hT
  -- Shrink the form by the factor `T` in the direction orthogonal to the hyperplane.
  let N := v ⬝ᵥ A⁻¹ *ᵥ v
  have N_pos : 0 < N := posDef.inv.dotProduct_mulVec_pos ne
  let s := (1 - T⁻¹) / N
  let B := A - s • vecMulVec v v
  have det_eq : B.det = A.det * T⁻¹ := by
    rw [show B = A + vecMulVec (-s • v) v by simp [B, sub_eq_add_neg], vecMulVec_eq Unit,
      det_add_replicateCol_mul_replicateRow posDef.det_pos.ne'.isUnit, Matrix.mul_assoc,
      ← replicateCol_mulVec]
    simp [mulVec_neg, mulVec_smul, s, N, N_pos.ne']
  have value (y) : y ⬝ᵥ B *ᵥ y = y ⬝ᵥ A *ᵥ y - s * (y ⬝ᵥ v) ^ 2 := by
    simp [B, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm v, sq]
  have lower (y) : T⁻¹ * (y ⬝ᵥ A *ᵥ y) ≤ y ⬝ᵥ B *ᵥ y := by
    grw [value, dotProduct_comm y v, posDef.dotProduct_sq_le_inv_mul]
    · simp [s, N, N_pos.ne', ← mul_assoc, sub_mul]
    · bound
  have hB : B.PosSemidef := .of_dotProduct_mulVec_nonneg (hA.1.sub (by simp [IsHermitian]))
    fun y ↦ (mul_nonneg (by positivity) (hA.dotProduct_mulVec_nonneg y)).trans (lower y)
  -- The new form is still at least `1 / c`: it has not changed at the short vectors.
  have B_long (x : ι → ℤ) (ne : x ≠ 0) : 1 ≤ c * ((↑) ∘ x ⬝ᵥ B *ᵥ (↑) ∘ x) := by
    obtain short | large := le_total (c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) T
    · simpa [value, orthogonal ⟨x, subset_span short⟩] using long x ne
    · grw [← lower, mul_left_comm, ← large, inv_mul_cancel₀ (by positivity)]
  -- This contradicts Hermite's inequality.
  refine (hB.one_le_pow_mul_det hc B_long).not_gt ?_
  rwa [det_eq, ← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul]

end Matrix

end

/- Original module Lib.Group.Macbeath -/
@[expose] public section

/-!
# Macbeath's theorem on generators

This file proves a criterion for a set of elements to generate a group that acts on a metric space.
Let `G` act by isometries, and let a connected set `S` contain the orbit of a point `o`. If each
point of `S` is at a distance less than `r` from the orbit, then `G` is generated by the elements
that move `o` by less than `2 r`. The statement (`Subgroup.mem_of_isPreconnected`) has an arbitrary
map `p` from `G` to the space in place of `g ↦ g • o`.

For the proof, let `N` be the subgroup that these elements generate. The open balls of radius `r`
about the points `g • o` cover `S`, and those with `g ∈ N` are disjoint from those with `g ∉ N`. As
`S` is connected, `N = G`. The theorem is applied to Fuchsian groups
(`Lib.Complex.Uniformization.HalfPlane`) and to subgroups of a Euclidean space
(`Lib.GeometryOfNumbers.Transference`).

Reference: Macbeath, Groups of homeomorphisms of a simply connected space, 1964; Bridson, Haefliger,
Metric Spaces of Non-Positive Curvature, I.8.10(1).
-/

/-- **Macbeath's theorem on generators.** Let `p` be a map from a group to a pseudometric space, for
example an orbit map, and let each point of a connected set `S` be at a distance less than `r` from
a value of `p`. Suppose that the subgroup `N` contains `a⁻¹ b` whenever the distance from `p a` to
`p b` is less than `2 r`. If `S` contains `p 1` and `p g`, then `N` contains `g`. -/
@[to_additive /-- **Macbeath's theorem on generators**, for a group that is written additively. -/]
theorem Subgroup.mem_of_isPreconnected {G X : Type*} [Group G] [PseudoMetricSpace X]
    {N : Subgroup G} {S : Set X} {r : ℝ} {g : G} (p : G → X) (hS : IsPreconnected S)
    (dense : ∀ x ∈ S, ∃ a, dist x (p a) < r) (near : ∀ a b, dist (p a) (p b) < 2 * r → a⁻¹ * b ∈ N)
    (one_mem : p 1 ∈ S) (mem : p g ∈ S) : g ∈ N := by
  -- The balls about the `p a` with `a ∈ N` and those with `a ∉ N` cover `S`. If `g ∉ N`, both
  -- kinds meet `S`, so two balls of different kinds overlap.
  by_contra notMem
  let U (A : Set G) := Metric.thickening r (p '' A)
  have cover : S ⊆ U N ∪ U Nᶜ := by grind [Metric.mem_thickening_iff]
  have pos : 0 < r := (dense _ mem).elim fun _ ↦ dist_nonneg.trans_lt
  obtain ⟨x, -, near_in, near_out⟩ : (S ∩ (U N ∩ U Nᶜ)).Nonempty :=
    hS _ _ Metric.isOpen_thickening Metric.isOpen_thickening cover
      ⟨_, one_mem, Metric.self_subset_thickening pos _ ⟨1, N.one_mem, rfl⟩⟩
      ⟨_, mem, Metric.self_subset_thickening pos _ ⟨g, notMem, rfl⟩⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, near_a⟩ := Metric.mem_thickening_iff.1 near_in
  obtain ⟨_, ⟨b, hb, rfl⟩, near_b⟩ := Metric.mem_thickening_iff.1 near_out
  exact hb ((N.mul_mem_cancel_left (inv_mem ha)).1
    (near a b (by linarith [dist_triangle_left (p a) (p b) x])))

end
