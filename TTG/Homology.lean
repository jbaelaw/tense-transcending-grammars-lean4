import TTG.Extinction
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic

/-! Augmented simplicial chains in the three relevant degrees.
Write k = |B|. Orient the basis of (k-2)-faces by the *signed* deletions
of the oriented top face, so the top differential has all coefficients +1.
Orient the (k-3)-face missing i,j by deletion of j from the signed i-facet.
Its two incident entries are then +1 and -1. For k=1 the only facet is
the empty face in degree -1. The ridge module is zero in that case. -/
noncomputable section
open scoped Classical
open Finset
namespace TTG.Top

variable {I : Type*} [DecidableEq I] (R : Type*) [CommRing R]
    (J : Finset I → Prop) (B : Finset I)

/-- Relative chains have the nonfaces as basis. In degree k-1 there is
just one candidate generator, which disappears if the whole B belongs to K. -/
def relTop : Submodule R R where
  carrier := {a | J B → a = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {a b} h k e => by rw [h e,k e,zero_add]
  smul_mem' := fun c a h e => by rw [h e,smul_zero]

abbrev Lost := {i : B // ¬ J (B.erase i.val)}

def relBoundary : relTop R J B →ₗ[R] (Lost J B → R) where
  toFun a := fun _ => a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- There are no k-faces of the full simplex, hence no incoming boundaries. -/
abbrev Relative := LinearMap.ker (relBoundary R J B)

def facet : Submodule R (B → R) where
  carrier := {v | ∀ i : B, ¬ J (B.erase i.val) → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} h k i e => by rw [Pi.add_apply,h i e,k i e,zero_add]
  smul_mem' := fun c a h i e => by rw [Pi.smul_apply,h i e,smul_zero]

abbrev Ridge := {p : B × B // Fintype.equivFin B p.1 < Fintype.equivFin B p.2 ∧
    J ((B.erase p.1.val).erase p.2.val)}

def faceBoundary : facet R J B →ₗ[R] (Ridge J B → R) where
  toFun a := fun p => a.val p.val.1 - a.val p.val.2
  map_add' a b := by ext; simp; abel
  map_smul' c a := by ext; simp [mul_sub]

abbrev Cycles := LinearMap.ker (faceBoundary R J B)

def topIn : Submodule R R where
  carrier := {a | ¬ J B → a = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {a b} h k e => by rw [h e,k e,zero_add]
  smul_mem' := fun c a h e => by rw [h e,smul_zero]

def cycle (a : R) (h : ∀ i : B, ¬ J (B.erase i.val) → a = 0) : Cycles R J B :=
  ⟨⟨fun _ => a,h⟩,show faceBoundary R J B _ = 0 from funext fun _ => sub_self a⟩

variable {J} (down : Down J)

def topBoundary (down : Down J) : topIn R J B →ₗ[R] Cycles R J B where
  toFun a := cycle R J B a.val (fun _ n => a.property
    (fun j => n (down (erase_subset _ _) j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Reduced (down : Down J) := Cycles R J B ⧸ LinearMap.range (topBoundary R B down)

variable {B R}
include down in
theorem cycles_constant (v : Cycles R J B) (i j : B) : v.val.val i = v.val.val j := by
  have pair (s t : B) (lt : Fintype.equivFin B s < Fintype.equivFin B t) :
      v.val.val s = v.val.val t := by
    by_cases e : J ((B.erase s.val).erase t.val)
    · let p : Ridge J B := ⟨(s,t),lt,e⟩
      exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp v.property) p)
    · have a : ¬ J (B.erase s.val) := fun h => e (down (erase_subset _ _) h)
      have b : ¬ J (B.erase t.val) := by
        rw [Finset.erase_right_comm] at e
        exact fun h => e (down (erase_subset _ _) h)
      exact (v.val.property s a).trans (v.val.property t b).symm
  rcases lt_trichotomy (Fintype.equivFin B i) (Fintype.equivFin B j) with h|h|h
  · exact pair i j h
  · rw [(Fintype.equivFin B).injective h]
  · exact (pair j i h).symm

def connecting (R : Type*) [CommRing R] (B : Finset I) (down : Down J) :
    Relative R J B →ₗ[R] Reduced R B down where
  toFun a := Submodule.Quotient.mk (cycle R J B a.val.val (fun i h =>
    congrFun (LinearMap.mem_ker.mp a.property) ⟨i,h⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The connecting isomorphism, proved on cycles modulo actual boundaries. -/
def relative_reduced (R : Type*) [CommRing R] (down : Down J) (ne : B.Nonempty) :
    Relative R J B ≃ₗ[R] Reduced R B down := by
  let i : B := ⟨ne.choose,ne.choose_spec⟩
  apply LinearEquiv.ofBijective (connecting R B down)
  constructor
  · intro x y e
    obtain ⟨a,h⟩ := (Submodule.Quotient.eq (LinearMap.range (topBoundary R B down))).mp e
    apply Subtype.ext
    apply Subtype.ext
    by_cases j : J B
    · exact (x.val.property j).trans (y.val.property j).symm
    · have k := congrArg (fun v : Cycles R J B => v.val.val i) h
      change a.val = x.val.val - y.val.val at k
      exact sub_eq_zero.mp (k.symm.trans (a.property j))
  · intro q
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have constant (j : B) := cycles_constant down v i j
    by_cases e : J B
    · refine ⟨0,?_⟩
      rw [map_zero]
      symm
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨v.val.val i,fun h => (h e).elim⟩,?_⟩
      exact Subtype.ext (Subtype.ext (funext constant))
    · let x : relTop R J B := ⟨v.val.val i,fun h => (e h).elim⟩
      have ok : x ∈ Relative R J B := by
        apply LinearMap.mem_ker.mpr
        exact funext fun p => (constant p.val).trans (v.val.property p.val p.property)
      refine ⟨⟨x,ok⟩,?_⟩
      exact congrArg (Submodule.Quotient.mk (p:=LinearMap.range (topBoundary R B down)))
        (Subtype.ext (Subtype.ext (funext constant)))

def generator (R : Type*) [CommRing R] (m : Missing J B) : Relative R J B ≃ₗ[R] R where
  toFun a := a.val.val
  invFun a := ⟨⟨a,fun e => (m.1 e).elim⟩,by
    apply LinearMap.mem_ker.mpr
    exact funext fun p => (p.property (m.2 _ (erase_ssubset p.val.property))).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include down in
theorem nonmissing (R : Type*) [CommRing R] (no : ¬ Missing J B) :
    Subsingleton (Relative R J B) := by
  have van (a : Relative R J B) : a.val.val = 0 := by
    by_cases j : J B
    · exact a.val.property j
    · have bad : ∃ P, P ⊂ B ∧ ¬ J P := by
        by_contra! all
        exact no ⟨j,all⟩
      obtain ⟨P,h,n⟩ := bad
      obtain ⟨i,mem,absent⟩ := (Finset.ssubset_iff_of_subset h.1).mp h
      have sub : P ⊆ B.erase i := fun k hk =>
        mem_erase.mpr ⟨fun eq => absent (eq ▸ hk),h.1 hk⟩
      let p : Lost J B := ⟨⟨i,mem⟩,fun e => n (down sub e)⟩
      exact congrFun (LinearMap.mem_ker.mp a.property) p
  exact ⟨fun x y => Subtype.ext (Subtype.ext ((van x).trans (van y).symm))⟩

include down in
theorem relative_iff (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (Relative R J B) ↔ Missing J B := by
  constructor
  · intro h
    by_contra no
    have := nonmissing down R no
    exact not_nontrivial_iff_subsingleton.mpr this h
  · intro m; exact (generator R m).toEquiv.nontrivial

include down in
theorem rank_det (ne : B.Nonempty) :
    |(H J B).det| = (Module.finrank ℤ (Relative ℤ J B) : ℤ) := by
  rw [unit_det down ne]
  by_cases m : Missing J B
  · rw [(generator ℤ m).finrank_eq]
    split_ifs <;> simp_all
  · have := nonmissing down ℤ m
    simp [m,Module.finrank]

theorem survives (m : Missing J B) (N : ℕ) [NeZero N] (h : 1 < N) :
    ∃ z : Relative ℤ J B, (generator ℤ m) z = 1 ∧
      (generator (ZMod N) m).symm (((generator ℤ m) z : ℤ) : ZMod N) ≠ 0 := by
  let _ : Fact (1<N) := ⟨h⟩
  refine ⟨(generator ℤ m).symm 1,by simp,?_⟩
  simp

end TTG.Top
