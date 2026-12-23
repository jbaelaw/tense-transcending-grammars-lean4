import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic

/-! Well-ordered selection on a family of sets, §§5 and 9.
    A visit order is an actual order on the queries, with no cardinality bound. -/
noncomputable section
open scoped Classical
namespace TTG

structure Visit (T : Type*) where
  order : LinearOrder T
  wf : WellFounded order.lt

variable {T : Type*}

namespace Visit

abbrev lt (π : Visit T) := π.order.lt

instance : Nonempty (Visit T) := by
  obtain ⟨o,w⟩ := exists_wellFoundedLT T
  exact ⟨⟨o,w⟩⟩

theorem trans {π : Visit T} {s t u : T} (a : π.lt s t) (b : π.lt t u) : π.lt s u := by
  let _ := π.order
  exact lt_trans a b

/-- Order by a natural priority, breaking ties by a well-order of the whole type. -/
theorem prioritize (p : T → ℕ) :
    ∃ π : Visit T, ∀ s t, p s < p t → π.lt s t := by
  let o : LinearOrder T := Classical.choice (inferInstance : Nonempty (Visit T)) |>.order
  have w : WellFounded o.lt := (Classical.choice (inferInstance : Nonempty (Visit T))).wf

  let f : T → ℕ ×ₗ T := fun t => toLex (p t, t)
  have inj : Function.Injective f := fun _ _ e => congrArg (fun z => (ofLex z).2) e
  let ord := LinearOrder.lift' f inj
  have wf : WellFounded ord.lt := InvImage.wf f (Nat.lt_wfRel.wf.prod_lex w)
  refine ⟨⟨ord,wf⟩,fun s t h => ?_⟩
  exact Prod.Lex.left (rb := o.lt) s t h

def Initial (π : Visit T) (S : Set T) := ∀ ⦃s t⦄, π.lt s t → t ∈ S → s ∈ S

theorem putFirst (S : Set T) : ∃ π : Visit T, π.Initial S := by
  obtain ⟨π,h⟩ := prioritize (fun t => if t ∈ S then 0 else 1)
  refine ⟨π,?_⟩
  intro s t lt ht
  by_contra hs
  exact π.wf.asymmetric _ _ lt (h t s (by simp [hs,ht]))

theorem prescribe (S : Set T) (t : T) (ht : t ∉ S) :
    ∃ π : Visit T, ∀ s, π.lt s t ↔ s ∈ S := by
  obtain ⟨π,h⟩ := prioritize (fun s => if s ∈ S then 0 else if s = t then 1 else 2)
  refine ⟨π,fun s => ⟨fun lt => ?_, fun hs => h s t (by simp [hs,ht])⟩⟩
  by_contra hs
  have ne : s ≠ t := by
    rintro rfl
    exact π.wf.asymmetric _ _ lt lt
  exact π.wf.asymmetric _ _ lt (h t s (by simp [ht,hs,ne]))

def prior (π : Visit T) (D : Set T) (t : T) := {s | π.lt s t ∧ s ∈ D}
end Visit

/-- Sets of queries witnessed by a single object. -/
def Fits (C : Set (Set T)) (S : Set T) : Prop := ∃ c ∈ C, S ⊆ c

def FiniteCharacter (C : Set (Set T)) : Prop :=
  ∀ S : Set T, (∀ B : Finset T, ↑B ⊆ S → Fits C B) → Fits C S

def Boundary (C : Set (Set T)) (B : Finset T) : Prop :=
  ∀ P : Finset T, P ⊆ B → (Fits C P ↔ P ≠ B)

def Run (C : Set (Set T)) (π : Visit T) (D : Set T) : Prop :=
  ∀ t, t ∈ D ↔ Fits C (insert t (π.prior D t))

def MaximalMember (C : Set (Set T)) (D : Set T) : Prop :=
  D ∈ C ∧ ∀ E ∈ C, D ⊆ E → E = D

variable {C : Set (Set T)} {π : Visit T} {D E S : Set T} {B : Finset T} {t : T}

theorem Fits.restrict (h : Fits C D) (s : S ⊆ D) : Fits C S := by
  obtain ⟨c,hc,u⟩ := h
  exact ⟨c,hc,s.trans u⟩

theorem Boundary.bad (b : Boundary C B) : ¬ Fits C B :=
  fun h => (b _ (Finset.Subset.refl _)).mp h rfl

theorem Boundary.single (b : Boundary C B) (n : 2 ≤ B.card) (ht : t ∈ B) :
    Fits C {t} := by
  have h := (b {t} (Finset.singleton_subset_iff.mpr ht)).mpr (by
    intro e
    rw [←e, Finset.card_singleton] at n
    omega)
  simpa using h

theorem FiniteCharacter.obstruction (fc : FiniteCharacter C) (no : ¬ Fits C S) :
    ∃ B : Finset T, ↑B ⊆ S ∧ Boundary C B := by
  have ex : ∃ V : Finset T, ↑V ⊆ S ∧ ¬ Fits C V := by
    by_contra! h
    exact no (fc S h)
  obtain ⟨V,s,v⟩ := ex
  let F := V.powerset.filter fun P : Finset T => ¬ Fits C P
  have mem (P : Finset T) : P ∈ F ↔ P ⊆ V ∧ ¬ Fits C P := by
    simp only [F,Finset.mem_filter,Finset.mem_powerset]
  obtain ⟨B,hB,minimal⟩ := F.exists_min_image Finset.card
    ⟨V,(mem V).mpr ⟨Finset.Subset.refl _,v⟩⟩
  obtain ⟨sub,bad⟩ := (mem B).mp hB
  refine ⟨B,Set.Subset.trans (Finset.coe_subset.mpr sub) s,?_⟩
  intro P hp
  constructor
  · exact fun ok e => bad (e ▸ ok)
  · intro ne
    by_contra fail
    have small := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hp,ne⟩)
    exact (not_le_of_gt small) (minimal P ((mem _).mpr ⟨hp.trans sub,fail⟩))

/-- Literal well-founded recursion, including the limit-stage prefix. -/
def selected (C : Set (Set T)) (π : Visit T) : T → Prop :=
  π.wf.fix (C := fun _ => Prop) fun t f =>
    Fits C (insert t {s | ∃ h : π.lt s t, f s h})

def select (C : Set (Set T)) (π : Visit T) : Set T := {t | selected C π t}

theorem select_run (C : Set (Set T)) (π : Visit T) : Run C π (select C π) := by
  intro t
  change selected C π t ↔ Fits C (insert t (π.prior (select C π) t))
  unfold select selected
  rw [WellFounded.fix_eq]
  simp only [exists_prop]
  rfl

theorem Run.unique (h : Run C π D) (k : Run C π E) : D = E := by
  ext t
  induction t using π.wf.induction with
  | h t ih =>
    have eq : π.prior D t = π.prior E t := by
      ext s
      exact and_congr_right (ih s)
    rw [h t,k t,eq]

theorem Run.first (r : Run C π D) (a : π.Initial S) (f : Fits C S) : S ⊆ D := by
  intro t ht
  exact (r t).mpr (f.restrict (Set.insert_subset ht (fun _ h => a h.1 ht)))

theorem Run.feasible (r : Run C π D) (fc : FiniteCharacter C) (ne : C.Nonempty) :
    Fits C D := by
  let _ := π.order
  apply fc
  intro V sub
  rcases V.eq_empty_or_nonempty with empty|nonempty
  · obtain ⟨c,hc⟩ := ne
    exact ⟨c,hc,by simp [empty]⟩
  obtain ⟨x,xv,hx⟩ := V.exists_max_image id nonempty
  apply ((r x).mp (sub xv)).restrict
  intro y hy
  rcases (show y ≤ x from hx y hy).eq_or_lt with e|l
  · exact .inl e
  · exact .inr ⟨l,sub hy⟩

theorem Run.maximal (r : Run C π D) (f : Fits C D) : MaximalMember C D := by
  have top (E) (e : E ∈ C) (sub : D ⊆ E) : E = D := by
    apply Set.Subset.antisymm _ sub
    intro t ht
    exact (r t).mpr ⟨E,e,Set.insert_subset ht (fun _ h => sub h.2)⟩
  obtain ⟨E,e,sub⟩ := f
  exact ⟨top E e sub ▸ e,top⟩

theorem unified_selection (fc : FiniteCharacter C) (ne : C.Nonempty) :
    Set.range (select C) = {D | MaximalMember C D} ∧
    (∀ E ∈ C, ∀ π : Visit T, π.Initial E → E ⊆ select C π) := by
  have maximal (π) := (select_run C π).maximal ((select_run C π).feasible fc ne)
  have first (E) (e : E ∈ C) (π : Visit T) (a : π.Initial E) :=
    (select_run C π).first a ⟨E,e,Set.Subset.rfl⟩
  refine ⟨Set.ext fun D => ⟨?_,?_⟩,first⟩
  · rintro ⟨π,rfl⟩
    exact maximal π
  · intro d
    obtain ⟨π,h⟩ := Visit.putFirst D
    exact ⟨π,d.2 _ (maximal π).1 (first D d.1 π h)⟩

/-- Every rejection has a finite, inclusion-minimal obstruction, possibly a singleton. -/
theorem Run.rejection (r : Run C π D) (fc : FiniteCharacter C) (f : Fits C D)
    (reject : t ∉ D) :
    ∃ B : Finset T, t ∈ B ∧ (↑B : Set T) \ {t} ⊆ π.prior D t ∧ Boundary C B := by
  obtain ⟨B,sub,b⟩ := fc.obstruction (mt (r t).mpr reject)
  rcases Set.subset_insert_iff.mp sub with small|⟨mem,rest⟩
  · exact (b.bad (f.restrict (fun _ h => (small h).2))).elim
  exact ⟨B,mem,rest,b⟩

theorem Run.divergence (r : Run C π D) (fc : FiniteCharacter C) (f : Fits C D) (t : T) :
    Fits C {t} ∧ t ∉ D ↔ ∃ B : Finset T, t ∈ B ∧ 2 ≤ B.card ∧
      (↑B : Set T) \ {t} ⊆ π.prior D t ∧ Boundary C B := by
  constructor
  · rintro ⟨yes,no⟩
    obtain ⟨B,mem,sub,b⟩ := r.rejection fc f no
    refine ⟨B,mem,?_,sub,b⟩
    by_contra! small
    exact b.bad (yes.restrict (fun i hi => Finset.card_le_one.mp (by omega) i hi t mem))
  · rintro ⟨B,mem,n,sub,b⟩
    refine ⟨b.single n mem,fun yes => b.bad ?_⟩
    exact ((r t).mp yes).restrict (Set.subset_insert_iff.mpr (.inr ⟨mem,sub⟩))

theorem Run.last (r : Run C π D) (b : Boundary C B) (n : 2 ≤ B.card) (mem : t ∈ B)
    (order : ∀ s, π.lt s t ↔ s ∈ (↑B : Set T) \ {t}) :
    Fits C {t} ∧ t ∉ D := by
  let S := (↑B : Set T) \ {t}
  have a : π.Initial S := fun _ _ h hs => (order _).mp (Visit.trans h ((order _).mpr hs))
  have f : Fits C S := by
    have e := (b (B.erase t) (Finset.erase_subset _ _)).mpr (by
      intro e
      exact Finset.notMem_erase t B (e.symm ▸ mem))
    simpa [S] using e
  have sub := r.first a f
  refine ⟨b.single n mem,fun yes => b.bad (((r t).mp yes).restrict ?_)⟩
  exact Set.subset_insert_iff.mpr (.inr ⟨mem, fun _ h => ⟨(order _).mpr h,sub h⟩⟩)

end TTG
