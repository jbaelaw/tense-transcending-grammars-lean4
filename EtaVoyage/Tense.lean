import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Lattice

/-!
# 시초문: 전 시제 의미

An original assignment is a finite Boolean vector. A tense fixes some coordinates.
The boundary and splitting laws characterize the entire family of observations.
All context intersections below retain the same original assignment.
-/

namespace EtaVoyage

abbrev Assignment (n : ℕ) := Fin n → Bool
abbrev Formula (n : ℕ) := Assignment n → Bool
abbrev Tense (n : ℕ) := Fin n → Option Bool

namespace Tense

variable {n : ℕ}

/-- The tense with no fixed coordinates. -/
def empty : Tense n := fun _ => none

/-- A complete assignment treated as a tense. -/
def complete (a : Assignment n) : Tense n := fun i => some (a i)

/-- The tense obtained by assigning the indicated coordinate. -/
def refine (u : Tense n) (i : Fin n) (b : Bool) : Tense n :=
  fun j => if j = i then some b else u j

/-- A complete assignment extends the tense if it keeps every fixed coordinate. -/
def Extends (u : Tense n) (a : Assignment n) : Prop :=
  ∀ i b, u i = some b → a i = b

instance (u : Tense n) (a : Assignment n) : Decidable (Extends u a) := by
  unfold Extends
  infer_instance

def context (u : Tense n) : Set (Assignment n) := {a | Extends u a}

theorem extends_empty (a : Assignment n) : Extends empty a := by
  simp [Extends, empty]

theorem extends_complete_iff (a d : Assignment n) : Extends (complete a) d ↔ d = a := by
  constructor
  · intro h
    funext i
    exact h i (a i) rfl
  · rintro rfl
    simp [Extends, complete]

theorem extends_refine_iff {u : Tense n} {a : Assignment n} {i : Fin n} {b : Bool}
    (hi : u i = none) : Extends (refine u i b) a ↔ Extends u a ∧ a i = b := by
  constructor
  · intro h
    refine ⟨?_, h i b (by simp [refine])⟩
    intro j c hj
    by_cases hji : j = i
    · subst j
      simp [hi] at hj
    · exact h j c (by simpa [refine, hji] using hj)
  · rintro ⟨hu, hb⟩ j c hj
    by_cases hji : j = i
    · subst j
      have hbc : b = c := by simpa [refine] using hj
      exact hb.trans hbc
    · exact hu j c (by simpa [refine, hji] using hj)

theorem context_split {u : Tense n} {i : Fin n} (hi : u i = none) :
    context u = context (refine u i false) ∪ context (refine u i true) := by
  ext a
  change Extends u a ↔ Extends (refine u i false) a ∨ Extends (refine u i true) a
  rw [extends_refine_iff hi, extends_refine_iff hi]
  cases a i <;> simp

theorem context_split_disjoint {u : Tense n} {i : Fin n} (hi : u i = none) :
    Disjoint (context (refine u i false)) (context (refine u i true)) := by
  rw [Set.disjoint_left]
  intro a hf ht
  exact Bool.false_ne_true
    (((extends_refine_iff hi).mp hf).2.symm.trans ((extends_refine_iff hi).mp ht).2)

/-- The remaining coordinates of a tense. -/
def holes (u : Tense n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => u i = none)

theorem holes_refine (u : Tense n) (i : Fin n) (b : Bool) :
    holes (refine u i b) = (holes u).erase i := by
  ext j
  simp only [holes, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hji : j = i <;> simp [refine, hji]

theorem exists_complete_of_holes_empty {u : Tense n} (h : holes u = ∅) :
    ∃ a : Assignment n, u = complete a := by
  refine ⟨fun i => (u i).getD false, ?_⟩
  funext i
  cases hui : u i with
  | none =>
      have hm : i ∈ holes u := by simp [holes, hui]
      rw [h] at hm
      simp at hm
  | some b => simp [complete, hui]

/-- Two tenses are compatible exactly when they do not disagree on a fixed address. -/
def Compatible (u v : Tense n) : Prop :=
  ∀ i b c, u i = some b → v i = some c → b = c

instance (u v : Tense n) : Decidable (Compatible u v) := by
  unfold Compatible
  infer_instance

/-- Keep the first record's fixed values and fill its gaps with the second record. -/
def overlay (u v : Tense n) : Tense n :=
  fun i => match u i with
    | none => v i
    | some b => some b

/-- The join of two tenses, with a separate case for incompatible records. -/
def merge (u v : Tense n) : Option (Tense n) :=
  if Compatible u v then some (overlay u v) else none

theorem extends_overlay_iff {u v : Tense n} {a : Assignment n} (h : Compatible u v) :
    Extends (overlay u v) a ↔ Extends u a ∧ Extends v a := by
  constructor
  · intro ha
    refine ⟨?_, ?_⟩
    · intro i b hui
      exact ha i b (by simp [overlay, hui])
    · intro i b hvi
      cases hui : u i with
      | none => exact ha i b (by simp [overlay, hui, hvi])
      | some c =>
        have hcb : c = b := h i c b hui hvi
        exact ha i b (by simp [overlay, hui, hcb])
  · rintro ⟨hu, hv⟩ i b hov
    cases hui : u i with
    | none => exact hv i b (by simpa [overlay, hui] using hov)
    | some c =>
      have hcb : c = b := by simpa [overlay, hui] using hov
      exact hu i b (hui.trans (congrArg some hcb))

theorem context_merge {u v w : Tense n} (h : merge u v = some w) :
    context w = context u ∩ context v := by
  by_cases hc : Compatible u v
  · have hw : overlay u v = w := by simpa [merge, hc] using h
    rw [← hw]
    ext a
    exact extends_overlay_iff hc
  · simp [merge, hc] at h

theorem context_inter_eq_empty_of_merge_eq_none {u v : Tense n} (h : merge u v = none) :
    context u ∩ context v = ∅ := by
  by_cases hc : Compatible u v
  · simp [merge, hc] at h
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨hu, hv⟩
    apply hc
    intro i b c hui hvi
    exact (hu i b hui).symm.trans (hv i c hvi)

/-- Merge a finite list of tenses, retaining the original fixed coordinates. -/
def mergeMany : List (Tense n) → Option (Tense n)
  | [] => some empty
  | u :: us => (mergeMany us).bind (merge u)

/-- A failed merge has no witnesses; a successful merge uses its original completions. -/
def mergedContext : Option (Tense n) → Set (Assignment n)
  | none => ∅
  | some u => context u

theorem mergedContext_merge (u v : Tense n) :
    mergedContext (merge u v) = context u ∩ context v := by
  cases h : merge u v with
  | none =>
      exact (context_inter_eq_empty_of_merge_eq_none h).symm
  | some w =>
      exact context_merge h

theorem mergedContext_mergeMany (us : List (Tense n)) :
    mergedContext (mergeMany us) = {a | ∀ u ∈ us, Extends u a} := by
  induction us with
  | nil =>
      ext a
      simp [mergedContext, mergeMany, context, extends_empty]
  | cons u us ih =>
      have he : mergedContext (mergeMany (u :: us)) =
          context u ∩ mergedContext (mergeMany us) := by
        cases h : mergeMany us with
        | none => simp [mergeMany, h, mergedContext]
        | some v => simpa [mergeMany, h, mergedContext] using mergedContext_merge u v
      rw [he, ih]
      ext a
      simp [context]

end Tense

variable {n : ℕ}

/-- The original witnesses shared by the formula and a context. -/
def witnesses (F : Formula n) (c : Set (Assignment n)) : Set (Assignment n) :=
  {a | F a = true ∧ a ∈ c}

theorem witnesses_inter (F : Formula n) (c d : Set (Assignment n)) :
    witnesses F (c ∩ d) = witnesses F c ∩ witnesses F d := by
  ext a
  simp only [witnesses, Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

theorem witnesses_union (F : Formula n) (c d : Set (Assignment n)) :
    witnesses F (c ∪ d) = witnesses F c ∪ witnesses F d := by
  ext a
  simp only [witnesses, Set.mem_ofPred_eq, Set.mem_union]
  tauto

/-- The all-tense observation from the canonical endpoint and split laws. -/
def viable (F : Formula n) (u : Tense n) : Prop :=
  (witnesses F (Tense.context u)).Nonempty

theorem viable_iff (F : Formula n) (u : Tense n) :
    viable F u ↔ ∃ a, F a = true ∧ Tense.Extends u a := Iff.rfl

theorem viable_endpoint (F : Formula n) (a : Assignment n) :
    viable F (Tense.complete a) ↔ F a = true := by
  rw [viable_iff]
  simp [Tense.extends_complete_iff]

theorem viable_split (F : Formula n) {u : Tense n} {i : Fin n} (hi : u i = none) :
    viable F u ↔ viable F (Tense.refine u i false) ∨ viable F (Tense.refine u i true) := by
  unfold viable
  rw [Tense.context_split hi, witnesses_union, Set.union_nonempty]

theorem viable_empty (F : Formula n) :
    viable F Tense.empty ↔ ∃ a, F a = true := by
  simp [viable_iff, Tense.extends_empty]

/-- An executable all-tense truth function obtained by finite enumeration. -/
def viableBool (F : Formula n) (u : Tense n) : Bool :=
  decide ((Finset.univ.filter (fun a => F a = true ∧ Tense.Extends u a)).Nonempty)

theorem viableBool_eq_true (F : Formula n) (u : Tense n) :
    viableBool F u = true ↔ viable F u := by
  simp [viableBool, Finset.filter_nonempty_iff, viable_iff]

/-- Compatible contexts share exactly the witnesses of their merged tense. -/
theorem witnesses_merge (F : Formula n) {u v w : Tense n} (h : Tense.merge u v = some w) :
    witnesses F (Tense.context u ∩ Tense.context v) = witnesses F (Tense.context w) := by
  rw [Tense.context_merge h]

/-- Incompatible contexts admit no common witness for any formula. -/
theorem witnesses_merge_none (F : Formula n) {u v : Tense n} (h : Tense.merge u v = none) :
    witnesses F (Tense.context u ∩ Tense.context v) = ∅ := by
  rw [Tense.context_inter_eq_empty_of_merge_eq_none h]
  ext a
  simp [witnesses]

/-- A candidate semantics satisfies the two laws of the original 시초문 definition. -/
structure TenseLaws (F : Formula n) (V : Tense n → Prop) : Prop where
  endpoint : ∀ a, V (Tense.complete a) ↔ F a = true
  split : ∀ u i, u i = none →
    (V u ↔ V (Tense.refine u i false) ∨ V (Tense.refine u i true))

theorem viable_laws (F : Formula n) : TenseLaws F (viable F) :=
  ⟨viable_endpoint F, fun _ _ => viable_split F⟩

/-- The original endpoint and split laws uniquely determine the semantics. -/
theorem TenseLaws.eq_viable {F : Formula n} {V : Tense n → Prop} (laws : TenseLaws F V) :
    V = viable F := by
  funext u
  apply propext
  induction hm : (Tense.holes u).card using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    by_cases he : Tense.holes u = ∅
    · obtain ⟨a, rfl⟩ := Tense.exists_complete_of_holes_empty he
      exact (laws.endpoint a).trans (viable_endpoint F a).symm
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hui : u i = none := by simpa [Tense.holes] using hi
      have hlt (b : Bool) : (Tense.holes (Tense.refine u i b)).card < m := by
        rw [← hm, Tense.holes_refine]
        exact Finset.card_erase_lt_of_mem hi
      rw [laws.split u i hui, viable_split F hui]
      exact or_congr (ih _ (hlt false) _ rfl) (ih _ (hlt true) _ rfl)

theorem tense_laws_iff (F : Formula n) (V : Tense n → Prop) :
    TenseLaws F V ↔ V = viable F :=
  ⟨TenseLaws.eq_viable, fun h => h ▸ viable_laws F⟩

/-- One shared set of original witnesses for a family of contexts. -/
def jointWitnesses {ι : Type*} (F : Formula n) (cs : ι → Set (Assignment n)) :
    Set (Assignment n) := witnesses F (⋂ i, cs i)

/-- The truth of the joint return in these contexts. -/
def joint {ι : Type*} (F : Formula n) (cs : ι → Set (Assignment n)) : Prop :=
  (jointWitnesses F cs).Nonempty

theorem mem_jointWitnesses {ι : Type*} (F : Formula n) (cs : ι → Set (Assignment n))
    (a : Assignment n) : a ∈ jointWitnesses F cs ↔ F a = true ∧ ∀ i, a ∈ cs i := by
  simp [jointWitnesses, witnesses]

theorem joint_iff {ι : Type*} (F : Formula n) (cs : ι → Set (Assignment n)) :
    joint F cs ↔ ∃ a, F a = true ∧ ∀ i, a ∈ cs i := by
  simp [joint, Set.Nonempty, mem_jointWitnesses]

theorem jointWitnesses_restrict {ι : Type*} (F : Formula n) (cs : ι → Set (Assignment n))
    (d : Set (Assignment n)) :
    jointWitnesses F cs ∩ d = witnesses F (d ∩ ⋂ i, cs i) := by
  ext a
  simp only [Set.mem_inter_iff, mem_jointWitnesses, witnesses, Set.mem_ofPred_eq, Set.mem_iInter]
  tauto

/-- The list merge changes the tense representation but retains every original joint witness. -/
theorem witnesses_mergeMany (F : Formula n) (us : List (Tense n)) :
    witnesses F (Tense.mergedContext (Tense.mergeMany us)) =
      {a | F a = true ∧ ∀ u ∈ us, Tense.Extends u a} := by
  ext a
  simp [witnesses, Tense.mergedContext_mergeMany]

/-- A discrepancy between two formulas is observable by a complete pin. -/
theorem same_all_observations_iff (F G : Formula n) :
    (∀ u, viable F u ↔ viable G u) ↔ F = G := by
  constructor
  · intro h
    funext a
    have htruth := h (Tense.complete a)
    rw [viable_endpoint, viable_endpoint] at htruth
    cases hF : F a <;> cases hG : G a <;> simp_all
  · rintro rfl _
    exact Iff.rfl

namespace CNF

/-- Each literal records its coordinate and the Boolean value it requires. -/
abbrev Literal (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := List (Literal n)
abbrev Syntax (n : ℕ) := List (Clause n)

/-- Evaluate the original clause on the same assignment for every literal. -/
def evalClause (a : Assignment n) (c : Clause n) : Bool :=
  c.any (fun l => a l.1 == l.2)

/-- Evaluate a conjunctive normal form on an original assignment. -/
def eval (f : Syntax n) : Formula n :=
  fun a => f.all (evalClause a)

theorem evalClause_eq_true (a : Assignment n) (c : Clause n) :
    evalClause a c = true ↔ ∃ l ∈ c, a l.1 = l.2 := by
  simp [evalClause, List.any_eq_true]

theorem eval_eq_true (f : Syntax n) (a : Assignment n) :
    eval f a = true ↔ ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2 := by
  simp [eval, List.all_eq_true, evalClause_eq_true]

theorem viable_eval (f : Syntax n) (u : Tense n) :
    viable (eval f) u ↔
      ∃ a : Assignment n, (∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2) ∧ Tense.Extends u a := by
  simp only [viable_iff, eval_eq_true]

end CNF

end EtaVoyage
