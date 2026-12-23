import Note.Nine
import TTG.Gap
import TTG.Simultaneous
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.DirectSum.Finsupp

/-! # Problem 5 of the TTG research note, label prob:formalization

Independent formalization entry point. This module uses Note.Net and Note.X
throughout the complexity statements, and retains every row and column
index and the direction of quantification from the note.
-/

/-! Problem 5, Chapter 8. The chain models use signed deletion bases,
including the empty face in degree -1 for a singleton. -/
noncomputable section
open scoped Classical
open TTG.Top TTG.Boolean EtaVoyage EtaVoyage.Tense Finset
namespace Note.ProblemFive

variable {I : Type*} [DecidableEq I] {J : Finset I → Prop} {B : Finset I}

/-- The manuscript tests one deletion at a time. -/
def minimalZero (J : Finset I → Prop) (B : Finset I) :=
  ¬ J B ∧ ∀ e ∈ B, J (B.erase e)

theorem minimal_iff (d : Down J) : minimalZero J B ↔ Missing J B := by
  constructor
  · rintro ⟨bad,one⟩
    refine ⟨bad,fun S hs => ?_⟩
    obtain ⟨i,hi,ho⟩ := Finset.exists_of_ssubset hs
    exact d (Finset.subset_erase.mpr ⟨hs.1,ho⟩) (one i hi)
  · exact fun h => ⟨h.1,fun _ hi => h.2 _ (Finset.erase_ssubset hi)⟩

def mobius (J : Finset I → Prop) (B R : Finset I) : ℤ :=
  ∑ T ∈ (B \ R).powerset, (-1 : ℤ)^T.card * TTG.Top.val J (R ∪ T)

theorem coefficient_eq {R : Finset I} (h : R ⊆ B) :
    mobius J B R = coeff J B R := by
  rw [link_euler J h]
  unfold mobius reducedEuler link
  rw [neg_neg, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases e : J (R ∪ T) <;> simp [TTG.Top.val,e]

def UnitLaw (J : Finset I → Prop) (B : Finset I) : Prop :=
  (zeta B).det = 1 ∧
  H J B = zeta B * Matrix.diagonal (fun R : Face B => mobius J B R.val) * (zeta B).transpose ∧
  (H J B).det = (∏ R ∈ proper B, mobius J B R) ∧
  (∀ R ⊆ B, mobius J B R = if J R then -reducedEuler (link J B R) else 0) ∧
  (|(H J B).det| = 1 ↔ minimalZero J B) ∧
  (H J B).det = if minimalZero J B then (if B.card = 1 then 1 else -1) else 0

theorem unit (d : Down J) (ne : B.Nonempty) : UnitLaw J B := by
  have h : (fun R : Face B => mobius J B R.val) = fun R => coeff J B R.val :=
    funext fun R => coefficient_eq (strict R).1
  refine ⟨det_zeta B,?_,?_,?_,(unit_iff d ne).trans (minimal_iff d).symm,?_⟩
  · rw [h]; exact factor J B
  · rw [product_formula]
    exact Finset.prod_congr rfl (fun R hr => (coefficient_eq (strict (B:=B) ⟨R,hr⟩).1).symm)
  · intro R hr
    rw [coefficient_eq hr]
    split
    · exact link_euler J hr
    · exact off_complex d ‹¬ J R›
  · simpa only [minimal_iff d] using unit_det d ne

/-- Reduction is induced by reducing the coefficient of the oriented
top simplex. It is defined on every class, not just on the generator. -/
def reduceCoeff (N : ℕ) : Relative ℤ J B →+ Relative (ZMod N) J B where
  toFun a := by
    refine ⟨⟨(a.val.val : ZMod N),fun h => ?_⟩,?_⟩
    · rw [a.val.property h,Int.cast_zero]
    · apply LinearMap.mem_ker.mpr
      funext i
      have h : a.val.val = 0 := congrFun (LinearMap.mem_ker.mp a.property) i
      change (a.val.val : ZMod N) = 0
      rw [h,Int.cast_zero]
  map_zero' := Subtype.ext (Subtype.ext (Int.cast_zero))
  map_add' x y := Subtype.ext (Subtype.ext (Int.cast_add x.val.val y.val.val))

def HomologyLaw (J : Finset I → Prop) (B : Finset I) (d : Down J) : Prop :=
  Nonempty (Relative ℤ J B ≃ₗ[ℤ] Reduced ℤ B d) ∧
  (minimalZero J B →
    Nonempty (Relative ℤ J B ≃ₗ[ℤ] ℤ) ∧ Nonempty (Reduced ℤ B d ≃ₗ[ℤ] ℤ) ∧
    ∃ z : Relative ℤ J B, z.val.val = 1 ∧
      ∀ p q : ℕ, Nat.Prime p → 0 < q → reduceCoeff (p^q) z ≠ 0) ∧
  (¬minimalZero J B → Subsingleton (Relative ℤ J B) ∧ Subsingleton (Reduced ℤ B d)) ∧
  |(H J B).det| = (Module.finrank ℤ (Relative ℤ J B) : ℤ) ∧
  ∀ (n : ℤ) (x : Relative ℤ J B), n ≠ 0 → n • x = 0 → x = 0

theorem homology (d : Down J) (ne : B.Nonempty) : HomologyLaw J B d := by
  let e := relative_reduced ℤ d ne
  refine ⟨⟨e⟩,?_,?_,rank_det d ne,?_⟩
  · intro h
    let g := generator ℤ ((minimal_iff d).mp h)
    let z := g.symm 1
    have z1 : z.val.val = 1 := g.apply_symm_apply 1
    refine ⟨⟨g⟩,⟨e.symm.trans g⟩,z,z1,?_⟩
    intro p q hp hq
    have hn : 1 < p^q := one_lt_pow₀ hp.one_lt hq.ne'
    let _ : Fact (1 < p^q) := ⟨hn⟩
    intro hz
    have b : (z.val.val : ZMod (p^q)) = 0 :=
      congrArg (fun a : Relative (ZMod (p^q)) J B => a.val.val) hz
    rw [z1,Int.cast_one] at b
    exact one_ne_zero b
  · intro h
    have sub := nonmissing d ℤ (mt (minimal_iff d).mpr h)
    exact ⟨sub, ⟨fun a b => e.symm.injective (sub.allEq _ _)⟩⟩
  · intro n x hn hx
    have k : n * x.val.val = 0 :=
      congrArg (fun a : Relative ℤ J B => a.val.val) hx
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp k).resolve_left hn))

abbrev Components (J : Finset I → Prop) (D : Finset I) (B : ↥(D.powerset.erase ∅)) :=
  ↥(Relative ℤ J B.val)

abbrev Errors (J : Finset I → Prop) (D : Finset I) :=
  DirectSum (↥(D.powerset.erase ∅)) (Components J D)

theorem direct_sum {D : Finset I} :
    Nontrivial (Errors J D) ↔ Nontrivial (ObstructionGroup J D) := by
  let e := DirectSum.linearEquivFunOnFintype ℤ _ (Components J D)
  exact ⟨fun h => @Equiv.nontrivial _ _ e.toEquiv.symm h,
         fun h => @Equiv.nontrivial _ _ e.toEquiv h⟩

variable {n : ℕ}
def CompatibleLiterals (u : Tense n) (B : Finset (Fin n × Bool)) : Prop :=
  B.Nonempty ∧ (∀ l ∈ B, u l.1 = none) ∧
    ∀ l ∈ B, ∀ k ∈ B, l.1 = k.1 → l.2 = k.2

theorem literal_set (u : Tense n) (z : Assignment n) {B : Finset (Fin n × Bool)}
    (h : B.Nonempty) (s : B ⊆ literals u z) : CompatibleLiterals u B := by
  refine ⟨h,?_,?_⟩
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (s hl)
    exact (Finset.mem_filter.mp hi).2
  · intro l hl k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (s hl)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (s hk)
    exact congrArg z

/-- The equality has no extra hypothesis that u has a nonempty literal set. -/
theorem error_identity (F : Formula n) (u : Tense n) (ok : viable F u) :
    ∀ z : Assignment n, Extends u z →
      (Truth F u).toNat - (F z).toNat =
        if Nontrivial (Errors (joint F u) (literals u z)) then 1 else 0 := by
  intro z ext
  have verdict := (return_error F u ok z ext).1
  rw [←direct_sum] at verdict
  have yes : Truth F u = true := (viableBool_eq_true _ _).mpr ok
  rw [yes] at verdict ⊢
  cases h : F z <;> simp [←verdict,h]

theorem topology (F : Formula n) (u : Tense n) (ok : viable F u) :
    (∀ B : Finset (Fin n × Bool), CompatibleLiterals u B →
      UnitLaw (joint F u) B ∧ HomologyLaw (joint F u) B (joint_down F u)) ∧
    ∀ z : Assignment n, Extends u z →
      (Truth F u).toNat - (F z).toNat =
        if Nontrivial (Errors (joint F u) (literals u z)) then 1 else 0 :=
  ⟨fun _ ad => ⟨unit (joint_down F u) ad.1, homology (joint_down F u) ad.1⟩,
    error_identity F u ok⟩
end Note.ProblemFive
end

/-! Chapter 9 on precisely the circuit domain and the binary query of Note.Nine.
There is no extra input field. The product tests a grammar against its own
return point. Validity of the net is part of the domain. -/
noncomputable section
open scoped Classical
open TTG.Boolean EtaVoyage
namespace Note.ProblemFive

abbrev Circuit := {c : Net // c.Valid}

def testFactor (r : Word → Bool) (c : Circuit) (u : Tense c.val.n) : ℤ :=
  let v := reads r c.val
  1 - |((v u).toNat : ℤ) - ((returned c.val.value (act v) u).toNat : ℤ)|

def V (c : Circuit) (g : TTG.Grammar) : ℤ := ∏ u, testFactor g.run c u
def passSet (g : TTG.Grammar) := {c : Circuit | V c g = 1}

theorem test_spec (c : Circuit) (g : TTG.Grammar) :
    V c g = 1 ↔ reads g.run c.val = Truth c.val.value := by
  let r := reads g.run c.val
  have h (u : Tense c.val.n) :
      testFactor g.run c u = if r u = returned c.val.value (act r) u then 1 else 0 := by
    change 1 - |((r u).toNat:ℤ) - ((returned c.val.value (act r) u).toNat:ℤ)| = _
    cases r u <;> cases returned c.val.value (act r) u <;> decide
  rw [←(semantic_unique c.val.value r).2]
  constructor
  · intro pass
    funext u
    by_contra e
    have z : V c g = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u) ((h u).trans (ite_eq_right e))
    exact zero_ne_one (z.symm.trans pass)
  · intro e
    apply Finset.prod_eq_one
    intro u _
    exact (h u).trans (ite_eq_left (congrFun e u))

theorem test_bit (c : Circuit) (g : TTG.Grammar) : V c g = 0 ∨ V c g = 1 := by
  by_cases h : V c g = 1
  · exact Or.inr h
  · have e := mt (test_spec c g).mpr h
    have z := mt (semantic_unique c.val.value (reads g.run c.val)).2.mp e
    obtain ⟨u,ne⟩ := Function.ne_iff.mp z
    left
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    generalize heq : reads g.run c.val = r at ne
    unfold testFactor
    rw [heq]
    change (1:ℤ) - |((r u).toNat:ℤ) - ((returned c.val.value (act r) u).toNat:ℤ)| = 0
    cases a : r u <;> cases b : returned c.val.value (act r) u <;> simp_all

theorem passes (c : Circuit) (g : TTG.Grammar) :
    c ∈ passSet g ↔ ∀ u, g.run (query c.val u) = total (query c.val u) := by
  change V c g = 1 ↔ _
  rw [test_spec,funext_iff]
  exact forall_congr' fun u => by rw [query,total_exact c.property];rfl

/-- A change on finitely many raw words. No uniform truth evaluator
is assumed. Only the already proved single-word grammar lemma is used. -/
theorem finite_agreement (g : TTG.Grammar) (s : Finset Word) :
    ∃ k : TTG.Grammar, ∀ x, k.run x = if x ∈ s then total x else g.run x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g,by simp⟩
  | insert x s _ ih =>
    obtain ⟨w,h⟩ := ih
    obtain ⟨k,e⟩ := TTG.patch w x (total x)
    refine ⟨k,fun y => ?_⟩
    rw [e,h]
    by_cases hy : y=x
    · subst y;simp
    · simp [hy]

theorem enlarge (g : TTG.Grammar) (s : Finset Circuit) :
    ∃ h : TTG.Grammar, passSet g ∪ (s : Set Circuit) ⊆ passSet h := by
  let words (c : Circuit) := Finset.univ.image (query c.val)
  obtain ⟨k,e⟩ := finite_agreement g (s.biUnion words)
  refine ⟨k,fun c hc => (passes c k).mpr (fun u => ?_)⟩
  rw [e]
  split
  · rfl
  next h =>
    rcases hc with old|new
    · exact (passes c g).mp old u
    · exact (h (Finset.mem_biUnion.mpr ⟨c,new,Finset.mem_image.mpr
        ⟨u,Finset.mem_univ _,rfl⟩⟩)).elim

/-- The guard on malformed words is essential for the exact raw-word
definition of X used in the manuscript edition. -/
theorem universal : Note.X ↔ ∃ g : TTG.Grammar, ∀ c, c ∈ passSet g := by
  constructor
  · rintro ⟨g,_,fixed⟩
    exact ⟨g,fun c => (test_spec c g).mpr ((exact_fixed _).mpr fixed c.val c.property)⟩
  · rintro ⟨g,all⟩
    have eq : total = fun x => if Valid x then g.run x else false := by
      funext x
      by_cases v : Valid x
      · rw [ite_eq_left v]
        obtain ⟨⟨c,u⟩,ok,rfl⟩ := (valid_iff _).mp v
        exact ((passes ⟨c,ok⟩ g).mp (all _) u).symm
      · rw [ite_eq_right v,clean_total _ v]
    apply semantic.mp
    apply direct.mp
    unfold Decide
    rw [eq]
    let a := raw (id : Word → Word)
    exact (Bit.ite a.valid (a.call g.fast) (.const false)).tm

theorem pass_maximality :
    Note.X ↔ ∃ D : Set Circuit, TTG.MaximalMember (Set.range passSet) D := by
  rw [universal]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨_,⟨g,rfl⟩,fun E _ sub => Set.Subset.antisymm (fun p _ => h p) sub⟩
  · rintro ⟨_,⟨g,rfl⟩,maximal⟩
    refine ⟨g,fun c => ?_⟩
    obtain ⟨h,sub⟩ := enlarge g {c}
    rw [←maximal _ ⟨h,rfl⟩ (fun _ e => sub (.inl e))]
    exact sub (.inr (Finset.mem_singleton_self _))

end Note.ProblemFive
end

/-! All columns of the matrix are retained. The zero-based column b in Lean
is the positive bound b+1 in the research note. -/
noncomputable section
open scoped Classical
namespace Note.ProblemFive

structure Listing where
  circuits : ℕ → Circuit
  grammars : ℕ → TTG.Grammar
  coversC : Function.Surjective circuits
  coversG : Function.Surjective grammars

theorem listing_exists : Nonempty Listing := by
  let _ : Countable Circuit := Function.Injective.countable (f:=fun c : Circuit => c.val.code)
    (by
      intro c d h
      exact Subtype.ext ((raw_code c.property).symm.trans
        ((congrArg Net.parse h).trans (raw_code d.property))))
  let _ : Nonempty Circuit := ⟨⟨⟨1,0,Fin.elim0,0⟩,by simp [Net.Valid]⟩⟩
  let _ : Nonempty TTG.Grammar := ⟨TTG.reject⟩
  obtain ⟨c,h⟩ := exists_surjective_nat Circuit
  obtain ⟨g,k⟩ := exists_surjective_nat TTG.Grammar
  exact ⟨⟨c,g,h,k⟩⟩

namespace Listing
variable (L : Listing)
def D (n : ℕ) : Finset Circuit := (Finset.range n).image L.circuits
def accepts (n j : ℕ) := ∀ i < n, L.circuits i ∈ passSet (L.grammars j)
def cumulative (n b : ℕ) := ∃ j < b, L.accepts n j

theorem product_test (n j : ℕ) :
    L.accepts n j ↔ (∏ c ∈ L.D n, V c (L.grammars j)) = 1 := by
  constructor
  · intro h
    apply Finset.prod_eq_one
    intro c hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    exact h i (Finset.mem_range.mp hi)
  · intro h i hi
    rcases test_bit (L.circuits i) (L.grammars j) with z|e
    · have a : L.circuits i ∈ L.D n :=
        Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
      have v : (∏ c ∈ L.D n, V c (L.grammars j)) = 0 := Finset.prod_eq_zero a z
      exact (zero_ne_one (v.symm.trans h)).elim
    · exact e

theorem finite (n : ℕ) : ∃ j, L.accepts n j := by
  obtain ⟨g,h⟩ := enlarge TTG.reject (L.D n)
  obtain ⟨j,rfl⟩ := L.coversG g
  exact ⟨j,fun i hi => h (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩))⟩

def first (n : ℕ) := Nat.find (L.finite n)
def m (n : ℕ) := L.first n + 1
def M (n b : ℕ) : ℕ := if L.cumulative n b then 1 else 0
def δ (n : ℕ) := 1 - L.M (n+1) (L.m n)

theorem feasible (n : ℕ) : L.accepts n (L.first n) := Nat.find_spec (L.finite n)
theorem cut (n b : ℕ) : L.cumulative n b ↔ L.m n ≤ b := by
  constructor
  · rintro ⟨j,hj,h⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.find_min' (L.finite n) h) hj)
  · intro h
    exact ⟨_,h,L.feasible n⟩

theorem min_spec (n : ℕ) : IsLeast {b : ℕ | 1 ≤ b ∧ L.M n b = 1} (L.m n) := by
  refine ⟨⟨Nat.succ_pos _,by simp [M,cut]⟩,?_⟩
  intro b hb
  exact (L.cut n b).mp (by simpa [M] using hb.2)

theorem initial : L.m 0 = 1 := by
  have e : L.cumulative 0 1 := ⟨0,by decide,by simp [accepts]⟩
  exact le_antisymm ((L.cut _ _).mp e) (Nat.succ_pos _)

theorem mono : Monotone L.first := by
  intro n k h
  exact Nat.find_min' (L.finite n) (fun i hi => L.feasible k i (hi.trans_le h))

theorem jump (n : ℕ) : L.δ n = TTG.Staircase.jump L.first n := by
  simp only [δ,M,cut,m,TTG.Staircase.jump,Nat.add_le_add_iff_right]
  split_ifs <;> omega

theorem universal_bound : Note.X ↔ ∃ b, ∀ n, L.first n ≤ b := by
  rw [universal]
  constructor
  · rintro ⟨g,ok⟩
    obtain ⟨j,rfl⟩ := L.coversG g
    exact ⟨j,fun n => Nat.find_min' (L.finite n) (fun i _ => ok _)⟩
  · rintro ⟨b,h⟩
    by_contra! bad
    have fail (j : Fin (b+1)) : ∃ i, L.circuits i ∉ passSet (L.grammars j) := by
      obtain ⟨c,hc⟩ := bad (L.grammars j)
      obtain ⟨i,rfl⟩ := L.coversC c
      exact ⟨i,hc⟩
    choose f hf using fail
    let k := Finset.univ.sup f
    let j : Fin (b+1) := ⟨L.first (k+1), Nat.lt_succ_of_le (h _)⟩
    exact hf j (L.feasible (k+1) (f j)
      (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))))

variable (K : Type*) [Field K]
def row (n b : ℕ) : K := (L.M n (b+1) : K)
def rank (N : ℕ) := Module.finrank K
  (Submodule.span K (Set.range (fun i : Fin (N+1) => L.row K i.val)))
def infiniteRank : ℕ∞ := ⨆ N, (L.rank K N : ℕ∞)

theorem rank_eq (N : ℕ) : L.rank K N = TTG.Staircase.rank K L.first N := by
  have e : L.row K = fun n => TTG.Staircase.row K (L.first n) := by
    funext n b
    simp [row,M,cut,m,TTG.Staircase.row]
  rw [rank,e]
  rfl

theorem finite_rows (N : ℕ) :
    L.rank K N = 1 + ∑ n ∈ Finset.range N, L.δ n := by
  simp only [rank_eq,jump,TTG.Staircase.rank_formula K L.first L.mono]

theorem finite_rank : Note.X ↔ L.infiniteRank K < ⊤ := by
  rw [infiniteRank,ENat.iSup_natCast_lt_top,L.universal_bound]
  have z := TTG.Staircase.bounded_rank K L.first L.mono
  rw [←z]
  constructor
  · rintro ⟨r,h⟩
    refine ⟨r,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (L.rank_eq K n).trans_le (h n)
  · rintro ⟨r,h⟩
    exact ⟨r,fun n => (L.rank_eq K n).symm.trans_le (h ⟨n,rfl⟩)⟩

theorem field_independent (K' : Type*) [Field K'] (N : ℕ) :
    L.rank K N = L.rank K' N := (L.finite_rows K N).trans (L.finite_rows K' N).symm

end Listing
end Note.ProblemFive
end

/-! A closed statement for the whole formalization request, prob:formalization.
The well-order is an input, not selected once and then fixed for all instances.
In Chapter 9 we quantify over all surjective listings, and separately
prove that such listings exist. -/
noncomputable section
open scoped Classical
open TTG.Boolean TTG.Top EtaVoyage EtaVoyage.Tense
namespace Note.ProblemFive
universe u v w k

def OrderClaims : Prop :=
  ∀ (G : Type u) (Y : Type v) (A : Type w)
    [Group G] [AddCommMonoid A] [DistribMulAction G A] (M : TTG.System G Y A),
    (∀ π : TTG.Visit (Y × ℚ), M.η π ∈ M.H) ∧
    (Set.range M.η = {h | M.Minimal h} ∧ ∀ h ∈ M.H, ∃ π, M.η π ≤ h) ∧
    (∀ π t, M.emptyJ t ∧ ¬M.J π t ↔
      ∃ B : Finset (Y × ℚ), t ∈ B ∧ 2 ≤ B.card ∧
         (↑B : Set (Y × ℚ)) \ {t} ⊆ M.prior π t ∧ M.K B = {P | P ⊂ B}) ∧
    (∀ [Add Y], (∀ a b, M.tag (a+b) = M.tag a + M.tag b) →
      ((∀ a b, M.defect a b = 0) ↔ M.Sim) ∧ (M.m ∈ M.H ↔ M.Sim) ∧
      ((∃ π, M.Agree π) ↔ M.Sim) ∧ ((∀ π, M.Agree π) ↔ M.Sim) ∧
      (M.OrdIndependent ↔ M.Sim))

theorem orders : OrderClaims.{u,v,w} := by
  intro G Y A _ _ _ M
  refine ⟨fun π => (M.record π).1, M.greedy_minimal, M.divergence_bundle, ?_⟩
  intro _ a
  exact M.sim_equiv a

def GrammarClaims : Prop :=
  (∀ f : Word → Bool, TTG.Poly id f ↔ ∃ g : TTG.Grammar, ∀ x, g.run x = f x) ∧
  ({L : TTG.Bits → Prop | ∃ g : TTG.Grammar, ∀ x, g.run x = true ↔ L x} = TTG.P) ∧
  (TTG.P = TTG.NP ↔ Decide) ∧ (TTG.P = TTG.NP ↔ WeakChoice) ∧
  (TTG.P = TTG.NP ↔ Shift) ∧ (TTG.P = TTG.NP ↔ Direct) ∧
  (TTG.P = TTG.NP ↔ Note.X) ∧ (TTG.P = TTG.NP ↔ Actions) ∧
  (TTG.P = TTG.NP ↔ Vanishing) ∧ (TTG.P = TTG.NP ↔ Zero)

theorem grammars : GrammarClaims :=
  ⟨fun f => (TTG.realizes_iff id f).symm, TTG.lfp_p, Note.nine⟩

def TopologyClaims : Prop :=
  ∀ {n : ℕ} (F : Formula n) (u : Tense n), viable F u →
    (∀ B : Finset (Fin n × Bool), CompatibleLiterals u B →
      UnitLaw (joint F u) B ∧ HomologyLaw (joint F u) B (joint_down F u)) ∧
    ∀ z : Assignment n, Extends u z →
      (Truth F u).toNat - (F z).toNat =
        if Nontrivial (Errors (joint F u) (literals u z)) then 1 else 0

def RankClaims : Prop :=
  Nonempty Listing ∧
  (∀ c g, V c g = 1 ↔ reads g.run c.val = Truth c.val.value) ∧
  (∀ L : Listing, L.m 0 = 1 ∧
    (∀ n, IsLeast {b : ℕ | 1 ≤ b ∧ L.M n b = 1} (L.m n)) ∧
    (∀ n b, L.cumulative n b ↔ ∃ j < b, (∏ c ∈ L.D n, V c (L.grammars j)) = 1) ∧
    ∀ (K : Type k) [Field K],
      (∀ N : ℕ, L.rank K N = 1 + ∑ n ∈ Finset.range N, L.δ n) ∧
      (Note.X ↔ L.infiniteRank K < ⊤)) ∧
  (Note.X ↔ ∃ D : Set Circuit, TTG.MaximalMember (Set.range passSet) D)

theorem second_order : RankClaims.{k} := by
  refine ⟨listing_exists, test_spec, ?_, pass_maximality⟩
  intro L
  refine ⟨L.initial,L.min_spec,?_,?_⟩
  · intro n b
    exact exists_congr fun j => and_congr_right fun _ => L.product_test n j
  · intro K _
    exact ⟨L.finite_rows K,L.finite_rank K⟩

/-- Research note, Problem 5. All four sections are conclusions. -/
theorem problem_five : OrderClaims.{u,v,w} ∧ GrammarClaims ∧ TopologyClaims ∧ RankClaims.{k} :=
  ⟨orders, grammars, @topology, second_order⟩

end Note.ProblemFive
end

/-! Declaration audit. -/
#print Note.ProblemFive.UnitLaw
#print Note.ProblemFive.HomologyLaw
#print Note.ProblemFive.OrderClaims
#print Note.ProblemFive.GrammarClaims
#print Note.ProblemFive.TopologyClaims
#print Note.ProblemFive.RankClaims
#check Note.ProblemFive.problem_five
#print axioms Note.ProblemFive.problem_five
#check Note.ProblemFive.OrderClaims
#print axioms Note.ProblemFive.OrderClaims
#check Note.ProblemFive.GrammarClaims
#print axioms Note.ProblemFive.GrammarClaims
#check Note.ProblemFive.TopologyClaims
#print axioms Note.ProblemFive.TopologyClaims
#check Note.ProblemFive.RankClaims
#print axioms Note.ProblemFive.RankClaims
#check Note.ProblemFive.orders
#print axioms Note.ProblemFive.orders
#check Note.ProblemFive.grammars
#print axioms Note.ProblemFive.grammars
#check Note.ProblemFive.minimal_iff
#print axioms Note.ProblemFive.minimal_iff
#check Note.ProblemFive.coefficient_eq
#print axioms Note.ProblemFive.coefficient_eq
#check Note.ProblemFive.unit
#print axioms Note.ProblemFive.unit
#check Note.ProblemFive.reduceCoeff
#print axioms Note.ProblemFive.reduceCoeff
#check Note.ProblemFive.homology
#print axioms Note.ProblemFive.homology
#check Note.ProblemFive.direct_sum
#print axioms Note.ProblemFive.direct_sum
#check Note.ProblemFive.literal_set
#print axioms Note.ProblemFive.literal_set
#check Note.ProblemFive.error_identity
#print axioms Note.ProblemFive.error_identity
#check Note.ProblemFive.topology
#print axioms Note.ProblemFive.topology
#check Note.ProblemFive.test_spec
#print axioms Note.ProblemFive.test_spec
#check Note.ProblemFive.test_bit
#print axioms Note.ProblemFive.test_bit
#check Note.ProblemFive.passes
#print axioms Note.ProblemFive.passes
#check Note.ProblemFive.universal
#print axioms Note.ProblemFive.universal
#check Note.ProblemFive.finite_agreement
#print axioms Note.ProblemFive.finite_agreement
#check Note.ProblemFive.enlarge
#print axioms Note.ProblemFive.enlarge
#check Note.ProblemFive.pass_maximality
#print axioms Note.ProblemFive.pass_maximality
#check Note.ProblemFive.listing_exists
#print axioms Note.ProblemFive.listing_exists
#check Note.ProblemFive.Listing.min_spec
#print axioms Note.ProblemFive.Listing.min_spec
#check Note.ProblemFive.Listing.initial
#print axioms Note.ProblemFive.Listing.initial
#check Note.ProblemFive.Listing.product_test
#print axioms Note.ProblemFive.Listing.product_test
#check Note.ProblemFive.Listing.feasible
#print axioms Note.ProblemFive.Listing.feasible
#check Note.ProblemFive.Listing.cut
#print axioms Note.ProblemFive.Listing.cut
#check Note.ProblemFive.Listing.mono
#print axioms Note.ProblemFive.Listing.mono
#check Note.ProblemFive.Listing.jump
#print axioms Note.ProblemFive.Listing.jump
#check Note.ProblemFive.Listing.universal_bound
#print axioms Note.ProblemFive.Listing.universal_bound
#check Note.ProblemFive.Listing.finite_rows
#print axioms Note.ProblemFive.Listing.finite_rows
#check Note.ProblemFive.Listing.finite_rank
#print axioms Note.ProblemFive.Listing.finite_rank
#check Note.ProblemFive.Listing.field_independent
#print axioms Note.ProblemFive.Listing.field_independent
#check Note.ProblemFive.second_order
#print axioms Note.ProblemFive.second_order
#check TTG.System.record
#print axioms TTG.System.record
#check TTG.System.greedy_minimal
#print axioms TTG.System.greedy_minimal
#check TTG.System.divergence_bundle
#print axioms TTG.System.divergence_bundle
#check TTG.System.sim_equiv
#print axioms TTG.System.sim_equiv
#check TTG.lfp_p
#print axioms TTG.lfp_p
#check Note.main_equiv
#print axioms Note.main_equiv
#check Note.nine
#print axioms Note.nine
#check TTG.Top.factor
#print axioms TTG.Top.factor
#check TTG.Top.unit_det
#print axioms TTG.Top.unit_det
#check TTG.Top.relative_reduced
#print axioms TTG.Top.relative_reduced
#check TTG.Top.rank_det
#print axioms TTG.Top.rank_det
#check TTG.Boolean.return_error
#print axioms TTG.Boolean.return_error
