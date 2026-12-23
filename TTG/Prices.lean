import TTG.Selection
import InvariantPrices.Record

/-! §5. Concrete queries need not be distinct on the price quotient.
The same proofs apply to the identity presentation and to definable subspaces. -/
noncomputable section
open scoped Classical
open Prices
namespace TTG

structure System (G X A : Type*) [Group G] [AddCommMonoid A] [DistribMulAction G A] where
  R : Rel A
  rules : Rules G R
  lf : LF G
  safe : Safe R
  tag : X → A
  onto : Function.Surjective tag

variable {G X A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
namespace System
variable (M : System G X A)
abbrev Q (X : Type*) := X × ℚ

def H := {h : X → ℝ | ∃ f : A → ℝ, Value G M.R f ∧ h = f ∘ M.tag}
def bounds (h : X → ℝ) := {t : Q X | h t.1 ≤ (t.2:ℝ)}
def family := bounds '' M.H
def test (t : Q X) : Test A := ⟨0,M.tag t.1,t.2⟩
def emptyJ (t : Q X) := Safe (Ledger G M.R {M.test t})

variable (π : Visit (Q X))

def ans : Q X → Bool :=
  let _ := π.order
  bit G M.R π.wf M.test

def J (t : Q X) :=
  let _ := π.order
  Safe (Ledger G M.R (insert (M.test t) (before (greedy G M.R π.wf M.test) t)))

def η (x : X) := sSup (lowerBits (fun q => M.ans π (x,q)))

theorem record :
    M.η π ∈ M.H ∧
    (∀ t, M.ans π t = true ↔ (t.2:ℝ) < M.η π t.1) ∧
    ∀ x, sInf (upperBits (fun q => M.ans π (x,q))) = M.η π x := by
  let _ := π.order
  have cover (a : A) (q : ℚ) : ∃ i, M.test i = ⟨0,a,q⟩ := by
    obtain ⟨x,rfl⟩ := M.onto a
    exact ⟨(x,q),rfl⟩
  obtain ⟨_,_,vf,ag⟩ := greedy_height M.lf M.rules M.safe π.wf M.test cover
  let f := raw (Ledger G M.R (Set.range (greedy G M.R π.wf M.test)))
  have hb (t : Q X) : M.ans π t = true ↔ (t.2:ℝ) < f (M.tag t.1) := by
    unfold ans
    rw [bit_iff vf π.wf M.test ag]
    simp only [test,vf.zero,sub_zero]
    rfl
  have e : M.η π = f ∘ M.tag := funext fun x =>
    (decode (fun q => M.ans π (x,q)) _ (fun q => hb (x,q))).1
  rw [e]
  exact ⟨⟨f,vf,rfl⟩,hb,fun x => (decode _ _ (fun q => hb (x,q))).2⟩

theorem decision (t : Q X) : M.J π t ↔ t ∈ bounds (M.η π) := by
  change _ ↔ M.η π t.1 ≤ _
  rw [←not_lt,←(M.record π).2.1]
  change M.J π t ↔ ¬ (if M.J π t then false else true) = true
  split <;> simp_all

theorem fits (S : Set (Q X)) :
    Fits M.family S ↔ ∃ f : A → ℝ, Value G M.R f ∧ Respects f (M.test '' S) := by
  constructor
  · rintro ⟨_,⟨_,⟨f,v,rfl⟩,rfl⟩,sub⟩
    refine ⟨f,v,?_⟩
    rintro _ ⟨t,h,rfl⟩
    simp only [test,v.zero,sub_zero]
    exact sub h
  · rintro ⟨f,v,r⟩
    refine ⟨_,⟨_,⟨f,v,rfl⟩,rfl⟩,fun t h => ?_⟩
    have k := r (M.test t) ⟨t,h,rfl⟩
    simp only [test,v.zero,sub_zero] at k
    exact k

theorem unconditioned (t : Q X) : M.emptyJ t ↔ Fits M.family {t} := by
  rw [emptyJ,M.fits,Set.image_singleton,ledger_iff M.lf M.rules]

theorem compact : FiniteCharacter M.family := by
  intro S localFits
  rw [M.fits]
  apply finite_tests M.lf M.rules
  intro V sub
  have lift (w : V) : ∃ t ∈ S, M.test t = w.val := sub _ w.property
  choose f fs e using lift
  let B := Finset.univ.image f
  have ok : (B : Set (Q X)) ⊆ S := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact fs i
  obtain ⟨g,v,r⟩ := (M.fits _).mp (localFits B ok)
  exact ⟨g,v,fun w hw => r w ⟨f ⟨w,hw⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),e _⟩⟩

def prior (t : Q X) := π.prior (bounds (M.η π)) t

/-- Every rejected test is *strictly* reversed by each height satisfying
all accepted earlier upper bounds. -/
theorem forced {h : X → ℝ} (v : h ∈ M.H) (t : Q X)
    (ag : M.prior π t ⊆ bounds h) (no : t ∉ bounds (M.η π)) :
    (t.2:ℝ) < h t.1 := by
  let _ := π.order
  obtain ⟨f,vf,rfl⟩ := v
  have bit_eq (s : Q X) : M.ans π s = true ↔ s ∉ bounds (M.η π) :=
    ((M.record π).2.1 s).trans (not_le.symm)
  induction t using π.wf.induction with
  | h t ih =>
    have priorBits (s : Q X) (lt : π.lt s t) :
        M.ans π s = true ↔ (M.test s).fee < f (M.test s).dst - f (M.test s).src := by
      simp only [test,vf.zero,sub_zero,bit_eq]
      refine ⟨fun bad => ih s lt bad (fun j hj => ag ⟨Visit.trans hj.1 lt,hj.2⟩),?_⟩
      exact fun k hs => not_le.mpr k (ag ⟨lt,hs⟩)
    have a := first_disagreement vf π.wf M.test t priorBits ((bit_eq t).mpr no)
    simpa [test,vf.zero] using a

theorem actual_run : Run M.family π (bounds (M.η π)) := by
  intro t
  constructor
  · intro h
    exact ⟨_,⟨_,(M.record π).1,rfl⟩,Set.insert_subset h (fun _ s => s.2)⟩
  · rintro ⟨_,⟨h,v,rfl⟩,sub⟩
    by_contra no
    exact not_le.mpr (M.forced π v t (fun _ e => sub (.inr e)) no) (sub (.inl rfl))

theorem fit_all : Fits M.family (bounds (M.η π)) :=
  ⟨_,⟨_,(M.record π).1,rfl⟩,Set.Subset.rfl⟩

theorem ordering (f g : X → ℝ) : f ≤ g ↔ bounds g ⊆ bounds f := by
  constructor
  · exact fun h t e => (h t.1).trans e
  · intro sub x
    by_contra! lt
    obtain ⟨q,k,r⟩ := exists_rat_btwn lt
    have le : f x ≤ (q:ℝ) := @sub (x,q) k.le
    exact r.not_ge le

theorem below {h : X → ℝ} (vh : h ∈ M.H) : ∃ π, M.η π ≤ h := by
  obtain ⟨p,ini⟩ := Visit.putFirst (bounds h)
  exact ⟨p,(ordering _ _).mpr ((M.actual_run p).first ini ⟨_,⟨h,vh,rfl⟩,Set.Subset.rfl⟩)⟩

def Minimal (h : X → ℝ) := h ∈ M.H ∧ ∀ k ∈ M.H, k ≤ h → k = h

theorem minimal : M.Minimal (M.η π) := by
  refine ⟨(M.record π).1,fun k hk le => le_antisymm le ?_⟩
  have e := ((M.actual_run π).maximal (M.fit_all π)).2 _ ⟨k,hk,rfl⟩ ((ordering _ _).mp le)
  exact (ordering _ _).mpr (le_of_eq e)

theorem greedy_minimal :
    Set.range M.η = {h | M.Minimal h} ∧ ∀ h ∈ M.H, ∃ π, M.η π ≤ h := by
  refine ⟨Set.ext fun h => ⟨?_,?_⟩,fun _ v => M.below v⟩
  · rintro ⟨π,rfl⟩; exact M.minimal π
  · intro v
    obtain ⟨π,le⟩ := M.below v.1
    exact ⟨π,v.2 _ (M.record π).1 le⟩

def K (B : Finset (Q X)) := {P : Finset (Q X) | P ⊆ B ∧ Fits M.family P}

theorem boundary_iff (B : Finset (Q X)) :
    Boundary M.family B ↔ M.K B = {P | P ⊂ B} := by
  rw [Set.ext_iff]
  simp only [K, Set.mem_ofPred_eq,Finset.ssubset_iff_subset_ne]
  exact ⟨fun b P => and_congr_right (b P),fun e P h =>
    ⟨fun f => ((e P).mp ⟨h,f⟩).2,fun n => ((e P).mpr ⟨h,n⟩).2⟩⟩

theorem divergence_bundle (t : Q X) :
    M.emptyJ t ∧ ¬ M.J π t ↔ ∃ B : Finset (Q X), t ∈ B ∧ 2 ≤ B.card ∧
      (↑B : Set (Q X)) \ {t} ⊆ M.prior π t ∧ M.K B = {P | P ⊂ B} := by
  simp only [M.unconditioned,M.decision,←M.boundary_iff]
  exact (M.actual_run π).divergence M.compact (M.fit_all π) t

theorem bundle_order {B : Finset (Q X)} (bad : M.K B = {P | P ⊂ B})
    (n : 2 ≤ B.card) {t : Q X} (mem : t ∈ B) :
    ∃ π : Visit (Q X), (∀ s, π.lt s t ↔ s ∈ (↑B : Set (Q X)) \ {t}) ∧
      M.emptyJ t ∧ ¬ M.J π t := by
  obtain ⟨p,h⟩ := Visit.prescribe ((↑B : Set (Q X)) \ {t}) t (by simp)
  refine ⟨p,h,?_⟩
  rw [M.unconditioned,M.decision]
  exact (M.actual_run p).last ((M.boundary_iff B).mpr bad) n mem h

end System
end TTG
