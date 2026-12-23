import TTG.SparseTest

/-! Full quantifiers of the finite-pool criterion. The pool may be empty,
b may be zero, and neither is bounded by an absolute constant. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense)
namespace TTG.Sparse
open FO Front Boolean

def Safe (f : Bits → Bool) := ∀ φ, f (encodeCNF φ) = true → SAT φ

theorem iterate (k : ℕ) (f : Bits → Bool) (p : Poly id f) (sound : Safe f) :
    ∃ g : Bits → Bool, Poly id g ∧ Safe g ∧
      ∀ φ (l : List Pin), l.length = k → (∀ z ∈ l, z.1 < width φ) →
        f (encodeCNF (append φ l)) = true → g (encodeCNF φ) = true := by
  induction k with
  | zero =>
    refine ⟨f,p,sound,?_⟩
    intro φ l e _ h
    simp only [List.length_eq_zero_iff] at e
    simpa [e,append] using h
  | succ k ih =>
    obtain ⟨g,q,ok,complete⟩ := ih
    obtain ⟨h,r,s⟩ := pick g q
    refine ⟨h,r,?_,?_⟩
    · intro φ win
      obtain ⟨i,v,good⟩ := (s (encodeCNF φ)).2 win
      rw [←append_one] at good
      exact append_sat (ok _ good)
    · intro φ l e bound win
      cases l with
      | nil => simp at e
      | cons z l =>
        rcases z with ⟨i,v⟩
        let ψ := append φ [(i,v)]
        have eq : append φ ((i,v)::l) = append ψ l := by simp [ψ,append]
        rw [eq] at win
        apply (s _).1 i (bound (i,v) (by simp)).le v
        rw [←append_one]
        exact complete ψ l (by simpa using e) (fun z hz =>
          (bound z (List.mem_cons_of_mem _ hz)).trans_le (larger _ _)) win

def Covers (g : Grammar) (b : ℕ) (f : Bits → Bool) :=
  ∀ φ (u : Tense (width φ)), (pins u).length ≤ b →
    (circuit φ).eval (point g (circuit φ) u) = true → f (encodeCNF φ) = true

theorem at_depth (g : Grammar) (hg : Eligible g) (b : ℕ) :
    ∃ f : Bits → Bool, Poly id f ∧ Safe f ∧ Covers g b f := by
  have fixed (k : ℕ) : ∃ f : Bits → Bool, Poly id f ∧ Safe f ∧
      ∀ φ (u : Tense (width φ)), (pins u).length = k →
        (circuit φ).eval (point g (circuit φ) u) = true → f (encodeCNF φ) = true := by
    obtain ⟨v,hv,sv,cv⟩ := check g hg k
    obtain ⟨f,p,s,t⟩ := iterate k v hv sv
    refine ⟨f,p,s,fun φ u e ok => t φ _ e ?_ (cv φ u e ok)⟩
    rintro ⟨i,b⟩ h
    obtain ⟨j,rfl,_⟩ := (pinned _ _ _).mp h
    exact j.isLt
  induction b with
  | zero =>
    obtain ⟨f,hf,s,c⟩ := fixed 0
    exact ⟨f,hf,s,fun φ u le => c φ u (Nat.eq_zero_of_le_zero le)⟩
  | succ b ih =>
    obtain ⟨f,hf,s,c⟩ := fixed (b+1)
    obtain ⟨h,p,sh,ch⟩ := ih
    refine ⟨_,Probe.combine hf p,fun φ y => ?_,fun φ u le win => ?_⟩
    · exact ((Bool.or_eq_true _ _).mp y).elim (s φ) (sh φ)
    · rw [Bool.or_eq_true]
      rcases le.eq_or_lt with e|lt
      · exact .inl (c φ u e win)
      · exact .inr (ch φ u (Nat.le_of_lt_succ lt) win)

def PoolEligible (C : Finset Grammar) := ∀ g ∈ C, Eligible g

theorem at_pool (C : Finset Grammar) (hC : PoolEligible C) (b : ℕ) :
    ∃ f : Bits → Bool, Poly id f ∧ Safe f ∧ ∀ g ∈ C, Covers g b f := by
  induction C using Finset.induction_on with
  | empty => exact ⟨_,no_machine,fun _ h => (Bool.false_ne_true h).elim,by simp⟩
  | insert g C _ ih =>
    obtain ⟨f,p,s,t⟩ := at_depth g (hC _ (Finset.mem_insert_self _ _)) b
    obtain ⟨v,q,ok,all⟩ := ih (fun a h => hC a (Finset.mem_insert_of_mem h))
    refine ⟨_,Probe.combine p q,fun φ y => ((Bool.or_eq_true _ _).mp y).elim (s _) (ok _),?_⟩
    intro a ha φ u k win
    rw [Bool.or_eq_true]
    rcases Finset.mem_insert.mp ha with rfl|mem
    · exact .inl (t _ _ k win)
    · exact .inr (all _ mem _ _ k win)

def ConditionB := ∀ C : Finset Grammar, PoolEligible C → ∀ b : ℕ,
  ∃ (n : ℕ) (F : Circuit n), Truth F.eval Tense.empty = true ∧
    ∀ g ∈ C, ∀ u : Tense n, n - (Tense.holes u).card ≤ b → F.eval (point g F u) = false

theorem conditionB_iff : P ≠ NP ↔ ConditionB := by
  constructor
  · intro no C eligible b
    obtain ⟨f,p,ok,all⟩ := at_pool C eligible b
    have missed : ∃ φ, SAT φ ∧ f (encodeCNF φ) = false := by
      by_contra! h
      exact no (sat_iff.mpr ⟨_,p.precomp encodeCNF (fun _ => rfl),
        fun φ => ⟨ok φ,fun y => Bool.eq_true_of_not_eq_false (h _ y)⟩⟩)
    obtain ⟨φ,sat,miss⟩ := missed
    refine ⟨_,circuit φ,(root_yes φ).mpr sat,?_⟩
    intro g hg u k
    exact Bool.eq_false_iff.mpr (fun yes => Bool.false_ne_true
      (miss.symm.trans (all g hg _ _ (by rw [count];exact k) yes)))
  · intro h eq
    obtain ⟨g,p⟩ := building eq
    have eligible : PoolEligible {g} := by
      intro a ha n F
      rw [Finset.mem_singleton.mp ha,p]
      exact canonical_saves _
    obtain ⟨n,F,yes,no⟩ := h {g} eligible 0
    have fail := no g (Finset.mem_singleton_self _) Tense.empty (by simp [Tense.holes,Tense.empty])
    rw [p] at fail
    exact Bool.false_ne_true (fail.symm.trans (canonical_solves _ _ yes))

theorem fixed_iff : ¬ Front.Fixed ↔ ConditionB := by rw [←Front.fixed];exact conditionB_iff
end TTG.Sparse
