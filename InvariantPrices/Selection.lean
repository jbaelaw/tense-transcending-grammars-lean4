module

public import InvariantPrices.Ledger

@[expose] public section

/-! A prescribed well-order and prescribed first choices. Safety of the
entire traversal uses the finite support of derivations, not an assumed
valuation or a decision procedure for the extension predicate. -/
noncomputable section
namespace Prices
open scoped Classical
variable {G A I : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable {R S : Rel A} {U V : Set (Test A)} {a b : A} {c : ℝ}

def Test.flip (w : Test A) : Test A := ⟨w.dst,w.src,-w.fee⟩

theorem Ledger.lift (l : Rules G S) (old : R ≤ S)
    (new : ∀ w ∈ U, S w.src w.dst w.fee) (t : Ledger G R U a b c) : S a b c := by
  induction t with
  | old t => exact old _ _ _ t
  | ask w h g => exact l.act (new w h) g
  | chain _ _ i j => exact l.trans i j
  | beside _ z i => exact l.frame i z

theorem Ledger.atTest (w : Test A) (hw : w ∈ U) :
    Ledger G R U w.src w.dst w.fee := by
  simpa only [one_smul] using Ledger.ask (R:=R) w hw (1:G)

theorem Ledger.grow (l : Rules G R) (sub : U ⊆ V) : Ledger G R U ≤ Ledger G R V :=
  fun _ _ _ t => t.lift (l.ledger V) (fun _ _ _ h => .old h)
    (fun w hw => Ledger.atTest w (sub hw))

theorem insert_le (l : Rules G R) (U : Set (Test A)) (w : Test A) :
    Ledger G R (insert w U) ≤ Extend G (Ledger G R U) w.src w.dst w.fee := by
  intro a b c t
  apply t.lift ((l.ledger U).extend ..) (fun _ _ _ h => .old (.old h))
  rintro t (rfl|ht)
  · exact Extend.single _ _ _ _ _
  · exact .old (Ledger.atTest t ht)

theorem safe_insert (lf : LF G) (l : Rules G R) (ok : Safe (Ledger G R U))
    (w : Test A) :
    Safe (Ledger G R (insert w U)) ∨ Safe (Ledger G R (insert w.flip U)) := by
  rcases Prices.split lf (l.ledger U) ok w.src w.dst w.fee with v|v
  · exact .inl (fun {_} h => v (insert_le l U w _ _ _ h))
  · exact .inr (fun {_} h => v (insert_le l U w.flip _ _ _ h))

variable [LinearOrder I]

def before (p : I → Test A) (i : I) : Set (Test A) :=
  {w | ∃ j, j < i ∧ p j = w}
def through (p : I → Test A) (i : I) : Set (Test A) := insert (p i) (before p i)

omit [AddCommMonoid A] in
theorem through_mono (p : I → Test A) {i j : I} (h : i ≤ j) : through p i ⊆ through p j := by
  rintro w (e|⟨k,kt,rfl⟩)
  · rcases h.eq_or_lt with rfl|lt
    · exact .inl e
    · exact .inr ⟨i,lt,e.symm⟩
  · exact .inr ⟨k,kt.trans_le h,rfl⟩

/- Every finite group of commitments already appears at one of the stages
at which an entry from that group was considered. -/
omit [AddCommMonoid A] in
theorem bound_batch (p : I → Test A) (V : Set I) (s : Finset (Test A))
    (h : ∀ w ∈ s, w ∈ p '' V) :
    s = ∅ ∨ ∃ i ∈ V, (s : Set (Test A)) ⊆ through p i := by
  induction s using Finset.induction_on with
  | empty => exact .inl rfl
  | @insert w s fresh ih =>
    obtain ⟨i,iv,rfl⟩ := h w (Finset.mem_insert_self _ _)
    have mem : p i ∈ through p i := .inl rfl
    right
    rcases ih (fun t ht => h t (Finset.mem_insert_of_mem ht)) with eq|⟨j,jv,k⟩
    · exact ⟨i,iv,by simpa [eq] using mem⟩
    · rcases le_total i j with e|e
      · refine ⟨j,jv,?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl|v
        · exact through_mono p e mem
        · exact k v
      · refine ⟨i,iv,?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl|v
        · exact mem
        · exact through_mono p e (k v)

/-- The limit step needs only finite derivations. -/
theorem limit_safe (l : Rules G R) (ok : Safe R) (p : I → Test A) (V : Set I)
    (done : ∀ i ∈ V, Safe (Ledger G R (through p i))) :
    Safe (Ledger G R (p '' V)) := by
  apply (batch_test l _).mpr
  intro a b r d bch rev
  obtain ⟨s,sub,get⟩ := bch.finite_support
  rcases bound_batch p V s sub with empty|⟨i,iv,t⟩
  · have tmp : Ledger G R ∅ a b r := (get ∅ (by simp [empty])).toLedger l
    have orig := tmp.lift l le_rfl (by simp)
    exact l.loop ok (l.trans orig rev)
  · exact (batch_test l _).mp (done i iv) a b r d (get _ (fun _ h => t h)) rev

/-- First try the displayed upper comparison. Only a finite obstruction forces
a switch to its reverse. -/
def greedy (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A)
    (wf : WellFounded ((· < ·) : I → I → Prop)) (code : I → Test A) : I → Test A :=
  wf.fix (C:=fun _ => Test A) fun i f =>
    if Safe (Ledger G R (insert (code i) {w | ∃ j, ∃ h : j < i, f j h = w}))
      then code i else (code i).flip

theorem greedy_eq (G : Type*) [Group G] [DistribMulAction G A] (R : Rel A)
    (wf : WellFounded ((· < ·) : I → I → Prop)) (code : I → Test A) (i : I) :
    greedy G R wf code i =
      if Safe (Ledger G R (insert (code i) (before (greedy G R wf code) i)))
      then code i else (code i).flip := by
  unfold greedy before
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

theorem greedy_safe (lf : LF G) (l : Rules G R) (ok : Safe R)
    (wf : WellFounded ((· < ·) : I → I → Prop)) (code : I → Test A) :
    Safe (Ledger G R (Set.range (greedy G R wf code))) := by
  let p := greedy G R wf code
  have steps : ∀ i, Safe (Ledger G R (through p i)) := by
    intro i
    induction i using wf.induction with
    | h i ih =>
      have start : Safe (Ledger G R (before p i)) := limit_safe l ok p {j | j < i} ih
      unfold through
      have step := greedy_eq G R wf code i
      change p i = if Safe (Ledger G R (insert (code i) (before p i)))
                     then code i else (code i).flip at step
      rw [step]
      intro c e
      split_ifs at e with yes
      · exact yes e
      · exact ((safe_insert lf l start (code i)).resolve_left yes) e
  change Safe (Ledger G R (Set.range p))
  rw [←Set.image_univ]
  exact limit_safe l ok p Set.univ (fun i _ => steps i)

/-- Literal rational-cut construction. Every enumeration covering all
one-object tests produces a height, read by the two rational cuts. -/
theorem greedy_height (lf : LF G) (l : Rules G R) (ok : Safe R)
    (wf : WellFounded ((· < ·) : I → I → Prop)) (code : I → Test A)
    (covers : ∀ (a : A) (q : ℚ), ∃ i, code i = ⟨0,a,q⟩) :
    let U := Set.range (greedy G R wf code)
    let S := Ledger G R U
    Safe S ∧ Decided S ∧ Value G R (raw S) ∧ Respects (raw S) U := by
  intro U S
  have s : Safe S := greedy_safe lf l ok wf code
  have done : Decided S := by
    intro a q
    obtain ⟨i,hi⟩ := covers a q
    have t : greedy G R wf code i ∈ U := ⟨i,rfl⟩
    have u := Ledger.atTest (R:=R) (G:=G) _ t
    have eq := greedy_eq G R wf code i
    rw [hi] at eq
    rw [eq] at u
    split_ifs at u
    · exact .inl u
    · exact .inr u
  have h := (l.ledger U).read s done
  exact ⟨s,done,h.restrict (fun _ _ _ r => .old r),fun w hw => h.pay (Ledger.atTest w hw)⟩

end Prices
