import UniversalSatNote.Machine.WordMemory

/-! Compilation of simultaneous inflating rounds on the original input bits. -/
namespace UniversalSatNote.Machine

set_option maxHeartbeats 1200000

open EtaVoyage
open EtaVoyage.Observation (Address Records)
open EtaVoyage.UniversalSatObservation (wordSignature wordInput)
open NPComplete.BoundedWhile
open NPComplete.RAMToTM

variable {r : ℕ} {arity : Fin r → ℕ}

abbrev InputProgram (arity : Fin r → ℕ) := Observation.Program (wordSignature arity)

def answerRole (arity : Fin r → ℕ) : ℕ := greatestArity (wordSignature arity) + 1

def firstScratch (arity : Fin r → ℕ) : ℕ := answerRole arity + 1

def heapRole (P : InputProgram arity) : ℕ := firstScratch arity +
  max (scratchWidth P.readout) (Finset.univ.sup fun i => scratchWidth (P.rule i))

theorem answer_lt_heap (P : InputProgram arity) : answerRole arity < heapRole P := by
  unfold heapRole firstScratch
  omega

theorem rule_scratch_le_heap (P : InputProgram arity) (i : Fin r) :
    firstScratch arity + scratchWidth (P.rule i) ≤ heapRole P := by
  apply Nat.add_le_add_left
  exact (Finset.le_sup (f := fun i => scratchWidth (P.rule i)) (Finset.mem_univ i)).trans
    (le_max_right _ _)

theorem readout_scratch_le_heap (P : InputProgram arity) :
    firstScratch arity + scratchWidth P.readout ≤ heapRole P := by
  exact Nat.add_le_add_left (le_max_left _ _) _

private def scratchRegion (N endRole : ℕ) (a : ℕ) : Prop :=
  localIndex N 0 < a ∧ a < localIndex N endRole

private theorem formulaFoot_within {N width H : ℕ} (Hbound : firstScratch arity + width ≤ H)
    (h : answerRole arity < H) :
    ∀ a, formulaFoot N (answerRole arity) (firstScratch arity) width a → scratchRegion N H a := by
  intro a mem
  unfold formulaFoot scratchRegion localIndex at *
  have ans : 0 < answerRole arity := by simp [answerRole]
  have next : 0 < firstScratch arity := by simp [firstScratch]
  rcases mem with hmem | ⟨left, right⟩ <;> omega

def nextTime : Expr := .add (localRead 0) (.const 1)

def rowEnvironment (i : Fin r) (j : Fin (arity i)) : ℕ := 1 + j.val

def rowBody (P : InputProgram arity) (i : Fin r) : Program :=
  let env := rowEnvironment (arity := arity) i
  let args := localRead ∘ env
  let atoms := wordAtoms arity (heapRole P)
  .seq (compileFormula atoms (P.rule i) env (answerRole arity) (firstScratch arity))
    (.assignInd (recordExpr (wordSignature arity) (heapRole P) nextTime i args)
      (bOr (atoms.record i args) (localRead (answerRole arity))))

def relationPass (P : InputProgram arity) (i : Fin r) : Program :=
  tupleLoop (arity i) 1 (rowBody P i)

def pass (P : InputProgram arity) : List (Fin r) → Program
  | [] => .skip
  | i :: is => .seq (relationPass P i) (pass P is)

def roundBody (P : InputProgram arity) : Program := pass P (List.finRange r)

def rounds (P : InputProgram arity) : Program :=
  localCounter 0 (.add (slotsExpr (wordSignature arity)) (.const 1)) (roundBody P)

def readoutProgram (P : InputProgram arity) : Program :=
  compileFormula (wordAtoms arity (heapRole P)) P.readout Fin.elim0
    (answerRole arity) (firstScratch arity)

def observationMachine (P : InputProgram arity) : Program :=
  .seq (rounds P) (.seq (readoutProgram P) (.assign 0 (localRead (answerRole arity))))

theorem observationMachine_scanFree (P : InputProgram arity) : ScanFree (observationMachine P) := by
  have passFree : ∀ is, ScanFree (pass P is) := by
    intro is
    induction is with
    | nil => trivial
    | cons i is ih =>
      exact ⟨tupleLoop_scanFree _ _ ⟨compileFormula_scanFree _ _ _ _ _, trivial⟩, ih⟩
  exact ⟨localCounter_scanFree _ _ (passFree _), compileFormula_scanFree _ _ _ _ _, trivial⟩

private abbrev WordAddress (arity : Fin r → ℕ) (x : List Bool) :=
  Address (wordSignature arity) (x.length+2)

private abbrev budgetValue (P : InputProgram arity) (x : List Bool) :=
  storageLimit (wordSignature arity) (heapRole P) x.length

private abbrev snapshot (P : InputProgram arity) (x : List Bool) (t : ℕ) :=
  P.stage (wordInput x) t

private def Prepared (P : InputProgram arity) (x : List Bool) (t : ℕ)
    (visited : Set (WordAddress arity x)) (σ : Store) : Prop :=
  ObservationState x (heapRole P) t (snapshot P x t) σ ∧
    StoreValuesLe (budgetValue P x) σ ∧
    ∀ a ∈ visited, σ (addressOf x.length (heapRole P) (t+1) a) =
      boolNat (decide (a ∈ snapshot P x (t+1)))

private theorem preserve_scratch {P : InputProgram arity} {x : List Bool} {t : ℕ}
    {visited : Set (WordAddress arity x)} {σ τ : Store} (h : Prepared P x t visited σ)
    (frame : SameOff (scratchRegion x.length (heapRole P)) σ τ)
    (bound : StoreValuesLe (budgetValue P x) τ) : Prepared P x t visited τ := by
  change (InputMatches x τ ∧ τ (localIndex x.length 0) = t ∧
    SnapshotMatches x (heapRole P) t (snapshot P x t) τ) ∧ _ ∧ _
  have noInput (a : ℕ) (ha : a ≤ x.length) : ¬ scratchRegion x.length (heapRole P) a := by
    unfold scratchRegion localIndex
    omega
  refine ⟨⟨⟨(frame 0 (noInput 0 (Nat.zero_le _))).trans h.1.1.1, ?_⟩,
    (frame _ fun hh => (lt_irrefl _ hh.1)).trans h.1.2.1, ?_⟩, bound, ?_⟩
  · intro i hi
    exact (frame _ (noInput _ (Nat.succ_le_of_lt hi))).trans (h.1.1.2 i hi)
  · intro a
    exact (frame _ (fun bad => (not_lt_of_ge (heap_le_address x.length (heapRole P) t a)) bad.2)).trans
      (h.1.2.2 a)
  · intro a ha
    exact (frame _ (fun bad =>
      (not_lt_of_ge (heap_le_address x.length (heapRole P) (t+1) a)) bad.2)).trans (h.2.2 a ha)

private theorem stage_bit (P : InputProgram arity) (x : List Bool) (t : ℕ) (a : WordAddress arity x) :
    (decide (a ∈ snapshot P x t) || (P.rule a.1).eval (wordInput x) (snapshot P x t) a.2) =
      decide (a ∈ snapshot P x (t+1)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rw [Observation.Formula.eval_true_iff_holds]
  exact (P.mem_update_iff (wordInput x) (snapshot P x t) a).symm

private theorem row_correct (P : InputProgram arity) (x : List Bool) (t : ℕ)
    (lt : t < slots (wordSignature arity) (x.length+2) + 1)
    (i : Fin r) (a : Fin (arity i) → Fin (x.length + 2))
    (visited : Set (WordAddress arity x)) (σ : Store) (h : Prepared P x t visited σ)
    (henv : ∀ j, (localRead (rowEnvironment (arity := arity) i j)).eval σ = (a j).val) :
    Prepared P x t (insert ⟨i,a⟩ visited) ((rowBody P i).eval σ) ∧
      ProgramBoundedIn (budgetValue P x) σ (rowBody P i) ∧
        ∀ j, (localRead (rowEnvironment (arity := arity) i j)).eval ((rowBody P i).eval σ) = (a j).val := by
  let N := x.length
  let H := heapRole P
  let B := budgetValue P x
  let ctx := wordContext (arity := arity) x H t (snapshot P x t) (scratchRegion N H)
    (Nat.le_of_lt lt) (fun _ h => h)
  let env := rowEnvironment (arity := arity) i
  let args := localRead ∘ env
  let p := compileFormula (wordAtoms arity H) (P.rule i) env (answerRole arity) (firstScratch arity)
  let τ := p.eval σ
  let newAddress := recordExpr (wordSignature arity) H nextTime i args
  let value := bOr ((wordAtoms arity H).record i args) (localRead (answerRole arity))
  have len : σ 0 = N := h.1.1.1
  have envLow (j : Fin (arity i)) : env j < answerRole arity := by
    have kj := j.isLt
    have bound := recordArity_le (wordSignature arity) i
    change arity i ≤ greatestArity (wordSignature arity) at bound
    unfold env rowEnvironment answerRole
    omega
  have covers := formulaFoot_within (arity := arity) (N := N) (rule_scratch_le_heap P i) (answer_lt_heap P)
  have hFormula := compileFormula_spec ctx (P.rule i) env (answerRole arity) (firstScratch arity) σ a
    (storageLimit_domain _ _ _) (by simp [firstScratch])
    (fun j => ⟨by have := envLow j; unfold firstScratch; omega, Nat.ne_of_lt (envLow j)⟩)
    (storageLimit_local _ (rule_scratch_le_heap P i)) covers len h.1 h.2.1
    (fun j => by simpa only [localRead_eval, len] using henv j)
  have frame : SameOff (scratchRegion N H) σ τ := hFormula.effect.frame.mono covers
  have ht := preserve_scratch h frame hFormula.effect.values
  have hlen : τ 0 = N := ht.1.1.1
  have earlier (j : Fin (arity i)) : τ (localIndex N (env j)) = (a j).val := by
    have outside : ¬ formulaFoot N (answerRole arity) (firstScratch arity)
        (scratchWidth (P.rule i)) (localIndex N (env j)) := by
      have := envLow j
      unfold formulaFoot localIndex firstScratch
      omega
    exact (hFormula.effect.frame _ outside).trans
      (by simpa only [localRead_eval, len] using henv j)
  have boundsArgs (j : Fin (arity i)) : ExprBoundedIn B τ (args j) ∧ (args j).eval τ = (a j).val := by
    have e := (envLow j).le.trans (answer_lt_heap P).le
    have cap : localIndex N (env j) ≤ B := storageLimit_local _ e
    exact ⟨localRead_bounded (hlen.symm ▸ cap),
      by simpa only [args, Function.comp_apply, localRead_eval, hlen] using earlier j⟩
  have curTime : (localRead 0).eval τ = t := by simpa only [localRead_eval, hlen] using ht.1.2.1
  have hnext : nextTime.eval τ = t + 1 := by simp only [nextTime, Expr.eval_add, Expr.eval_const, curTime]
  have capTime : localIndex N 0 ≤ B := storageLimit_local _ (Nat.zero_le H)
  have tBound := storageLimit_time (wordSignature arity) H N
  have minimum := storageLimit_domain (wordSignature arity) H N
  have oneB : 1 ≤ B := (show 1 ≤ N + 2 by omega).trans minimum
  have bt : ExprBoundedIn B τ nextTime :=
    ⟨localRead_bounded (hlen.symm ▸ capTime), oneB,
      by rw [curTime, Expr.eval_const]; exact (Nat.succ_le_of_lt lt).trans tBound⟩
  have hAddress := @recordExpr_eval (wordSignature arity) τ N hlen H nextTime i args a
    (fun j => (boundsArgs j).2)
  have addr : newAddress.eval τ = addressOf N H (t+1) (⟨i,a⟩ : WordAddress arity x) := by
    simpa only [newAddress, hnext] using hAddress
  have hbAddr := recordExpr_bounded hlen H nextTime i args a boundsArgs bt
    (by rw [hnext]; exact Nat.succ_le_of_lt lt)
  have capOut : localIndex N (answerRole arity) ≤ B := storageLimit_local _ (answer_lt_heap P).le
  have resultBX : BX B τ ((P.rule i).eval (wordInput x) (snapshot P x t) a)
      (localRead (answerRole arity)) := by
    refine ⟨localRead_bounded (hlen.symm ▸ capOut), ?_⟩
    change (localRead (answerRole arity)).eval τ =
      boolNat ((P.rule i).eval (wordInput x) (snapshot P x t) a)
    rw [localRead_eval, hlen]
    exact hFormula.result
  have oldBX := ctx.record_ok τ ht.1 hlen ht.2.1 i args a boundsArgs
  have twoB : 2 ≤ B := (show 2 ≤ N + 2 by omega).trans minimum
  have v := oldBX.bOr resultBX twoB
  have vCorrect : value.eval τ = boolNat (decide ((⟨i,a⟩ : WordAddress arity x) ∈ snapshot P x (t+1))) :=
    v.2.trans (congrArg boolNat (stage_bit P x t ⟨i,a⟩))
  let jAddr := addressOf N H (t+1) (⟨i,a⟩ : WordAddress arity x)
  have ha : localIndex N H ≤ jAddr :=
    heap_le_address N H (t+1) (⟨i,a⟩ : WordAddress arity x)
  have written : (rowBody P i).eval σ = writeReg τ jAddr (value.eval τ) := by
    rw [rowBody, eval_seq, eval_assignInd]
    exact congrArg (fun k => writeReg τ k (value.eval τ)) addr
  have boundary : x.length < jAddr := by unfold N localIndex at ha; omega
  have pos : 0 < jAddr := (Nat.zero_le _).trans_lt boundary
  have tcell : localIndex N 0 < jAddr := by
    have hheap : 0 < H := (Nat.zero_le _).trans_lt (answer_lt_heap P)
    unfold localIndex at *
    omega
  have stepBound : ProgramBoundedIn B σ (rowBody P i) := by
    refine ⟨hFormula.effect.bounded, hbAddr, v.1, ?_⟩
    change newAddress.eval τ ≤ B
    rw [addr]
    exact addressOf_le_storageLimit N H (t+1) ⟨i,a⟩ (Nat.succ_le_of_lt lt)
  refine ⟨?_, stepBound, ?_⟩
  · rw [written]
    refine ⟨⟨⟨(writeReg_diff _ _ _ _ (Nat.ne_of_lt pos)).trans hlen, ?_⟩, ?_, ?_⟩,
      storeValuesLe_writeReg ht.2.1 _ (by rw [vCorrect]; exact (boolNat_le_one _).trans oneB), ?_⟩
    · intro b hb
      exact (writeReg_diff _ _ _ _ (Nat.ne_of_lt ((Nat.succ_le_of_lt hb).trans_lt boundary))).trans
        (ht.1.1.2 b hb)
    · exact (writeReg_diff _ _ _ _ (Nat.ne_of_lt tcell)).trans ht.1.2.1
    · intro b
      exact (writeReg_diff _ _ _ _ (Nat.ne_of_lt (address_lt_later N H (Nat.lt_succ_self t) b ⟨i,a⟩))).trans
        (ht.1.2.2 b)
    · intro b hb
      by_cases equal : b = (⟨i,a⟩ : WordAddress arity x)
      · subst b
        rw [writeReg_same, vCorrect]
      · have prior : b ∈ visited := by simpa [equal] using hb
        exact (writeReg_diff _ _ _ _ (fun eq => equal (address_injective N H (t+1) eq))).trans
          (ht.2.2 b prior)
  · intro j
    rw [written, localRead_eval]
    have len' : writeReg τ jAddr (value.eval τ) 0 = N :=
      (writeReg_diff _ _ _ _ (Nat.ne_of_lt pos)).trans hlen
    rw [len']
    have fr : localIndex N (env j) < jAddr := by
      have := envLow j
      have := answer_lt_heap P
      unfold localIndex at *
      omega
    exact (writeReg_diff _ _ _ _ (Nat.ne_of_lt fr)).trans (earlier j)

private def rowsOf (i : Fin r) {x : List Bool}
    (A : Set (Fin (arity i) → Fin (x.length+2))) : Set (WordAddress arity x) :=
  (fun a => (⟨i,a⟩ : WordAddress arity x)) '' A

private theorem rowsOf_all (i : Fin r) (x : List Bool) :
    rowsOf (arity := arity) (x := x) i Set.univ = {a | a.1 = i} := by
  ext a
  rcases a with ⟨j, args⟩
  constructor
  · rintro ⟨_, _, same⟩
    exact (congrArg Sigma.fst same).symm
  · intro same
    change j = i at same
    subst j
    exact ⟨args, Set.mem_univ _, rfl⟩

private theorem relation_correct (P : InputProgram arity) (x : List Bool) (t : ℕ)
    (lt : t < slots (wordSignature arity) (x.length+2) + 1)
    (i : Fin r) (visited : Set (WordAddress arity x)) (σ : Store) (h : Prepared P x t visited σ) :
    Prepared P x t (visited ∪ {a | a.1 = i}) ((relationPass P i).eval σ) ∧
      ProgramBoundedIn (budgetValue P x) σ (relationPass P i) := by
  let N := x.length
  let B := budgetValue P x
  let I := fun A σ => Prepared P x t (visited ∪ rowsOf (arity := arity) (x := x) i A) σ
  have rel := recordArity_le (wordSignature arity) i
  have large : 1 + arity i ≤ answerRole arity := by
    change arity i ≤ greatestArity (wordSignature arity) at rel
    unfold answerRole
    omega
  have hslot (s : ℕ) (lo : 1 ≤ s) (hi : s < 1 + arity i) :
      scratchRegion N (heapRole P) (localIndex N s) := by
    have := answer_lt_heap P
    unfold scratchRegion localIndex
    omega
  have zero : I ∅ σ := by
    change Prepared P x t (visited ∪ rowsOf (arity := arity) (x := x) i ∅) σ
    have emptyRows : rowsOf (arity := arity) (x := x) i ∅ = ∅ := Set.image_empty _
    rw [emptyRows, Set.union_empty]
    exact h
  have out := tupleLoop_correct (arity i) 1 N B (rowBody P i) I σ zero
    (fun _ _ hI => hI.1.1.1) (storageLimit_domain _ _ _)
    (fun s lo hi => storageLimit_local _ (by have := answer_lt_heap P; omega))
    (fun A τ s e hI lo hi value => by
      have fr : SameOff (scratchRegion N (heapRole P)) τ ((localWrite s e).eval τ) := by
        rw [localWrite_eval, hI.1.1.1]
        exact SameOff.writeReg (hslot s lo hi) _
      exact preserve_scratch hI fr (localWrite_storeBound hI.2.1 value))
    (fun A τ a hI env => by
      have step := row_correct P x t lt i a _ τ hI env
      have sets : visited ∪ rowsOf (arity := arity) (x := x) i (insert a A) =
          insert (⟨i,a⟩ : WordAddress arity x) (visited ∪ rowsOf i A) := by
        ext k
        change (k ∈ visited ∨ ∃ b ∈ insert a A, (⟨i,b⟩ : WordAddress arity x) = k) ↔
          k = ⟨i,a⟩ ∨ k ∈ visited ∨ ∃ b ∈ A, (⟨i,b⟩ : WordAddress arity x) = k
        simp only [Set.mem_insert_iff]
        constructor
        · rintro (seen | ⟨b, inside, kb⟩)
          · exact Or.inr (Or.inl seen)
          · rcases inside with rfl | inside
            · exact Or.inl kb.symm
            · exact Or.inr (Or.inr ⟨b, inside, kb⟩)
        · rintro (kb | seen | ⟨b, inside, kb⟩)
          · exact Or.inr ⟨a, Or.inl rfl, kb.symm⟩
          · exact Or.inl seen
          · exact Or.inr ⟨b, Or.inr inside, kb⟩
      exact ⟨by simpa only [I, sets] using step.1, step.2⟩)
  refine ⟨?_, out.2⟩
  have post := out.1
  change Prepared P x t (visited ∪ rowsOf (arity := arity) (x := x) i Set.univ) _ at post
  rw [rowsOf_all] at post
  exact post

private theorem pass_correct (P : InputProgram arity) (x : List Bool) (t : ℕ)
    (lt : t < slots (wordSignature arity) (x.length+2) + 1)
    (is : List (Fin r)) (visited : Set (WordAddress arity x)) (σ : Store)
    (h : Prepared P x t visited σ) :
    Prepared P x t (visited ∪ {a | a.1 ∈ is}) ((pass P is).eval σ) ∧
      ProgramBoundedIn (budgetValue P x) σ (pass P is) := by
  induction is generalizing visited σ with
  | nil =>
    refine ⟨?_, trivial⟩
    have none : visited ∪ {a | a.1 ∈ ([] : List (Fin r))} = visited := by
      ext a
      let j : Fin r := a.1
      change (a ∈ visited ∨ j ∈ ([] : List (Fin r))) ↔ a ∈ visited
      exact ⟨fun h => h.elim id (fun false_mem => (List.not_mem_nil false_mem).elim), Or.inl⟩
    rw [pass, eval_skip, none]
    exact h
  | cons i is ih =>
    have step := relation_correct P x t lt i visited σ h
    have rest := ih _ _ step.1
    refine ⟨?_, step.2, rest.2⟩
    rw [pass, eval_seq]
    have eq : (visited ∪ {a | a.1 = i}) ∪ {a | a.1 ∈ is} = visited ∪ {a | a.1 ∈ i :: is} := by
      ext a
      let j : Fin r := a.1
      change (a ∈ visited ∨ j = i) ∨ j ∈ is ↔ a ∈ visited ∨ j ∈ i :: is
      rw [List.mem_cons, or_assoc]
    rw [← eq]
    exact rest.1

private theorem round_all (P : InputProgram arity) (x : List Bool) (t : ℕ)
    (lt : t < slots (wordSignature arity) (x.length+2) + 1) (σ : Store)
    (state : ObservationState x (heapRole P) t (snapshot P x t) σ)
    (bounded : StoreValuesLe (budgetValue P x) σ) :
    Prepared P x t Set.univ ((roundBody P).eval σ) ∧
      ProgramBoundedIn (budgetValue P x) σ (roundBody P) := by
  have init : Prepared P x t ∅ σ := ⟨state, bounded, by simp⟩
  have all : (∅ : Set (WordAddress arity x)) ∪ {a | a.1 ∈ List.finRange r} = Set.univ := by
    ext a
    let j : Fin r := a.1
    change False ∨ j ∈ List.finRange r ↔ True
    exact ⟨fun _ => trivial, fun _ => Or.inr (List.mem_finRange j)⟩
  simpa only [roundBody, all] using pass_correct P x t lt (List.finRange r) ∅ σ init

def stopTime (arity : Fin r → ℕ) (x : List Bool) : ℕ := slots (wordSignature arity) (x.length+2) + 1

private theorem rounds_correct (P : InputProgram arity) (x : List Bool) :
    ObservationState x (heapRole P) (stopTime arity x) (snapshot P x (stopTime arity x))
      ((rounds P).eval (bitInputStore x)) ∧
    StoreValuesLe (budgetValue P x) ((rounds P).eval (bitInputStore x)) ∧
    ProgramBoundedIn (budgetValue P x) (bitInputStore x) (rounds P) := by
  let N := x.length
  let H := heapRole P
  let B := budgetValue P x
  let start := bitInputStore x
  let stop : Expr := .add (slotsExpr (wordSignature arity)) (.const 1)
  let I := fun t σ => ObservationState x H t (snapshot P x t) σ ∧ StoreValuesLe B σ
  have hStart : start 0 = N := bitInputStore_zero x
  have hMin : N + 2 ≤ B := storageLimit_domain _ _ _
  have init := initialObservationState (wordSignature arity) x H
  have hb : StoreValuesLe B start := by
    intro a
    cases a with
    | zero => rw [hStart]; omega
    | succ a => simp only [start, bitInputStore]; split <;> omega
  have startUnchanged : (localWrite 0 (.const 0)).eval start = start := by
    rw [localWrite_eval, hStart, Expr.eval_const]
    have clear : start (localIndex N 0) = 0 :=
      bitInputStore_eq_zero_of_ge_inputEnd x _ (by simp [localIndex, N])
    funext a
    by_cases same : a = localIndex N 0
    · subst a
      exact (writeReg_same _ _ _).trans clear.symm
    · exact writeReg_diff _ _ _ _ same
  have initial : I 0 ((localWrite 0 (.const 0)).eval start) := by
    rw [startUnchanged]
    exact ⟨init, hb⟩
  have hStop : stop.eval ((localWrite 0 (.const 0)).eval start) = stopTime arity x := by
    rw [startUnchanged]
    simp [stop, Expr.eval_add, Expr.eval_const, hStart, stopTime, N]
  have boundedStop : ExprBoundedIn B ((localWrite 0 (.const 0)).eval start) stop := by
    rw [startUnchanged]
    have oneB : 1 ≤ B := (show 1 ≤ N + 2 by omega).trans hMin
    refine ⟨slotsExpr_bounded hStart, oneB, ?_⟩
    rw [slotsExpr_eval, Expr.eval_const, hStart]
    exact storageLimit_time _ _ _
  have each : ∀ t < stop.eval ((localWrite 0 (.const 0)).eval start), ∀ σ, I t σ →
      I (t+1) ((localCounterStep 0 (roundBody P)).eval σ) ∧
        ProgramBoundedIn B σ (localCounterStep 0 (roundBody P)) := by
    intro t hlt σ hinv
    rw [hStop] at hlt
    obtain ⟨post, timeBound⟩ := round_all P x t hlt σ hinv.1 hinv.2
    let τ := (roundBody P).eval σ
    have hlen : τ 0 = N := post.1.1.1
    have current : (localRead 0).eval τ = t := by simpa only [localRead_eval, hlen] using post.1.2.1
    have nextBound : t+1 ≤ B := (Nat.succ_le_of_lt hlt).trans (storageLimit_time _ _ _)
    have q : localIndex (τ 0) 0 ≤ B := hlen.symm ▸ storageLimit_local _ (Nat.zero_le H)
    refine ⟨?_, localCounterStep_bounded timeBound q (by rw [current]; exact nextBound)⟩
    rw [localCounterStep_eval]
    change I (t+1) (writeReg τ (localIndex (τ 0) 0) ((localRead 0).eval τ+1))
    rw [hlen, current]
    have protect (i : ℕ) (h : i ≤ N) : i ≠ localIndex N 0 := by unfold localIndex; omega
    refine ⟨⟨⟨(writeReg_diff _ _ _ _ (protect 0 (Nat.zero_le _))).trans hlen, ?_⟩,
      writeReg_same _ _ _, ?_⟩, storeValuesLe_writeReg post.2.1 _ nextBound⟩
    · intro i hi
      exact (writeReg_diff _ _ _ _ (protect _ (Nat.succ_le_of_lt hi))).trans (post.1.1.2 i hi)
    · intro a
      have wa := heap_le_address N H (t+1) a
      have hH : 0 < H := (Nat.zero_le _).trans_lt (answer_lt_heap P)
      have ne : addressOf N H (t+1) a ≠ localIndex N 0 := by unfold localIndex at *; omega
      exact (writeReg_diff _ _ _ _ ne).trans (post.2.2 a (Set.mem_univ _))
  have finished := localCounter_invariant 0 stop (roundBody P) start B I initial boundedStop
    (hStart.symm ▸ storageLimit_local _ (Nat.zero_le H)) each
  rw [hStop] at finished
  exact ⟨finished.1.1, finished.1.2, finished.2⟩

/-- The actual scan-free RAM code computes the given observer, and every
intermediate operand is bounded by a fixed polynomial of the input length. -/
theorem observationMachine_spec (P : InputProgram arity) (x : List Bool) :
    (observationMachine P).eval (bitInputStore x) 0 = boolNat (P.output (wordInput x)) ∧
      ProgramBoundedIn (budgetValue P x) (bitInputStore x) (observationMachine P) := by
  let t := stopTime arity x
  let N := x.length
  let H := heapRole P
  let σ := (rounds P).eval (bitInputStore x)
  let ctx := wordContext (arity := arity) x H t (snapshot P x t) (scratchRegion N H)
    (by rfl) (fun _ h => h)
  obtain ⟨hs, hb, hp⟩ := rounds_correct P x
  have hs' := compileFormula_spec ctx P.readout Fin.elim0 (answerRole arity) (firstScratch arity) σ
    Fin.elim0 (storageLimit_domain _ _ _) (by simp [firstScratch]) (fun i => Fin.elim0 i)
    (storageLimit_local _ (readout_scratch_le_heap P))
    (formulaFoot_within (readout_scratch_le_heap P) (answer_lt_heap P)) hs.1.1 hs hb
    (fun i => Fin.elim0 i)
  have all : Observation.Program.budget (wordSignature arity) (N+2) ≤ t :=
    (budget_le_slots _ (by omega)).trans (Nat.le_succ _)
  obtain ⟨extra, htime⟩ := Nat.exists_eq_add_of_le all
  have fixed : snapshot P x t = P.saturate (wordInput x) := by
    change P.stage (wordInput x) t = P.saturate (wordInput x)
    rw [htime, P.stage_after_budget, P.saturate_eq_leastFixedPoint]
  have readLen : (readoutProgram P).eval σ 0 = x.length := hs'.effect.lengthCell
  have readResult : (readoutProgram P).eval σ (localIndex x.length (answerRole arity)) =
      boolNat (P.readout.eval (wordInput x) (snapshot P x t) Fin.elim0) := hs'.result
  refine ⟨?_, hp, hs'.effect.bounded, Nat.zero_le _, ?_⟩
  · rw [observationMachine, eval_seq, eval_seq, eval_assign, writeReg_same]
    change (localRead (answerRole arity)).eval ((readoutProgram P).eval σ) = _
    rw [localRead_eval, readLen, readResult, fixed]
    rfl
  · apply localRead_bounded
    change localIndex ((readoutProgram P).eval σ 0) (answerRole arity) ≤ budgetValue P x
    rw [readLen]
    exact storageLimit_local _ (answer_lt_heap P).le

end UniversalSatNote.Machine
