import Note.Residual

/-! Polynomial-time search from a weak action, on every partial assignment.
The calls use the canonical input, including fixed coordinates after a hole. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense Assignment)
namespace Note
open TTG.Boolean

def walk (d : Word → Bool) (c : Net) (s : Word) (i : ℕ) : Bool :=
  if atB s (2*i) then atB s (2*i+1)
  else d (pack c (word (2*c.n) (fun j =>
    if h : j/2 < i then (if j%2=0 then true else walk d c s (j/2)) else atB s j)))
termination_by i

def part (d : Word → Bool) (c : Net) (u : Tense c.n) (i : ℕ) : Tense c.n :=
  fun j => if j.val < i then some (walk d c (state u) j.val) else u j

theorem part_state (d : Word → Bool) (c : Net) (u : Tense c.n) (i : ℕ) :
    state (part d c u i) = word (2*c.n) (fun j =>
      if j/2 < i then (if j%2=0 then true else walk d c (state u) (j/2))
      else atB (state u) j) := by
  apply word_ext (by simp)
  intro j lt
  rw [state_size] at lt
  rw [word_at lt]
  unfold state
  rw [word_at lt,word_at lt]
  simp only [cell,dite_eq_left (show j/2<c.n by omega),part]
  by_cases h : j/2 < i <;> simp [h,bits]
  rfl

theorem advance {d : Word → Bool} {c : Net} {u : Tense c.n} (i : Fin c.n) :
    part d c u (i.val+1) = Tense.refine (part d c u i.val) i (walk d c (state u) i.val) := by
  funext j
  by_cases e : j=i
  · subst j; simp [Tense.refine,part]
  · have ne : j.val ≠ i.val := fun h => e (Fin.ext h)
    simp only [part,Tense.refine,ite_eq_right e]
    split_ifs <;> first | rfl | omega

theorem walk_free (d : Word → Bool) (c : Net) {u : Tense c.n} (i : Fin c.n)
    (h : u i = none) :
    walk d c (state u) i.val = reads d c (part d c u i.val) := by
  rw [walk,flag u i,h]
  unfold reads query Request.code
  rw [part_state]
  rfl

theorem walk_known (d : Word → Bool) (c : Net) {u : Tense c.n} (i : Fin c.n)
    {b} (h : u i = some b) : walk d c (state u) i.val = b := by
  rw [walk,flag u i,h,value_bit u i,h];rfl

theorem walk_weak (d : Word → Bool) (c : Net) (u : Tense c.n)
    (h : Weak c.value (reads d c)) :
    c.eval (word c.n (walk d c (state u))) = Truth c.value u := by
  let a : Assignment c.n := fun i => walk d c (state u) i.val
  change c.value a = _
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro win
    rw [Truth,EtaVoyage.viableBool_eq_true,EtaVoyage.viable_iff]
    exact ⟨a,win,fun i b him => walk_known _ _ _ him⟩
  · intro sat
    have inv (k : ℕ) (bound : k ≤ c.n) : Truth c.value (part d c u k) = true := by
      induction k with
      | zero =>
        have e : part d c u 0 = u := by funext i; simp [part]
        rw [e]; exact sat
      | succ k ih =>
        let i : Fin c.n := ⟨k,bound⟩
        have pre := ih (by omega)
        have step : part d c u (k+1) =
            Tense.refine (part d c u k) i (walk d c (state u) k) := advance i
        rw [step]
        cases e : u i with
        | some b =>
          have eq : Tense.refine (part d c u k) i (walk d c (state u) k) = part d c u k := by
            have same : walk d c (state u) k=b := walk_known d c i e
            funext j
            by_cases eq : j=i
            · subst j
              have x : part d c u k i = some b := by
                rw [part,ite_eq_right (show ¬i.val<k by exact Nat.lt_irrefl _),e]
              simp [Tense.refine,x,same]
            · simp [Tense.refine,eq]
          rw [eq];exact pre
        | none =>
          have emp : part d c u k i=none := by
            rw [part,ite_eq_right (show ¬i.val<k from Nat.lt_irrefl _),e]
          have op : Open (part d c u k) := ⟨i,by simp [Tense.holes,emp]⟩
          have eq : first (part d c u k) op = i := by
            apply le_antisymm (Finset.min'_le _ _ (by simp [Tense.holes,emp]))
            by_contra! lt
            have v := vacant (part d c u k) op
            change (first _ op).val < k at lt
            rw [part,ite_eq_left lt] at v
            contradiction
          have win := h _ op pre
          rw [child,eq] at win
          have val : walk d c (state u) k = reads d c (part d c u k) := walk_free d c i e
          rw [val];exact win
    have e : part d c u c.n = Tense.complete a := by
      funext i; simp [part,i.isLt,Tense.complete,a]
    have endp := inv _ le_rfl
    rw [e,Truth,EtaVoyage.viableBool_eq_true,EtaVoyage.viable_endpoint] at endp
    exact endp

theorem walk_bit {d : Word → Bool} (poly : TTG.Poly id d)
    {A : World} {f : A.I → Net} {w : A.I → Word} {t : A.I → ℕ}
    (c : N A f) (s : W A w) (a : Calc A t) :
    Bit A (fun i => walk d (f i) (w i) (t i)) := by
  let v (i : A.I) (k : ℕ) := if walk d (f i) (w i) k then 1 else 0
  refine Calc.table (v:=v) a ?_ ⟨1,by intro i k _;unfold v; rw [Polynomial.eval_one];split <;> decide⟩
  intro D m k ck _ prev
  let encodePrefix (i : D.I) := word (2*(f (m i)).n) (fun j =>
    if j/2 < k i then (if j%2=0 then true else walk d (f (m i)) (w (m i)) (j/2))
    else atB (w (m i)) j)
  have mk : W D encodePrefix := by
    unfold encodePrefix
    apply W.form ((Calc.const 2).mul (c.n.pull m))
    intro E r q cq _
    let P := fun i => q i/2 < k (r i)
    apply Bit.cases ((cq.div (.const 2)).lt (ck.pull r))
    · let l := restrict E P
      have old : Bit (E.sub P) (fun i => walk d (f (m (r i.val))) (w (m (r i.val))) (q i.val/2)) :=
        prev (r.comp l) _ ((cq.div (.const 2)).pull l) (fun i => i.property)
      exact (Bit.ite (((cq.pull l).mod (.const 2)).eq (.const 0)) (.const true) old).congr
        (fun i => (ite_eq_left i.property).symm)
    · let l := restrict E (fun i => ¬P i)
      exact (s.at' ((m.comp r).comp l) _ (cq.pull l)).congr
        (fun i => (ite_eq_right i.property).symm)
  have pos := (Calc.const 2).mul ck
  have bit := Bit.ite (s.at' m _ pos).test (s.at' m _ (pos.add (.const 1)))
    (((c.pull m).pack mk).call poly)
  refine Calc.congr bit ?_
  intro i
  unfold v
  rw [walk]
  rfl

theorem walk_word {d : Word → Bool} (poly : TTG.Poly id d)
    {A : World} {f : A.I → Net} {w : A.I → Word} (c : N A f) (s : W A w) :
    W A (fun i => word (f i).n (walk d (f i) (w i))) := by
  apply W.form c.n
  intro D m t a _
  exact walk_bit poly (c.pull m) (s.pull m) a

def Selects (d : Word → Bool) := ∀ c : Net, c.Valid → Weak c.value (reads d c)

theorem weak_reduction {d : Word → Bool} (fast : TTG.Poly id d) (law : Selects d) :
    TTG.P = TTG.NP := by
  ext L
  refine ⟨WordRule.inNP_of_inP,fun hn => ?_⟩
  obtain ⟨_,C,_,compiled,h⟩ := reduce_np hn
  have blanks : W root (fun i => state (Tense.empty : Tense (C i).n)) := by
    simp only [state_blank]
    exact W.repeatBits false ((Calc.const 2).mul compiled.n)
  have m := compiled.eval (walk_word fast compiled blanks)
  refine ⟨_,m.tm,fun x => ?_⟩
  have e := walk_weak d (C x) Tense.empty (law _ (h x).1)
  exact (congrArg (· = true) e).to_iff.trans
    (((EtaVoyage.viableBool_eq_true _ _).trans (EtaVoyage.viable_empty _)).trans (h x).2.2.symm)

end Note
