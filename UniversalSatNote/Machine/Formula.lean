import EtaVoyage.Observation
import UniversalSatNote.Machine.Primitives
import NPComplete.RAMToTM.Generic.Api.BoolExpr
import NPComplete.RAMToTM.Generic.Api.SameOff

/-! Compilation of each fixed first-order formula to scan-free bounded WHILE. -/
namespace UniversalSatNote.Machine

open EtaVoyage.Observation (Signature Input Records Formula)
open NPComplete.BoundedWhile
open NPComplete.RAMToTM

/-- Allocation of the input and old-snapshot reads, expressed as bounded
arithmetic on address expressions. -/
structure AtomCode (L : Signature) where
  input : (i : Fin L.inputCount) → (Fin (L.inputArity i) → Expr) → Expr
  record : (i : Fin L.recordCount) → (Fin (L.recordArity i) → Expr) → Expr

variable {L : Signature} {negative : Bool} {n : ℕ}

/-- Number of scratch cells besides the caller-supplied result cell. -/
def scratchWidth : {n : ℕ} → Formula L negative n → ℕ
  | _, .conj p q | _, .disj p q => max (scratchWidth p) (1 + scratchWidth q)
  | _, .all p | _, .ex p => 2 + scratchWidth p
  | _, _ => 0

private def combine (disj : Bool) (a b : Bool) : Bool :=
  if disj then a || b else a && b

private def combineExpr (disj : Bool) (a b : Expr) : Expr :=
  if disj then bOr a b else bAnd a b

private theorem combineExpr_ok {B : ℕ} {σ : Store} {a b : Bool} {u v : Expr}
    (hB : 2 ≤ B) (hu : BX B σ a u) (hv : BX B σ b v) (disj : Bool) :
    BX B σ (combine disj a b) (combineExpr disj u v) := by
  cases disj
  · exact hu.bAnd hv (by omega)
  · exact hu.bOr hv hB

private def binary (disj : Bool) (dst tmp : ℕ) (p q : Program) : Program :=
  .seq p (.seq q (localWrite dst (combineExpr disj (localRead dst) (localRead tmp))))

private def quantBody (disj : Bool) (dst tmp : ℕ) (p : Program) : Program :=
  .seq p (localWrite dst (combineExpr disj (localRead dst) (localRead tmp)))

private def quantifier (disj : Bool) (dst fresh : ℕ) (p : Program) : Program :=
  .seq (localWrite dst (.const (boolNat (!disj))))
    (localCounter fresh wordSize (quantBody disj dst (fresh + 1) p))

/-- The syntax tree is traversed once at construction time. Each quantified
variable contributes a loop over the input domain, with private scratch. -/
def compileFormula (C : AtomCode L) :
    {n : ℕ} → Formula L negative n → (Fin n → ℕ) → ℕ → ℕ → Program
  | _, .truth, _, dst, _ => localWrite dst (.const 1)
  | _, .falsity, _, dst, _ => localWrite dst (.const 0)
  | _, .equal i j, env, dst, _ => localWrite dst (.eq (localRead (env i)) (localRead (env j)))
  | _, .unequal i j, env, dst, _ =>
      localWrite dst (bNot (.eq (localRead (env i)) (localRead (env j))))
  | _, .less i j, env, dst, _ => localWrite dst (.lt (localRead (env i)) (localRead (env j)))
  | _, .notLess i j, env, dst, _ =>
      localWrite dst (bNot (.lt (localRead (env i)) (localRead (env j))))
  | _, .input i args, env, dst, _ => localWrite dst (C.input i (localRead ∘ env ∘ args))
  | _, .notInput i args, env, dst, _ =>
      localWrite dst (bNot (C.input i (localRead ∘ env ∘ args)))
  | _, .record i args, env, dst, _ => localWrite dst (C.record i (localRead ∘ env ∘ args))
  | _, .notRecord _ i args, env, dst, _ =>
      localWrite dst (bNot (C.record i (localRead ∘ env ∘ args)))
  | _, .conj p q, env, dst, fresh =>
      binary false dst fresh
        (compileFormula C p env dst fresh) (compileFormula C q env fresh (fresh+1))
  | _, .disj p q, env, dst, fresh =>
      binary true dst fresh
        (compileFormula C p env dst fresh) (compileFormula C q env fresh (fresh+1))
  | _, .all p, env, dst, fresh =>
      quantifier false dst fresh (compileFormula C p (Fin.cases fresh env) (fresh+1) (fresh+2))
  | _, .ex p, env, dst, fresh =>
      quantifier true dst fresh (compileFormula C p (Fin.cases fresh env) (fresh+1) (fresh+2))

theorem compileFormula_scanFree (C : AtomCode L) (f : Formula L negative n)
    (env : Fin n → ℕ) (dst fresh : ℕ) : ScanFree (compileFormula C f env dst fresh) := by
  induction f generalizing dst fresh with
  | truth | falsity | equal | unequal | less | notLess | input | notInput | record | notRecord =>
    trivial
  | conj p q ihp ihq | disj p q ihp ihq =>
    exact ⟨ihp _ _ _, ihq _ _ _, trivial⟩
  | all p ih | ex p ih =>
    exact ⟨trivial, localCounter_scanFree _ _ ⟨ih _ _ _, trivial⟩⟩

/-- Exact allowed write addresses for a formula. -/
def formulaFoot (N dst fresh width : ℕ) (address : ℕ) : Prop :=
  address = localIndex N dst ∨
    localIndex N fresh ≤ address ∧ address < localIndex N (fresh + width)

private theorem mem_dst (N dst fresh width : ℕ) :
    formulaFoot N dst fresh width (localIndex N dst) := Or.inl rfl

private theorem mem_scratch {N dst fresh width r : ℕ} (lo : fresh ≤ r) (hi : r < fresh + width) :
    formulaFoot N dst fresh width (localIndex N r) := by
  exact Or.inr ⟨Nat.add_le_add_left lo _, Nat.add_lt_add_left hi _⟩

private theorem outside_low {N dst fresh width r : ℕ} (lo : r < fresh) (ne : r ≠ dst) :
    ¬ formulaFoot N dst fresh width (localIndex N r) := by
  unfold formulaFoot localIndex
  omega

private theorem foot_mono {N dst fresh w w' : ℕ} (h : w ≤ w') :
    ∀ a, formulaFoot N dst fresh w a → formulaFoot N dst fresh w' a := by
  intro a ha
  simp only [formulaFoot, localIndex] at ha ⊢
  omega

/-- Atom realization against a fixed input and old record snapshot. The
invariant is independent of scratch writes in W. -/
structure FormulaContext (C : AtomCode L) (N B : ℕ)
    (input : Input L (N+2)) (records : Records L (N+2)) (W : ℕ → Prop) where
  holds : Store → Prop
  stable : ∀ {σ τ}, holds σ → SameOff W σ τ → holds τ
  input_ok : ∀ (σ : Store), holds σ → σ 0 = N → StoreValuesLe B σ →
    ∀ (i : Fin L.inputCount) (es : Fin (L.inputArity i) → Expr)
      (xs : Fin (L.inputArity i) → Fin (N+2)),
      (∀ j, ExprBoundedIn B σ (es j) ∧ (es j).eval σ = (xs j).val) →
      BX B σ (input i xs) (C.input i es)
  record_ok : ∀ (σ : Store), holds σ → σ 0 = N → StoreValuesLe B σ →
    ∀ (i : Fin L.recordCount) (es : Fin (L.recordArity i) → Expr)
      (xs : Fin (L.recordArity i) → Fin (N+2)),
      (∀ j, ExprBoundedIn B σ (es j) ∧ (es j).eval σ = (xs j).val) →
      BX B σ (decide (⟨i, xs⟩ ∈ records)) (C.record i es)

/-- A bounded run, with its frame and its preserved context. -/
structure FormulaEffect (N B : ℕ) (Q : Store → Prop) (W : ℕ → Prop)
    (p : Program) (σ : Store) : Prop where
  bounded : ProgramBoundedIn B σ p
  lengthCell : p.eval σ 0 = N
  frame : SameOff W σ (p.eval σ)
  invariant : Q (p.eval σ)
  values : StoreValuesLe B (p.eval σ)

private theorem FormulaEffect.weaken {N B : ℕ} {Q : Store → Prop} {W W' : ℕ → Prop}
    {p : Program} {σ : Store} (h : FormulaEffect N B Q W p σ) (inc : ∀ a, W a → W' a) :
    FormulaEffect N B Q W' p σ :=
  ⟨h.bounded, h.lengthCell, h.frame.mono inc, h.invariant, h.values⟩

private theorem FormulaEffect.seq {N B : ℕ} {Q : Store → Prop} {W : ℕ → Prop}
    {p q : Program} {σ : Store}
    (hp : FormulaEffect N B Q W p σ) (hq : FormulaEffect N B Q W q (p.eval σ)) :
    FormulaEffect N B Q W (.seq p q) σ := by
  refine ⟨⟨hp.bounded, hq.bounded⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [eval_seq] using hq.lengthCell
  · simpa only [eval_seq] using hp.frame.trans hq.frame
  · simpa only [eval_seq] using hq.invariant
  · simpa only [eval_seq] using hq.values

variable {C : AtomCode L} {N B : ℕ} {input : Input L (N+2)} {records : Records L (N+2)}
  {W : ℕ → Prop}

private theorem write_effect (ctx : FormulaContext C N B input records W)
    {F : ℕ → Prop} {σ : Store} {r : ℕ} {e : Expr}
    (hB : 1 ≤ B) (h0 : σ 0 = N) (hq : ctx.holds σ) (hv : StoreValuesLe B σ)
    (inside : F (localIndex N r)) (cover : ∀ a, F a → W a)
    (address : localIndex N r ≤ B) (bound : ExprBoundedIn B σ e) :
    FormulaEffect N B ctx.holds F (localWrite r e) σ := by
  have fr : SameOff F σ ((localWrite r e).eval σ) := by
    rw [localWrite_eval, h0]
    exact SameOff.writeReg inside _
  exact ⟨localWrite_bounded (h0.symm ▸ address) bound, by simp [h0], fr,
    ctx.stable hq (fr.mono cover),
    localWrite_storeBound hv (expr_eval_le_of_bounded_in hv hB e bound)⟩

private def EnvMatches (N : ℕ) (σ : Store) (env : Fin n → ℕ)
    (η : Fin n → Fin (N+2)) : Prop :=
  ∀ i, σ (localIndex N (env i)) = (η i).val

private theorem env_of_frame {σ τ : Store} {env : Fin n → ℕ} {η : Fin n → Fin (N+2)}
    {dst fresh width : ℕ} (matchEnv : EnvMatches N σ env η)
    (protectedEnv : ∀ i, env i < fresh ∧ env i ≠ dst)
    (frame : SameOff (formulaFoot N dst fresh width) σ τ) :
    EnvMatches N τ env η := fun i =>
  (frame _ (outside_low (protectedEnv i).1 (protectedEnv i).2)).trans (matchEnv i)

private theorem bounded_local {k r : ℕ} {σ : Store} (h0 : σ 0 = N)
    (cap : localIndex N k ≤ B) (h : r ≤ k) :
    ExprBoundedIn B σ (localRead r) :=
  localRead_bounded (by rw [h0]; exact (Nat.add_le_add_left h _).trans cap)

private theorem bx_local {k r : ℕ} {σ : Store} {b : Bool} (h0 : σ 0 = N)
    (cap : localIndex N k ≤ B) (h : r ≤ k) (value : σ (localIndex N r) = boolNat b) :
    BX B σ b (localRead r) :=
  ⟨bounded_local h0 cap h, by simpa only [localRead_eval, h0, boolNat] using value⟩

/-- The result of evaluating a compiled formula in an encoded environment. -/
structure FormulaResult (N B : ℕ) (Q : Store → Prop) (F : ℕ → Prop)
    (p : Program) (σ : Store) (dst : ℕ) (value : Bool) : Prop where
  effect : FormulaEffect N B Q F p σ
  result : p.eval σ (localIndex N dst) = boolNat value

private theorem write_result (ctx : FormulaContext C N B input records W)
    {F : ℕ → Prop} {σ : Store} {r : ℕ} {e : Expr} {b : Bool}
    (hB : 1 ≤ B) (h0 : σ 0 = N) (hq : ctx.holds σ) (hv : StoreValuesLe B σ)
    (inside : F (localIndex N r)) (cover : ∀ a, F a → W a)
    (address : localIndex N r ≤ B) (bx : BX B σ b e) :
    FormulaResult N B ctx.holds F (localWrite r e) σ r b :=
  ⟨write_effect ctx hB h0 hq hv inside cover address bx.1,
    by simpa [h0, boolNat] using bx.2⟩

private def Contract (ctx : FormulaContext C N B input records W) (f : Formula L negative n) : Prop :=
  ∀ (env : Fin n → ℕ) (dst fresh : ℕ) (σ : Store) (η : Fin n → Fin (N+2)),
    dst < fresh → (∀ i, env i < fresh ∧ env i ≠ dst) →
    localIndex N (fresh + scratchWidth f) ≤ B →
    (∀ a, formulaFoot N dst fresh (scratchWidth f) a → W a) →
    σ 0 = N → ctx.holds σ → StoreValuesLe B σ → EnvMatches N σ env η →
    FormulaResult N B ctx.holds (formulaFoot N dst fresh (scratchWidth f))
      (compileFormula C f env dst fresh) σ dst (f.eval input records η)

private theorem bounded_atom (ctx : FormulaContext C N B input records W)
    {dst fresh : ℕ} {σ : Store} {b : Bool} {e : Expr}
    (hf : dst < fresh) (cap : localIndex N fresh ≤ B)
    (cover : ∀ a, formulaFoot N dst fresh 0 a → W a)
    (h0 : σ 0 = N) (hq : ctx.holds σ) (hv : StoreValuesLe B σ) (hB : N+2 ≤ B)
    (bx : BX B σ b e) :
    FormulaResult N B ctx.holds (formulaFoot N dst fresh 0) (localWrite dst e) σ dst b :=
  write_result ctx (by omega) h0 hq hv (mem_dst ..) cover
    ((Nat.add_le_add_left hf.le _).trans cap) bx

private theorem bx_env_eq {env : Fin n → ℕ} {η : Fin n → Fin (N+2)}
    {σ : Store} {fresh : ℕ} (h0 : σ 0 = N) (cap : localIndex N fresh ≤ B)
    (valid : ∀ i, env i < fresh) (matchEnv : EnvMatches N σ env η) (i j : Fin n) :
    BX B σ (decide (η i = η j)) (.eq (localRead (env i)) (localRead (env j))) := by
  refine ⟨⟨bounded_local h0 cap (valid i).le, bounded_local h0 cap (valid j).le⟩, ?_⟩
  simp [Expr.eval_eq, h0, matchEnv i, matchEnv j, Fin.ext_iff]

private theorem bx_env_lt {env : Fin n → ℕ} {η : Fin n → Fin (N+2)}
    {σ : Store} {fresh : ℕ} (h0 : σ 0 = N) (cap : localIndex N fresh ≤ B)
    (valid : ∀ i, env i < fresh) (matchEnv : EnvMatches N σ env η) (i j : Fin n) :
    BX B σ (decide (η i < η j)) (.lt (localRead (env i)) (localRead (env j))) := by
  refine ⟨⟨bounded_local h0 cap (valid i).le, bounded_local h0 cap (valid j).le⟩, ?_⟩
  simp [Expr.eval_lt, h0, matchEnv i, matchEnv j]

private theorem bx_env_args {k : ℕ} {env : Fin n → ℕ} {η : Fin n → Fin (N+2)}
    {σ : Store} {fresh : ℕ} (h0 : σ 0 = N) (cap : localIndex N fresh ≤ B)
    (valid : ∀ i, env i < fresh) (matchEnv : EnvMatches N σ env η) (args : Fin k → Fin n) :
    ∀ i, ExprBoundedIn B σ ((localRead ∘ env ∘ args) i) ∧
      ((localRead ∘ env ∘ args) i).eval σ = ((η ∘ args) i).val :=
  fun i => ⟨bounded_local h0 cap (valid (args i)).le, by simp [h0, matchEnv (args i)]⟩

private theorem binary_result (ctx : FormulaContext C N B input records W) (hB : N+2 ≤ B)
    (p q : Formula L negative n) (disj : Bool) (hp : Contract ctx p) (hq : Contract ctx q)
    (env : Fin n → ℕ) (dst fresh : ℕ) (σ : Store) (η : Fin n → Fin (N+2))
    (hd : dst < fresh) (he : ∀ i, env i < fresh ∧ env i ≠ dst)
    (cap : localIndex N (fresh + max (scratchWidth p) (1 + scratchWidth q)) ≤ B)
    (cover : ∀ a, formulaFoot N dst fresh (max (scratchWidth p) (1+scratchWidth q)) a → W a)
    (hz : σ 0 = N) (hinv : ctx.holds σ) (hval : StoreValuesLe B σ)
    (matchEnv : EnvMatches N σ env η) :
    FormulaResult N B ctx.holds (formulaFoot N dst fresh (max (scratchWidth p) (1+scratchWidth q)))
      (binary disj dst fresh (compileFormula C p env dst fresh) (compileFormula C q env fresh (fresh+1)))
      σ dst (combine disj (p.eval input records η) (q.eval input records η)) := by
  let width := max (scratchWidth p) (1 + scratchWidth q)
  let F := formulaFoot N dst fresh width
  have lp : scratchWidth p ≤ width := le_max_left _ _
  have lq : 1 + scratchWidth q ≤ width := le_max_right _ _
  have frameP : ∀ a, formulaFoot N dst fresh (scratchWidth p) a → F a := foot_mono lp
  have frameQ : ∀ a, formulaFoot N fresh (fresh+1) (scratchWidth q) a → F a := by
    intro a h
    simp only [F, width, formulaFoot, localIndex] at h ⊢
    omega
  have pb := hp env dst fresh σ η hd he (by unfold localIndex at *; omega)
    (fun a h => cover a (frameP a h)) hz hinv hval matchEnv
  let τ := (compileFormula C p env dst fresh).eval σ
  have qb := hq env fresh (fresh+1) τ η (by omega)
    (fun i => ⟨by have := (he i).1; omega, (he i).1.ne⟩)
    (by unfold localIndex at *; omega) (fun a h => cover a (frameQ a h))
    pb.effect.lengthCell pb.effect.invariant pb.effect.values
    (env_of_frame matchEnv he pb.effect.frame)
  let υ := (compileFormula C q env fresh (fresh+1)).eval τ
  have pvalue : υ (localIndex N dst) = boolNat (p.eval input records η) :=
    (qb.effect.frame _ (outside_low (by omega) hd.ne)).trans pb.result
  have expr := combineExpr_ok (by omega)
    (bx_local qb.effect.lengthCell cap (by omega) pvalue)
    (bx_local qb.effect.lengthCell cap (by omega) qb.result) disj
  have w := write_result (F := F) ctx (by omega) qb.effect.lengthCell qb.effect.invariant
    qb.effect.values (mem_dst ..) cover (by unfold localIndex at *; omega) expr
  exact ⟨FormulaEffect.seq (pb.effect.weaken frameP)
    (FormulaEffect.seq (qb.effect.weaken frameQ) w.effect),
    by simpa only [binary, eval_seq, τ] using w.result⟩

private def prefixValue (disj : Bool) (G : ℕ → Bool) : ℕ → Bool
  | 0 => !disj
  | j+1 => combine disj (prefixValue disj G j) (G j)

private theorem prefix_exists (G : ℕ → Bool) (m : ℕ) :
    prefixValue true G m = true ↔ ∃ i < m, G i = true := by
  induction m with
  | zero => simp [prefixValue]
  | succ m ih => simp [prefixValue, combine, Bool.or_eq_true, ih, Nat.exists_lt_succ_right]

private theorem prefix_all (G : ℕ → Bool) (m : ℕ) :
    prefixValue false G m = true ↔ ∀ i < m, G i = true := by
  induction m with
  | zero => simp [prefixValue]
  | succ m ih => simp [prefixValue, combine, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

private theorem prefix_finRange (disj : Bool) (m : ℕ) (g : Fin m → Bool) :
    prefixValue disj (fun i => if h : i < m then g ⟨i,h⟩ else false) m =
      if disj then (List.finRange m).any g else (List.finRange m).all g := by
  rw [Bool.eq_iff_iff]
  cases disj
  · rw [prefix_all]
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
    constructor
    · intro h i _
      simpa [i.isLt] using h i.val i.isLt
    · intro h i hi
      simpa [hi] using h ⟨i, hi⟩ (List.mem_finRange _)
  · rw [prefix_exists]
    simp only [↓reduceIte, List.any_eq_true]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨⟨i,hi⟩, List.mem_finRange _, by simpa [hi] using h⟩
    · rintro ⟨i, _, h⟩
      exact ⟨i.val, i.isLt, by simpa [i.isLt] using h⟩

private theorem quant_result (ctx : FormulaContext C N B input records W) (hB : N+2 ≤ B)
    (p : Formula L negative (n+1)) (disj : Bool) (hp : Contract ctx p)
    (env : Fin n → ℕ) (dst fresh : ℕ) (σ : Store) (η : Fin n → Fin (N+2))
    (hd : dst < fresh) (he : ∀ i, env i < fresh ∧ env i ≠ dst)
    (cap : localIndex N (fresh + (2 + scratchWidth p)) ≤ B)
    (cover : ∀ a, formulaFoot N dst fresh (2 + scratchWidth p) a → W a)
    (hz : σ 0 = N) (hinv : ctx.holds σ) (hval : StoreValuesLe B σ)
    (matchEnv : EnvMatches N σ env η) :
    FormulaResult N B ctx.holds (formulaFoot N dst fresh (2 + scratchWidth p))
      (quantifier disj dst fresh (compileFormula C p (Fin.cases fresh env) (fresh+1) (fresh+2)))
      σ dst (if disj then (List.finRange (N+2)).any (fun i => p.eval input records (Fin.cases i η))
        else (List.finRange (N+2)).all (fun i => p.eval input records (Fin.cases i η))) := by
  let F := formulaFoot N dst fresh (2 + scratchWidth p)
  let G : ℕ → Bool := fun j => if hj : j < N+2 then p.eval input records (Fin.cases ⟨j,hj⟩ η) else false
  let child := compileFormula C p (Fin.cases fresh env) (fresh+1) (fresh+2)
  let body := quantBody disj dst (fresh+1) child
  let init := (localWrite dst (.const (boolNat (!disj)))).eval σ
  have hidx : localIndex N fresh ≤ B := by unfold localIndex at *; omega
  have hdst : localIndex N dst ≤ B := by unfold localIndex at *; omega
  have hdmem : F (localIndex N dst) := mem_dst ..
  have himem : F (localIndex N fresh) := mem_scratch (Nat.le_refl _) (by omega)
  have hcapChild : localIndex N (fresh+2+scratchWidth p) ≤ B := by
    unfold localIndex at *
    omega
  have childFoot : ∀ a, formulaFoot N (fresh+1) (fresh+2) (scratchWidth p) a → F a := by
    intro a h
    simp only [F, formulaFoot, localIndex] at h ⊢
    omega
  have protectChild (i : Fin (n+1)) :
      Fin.cases fresh env i < fresh+2 ∧ Fin.cases fresh env i ≠ fresh+1 := by
    cases i using Fin.cases with
    | zero => change fresh < fresh + 2 ∧ fresh ≠ fresh + 1; omega
    | succ i => simpa using (show env i < fresh+2 ∧ env i ≠ fresh+1 from by
        have := (he i).1; omega)
  have start := write_result (F := F) ctx (by omega) hz hinv hval hdmem cover hdst
    (BX.const (!disj) (by omega))
  have initLength : init 0 = N := start.effect.lengthCell
  have startIx := write_effect (F := F) ctx (by omega) initLength
    start.effect.invariant start.effect.values himem cover hidx
    (show ExprBoundedIn B init (.const 0) from Nat.zero_le _)
  have initIxLength : (localWrite fresh (.const 0)).eval init 0 = N :=
    startIx.lengthCell
  let I (i : ℕ) (τ : Store) : Prop :=
    τ 0 = N ∧ ctx.holds τ ∧ StoreValuesLe B τ ∧ SameOff F σ τ ∧
      τ (localIndex N fresh) = i ∧ τ (localIndex N dst) = boolNat (prefixValue disj G i)
  have startInv : I 0 ((localWrite fresh (.const 0)).eval init) := by
    refine ⟨startIx.lengthCell, startIx.invariant, startIx.values,
      start.effect.frame.trans startIx.frame, ?_, ?_⟩
    · rw [localWrite_eval, initLength, writeReg_same, Expr.eval_const]
    · have separate : localIndex N dst ≠ localIndex (init 0) fresh := by
        rw [initLength]
        exact fun h => hd.ne (localIndex_injective N h)
      rw [localWrite_frame _ _ _ _ separate]
      exact start.result
  have hbound : wordSize.eval ((localWrite fresh (.const 0)).eval init) = N+2 := by
    rw [wordSize_eval, initIxLength]
  have loopBound : ExprBoundedIn B ((localWrite fresh (.const 0)).eval init) wordSize :=
    wordSize_bounded (by rw [initIxLength]; exact hB)
  have step (i : ℕ) (hi : i < wordSize.eval ((localWrite fresh (.const 0)).eval init))
      (τ : Store) (inv : I i τ) :
      I (i+1) ((localCounterStep fresh body).eval τ) ∧
        ProgramBoundedIn B τ (localCounterStep fresh body) := by
    have hik : i < N+2 := hbound ▸ hi
    obtain ⟨tz, tq, tv, tfr, ti, ta⟩ := inv
    let a : Fin (N+2) := ⟨i,hik⟩
    have env' : EnvMatches N τ (Fin.cases fresh env) (Fin.cases a η) := by
      intro j
      cases j using Fin.cases with
      | zero => exact ti
      | succ j => exact env_of_frame matchEnv he tfr j
    have got : FormulaResult N B ctx.holds (formulaFoot N (fresh+1) (fresh+2) (scratchWidth p))
        child τ (fresh+1) (p.eval input records (Fin.cases a η)) :=
      hp (Fin.cases fresh env) (fresh+1) (fresh+2) τ (Fin.cases a η) (by omega)
        protectChild hcapChild (fun a ha => cover a (childFoot a ha)) tz tq tv env'
    have oldValue : child.eval τ (localIndex N dst) = boolNat (prefixValue disj G i) :=
      (got.effect.frame _ (outside_low (by omega) (by omega))).trans ta
    have oldIx : child.eval τ (localIndex N fresh) = i :=
      (got.effect.frame _ (outside_low (by omega) (by omega))).trans ti
    have nextValue : G i = p.eval input records (Fin.cases a η) := by simp [G, hik, a]
    have childValue : child.eval τ (localIndex N (fresh+1)) = boolNat (G i) := by
      rw [nextValue]
      exact got.result
    have comb := combineExpr_ok (by omega)
      (bx_local got.effect.lengthCell cap (by omega) oldValue)
      (bx_local got.effect.lengthCell cap (by omega) childValue) disj
    have writeAcc := write_result (F := F) ctx (by omega) got.effect.lengthCell got.effect.invariant
      got.effect.values hdmem cover hdst comb
    have afterBody : FormulaEffect N B ctx.holds F body τ :=
      FormulaEffect.seq (got.effect.weaken childFoot) writeAcc.effect
    have bodyIx : body.eval τ (localIndex N fresh) = i := by
      simp only [body, quantBody, eval_seq]
      have separate : localIndex N fresh ≠ localIndex (child.eval τ 0) dst := by
        rw [got.effect.lengthCell]
        exact fun h => hd.ne (localIndex_injective N h).symm
      exact (localWrite_frame dst _ (child.eval τ) _ separate).trans oldIx
    have nextIndex : (localRead fresh).eval (body.eval τ) + 1 ≤ B := by
      rw [localRead_eval, afterBody.lengthCell, bodyIx]
      omega
    have incBound : ExprBoundedIn B (body.eval τ) (.add (localRead fresh) (.const 1)) :=
      ⟨localRead_bounded (afterBody.lengthCell.symm ▸ hidx),
        (show 1 ≤ B by omega), nextIndex⟩
    have afterInc := write_effect (F := F) ctx (by omega) afterBody.lengthCell afterBody.invariant
      afterBody.values himem cover hidx incBound
    have afterStep : FormulaEffect N B ctx.holds F (localCounterStep fresh body) τ :=
      FormulaEffect.seq afterBody afterInc
    refine ⟨⟨afterStep.lengthCell, afterStep.invariant, afterStep.values,
      tfr.trans afterStep.frame, ?_, ?_⟩, afterStep.bounded⟩
    · simp [localCounterStep_eval, afterBody.lengthCell, bodyIx]
    · have separate : localIndex N dst ≠ localIndex (body.eval τ 0) fresh := by
        rw [afterBody.lengthCell]
        exact fun h => hd.ne (localIndex_injective N h)
      rw [localCounterStep, eval_seq, localWrite_frame _ _ _ _ separate]
      simpa only [body, quantBody, eval_seq, prefixValue] using writeAcc.result
  have finish := localCounter_invariant fresh wordSize body init B I startInv loopBound
    (initLength.symm ▸ hidx) step
  rw [hbound] at finish
  have ev : (quantifier disj dst fresh child).eval σ = (localCounter fresh wordSize body).eval init := by
    rw [quantifier, eval_seq]
  obtain ⟨⟨sz, hl, hv, fr, _, out⟩, bnd⟩ := finish
  refine ⟨⟨⟨start.effect.bounded, bnd⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ev]
    exact sz
  · rw [ev]
    exact fr
  · rw [ev]
    exact hl
  · rw [ev]
    exact hv
  · rw [ev, out]
    exact congrArg boolNat (prefix_finRange disj (N+2)
      (fun i => p.eval input records (Fin.cases i η)))

private theorem proveContract (ctx : FormulaContext C N B input records W) (hB : N+2 ≤ B)
    (f : Formula L negative n) : Contract ctx f := by
  induction f with
  | truth =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd _ cap cover h0 hq hv _
    exact bounded_atom ctx hd cap cover h0 hq hv hB (BX.const true (by omega))
  | falsity =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd _ cap cover h0 hq hv _
    exact bounded_atom ctx hd cap cover h0 hq hv hB (BX.const false (by omega))
  | equal i j =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd he cap cover h0 hq hv em
    exact bounded_atom ctx hd cap cover h0 hq hv hB
      (bx_env_eq h0 cap (fun i => (he i).1) em i j)
  | unequal i j =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd he cap cover h0 hq hv em
    have h := (bx_env_eq h0 cap (fun i => (he i).1) em i j).bNot (by omega)
    simpa only [compileFormula, scratchWidth, Formula.eval, decide_not] using
      bounded_atom ctx hd cap cover h0 hq hv hB h
  | less i j =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd he cap cover h0 hq hv em
    exact bounded_atom ctx hd cap cover h0 hq hv hB
      (bx_env_lt h0 cap (fun i => (he i).1) em i j)
  | notLess i j =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd he cap cover h0 hq hv em
    have h := (bx_env_lt h0 cap (fun i => (he i).1) em i j).bNot (by omega)
    simpa only [compileFormula, scratchWidth, Formula.eval, decide_not] using
      bounded_atom ctx hd cap cover h0 hq hv hB h
  | input i args =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd he cap cover h0 hq hv em
    exact bounded_atom ctx hd cap cover h0 hq hv hB
      (ctx.input_ok σ hq h0 hv i _ _ (bx_env_args h0 cap (fun i => (he i).1) em args))
  | notInput i args =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd he cap cover h0 hq hv em
    have h := ctx.input_ok σ hq h0 hv i _ _ (bx_env_args h0 cap (fun i => (he i).1) em args)
    exact bounded_atom ctx hd cap cover h0 hq hv hB (h.bNot (by omega))
  | record i args =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd he cap cover h0 hq hv em
    exact bounded_atom ctx hd cap cover h0 hq hv hB
      (ctx.record_ok σ hq h0 hv i _ _ (bx_env_args h0 cap (fun i => (he i).1) em args))
  | notRecord hn i args =>
    simp only [Contract, scratchWidth, Nat.add_zero, compileFormula, Formula.eval]
    intro env dst fresh σ η hd he cap cover h0 hq hv em
    have h := ctx.record_ok σ hq h0 hv i _ _ (bx_env_args h0 cap (fun i => (he i).1) em args)
    simpa only [compileFormula, scratchWidth, Formula.eval, decide_not] using
      bounded_atom ctx hd cap cover h0 hq hv hB (h.bNot (by omega))
  | conj p q hp hq =>
    simpa only [Contract, scratchWidth, compileFormula, Formula.eval, combine, Bool.false_eq_true, ↓reduceIte]
      using binary_result ctx hB p q false hp hq
  | disj p q hp hq =>
    simpa only [Contract, scratchWidth, compileFormula, Formula.eval, combine, ↓reduceIte]
      using binary_result ctx hB p q true hp hq
  | all p hp =>
    simpa only [Contract, scratchWidth, compileFormula, Formula.eval, Bool.false_eq_true, ↓reduceIte]
      using quant_result ctx hB p false hp
  | ex p hp =>
    simpa only [Contract, scratchWidth, compileFormula, Formula.eval, ↓reduceIte]
      using quant_result ctx hB p true hp

/-- The machine formula realization agrees with the positive first-order
interpreter and keeps every intermediate address and operand bounded. -/
theorem compileFormula_spec (ctx : FormulaContext C N B input records W)
    (f : Formula L negative n) (env : Fin n → ℕ) (dst fresh : ℕ)
    (σ : Store) (η : Fin n → Fin (N+2)) (hB : N+2 ≤ B)
    (hd : dst < fresh) (he : ∀ i, env i < fresh ∧ env i ≠ dst)
    (cap : localIndex N (fresh + scratchWidth f) ≤ B)
    (cover : ∀ a, formulaFoot N dst fresh (scratchWidth f) a → W a)
    (hz : σ 0 = N) (hinv : ctx.holds σ) (hval : StoreValuesLe B σ)
    (matchEnv : ∀ i, σ (localIndex N (env i)) = (η i).val) :
    FormulaResult N B ctx.holds (formulaFoot N dst fresh (scratchWidth f))
      (compileFormula C f env dst fresh) σ dst (f.eval input records η) :=
  proveContract ctx hB f env dst fresh σ η hd he cap cover hz hinv hval matchEnv

end UniversalSatNote.Machine
