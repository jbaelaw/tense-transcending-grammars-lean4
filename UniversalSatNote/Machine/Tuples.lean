import UniversalSatNote.Machine.Primitives

/-! Fixed-length tuples are addresses in the dense record tables. -/
namespace UniversalSatNote.Machine

open NPComplete.BoundedWhile (Expr Program Store)
open NPComplete.RAMToTM (ExprBoundedIn ProgramBoundedIn ScanFree)

/-- Little-endian address of a tuple in radix `m`. -/
def tupleRank {m : ℕ} : {k : ℕ} → (Fin k → Fin m) → ℕ
  | 0, _ => 0
  | k + 1, xs => (xs 0).val + m * tupleRank (fun i : Fin k => xs i.succ)

@[simp] theorem tupleRank_cases {m k : ℕ} (x : Fin m) (xs : Fin k → Fin m) :
    tupleRank (Fin.cases x xs) = x.val + m * tupleRank xs := rfl

private theorem digit_add_mul_lt {d radix high bound : ℕ} (hd : d < radix)
    (hh : high < bound) : d + radix * high < bound * radix := by
  have h₁ : radix * (high + 1) ≤ radix * bound :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)
  rw [Nat.mul_add, Nat.mul_one] at h₁
  rw [Nat.mul_comm bound radix]
  omega

theorem tupleRank_lt {m k : ℕ} (xs : Fin k → Fin m) : tupleRank xs < m ^ k := by
  induction k with
  | zero => simp [tupleRank]
  | succ k ih =>
    rw [tupleRank, Nat.pow_succ]
    exact digit_add_mul_lt (xs 0).isLt (ih fun i => xs i.succ)

theorem tupleRank_injective {m k : ℕ} (hm : 0 < m) :
    Function.Injective (@tupleRank m k) := by
  induction k with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro x y h
    rw [tupleRank, tupleRank] at h
    have sameHead := congrArg (fun z : ℕ => z % m) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).isLt,
      Nat.mod_eq_of_lt (y 0).isLt] at sameHead
    rw [sameHead] at h
    have sameTail := ih (Nat.mul_left_cancel hm (Nat.add_left_cancel h))
    funext i
    induction i using Fin.cases with
    | zero => exact Fin.ext sameHead
    | succ i => exact congrFun sameTail i

/-- An arithmetic expression evaluating the same mixed-radix address. Its
syntax has fixed size because the arity is fixed when compiling a rule. -/
def tupleExpr (radix : Expr) : {k : ℕ} → (Fin k → Expr) → Expr
  | 0, _ => .const 0
  | k + 1, env => .add (env 0) (.mul radix (tupleExpr radix (fun i : Fin k => env i.succ)))

theorem tupleExpr_eval {m k : ℕ} (radix : Expr) (env : Fin k → Expr) (σ : Store)
    (xs : Fin k → Fin m) (hm : radix.eval σ = m) (hxs : ∀ i, (env i).eval σ = (xs i).val) :
    (tupleExpr radix env).eval σ = tupleRank xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tupleExpr, tupleRank, Expr.eval_add, Expr.eval_mul, hxs, hm]
    rw [ih (fun i => env i.succ) (fun i => xs i.succ) (fun i => hxs i.succ)]

theorem tupleExpr_eval_lt {k : ℕ} (radix : Expr) (env : Fin k → Expr) (σ : Store)
    (hEnv : ∀ i, (env i).eval σ < radix.eval σ) :
    (tupleExpr radix env).eval σ < (radix.eval σ) ^ k := by
  let xs : Fin k → Fin (radix.eval σ) := fun i => ⟨(env i).eval σ, hEnv i⟩
  rw [tupleExpr_eval radix env σ xs rfl (fun _ => rfl)]
  exact tupleRank_lt xs

theorem tupleExpr_bounded {B k : ℕ} (radix : Expr) (env : Fin k → Expr) (σ : Store)
    (hr : ExprBoundedIn B σ radix) (hrPos : 1 ≤ radix.eval σ)
    (hEnv : ∀ i, ExprBoundedIn B σ (env i) ∧ (env i).eval σ < radix.eval σ)
    (hPow : (radix.eval σ) ^ k ≤ B) : ExprBoundedIn B σ (tupleExpr radix env) := by
  induction k with
  | zero => exact Nat.zero_le B
  | succ k ih =>
    let tail : Fin k → Expr := fun i => env i.succ
    have hTail : ∀ i, ExprBoundedIn B σ (tail i) ∧ (tail i).eval σ < radix.eval σ :=
      fun i => hEnv i.succ
    have hTailPow : (radix.eval σ) ^ k ≤ B := calc
      (radix.eval σ) ^ k = (radix.eval σ) ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ (radix.eval σ) ^ k * radix.eval σ := Nat.mul_le_mul_left _ hrPos
      _ = (radix.eval σ) ^ (k + 1) := (Nat.pow_succ _ _).symm
      _ ≤ B := hPow
    have hPartial := ih tail hTail hTailPow
    have hValue := (tupleExpr_eval_lt radix env σ (fun i => (hEnv i).2)).le.trans hPow
    change ExprBoundedIn B σ (.add (env 0) (.mul radix (tupleExpr radix tail)))
    exact ⟨(hEnv 0).1, ⟨hr, hPartial, by
      exact (Nat.le_add_left _ _).trans hValue⟩, hValue⟩

/-- Execute the body once for every tuple, using consecutive local roles
`r, ..., r+k-1` as the coordinates. -/
def tupleLoop : ℕ → ℕ → Program → Program
  | 0, _, body => body
  | k + 1, r, body => localCounter r wordSize (tupleLoop k (r + 1) body)

theorem tupleLoop_scanFree (k r : ℕ) {body : Program} (hBody : ScanFree body) :
    ScanFree (tupleLoop k r body) := by
  induction k generalizing r with
  | zero => exact hBody
  | succ k ih => exact localCounter_scanFree r wordSize (ih (r + 1))

private def visitedRows {m k : ℕ} (i : ℕ) (tail : Set (Fin k → Fin m)) :
    Set (Fin (k + 1) → Fin m) :=
  {xs | (xs 0).val < i ∨ (xs 0).val = i ∧ (fun j => xs j.succ) ∈ tail}

private theorem visitedRows_zero_empty {m k : ℕ} :
    visitedRows (m := m) (k := k) 0 ∅ = ∅ := by
  ext a
  simp [visitedRows]

private theorem visitedRows_full {m k : ℕ} :
    visitedRows (m := m) (k := k) m ∅ = Set.univ := by
  ext a
  simp [visitedRows]

private theorem visitedRows_next {m k : ℕ} (i : ℕ) :
    visitedRows (m := m) (k := k) i Set.univ = visitedRows (i + 1) ∅ := by
  ext a
  simp [visitedRows]
  omega

private theorem visitedRows_insert {m k : ℕ} (d : Fin m) (xs : Fin k → Fin m)
    (A : Set (Fin k → Fin m)) :
    visitedRows d.val (insert xs A) = insert (Fin.cases d xs) (visitedRows d.val A) := by
  ext t
  simp only [visitedRows, Set.mem_ofPred_eq, Set.mem_insert_iff]
  have eqTuple : t = Fin.cases d xs ↔ (t 0).val = d.val ∧ (fun j => t j.succ) = xs := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, ht⟩
      funext i
      induction i using Fin.cases with
      | zero => exact Fin.ext h0
      | succ i => exact congrFun ht i
  rw [eqTuple]
  constructor
  · rintro (h | ⟨h, ht | ht⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨h, ht⟩
    · exact Or.inr (Or.inr ⟨h, ht⟩)
  · rintro (⟨h, ht⟩ | h | ⟨h, ht⟩)
    · exact Or.inr ⟨h, Or.inl ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inr ht⟩

/-- The compiler can maintain any row invariant that is insensitive to
the counter roles. The body must establish the current row without changing
its coordinates. The result covers the whole finite tuple space. -/
theorem tupleLoop_correct (k r N B : ℕ) (body : Program)
    (I : Set (Fin k → Fin (N + 2)) → Store → Prop) (start : Store)
    (hInit : I ∅ start)
    (hLen : ∀ A σ, I A σ → σ 0 = N)
    (hDomain : N + 2 ≤ B)
    (hSlots : ∀ s, r ≤ s → s < r + k → localIndex N s ≤ B)
    (hScratch : ∀ A σ s e, I A σ → r ≤ s → s < r + k → e.eval σ ≤ B →
      I A ((localWrite s e).eval σ))
    (hRow : ∀ A σ a, I A σ → (∀ i : Fin k, (localRead (r + i.val)).eval σ = (a i).val) →
      I (insert a A) (body.eval σ) ∧ ProgramBoundedIn B σ body ∧
        ∀ i : Fin k, (localRead (r + i.val)).eval (body.eval σ) = (a i).val) :
    I Set.univ ((tupleLoop k r body).eval start) ∧
      ProgramBoundedIn B start (tupleLoop k r body) := by
  induction k generalizing r start with
  | zero =>
    let a : Fin 0 → Fin (N + 2) := Fin.elim0
    obtain ⟨out, bound, _⟩ := hRow ∅ start a hInit (fun i => Fin.elim0 i)
    have all : insert a (∅ : Set (Fin 0 → Fin (N + 2))) = Set.univ := by
      ext t
      have he : t = a := funext fun i => Fin.elim0 i
      simp [he]
    rw [all] at out
    exact ⟨out, bound⟩
  | succ k ih =>
    let rest := tupleLoop k (r + 1) body
    let J : ℕ → Store → Prop := fun i σ =>
      I (visitedRows i ∅) σ ∧ (localRead r).eval σ = i
    let entry := (localWrite r (.const 0)).eval start
    have hEntry : wordSize.eval entry = N + 2 := by
      simp only [entry, wordSize_eval, localWrite_cell0, hLen _ _ hInit]
    have hJ : J 0 entry := by
      rw [show J 0 entry ↔ I ∅ entry ∧ (localRead r).eval entry = 0 by
        simp only [J, visitedRows_zero_empty]]
      refine ⟨hScratch ∅ start r (.const 0) hInit le_rfl (by omega) (Nat.zero_le _), ?_⟩
      simpa only [entry, Expr.eval_const] using localWrite_local_same r (.const 0) start
    have hBound : ExprBoundedIn B entry wordSize := by
      apply wordSize_bounded
      simpa only [entry, localWrite_cell0, hLen _ _ hInit] using hDomain
    have hStart : localIndex (start 0) r ≤ B := by
      rw [hLen _ _ hInit]
      exact hSlots r le_rfl (by omega)
    have hNext : ∀ i < N + 2, ∀ τ, J i τ →
        J (i + 1) ((localCounterStep r rest).eval τ) ∧
          ProgramBoundedIn B τ (localCounterStep r rest) := by
      intro i hi τ current
      let d : Fin (N + 2) := ⟨i, hi⟩
      let K : Set (Fin k → Fin (N + 2)) → Store → Prop := fun A σ =>
        I (visitedRows i A) σ ∧ (localRead r).eval σ = i
      have hKSlots : ∀ s, r + 1 ≤ s → s < r + 1 + k → localIndex N s ≤ B :=
        fun s lo hi => hSlots s (by omega) (by omega)
      have hKScratch : ∀ A σ s e, K A σ → r + 1 ≤ s → s < r + 1 + k → e.eval σ ≤ B →
          K A ((localWrite s e).eval σ) := by
        intro A σ s e h lo hi val
        refine ⟨hScratch _ σ s e h.1 (by omega) (by omega) val, ?_⟩
        rw [localWrite_local_diff s r e σ (by omega)]
        exact h.2
      have hKRow : ∀ A σ a, K A σ →
          (∀ j : Fin k, (localRead (r + 1 + j.val)).eval σ = (a j).val) →
          K (insert a A) (body.eval σ) ∧ ProgramBoundedIn B σ body ∧
            ∀ j : Fin k, (localRead (r + 1 + j.val)).eval (body.eval σ) = (a j).val := by
        intro A σ a h coords
        let currentTuple : Fin (k + 1) → Fin (N + 2) := Fin.cases d a
        have idx (j : Fin k) : r + j.succ.val = r + 1 + j.val := by
          simp only [Fin.val_succ]
          omega
        have coords' (j : Fin (k + 1)) :
            (localRead (r + j.val)).eval σ = (currentTuple j).val := by
          induction j using Fin.cases with
          | zero => simpa only [Fin.val_zero, Nat.add_zero, currentTuple, Fin.cases_zero, d] using h.2
          | succ j =>
            simpa only [idx j, currentTuple, Fin.cases_succ] using coords j
        obtain ⟨hW, hB, hCoord⟩ := hRow (visitedRows i A) σ currentTuple h.1 coords'
        refine ⟨⟨?_, ?_⟩, hB, ?_⟩
        · rw [show i = d.val by rfl, visitedRows_insert]
          exact hW
        · simpa only [Fin.val_zero, Nat.add_zero, currentTuple, Fin.cases_zero, d]
            using hCoord (0 : Fin (k + 1))
        · intro j
          simpa only [idx j, currentTuple, Fin.cases_succ] using hCoord j.succ
      obtain ⟨done, bounded⟩ := ih (r + 1) K τ current
        (fun A σ h => hLen (visitedRows i A) σ h.1) hKSlots hKScratch hKRow
      have done' : I (visitedRows (i + 1) ∅) (rest.eval τ) := by
        have h : I (visitedRows i Set.univ) (rest.eval τ) := done.1
        rwa [visitedRows_next] at h
      have hv : (localRead r).eval (rest.eval τ) = i := done.2
      have hInc : (localRead r).eval (rest.eval τ) + 1 ≤ B := by
        rw [hv]
        omega
      have hAddr : localIndex (rest.eval τ 0) r ≤ B := by
        rw [hLen _ _ done']
        exact hSlots r le_rfl (by omega)
      refine ⟨⟨?_, ?_⟩, localCounterStep_bounded bounded hAddr hInc⟩
      · rw [localCounterStep, NPComplete.BoundedWhile.eval_seq]
        exact hScratch _ _ r _ done' le_rfl (by omega) hInc
      · rw [localCounterStep_local, hv]
    have h := localCounter_invariant r wordSize rest start B J hJ hBound hStart
      (fun i hi => hNext i (by simpa only [← hEntry] using hi))
    rw [show wordSize.eval ((localWrite r (.const 0)).eval start) = N + 2 from hEntry] at h
    obtain ⟨⟨out, _⟩, bound⟩ := h
    rw [visitedRows_full] at out
    exact ⟨out, bound⟩

end UniversalSatNote.Machine
