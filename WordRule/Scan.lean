import WordRule.Questions
import WordRule.Bounds

/-! Read the length of the query and the unary length of the written prefix.
    Both counters operate on the unchanged input code. -/
namespace WordRule.Coding

open NPComplete.CookLevin (pairBits pairBits_length)
open NPComplete.BoundedWhile NPComplete.RAMToTM

def bn (b : Bool) := if b then 1 else 0

theorem base_at (s : Store) (n : ℕ) (z w : Word) (loaded : BitsFrom s n (pairBits z w))
    (j : ℕ) (le : j ≤ z.length) :
    s (n+2*j) = (if j < z.length then 1 else 0) ∧
    ∀ h : j < z.length, s (n+2*j+1) = bn z[j] := by
  induction z generalizing n j with
  | nil =>
    have eq := Nat.eq_zero_of_le_zero le
    subst j
    have h := loaded 0 (by simp [pairBits])
    simpa [pairBits] using h
  | cons a z ih =>
    have dec : pairBits (a::z) w = [true,a] ++ pairBits z w := by simp [pairBits]
    rw [dec] at loaded
    cases j with
    | zero =>
      have t := loaded 0 (by simp)
      have v := loaded 1 (by simp)
      simpa [bn] using And.intro t v
    | succ j =>
      have right : BitsFrom s (n+2) (pairBits z w) := (bitsFrom_append _ _ _ _ loaded).2
      have h := ih (n+2) right j (Nat.le_of_succ_le_succ le)
      rw [show n+2*(j+1) = n+2+2*j by omega]
      simpa using h

theorem after_marker (s : Store) (n : ℕ) (z w : Word) (loaded : BitsFrom s n (pairBits z w))
    (j : ℕ) (lt : j < w.length) : s (n+2*z.length+1+j) = bn w[j] := by
  have h := (bitsFrom_append _ _ _ w loaded).2
  have eq : ((z.flatMap fun b => [true,b]) ++ [false]).length = 2*z.length+1 := by
    simpa only [pairBits,List.length_append,List.length_nil,Nat.add_zero] using pairBits_length z []
  rw [eq,← Nat.add_assoc] at h
  exact h j lt

def length (z w : Word) := (pairBits z w).length
def src (z w : Word) := producerSourceBase (length z w)
def maxCell (z w : Word) := src z w + length z w

theorem enough (z w : Word) : 64 + 4*length z w + 6 ≤ src z w := by
  exact producerSourceBase_output_room _

structure Loaded (z w : Word) (s : Store) : Prop where
  bits : BitsFrom s (src z w) (pairBits z w)
  num : s 0=length z w
  out : s 2=64
  base : s 3=src z w
  bounded : StoreValuesLe (maxCell z w) s

theorem start (z w : Word) :
    Loaded z w (producerPrelude.eval (bitInputStore (pairBits z w))) := by
  obtain ⟨b,n,o,c,_⟩ := producerPrelude_correct (pairBits z w)
  exact ⟨b,n,o,c,producerPrelude_storeValuesLe _ le_rfl⟩

theorem Loaded.write {z w : Word} {s : Store} (l : Loaded z w s) (r v : ℕ)
    (low : 4 ≤ r) (short : r ≤ 7) (val : v ≤ maxCell z w) :
    Loaded z w (writeReg s r v) := by
  have gap := enough z w
  refine ⟨bitsFrom_of_eq_on (fun i _ => writeReg_diff _ _ _ _ (by omega)) l.bits,?_,?_,?_,
    limit_write l.bounded val r⟩
  · rw [writeReg_diff _ _ _ _ (by omega),l.num]
  · rw [writeReg_diff _ _ _ _ (by omega),l.out]
  · rw [writeReg_diff _ _ _ _ (by omega),l.base]

def increment (r : ℕ) (e : Expr) : Program := .assign r (.add (.reg r) e)
def countUp (r : ℕ) (e : Expr) : Program :=
  .seq (.assign r (.const 0)) (.forN (.reg 0) (increment r e))

theorem count_correct (z w : Word) (r endAt : ℕ) (e : Expr) (s : Store)
    (hr : 4 ≤ r) (hs : r ≤ 7) (old : Loaded z w s) (room : endAt ≤ length z w)
    (body : ∀ τ, Loaded z w τ → τ r ≤ endAt →
        e.eval τ = if τ r < endAt then 1 else 0) :
    let done := (countUp r e).eval s
    Loaded z w done ∧ done r=endAt ∧ (∀ a, a≠r → done a=s a) ∧
    Small (maxCell z w) s (countUp r e) := by
  let init := writeReg s r 0
  let I (j : ℕ) (τ : Store) :=
    Loaded z w τ ∧ τ r=min j endAt ∧ ∀ a, a≠r → τ a=s a
  have li : Loaded z w init := old.write r _ hr hs (Nat.zero_le _)
  have first : I 0 init :=
    ⟨li,by simp [init],fun a diff => writeReg_diff _ _ _ _ diff⟩
  have hop (j : ℕ) (_ : j < (Expr.reg 0).eval init) (τ : Store) (prev : I j τ) :
      I (j+1) ((increment r e).eval τ) ∧ Small (maxCell z w) τ (increment r e) := by
    obtain ⟨load,atJ,keep⟩ := prev
    have inc := body _ load (by omega)
    have val : τ r + e.eval τ = min (j+1) endAt := by
      rw [inc]
      split <;> omega
    refine ⟨?_,load.bounded⟩
    simp only [increment,eval_assign,Expr.eval_add,Expr.eval_reg,val]
    exact ⟨load.write r _ hr hs (by unfold maxCell;omega),by simp,
      fun a diff => (writeReg_diff _ _ _ _ diff).trans (keep a diff)⟩
  have checked := repeat_checked (increment r e) init (.reg 0) (maxCell z w) I
    li.bounded first hop
  have last : min ((Expr.reg 0).eval init) endAt=endAt := by
    rw [Expr.eval_reg,li.num,Nat.min_eq_right room]
  simp only [countUp,eval_seq,eval_assign,Expr.eval_const,Small]
  exact ⟨checked.1.1,checked.1.2.1.trans last,checked.1.2.2,old.bounded,checked.2⟩

def tag (r : ℕ) : Expr := .regInd (.add (.reg 3) (.mul (.const 2) (.reg r)))
def leading : Expr := .mul (tag 5)
  (.regInd (.add (.add (.reg 3) (.mul (.const 2) (.reg 5))) (.const 1)))

def counters := Program.seq (countUp 4 (tag 4)) (countUp 5 leading)

theorem preamble (z w : Word) (s : Store) (old : Loaded z w s) :
    let τ := counters.eval s
    Loaded z w τ ∧ τ 4=z.length ∧ τ 5=front z ∧ Small (maxCell z w) s counters := by
  have size : z.length ≤ length z w := by rw [length,pairBits_length];omega
  have first := count_correct z w 4 z.length (tag 4) s (by decide) (by decide)
    old size (by
      intro τ load le
      simp only [tag,Expr.eval_regInd,Expr.eval_add,Expr.eval_reg,Expr.eval_mul,
        Expr.eval_const,load.base]
      exact (base_at _ _ _ _ load.bits _ le).1)
  have second := count_correct z w 5 (front z) leading _ (by decide) (by decide)
    first.1 ((front_le z).trans size) (by
      intro τ load le
      obtain ⟨a,b⟩ := base_at _ _ _ _ load.bits (τ 5) (le.trans (front_le z))
      simp only [leading,tag,Expr.eval_regInd,Expr.eval_add,Expr.eval_reg,Expr.eval_mul,
        Expr.eval_const,load.base,a]
      by_cases lt : τ 5 < z.length
      · have val := header z lt le
        rw [b lt]
        simp [lt,bn,val]
      · have h := front_le z
        simp [lt,show ¬τ 5 < front z by omega])
  simp only [counters,eval_seq,Small]
  exact ⟨second.1,(second.2.2.1 4 (by decide)).trans first.2.1,second.2.1,
    first.2.2.2,second.2.2.2⟩

theorem counters_scan : ScanFree counters := by
  simp [counters,countUp,increment,ScanFree]

end WordRule.Coding
