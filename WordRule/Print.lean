import WordRule.Scan

/-! A small output language. Each command is checked against the same
    input word, and appends its value at the output cursor. -/
namespace WordRule.Coding

open NPComplete.CookLevin (pairBits)
open NPComplete.BoundedWhile NPComplete.RAMToTM

structure View (z w pre : Word) (s : Store) : Prop where
  bits : BitsFrom s (src z w) (pairBits z w)
  num : s 0 = length z w
  base : s 3 = src z w
  size : s 4 = z.length
  init : s 5 = front z
  pos : s 2 = 64+pre.length
  output : BitsFrom s 64 pre
  values : StoreValuesLe (maxCell z w) s

variable {z w pre : Word} {s : Store} {i : ℕ} {p q : Program} {xs ys : Word}

theorem View.index (h : View z w pre s) (i : ℕ) (cap : i ≤ maxCell z w) :
    View z w pre (writeReg s 7 i) := by
  have gap := enough z w
  refine ⟨bitsFrom_of_eq_on (fun j _ => writeReg_diff _ _ _ _ (by omega)) h.bits,
    ?_,?_,?_,?_,?_,bitsFrom_of_eq_on (fun j _ => writeReg_diff _ _ _ _ (by omega)) h.output,
    limit_write h.values cap 7⟩
  all_goals simp [writeReg,h.num,h.base,h.size,h.init,h.pos]

def Emits (z w : Word) (p : Program) (xs : Word) : Prop :=
  ∀ (s : Store) (pre : Word), View z w pre s → 64+pre.length+xs.length ≤ src z w →
    View z w (pre++xs) (p.eval s) ∧ Small (maxCell z w) s p

def AtIndex (z w : Word) (i : ℕ) (p : Program) (xs : Word) : Prop :=
  ∀ (s : Store) (pre : Word), View z w pre s → s 7=i → 64+pre.length+xs.length ≤ src z w →
    View z w (pre++xs) (p.eval s) ∧ p.eval s 7=i ∧ Small (maxCell z w) s p

theorem Emits.seq (a : Emits z w p xs) (b : Emits z w q ys) :
    Emits z w (.seq p q) (xs++ys) := by
  intro s pre h room
  rw [List.length_append] at room
  obtain ⟨one,ok⟩ := a s pre h (by omega)
  obtain ⟨two,done⟩ := b _ _ one (by rw [List.length_append];omega)
  rw [eval_seq,← List.append_assoc]
  exact ⟨two,ok,done⟩

theorem AtIndex.seq (a : AtIndex z w i p xs) (b : AtIndex z w i q ys) :
    AtIndex z w i (.seq p q) (xs++ys) := by
  intro s pre h atI room
  rw [List.length_append] at room
  obtain ⟨one,same,ok⟩ := a s pre h atI (by omega)
  obtain ⟨two,kept,done⟩ := b _ _ one same (by rw [List.length_append];omega)
  rw [eval_seq,← List.append_assoc]
  exact ⟨two,kept,ok,done⟩

def putBit (e : Expr) := Program.seq (.assignInd (.reg 2) e) (incr 2)

theorem place (e : Expr) (b : Bool) (view : View z w pre s)
    (bit : e.eval s=bn b) (room : 64+pre.length+([b]:Word).length ≤ src z w) :
    View z w (pre++[b]) ((putBit e).eval s) ∧
    (putBit e).eval s 7 = s 7 ∧ Small (maxCell z w) s (putBit e) := by
  rw [List.length_singleton] at room
  let τ := writeReg s (64+pre.length) (bn b)
  let υ := writeReg τ 2 (64+pre.length+1)
  have cap : src z w ≤ maxCell z w := Nat.le_add_right _ _
  have val : bn b ≤ 1 := by cases b <;> decide
  have one : StoreValuesLe (maxCell z w) τ := limit_write view.values (by omega) _
  have leave (a : ℕ) (diff : a≠2) (safe : a≠64+pre.length) : υ a=s a := by
    unfold υ τ
    rw [writeReg_diff _ _ _ _ diff,writeReg_diff _ _ _ _ safe]
  have old : BitsFrom υ 64 pre :=
    bitsFrom_of_eq_on (fun j hj => leave _ (by omega) (by omega)) view.output
  have last : BitsFrom υ (64+pre.length) [b] := by
    intro j hj
    have zero : j=0 := by simpa using hj
    subst j
    change υ (64+pre.length+0) = bn b
    simp [υ,τ,writeReg,show 64+pre.length≠2 by omega]
  have same : (putBit e).eval s = υ := by
    rw [putBit,eval_seq,incr_eval,eval_assignInd,Expr.eval_reg,view.pos,bit]
    change writeReg τ 2 (τ 2 + 1)=υ
    have pos : τ 2 = s 2 := writeReg_diff _ _ _ _ (by omega)
    rw [pos,view.pos]
  have visited : Small (maxCell z w) s (putBit e) := by
    simp only [putBit,Small,eval_assignInd,Expr.eval_reg,view.pos,bit,incr]
    exact ⟨view.values,one⟩
  rw [same]
  refine ⟨⟨bitsFrom_of_eq_on (fun j _ => leave _ (by omega) (by omega)) view.bits,
    (leave _ (by decide) (by omega)).trans view.num,(leave _ (by decide) (by omega)).trans view.base,
    (leave _ (by decide) (by omega)).trans view.size,(leave _ (by decide) (by omega)).trans view.init,
    ?_,old.append last,limit_write one (by omega) _⟩,leave _ (by decide) (by omega),visited⟩
  simp [υ,Nat.add_assoc]

theorem AtIndex.bit (e : Expr) (b : Bool)
    (value : ∀ s pre, View z w pre s → s 7=i → e.eval s=bn b) :
    AtIndex z w i (putBit e) [b] := by
  intro s pre h index room
  obtain ⟨done,fixed,hits⟩ := place e b h (value _ _ h index) room
  exact ⟨done,fixed.trans index,hits⟩

theorem constant (b : Bool) : Emits z w (putBit (.const (bn b))) [b] := by
  intro s pre h room
  have eq := place (.const (bn b)) b h rfl room
  exact ⟨eq.1,eq.2.2⟩

theorem literal (b : Bool) : AtIndex z w i (putBit (.const (bn b))) [b] :=
  AtIndex.bit _ _ (fun _ _ _ _ => rfl)

def stream (e : Expr) (p : Program) :=
  Program.seq (.assign 7 (.const 0)) (.forN e (.seq p (incr 7)))

theorem stream_scan {e : Expr} (h : ScanFree p) : ScanFree (stream e p) :=
  ⟨trivial,h,trivial⟩

theorem stream_correct (e : Expr) (g : Bool → Word)
    (size : ∀ s pre, View z w pre s → e.eval s=xs.length)
    (fit : xs.length ≤ maxCell z w)
    (works : ∀ i, (h : i < xs.length) → AtIndex z w i p (g xs[i])) :
    Emits z w (stream e p) (xs.flatMap g) := by
  intro s pre h room
  let init := writeReg s 7 0
  let body := Program.seq p (incr 7)
  let I (i : ℕ) (τ : Store) :=
    View z w (pre ++ (xs.take i).flatMap g) τ ∧ τ 7=i
  have loaded : View z w pre init := h.index _ (Nat.zero_le _)
  have n := size init pre loaded
  have beginAt : I 0 init := by simpa [I,init,writeReg] using loaded
  have advance (j : ℕ) (hj : j < e.eval init) (τ : Store) (prev : I j τ) :
      I (j+1) (body.eval τ) ∧ Small (maxCell z w) τ body := by
    rw [n] at hj
    have bound : ((xs.take (j+1)).flatMap g).length ≤ (xs.flatMap g).length := by
      have eq : (xs.take (j+1)).flatMap g ++ (xs.drop (j+1)).flatMap g = xs.flatMap g := by
        rw [← List.flatMap_append,List.take_append_drop]
      have total := congrArg List.length eq
      rw [List.length_append] at total
      omega
    rw [List.take_succ_eq_append_getElem hj,List.flatMap_append,List.flatMap_singleton,
        List.length_append] at bound
    obtain ⟨after,kept,ok⟩ := works j hj τ _ prev.1 prev.2 (by
      rw [List.length_append];omega)
    have go : Small (maxCell z w) τ body := ⟨ok,after.values⟩
    refine ⟨?_,go⟩
    unfold I body
    rw [eval_seq,incr_eval,kept,List.take_succ_eq_append_getElem hj,List.flatMap_append,
      List.flatMap_singleton,← List.append_assoc]
    exact ⟨after.index _ (by omega),writeReg_same _ _ _⟩
  obtain ⟨done,ok⟩ := repeat_checked body init e _ I loaded.values beginAt advance
  rw [n] at done
  have last : View z w (pre++xs.flatMap g) ((Program.forN e body).eval init) := by
    simpa using done.1
  simp only [stream,eval_seq,eval_assign,Expr.eval_const]
  refine ⟨last,?_⟩
  simp only [Small,eval_assign,Expr.eval_const] at *
  exact ⟨h.values,ok⟩

end WordRule.Coding
