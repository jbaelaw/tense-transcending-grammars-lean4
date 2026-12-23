import WordRule.Print
import NPComplete.CookLevin.Tableau.TableauRamLoops

/-! Compute the pair sent to the underlying verifier. This adapter is
    total on every pair of bitstrings, including ill-formed state codes. -/
namespace WordRule.Coding

open NPComplete.CookLevin NPComplete.BoundedWhile NPComplete.RAMToTM

def minE (x y : Expr) := Expr.sub x (.sub x y)

theorem minE_eval (x y : Expr) (s : Store) :
    (minE x y).eval s = min (x.eval s) (y.eval s) := by
  simp only [minE,Expr.eval_sub];omega

def headWidth : Expr := .add (.reg 5) (.const 1)
def tailWidth : Expr := .sub (.reg 4) headWidth
def original : Expr := .sub tailWidth (.reg 5)
def written : Expr := minE (.reg 5) tailWidth
noncomputable def quota (p : Bound) : Expr := hornerExpr (coeffList p) original
noncomputable def kept (p : Bound) : Expr := minE (quota p) written
def offsetW : Expr := .add (.mul (.const 2) (.reg 4)) (.const 1)
noncomputable def extra (p : Bound) : Expr := minE (.sub (quota p) written) (.sub (.reg 0) offsetW)

def bitOf (e : Expr) : Expr := .regInd
  (.add (.add (.reg 3) (.mul (.const 2) e)) (.const 1))
def inputBit := bitOf (.add headWidth (.add (.reg 5) (.reg 7)))
def pastBit := bitOf (.add headWidth (.reg 7))
def extraBit : Expr := .regInd (.add (.add (.reg 3) offsetW) (.reg 7))

variable {z w pre : Word} {s : Store}

theorem original_eval (h : View z w pre s) : original.eval s=(input z).length := by
  simp only [original,tailWidth,headWidth,Expr.eval_sub,Expr.eval_add,Expr.eval_reg,
    Expr.eval_const,h.size,h.init,input,tail,List.length_drop]

theorem quota_eval (p : Bound) (h : View z w pre s) :
    (quota p).eval s=clock p (input z) := by
  rw [quota,hornerExpr_coeffList_eval,original_eval h]
  rfl

theorem written_eval (h : View z w pre s) : written.eval s=(past z).length := by
  simp only [written,minE_eval,tailWidth,headWidth,Expr.eval_sub,Expr.eval_add,
    Expr.eval_reg,Expr.eval_const,h.size,h.init,past,tail,List.length_take,List.length_drop]

theorem kept_eval (p : Bound) (h : View z w pre s) : (kept p).eval s=(first p z).length := by
  rw [kept,minE_eval,quota_eval p h,written_eval h,first,List.length_take]

theorem extra_eval (p : Bound) (h : View z w pre s) :
    (extra p).eval s=(rest p z w).length := by
  rw [extra,minE_eval,Expr.eval_sub,quota_eval p h,written_eval h,
    Expr.eval_sub,Expr.eval_reg,h.num,length,pairBits_length]
  simp only [offsetW,Expr.eval_reg,h.size,Expr.eval_add,Expr.eval_mul,Expr.eval_const,
    rest,List.length_take]
  omega

theorem input_eval (h : View z w pre s) {i : ℕ} (atI : s 7=i) (lt : i<(input z).length) :
    inputBit.eval s=bn (input z)[i] := by
  have inside : front z + 1 + (front z+i) < z.length := by
    simp only [input,tail,List.length_drop] at lt;omega
  simp only [inputBit,bitOf,headWidth,Expr.eval_regInd,Expr.eval_add,Expr.eval_reg,
    Expr.eval_const,Expr.eval_mul,h.base,h.init,atI,input,tail,List.getElem_drop]
  exact (base_at _ _ _ _ h.bits _ inside.le).2 inside

theorem first_eval (p : Bound) (h : View z w pre s) {i : ℕ} (atI : s 7=i)
    (lt : i<(first p z).length) : pastBit.eval s=bn (first p z)[i] := by
  have inside : front z + 1 + i < z.length := by
    simp only [first,past,tail,List.length_drop,List.length_take] at lt;omega
  simp only [pastBit,bitOf,headWidth,Expr.eval_regInd,Expr.eval_add,Expr.eval_reg,
    Expr.eval_const,Expr.eval_mul,h.base,h.init,atI,first,past,tail,List.getElem_take,List.getElem_drop]
  exact (base_at _ _ _ _ h.bits _ inside.le).2 inside

theorem rest_eval (p : Bound) (h : View z w pre s) {i : ℕ} (atI : s 7=i)
    (lt : i<(rest p z w).length) : extraBit.eval s=bn (rest p z w)[i] := by
  have inside : i<w.length := by simp only [rest,List.length_take] at lt;omega
  simp only [extraBit,offsetW,Expr.eval_regInd,Expr.eval_add,Expr.eval_reg,Expr.eval_const,
    Expr.eval_mul,h.base,h.size,atI,rest,List.getElem_take]
  rw [← Nat.add_assoc (src z w)]
  exact after_marker _ _ _ _ h.bits i inside

def wrap (v : Word) := pairBits v [true]

def four (b : Bool) : Word := [true,true,true,b]
def two (b : Bool) : Word := [true,b]

theorem wrap_shape (x a b : Word) :
    wrap (pairBits x (a++b)) =
      x.flatMap four ++ ([true,false] ++ (a.flatMap two ++ (b.flatMap two ++ [false,true]))) := by
  have eq : ((x.flatMap two).flatMap two) = x.flatMap four := by
    induction x with
    | nil => rfl
    | cons b x ih => rw [List.flatMap_cons,List.flatMap_append,ih,List.flatMap_cons];rfl
  simp only [wrap,pairBits,List.flatMap_append,List.append_assoc,← eq]
  rfl

def send (b : Bool) := putBit (.const (bn b))
def twoOut (e : Expr) := (send true).seq (putBit e)
def fourOut (e : Expr) := (send true).seq ((send true).seq (twoOut e))

noncomputable def writer (p : Bound) :=
  (stream original (fourOut inputBit)).seq
    (((send true).seq (send false)).seq
      ((stream (kept p) (twoOut pastBit)).seq
        ((stream (extra p) (twoOut extraBit)).seq
          ((send false).seq (send true)))))

theorem writer_scan (p : Bound) : ScanFree (writer p) := by
  simp [writer,stream,fourOut,twoOut,putBit,send,incr,ScanFree]

theorem writer_correct (p : Bound) (z w : Word) :
    Emits z w (writer p) (wrap (pairBits (input z) (newWord p z w))) := by
  have enough1 : z.length ≤ maxCell z w ∧ w.length ≤ maxCell z w := by
    unfold maxCell
    have size := pairBits_length z w
    rw [length,size];omega
  rw [newWord,wrap_shape,writer]
  refine Emits.seq (stream_correct _ _ (fun _ _ h => original_eval h) ?_ ?_) ?_
  · simp only [input,tail,List.length_drop];omega
  · intro i hi
    exact (literal true).seq ((literal true).seq ((literal true).seq
      (AtIndex.bit _ _ fun _ _ h eq => input_eval h eq hi)))
  refine Emits.seq ((constant true).seq (constant false)) ?_
  refine Emits.seq (stream_correct _ _ (fun _ _ h => kept_eval p h) ?_ ?_) ?_
  · simp only [first,past,tail,List.length_drop,List.length_take];omega
  · intro i hi
    exact (literal true).seq (AtIndex.bit _ _ (fun _ _ h eq => first_eval p h eq hi))
  refine Emits.seq (stream_correct _ _ (fun _ _ h => extra_eval p h) ?_ ?_)
    ((constant false).seq (constant true))
  · simp only [rest,List.length_take];omega
  · intro i hi
    exact (literal true).seq (AtIndex.bit _ _ (fun _ _ h eq => rest_eval p h eq hi))

def frame (p : Bound) (z w : Word) := wrap (pairBits (input z) (newWord p z w))

theorem frame_bound (p : Bound) (z w : Word) :
    (frame p z w).length ≤ 4*length z w + 6 := by
  simp only [frame,wrap,pairBits_length,newWord,List.length_append,first,rest,past,input,
    List.length_take,List.length_drop,List.length_singleton,tail,length]
  omega

theorem frame_end (p : Bound) (z w : Word) :
    (∃ xs, frame p z w=xs++[true]) ∧ 2 ≤ (frame p z w).length := by
  refine ⟨⟨_,rfl⟩,?_⟩
  simp only [frame,wrap,pairBits_length,List.length_singleton]
  omega

end WordRule.Coding
