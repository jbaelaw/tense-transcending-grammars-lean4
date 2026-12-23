import TTG.SparseCode

noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense Assignment)
namespace TTG.Sparse
open FO Front Boolean

def Eligible (g : Grammar) := ∀ n (F : Circuit n), Saves (point g F)
def corrected (g : Grammar) (k : ℕ) (y : Bits) :=
  decide (contains k true y) || ((!decide (contains k false y)) && g.run y)

theorem both {f g : Bits → Bool} (p : Poly id f) (q : Poly id g) :
    Poly id (fun x => f x && g x) := by
  simpa only [Bool.not_or,Bool.not_not] using
    Transport.neg (Probe.combine (Transport.neg p) (Transport.neg q))

theorem fast (g : Grammar) (k : ℕ) : Poly id (corrected g k) :=
  Probe.combine (Form.computable k true) (both (Transport.neg (Form.computable k false)) g.fast)


def call (x : Bits) (k i : ℕ) :=
  queried i (pairBits (List.replicate k false) x)

theorem exact_pin (g : Grammar) (hg : Eligible g) (φ : CNF) (u : Tense (width φ))
    (i : Fin (width φ)) :
    let k := (pins u).length
    corrected g k (call (encodeCNF (append φ (pins u))) k i) = point g (circuit φ) u i := by
  intro k
  let x := encodeCNF (append φ (pins u))
  let y := call x k i
  have e : y = ((List.replicate (i.val+i.val) true ++ [false]) ++
      ((List.replicate k false).flatMap (fun b => [true,b]) ++ [false]) ++
      (List.replicate k false ++ encodeCNF φ)) ++ suffix (pins u) := by
    simp [y,call,queried_eq,pairBits,x,append_code,k,List.append_assoc]
  have m : mark y (i.val+i.val) := mark_at _ _
  have read (b) : contains k b y ↔ u i = some b := by
    rw [detect k b rfl e m,pinned]
    exact ⟨fun ⟨j,h,p⟩ => (Fin.ext h : j=i) ▸ p,fun h => ⟨i,rfl,h⟩⟩
  change corrected g k y = _
  unfold corrected
  cases h : u i with
  | none =>
    have r := get_free φ u i h
    simp only [read,h,reduceCtorEq,decide_false,Bool.not_false,Bool.false_or,Bool.true_and]
    exact congrArg g.run r.symm
  | some b =>
    rw [(hg _ (circuit φ)).1 u i b h]
    cases b <;> simp [read,h]

def header : ℕ → Shape
  | 0 => .cat (.bit false) .raw
  | k+1 => .cat (.bit true) (.cat (.bit false) (header k))

theorem head_correct (x w : Bits) (k : ℕ) :
    (header k).eval x w = pairBits (List.replicate k false) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [header,List.replicate_succ]
    simp only [Shape.eval,ih]
    rfl

def script (k : ℕ) : Shape := .pair .ones (header k)
def output (g : Grammar) (k : ℕ) (x : Bits) :=
  history (script k) (corrected g k) x x.length

theorem agrees (g : Grammar) (hg : Eligible g) (φ : CNF) (u : Tense (width φ)) :
    restrict (width φ) (decodeAssignment
      (output g (pins u).length (encodeCNF (append φ (pins u))))) = point g (circuit φ) u := by
  funext i
  let k := (pins u).length
  let x := encodeCNF (append φ (pins u))
  have lt : i.val < x.length := i.isLt.trans_le (larger _ _)
  have e := history_at (script k) (corrected g k) x lt
  have eq : (script k).eval x (history (script k) (corrected g k) x i.val) = call x k i.val := by
    simp [script,Shape.eval_pair,Shape.eval,history_size,head_correct,call,queried]
  rw [eq] at e
  have ep : corrected g k (call x k i.val) = point g (circuit φ) u i := exact_pin g hg φ u i
  rw [ep] at e
  change (output g k x).getD i.val false = _
  rw [List.getD_eq_getElem?_getD]
  exact congrArg (fun z : Option Bool => z.getD false) e

def Checks (g : Grammar) (k : ℕ) (f : Bits → Bool) : Prop :=
  (∀ φ, f (encodeCNF φ) = true → SAT φ) ∧
  ∀ φ (u : Tense (width φ)), (pins u).length = k →
    (circuit φ).eval (point g (circuit φ) u) = true →
    f (encodeCNF (append φ (pins u))) = true

theorem check (g : Grammar) (hg : Eligible g) (k : ℕ) :
    ∃ f, Poly id f ∧ Checks g k f := by
  obtain ⟨v,hv,ev⟩ := evaluator
  let s : Bool → Shape := fun b => if b then .pair .raw .past else script k
  let f := cascade (flow (corrected g k) v) s true
  have eq (φ) : f (encodeCNF φ) = cnfSatBool (output g k (encodeCNF φ)) φ := ev _ _
  refine ⟨f,cascade_poly _ _ _ (fast_flow (fast g k) hv),fun φ h =>
    sat_of_cnfSatBool _ _ ((eq φ).symm.trans h),?_⟩
  intro φ u cnt win
  rw [eq,cnfSatBool_iff]
  let ψ := append φ (pins u)
  let z := decodeAssignment (output g k (encodeCNF ψ))
  have r : restrict (width φ) z = point g (circuit φ) u := by
    unfold z ψ
    rw [←cnt]
    exact agrees _ hg _ _
  change Probe.valid (append φ (pins u)) z
  rw [←body]
  simp only [Probe.valid,full,Query.body,Circuit.query,List.mem_append,or_imp,forall_and,Circuit.pins_iff]
  refine ⟨?_,by rw [r]; exact (hg _ _).1 u⟩
  apply (Circuit.agrees_on_cnf φ (cnfVarBound_le_encodeCNF φ) z).mp
  rw [r]
  exact win

end TTG.Sparse
