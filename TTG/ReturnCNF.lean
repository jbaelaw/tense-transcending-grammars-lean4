import TTG.Bit

/-! Two independence-preserving copies of the gate constraints. A leading
failure bit lets the lexicographic optimization choose the default completion
when no satisfying completion is available. The next bit after both output
words must be one at every point of disagreement. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open NPComplete.SAT (Literal)
open EtaVoyage (Tense Assignment)
namespace TTG.Compare
open Probe Boolean

def renameLit (f : ℕ → ℕ) : Literal → Literal
  | .pos i => .pos (f i)
  | .neg i => .neg (f i)

def gated (f : ℕ → ℕ) (p : Literal) (φ : CNF) : List Clause :=
  φ.clauses.map (fun c => ⟨p :: c.lits.map (renameLit f)⟩)

theorem gated_ok (z : Val) (f : ℕ → ℕ) (p : Literal) (φ : CNF) :
    (∀ c ∈ gated f p φ, Clause.Satisfied z c) ↔
    (p.eval z = true ∨ valid φ (z ∘ f)) := by
  have e (l) : (renameLit f l).eval z = l.eval (z ∘ f) := by cases l <;> rfl
  constructor
  · intro all
    by_cases a : p.eval z = true
    · exact .inl a
    right
    intro c hc
    obtain ⟨l,hl,t⟩ := all _ (List.mem_map_of_mem (f:=fun c : Clause =>
      (⟨p :: c.lits.map (renameLit f)⟩ : Clause)) hc)
    rcases List.mem_cons.mp hl with rfl|h
    · exact (a t).elim
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact ⟨k,hk,(e k).symm.trans t⟩
  · intro h C mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    rcases h with h|h
    · exact ⟨p,List.mem_cons_self,h⟩
    obtain ⟨l,a,b⟩ := h c hc
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=renameLit f) a),(e l).trans b⟩

variable {n : ℕ}

def fallback (u : Tense n) : Assignment n := fun i => (u i).getD true

def slot (n : ℕ) (b : Bool) (i : ℕ) : ℕ :=
  if i < n then (if b then n+2+i else 2+i)
  else 2*n+3+2*i+(if b then 1 else 0)

def flag (b : Bool) := if b then 1 else 0
def testPos (n : ℕ) := 2*n+2

def segment (F : Circuit n) (u : Tense n) (b : Bool) :=
  gated (slot n b) (.pos (flag b)) (F.query u) ++
  gated (slot n b) (.neg (flag b)) ⟨Circuit.pins (Tense.complete (fallback u))⟩

def view (n : ℕ) (b : Bool) (z : Val) := restrict n (z ∘ slot n b)

def Block (F : Circuit n) (u : Tense n) (b : Bool) (z : Val) :=
  (z (flag b) = false → valid (F.query u) (z ∘ slot n b)) ∧
  (z (flag b) = true → view n b z = fallback u)

theorem block_ok (F : Circuit n) (u : Tense n) (b : Bool) (z : Val) :
    (∀ c ∈ segment F u b, Clause.Satisfied z c) ↔ Block F u b z := by
  unfold segment Block
  rw [List.forall_mem_append,gated_ok,gated_ok]
  have e : valid ⟨Circuit.pins (Tense.complete (fallback u))⟩ (z ∘ slot n b) ↔
      view n b z = fallback u :=
    (Circuit.pins_iff _ _).trans (Tense.extends_complete_iff _ _)
  rw [e]
  cases h : z (flag b) <;> simp [Literal.eval,h]

def compareClauses (n : ℕ) : List Clause :=
  (List.finRange n).flatMap fun i : Fin n =>
    [⟨[.pos (testPos n),.neg (slot n false i.val),.pos (slot n true i.val)]⟩,
     ⟨[.pos (testPos n),.pos (slot n false i.val),.neg (slot n true i.val)]⟩]

theorem compare_ok (n : ℕ) (z : Val) :
    (∀ c ∈ compareClauses n, Clause.Satisfied z c) ↔
      (z (testPos n) = false → view n false z = view n true z) := by
  simp only [compareClauses,List.forall_mem_flatMap,List.mem_finRange,
    List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  cases h : z (testPos n) with
  | true => simp [Clause.Satisfied,Literal.eval,h]
  | false =>
    simp only [true_implies,funext_iff]
    apply forall_congr'
    intro i
    change _ ↔ z (slot n false i.val) = z (slot n true i.val)
    simp [Clause.Satisfied,Literal.eval,h]
    cases z (slot n false i.val) <;> cases z (slot n true i.val) <;> decide

def matrix (F : Circuit n) (u v : Tense n) : CNF :=
  stamped ⟨segment F u false ++ segment F v true ++ compareClauses n⟩ (testPos n)

theorem valid_iff (F : Circuit n) (u v : Tense n) (z : Val) :
    valid (matrix F u v) z ↔
    (Block F u false z ∧ Block F v true z) ∧
      (z (testPos n) = false → view n false z = view n true z) := by
  rw [matrix,stamp_valid,valid,List.forall_mem_append,List.forall_mem_append,
    block_ok,block_ok,compare_ok]

def assemble (n : ℕ) (a b : Val) (f g r : Bool) : Val := fun k =>
  if k = 0 then f else if k = 1 then g else if k < n+2 then a (k-2) else
  if k < 2*n+2 then b (k-(n+2)) else if k=2*n+2 then r else
  if (k-(2*n+3))%2 = 0 then a ((k-(2*n+3))/2) else b ((k-(2*n+3))/2)

theorem recover (n : ℕ) (a b : Val) (f g r s : Bool) :
    (assemble n a b f g r) ∘ slot n s = if s then b else a := by
  funext i
  change assemble n a b f g r (slot n s i) = _
  cases s <;> simp only [slot,assemble,Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> first | contradiction | omega | (congr 1; omega)

def Choice (F : Circuit n) (u : Tense n) (a : Val) (flag : Bool) :=
  (flag = false → valid (F.query u) a) ∧
  (flag = true → restrict n a = fallback u) ∧
  (flag = true ↔ ¬ EtaVoyage.viable F.eval u) ∧
  restrict n a = canonical F.eval u

theorem choose (F : Circuit n) (u : Tense n) : ∃ a f, Choice F u a f := by
  by_cases h : EtaVoyage.viable F.eval u
  · obtain ⟨z,p,e⟩ := realize ⟨_,F,u⟩ (canonical_min F.eval h).1
    exact ⟨z,false,fun _ => p,by simp,by simp [h],e⟩
  · obtain ⟨a,e⟩ := Circuit.based (fallback u)
    exact ⟨a,true,by simp,fun _ => e,by simp [h],by rw [canonical,dite_eq_right h]; exact e⟩

theorem candidate (F : Circuit n) (u v : Tense n) :
    ∃ z, valid (matrix F u v) z ∧
    (z 0 = true ↔ ¬ EtaVoyage.viable F.eval u) ∧
    (z 1 = true ↔ ¬ EtaVoyage.viable F.eval v) ∧
    view n false z = canonical F.eval u ∧ view n true z = canonical F.eval v ∧
    (z (testPos n) = false ↔ canonical F.eval u = canonical F.eval v) := by
  obtain ⟨a,f,ok⟩ := choose F u
  obtain ⟨b,g,h⟩ := choose F v
  let r := decide (canonical F.eval u ≠ canonical F.eval v)
  let z := assemble n a b f g r
  have f0 : z 0 = f := rfl
  have f1 : z 1 = g := rfl
  have eq : z (testPos n) = false ↔ canonical F.eval u = canonical F.eval v := by
    have e : z (testPos n) = r := by
      unfold z assemble testPos
      split_ifs <;> first | contradiction | omega | rfl
    simp [e,r]
  have ra : z ∘ slot n false = a := recover _ _ _ _ _ _ false
  have rb : z ∘ slot n true = b := recover _ _ _ _ _ _ true
  have va : view n false z = canonical F.eval u := by rw [view,ra,ok.2.2.2]
  have vb : view n true z = canonical F.eval v := by rw [view,rb,h.2.2.2]
  refine ⟨z,(valid_iff _ _ _ _).mpr ⟨⟨?_,?_⟩,fun z0 =>
    va.trans ((eq.mp z0).trans vb.symm)⟩,ok.2.2.1,h.2.2.1,va,vb,eq⟩
  · simp only [Block,flag,view,ra,Bool.false_eq_true,ite_false,f0]; exact ⟨ok.1,ok.2.1⟩
  · simp only [Block,flag,view,rb,ite_true,f1]; exact ⟨h.1,h.2.1⟩

end TTG.Compare
