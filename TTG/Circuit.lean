import TTG.Semantics
import NPComplete.CookLevin.Verifier.SATBool

/-! Topologically ordered circuits. A gate may use any preceding wire any
number of times. The optional final CNF is a fan-in-two AND of ORs, with
empty cases represented by constants. Its literal indices are bounded. -/
open EtaVoyage (Assignment Formula Tense)
open NPComplete.CookLevin
open NPComplete.SAT (Literal)
namespace TTG

inductive Gate (n : ℕ) where
  | const (v : Bool)
  | neg (i : Fin n)
  | conj (i j : Fin n)
  | disj (i j : Fin n)

variable {n : ℕ}

def Gate.eval (w : Assignment n) : Gate n → Bool
  | .const b => b
  | .neg i => !(w i)
  | .conj i j => w i && w j
  | .disj i j => w i || w j

def Gate.rules : Gate n → List Clause
  | .const b => [⟨[if b then .pos n else .neg n]⟩]
  | .neg i => [⟨[.neg n,.neg i]⟩,⟨[.pos n,.pos i]⟩]
  | .conj i j => [⟨[.neg n,.pos i]⟩,⟨[.neg n,.pos j]⟩,⟨[.pos n,.neg i,.neg j]⟩]
  | .disj i j => [⟨[.pos n,.neg i]⟩,⟨[.pos n,.neg j]⟩,⟨[.neg n,.pos i,.pos j]⟩]

abbrev restrict (n : ℕ) (a : Literal.Assignment) : Assignment n := fun i => a i.val

theorem Gate.correct (g : Gate n) (a : Literal.Assignment) :
    (∀ c ∈ g.rules, Clause.Satisfied a c) ↔ a n = g.eval (restrict n a) := by
  cases g with
  | const b => cases b <;> cases e : a n <;>
      simp [rules,eval,Clause.Satisfied,Literal.eval,e]
  | neg i => cases e : a n <;> cases u : a i <;>
      simp [rules,eval,Clause.Satisfied,Literal.eval,restrict,e,u]
  | conj i j | disj i j => cases e : a n <;> cases u : a i <;> cases v : a j <;>
      simp [rules,eval,Clause.Satisfied,Literal.eval,restrict,e,u,v]

inductive Circuit : ℕ → Type where
  | out {n : ℕ} (i : Fin n) : Circuit n
  | gate {n : ℕ} (g : Gate n) (rest : Circuit (n+1)) : Circuit n
  | clauses {n : ℕ} (φ : CNF) (bound : cnfVarBound φ ≤ n) : Circuit n

namespace Circuit

def eval : {n : ℕ} → Circuit n → Formula n
  | _, .out i, w => w i
  | _, .gate g rest, w => eval rest (Fin.snoc w (g.eval w))
  | _, .clauses φ _, w => cnfSatBool (List.ofFn w) φ

def checks : {n : ℕ} → Circuit n → List Clause
  | _, .out i => [⟨[.pos i]⟩]
  | _, .gate g rest => g.rules ++ checks rest
  | _, .clauses φ _ => φ.clauses

theorem based (w : Assignment n) :
    ∃ a : Literal.Assignment, restrict n a = w :=
  ⟨fun i => if h : i < n then w ⟨i,h⟩ else false,by funext i; simp [restrict]⟩

theorem snoc_iff (w : Assignment n) (g : Gate n) (a : Literal.Assignment) :
    restrict (n+1) a = Fin.snoc w (g.eval w) ↔
    restrict n a = w ∧ ∀ c ∈ g.rules, Clause.Satisfied a c := by
  rw [Gate.correct]
  constructor
  · intro h
    have e : restrict n a = w := by
      funext i
      simpa [restrict] using congrFun h i.castSucc
    refine ⟨e,?_⟩
    rw [e]
    simpa [restrict] using congrFun h (Fin.last n)
  · rintro ⟨e,h⟩
    subst w
    funext i
    cases i using Fin.lastCases
    · simpa [restrict] using h
    · simp [restrict]

theorem agrees_on_cnf (φ : CNF) (bound : cnfVarBound φ ≤ n)
    (a : Literal.Assignment) :
    cnfSatBool (List.ofFn (restrict n a)) φ = true ↔
      ∀ c ∈ φ.clauses, Clause.Satisfied a c := by
  rw [cnfSatBool_iff]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  unfold Clause.Satisfied
  exact exists_congr fun l => and_congr_right fun hl => by
    have k := (cnfVarBound_gt φ c hc l hl).trans_le bound
    cases l <;> simp only [Literal.var] at k <;>
      simp [Literal.eval,decodeAssignment, List.getD_eq_getElem?_getD,restrict,k]

/-- Exact local constraints, including the specified output. -/
theorem tseitin (C : Circuit n) (w : Assignment n) :
    C.eval w = true ↔ ∃ a : Literal.Assignment,
      restrict n a = w ∧ ∀ c ∈ C.checks, Clause.Satisfied a c := by
  induction C with
  | out i =>
    obtain ⟨a,rfl⟩ := based w
    constructor
    · exact fun h => ⟨a,rfl,by simpa [checks] using Clause.satisfied_pos (v:=i.val) h⟩
    · rintro ⟨b,e,h⟩
      rw [←e]
      simpa [checks,Clause.Satisfied,Literal.eval,eval,restrict] using h
  | gate g rest ih =>
    rw [eval,ih,checks]
    apply exists_congr
    intro a
    rw [snoc_iff]
    simp only [List.mem_append,or_imp,forall_and,and_assoc]
  | clauses φ bound =>
    constructor
    · intro h
      obtain ⟨a,rfl⟩ := based w
      exact ⟨a,rfl,(agrees_on_cnf φ bound a).mp h⟩
    · rintro ⟨a,rfl,h⟩
      exact (agrees_on_cnf φ bound a).mpr h

def pins (u : Tense n) : List Clause :=
  (List.finRange n).flatMap fun i =>
    match u i with
    | none => []
    | some b => [⟨[if b then .pos i else .neg i]⟩]

theorem pins_iff (u : Tense n) (a : Literal.Assignment) :
    (∀ c ∈ pins u, Clause.Satisfied a c) ↔ Tense.Extends u (restrict n a) := by
  simp only [pins,List.forall_mem_flatMap,List.mem_finRange,true_implies,Tense.Extends]
  apply forall_congr'
  intro i
  cases e : u i with
  | none => simp
  | some b =>
    cases b <;> simp [Clause.Satisfied,Literal.eval,restrict]

def query (C : Circuit n) (u : Tense n) : CNF := ⟨C.checks ++ pins u⟩

theorem query_iff (C : Circuit n) (u : Tense n) :
    SAT (C.query u) ↔ Boolean.Truth C.eval u = true := by
  rw [Boolean.Truth,EtaVoyage.viableBool_eq_true,EtaVoyage.viable_iff]
  simp only [SAT,query,List.mem_append,or_imp,forall_and,pins_iff]
  constructor
  · rintro ⟨a,h,ext⟩
    exact ⟨_,(C.tseitin _).mpr ⟨a,rfl,h⟩,ext⟩
  · rintro ⟨w,h,ext⟩
    obtain ⟨a,rfl,ha⟩ := (C.tseitin w).mp h
    exact ⟨a,ha,ext⟩

def fromCNF (φ : CNF) : Circuit (cnfVarBound φ) := .clauses φ le_rfl

theorem fromCNF_query (φ : CNF) : (fromCNF φ).query Tense.empty = φ := by
  have flat (l : List (Fin (cnfVarBound φ))) : l.flatMap (fun _ => ([] : List Clause)) = [] := by
    induction l <;> simp_all
  simp [fromCNF,query,checks,pins,Tense.empty,flat]

end Circuit
end TTG
