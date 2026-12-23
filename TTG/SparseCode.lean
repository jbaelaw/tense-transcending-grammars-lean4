import TTG.Guess
import TTG.PinReader
import TTG.CodeAudit

/-! A lossless coordinate encoding for the finite-pool theorem.
On a clause-list circuit we can serialize the nonempty pins in the suffix
of the formula itself. Its framed header gives the number of appended units.
The other format, including fixed-coordinate queries, retains the full circuit. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense Assignment)
namespace TTG.Sparse
open FO Front Boolean Probe

def append (φ : CNF) (l : List Pin) : CNF := ⟨φ.clauses ++ l.map (fun p => unit p.1 p.2)⟩

theorem append_sat {φ : CNF} {l : List Pin} (h : SAT (append φ l)) : SAT φ := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,fun c hc => hz _ (List.mem_append_left _ hc)⟩

theorem append_one (φ : CNF) (i : ℕ) (b : Bool) :
    encodeCNF (append φ [(i,b)]) = addPin (encodeCNF φ) i b := by
  simp only [encodeCNF,NPComplete.BitEncoding.encodeList,append,List.length_append,
    List.length_singleton,NPComplete.BitEncoding.encodeNat_succ,
    List.map_append,List.map_cons,List.map_nil,List.flatten_append,List.flatten_cons,
    List.flatten_nil,enc,List.append_nil,addPin,packet,List.cons_append,List.append_assoc]

theorem append_code (φ : CNF) (l : List Pin) :
    encodeCNF (append φ l) = List.replicate l.length false ++ encodeCNF φ ++ suffix l := by
  induction l using List.reverseRecOn with
  | nil => simp [append,suffix]
  | append_singleton l p ih =>
    rcases p with ⟨i,b⟩
    have e : append φ (l++[(i,b)]) = append (append φ l) [(i,b)] := by simp [append]
    rw [e,append_one,ih]
    simp [suffix,addPin,packet,List.append_assoc,List.replicate_succ]

theorem larger (φ : CNF) (l : List Pin) : width φ ≤ width (append φ l) := by
  simp only [width,append_code,List.length_append]
  omega

variable {n : ℕ}
def pins (u : Tense n) : List Pin :=
  ((List.finRange n).filter (fun i => (u i).isSome)).map (fun i => (i.val,(u i).getD false))

theorem count (u : Tense n) : (pins u).length = n - (Tense.holes u).card := by
  let l := (List.finRange n).filter (fun i => (u i).isSome)
  have nod := (List.nodup_finRange n).filter (fun i => (u i).isSome)
  have e : l.toFinset = Finset.univ.filter (fun i => u i ≠ none) := by
    ext i; cases h : u i <;> simp [l,h]
  unfold pins
  rw [List.length_map,← List.toFinset_card_of_nodup nod,e]
  have c := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => u i = none)
  rw [Finset.card_univ,Fintype.card_fin] at c
  unfold Tense.holes
  exact Nat.eq_sub_of_add_eq (by rw [Nat.add_comm]; exact c)

theorem pinned (u : Tense n) (i : ℕ) (b : Bool) :
    (i,b) ∈ pins u ↔ ∃ j : Fin n, j.val=i ∧ u j=some b := by
  simp only [pins,List.mem_map,List.mem_filter,List.mem_finRange,true_and,Prod.mk.injEq]
  apply exists_congr
  intro j
  cases e : u j <;> simp [and_comm]

theorem pin_clauses (u : Tense n) :
    (pins u).map (fun p => unit p.1 p.2) = Circuit.pins u := by
  unfold pins Circuit.pins
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases e : u i <;> simp [e,unit] at ih ⊢ <;> exact ih

def full (φ : CNF) (u : Tense (width φ)) : Query := ⟨_,circuit φ,u⟩
theorem body (φ : CNF) (u : Tense (width φ)) :
    (full φ u).body = append φ (pins u) := by
  unfold append
  rw [pin_clauses]
  rfl

def ordinary (q : Query) : Prop := ∃ φ u, q = full φ u

def key (q : Query) (i : Fin q.n) : Bits × CNF :=
  if ordinary q ∧ q.u i = none then (List.replicate (pins q.u).length false,q.body)
  else task q i

def code (q : Query) (i : Fin q.n) := ask i.val (key q i).1 (key q i).2
def point (g : Grammar) (F : Circuit n) (u : Tense n) : Assignment n :=
  fun i => g.run (code ⟨n,F,u⟩ i)

theorem get_free (φ : CNF) (u : Tense (width φ)) (i : Fin (width φ)) (h : u i=none) :
    code (full φ u) i = ask i.val (List.replicate (pins u).length false) (append φ (pins u)) := by
  have ok : ordinary (full φ u) ∧ (full φ u).u i = none := ⟨⟨φ,u,rfl⟩,h⟩
  unfold code key
  simp only [ite_eq_left ok,body]
  rfl

theorem building (eq : P = NP) :
    ∃ g, ∀ n (F : Circuit n), point g F = canonical F.eval := by
  obtain ⟨g,ans⟩ := probe eq
  refine ⟨g,fun n F => ?_⟩
  funext u i
  let q : Query := ⟨n,F,u⟩
  have correct (q : Query) (j : Fin q.n) : g.run (code q j) = canonical q.F.eval q.u j := by
    by_cases h : ordinary q ∧ q.u j = none
    · obtain ⟨⟨φ,t,rfl⟩,free⟩ := h
      have inc : width φ ≤ width (full φ t).body := by rw [body]; exact larger _ _
      have bound : j.val < width (full φ t).body := j.isLt.trans_le inc
      have a := response_bit (full φ t) j _ _ (fun _ => Iff.rfl) inc free
        (ans j.val (List.replicate (pins t).length false) _ bound)
      rw [body] at a
      erw [get_free φ t j free]
      exact a
    · simp only [code,key,ite_eq_right h]
      exact certified _ ans q j
  exact correct q i

theorem mem_inj {u v : Tense n} {φ ψ : CNF} (k : (pins u).length = (pins v).length)
    (h : append φ (pins u) = append ψ (pins v)) : φ = ψ ∧ u = v := by
  have eq := congrArg CNF.clauses h
  unfold append at eq
  dsimp only at eq
  have len : φ.clauses.length = ψ.clauses.length := by
    have z := congrArg List.length eq
    simp only [List.length_append,List.length_map] at z;omega
  have ep := congrArg (List.take φ.clauses.length) eq
  rw [List.take_left,len,List.take_left] at ep
  have phi : φ=ψ := by cases φ;cases ψ;exact congrArg CNF.mk ep
  subst ψ
  have inj : Function.Injective (fun p : Pin => unit p.1 p.2) := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    cases b <;> cases c <;> simp [unit] at e ⊢ <;> assumption
  have pl := List.map_injective_iff.mpr inj (List.append_cancel_left eq)
  refine ⟨rfl,?_⟩
  funext i
  have same (b) : u i=some b ↔ v i=some b := by
    have p : (i.val,b) ∈ pins u ↔ (i.val,b) ∈ pins v := by rw [pl]
    simpa [pinned,Fin.ext_iff.symm] using p
  cases e : u i <;> cases d : v i <;> simp_all

end TTG.Sparse
