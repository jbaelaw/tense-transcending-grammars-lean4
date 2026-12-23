import TTG.SparseCode

noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense)
namespace TTG.Sparse
open Probe Front

theorem identify {φ ψ : CNF} {u : Tense (width φ)} {v : Tense (width ψ)}
    (k : (pins u).length = (pins v).length)
    (eq : append φ (pins u) = append ψ (pins v)) : full φ u = full ψ v := by
  have e := congrArg CNF.clauses eq
  simp only [append] at e
  have n : φ.clauses.length = ψ.clauses.length := by
    have h := congrArg List.length e
    simp only [List.length_append,List.length_map] at h
    omega
  have a := congrArg (List.take φ.clauses.length) e
  rw [List.take_left,n,List.take_left] at a
  have id : φ=ψ := by cases φ; cases ψ; exact congrArg CNF.mk a
  subst ψ
  rw [(mem_inj k eq).2]

theorem long_form {q : Query} {i : Fin q.n} (h : ¬(ordinary q ∧ q.u i = none)) :
    (task q i).1 = true :: q.encode := by
  unfold task
  split
  next ex =>
    obtain ⟨φ,rfl⟩ := ex
    exact (h ⟨⟨φ,_,rfl⟩,by simp [query,pin]⟩).elim
  next => rfl

theorem different (n : ℕ) (x : Bits) : List.replicate n false ≠ true::x := by
  cases n <;> simp [List.replicate_succ]

theorem key_inj {q r : Query} {i : Fin q.n} {j : Fin r.n} (e : key q i = key r j) : q=r := by
  unfold key at e
  by_cases a : ordinary q ∧ q.u i = none <;> by_cases b : ordinary r ∧ r.u j = none
  · rw [ite_eq_left a,ite_eq_left b] at e
    obtain ⟨φ,u,rfl⟩ := a.1
    obtain ⟨ψ,v,rfl⟩ := b.1
    obtain ⟨l,eq⟩ := Prod.mk.inj e
    rw [body,body] at eq
    exact identify (by simpa [full] using congrArg List.length l) eq
  · rw [ite_eq_left a,ite_eq_right b] at e
    exact (different _ _ ((congrArg Prod.fst e).trans (long_form b))).elim
  · rw [ite_eq_right a,ite_eq_left b] at e
    exact (different _ _ ((congrArg Prod.fst e.symm).trans (long_form a))).elim
  · rw [ite_eq_right a,ite_eq_right b] at e
    exact task_inj e

def number (p : Addressed) := code p.1 p.2

theorem prefix_free {u v : Addressed} {a b : Bits}
    (h : number u ++ a = number v ++ b) : u = v ∧ a = b := by
  rcases u with ⟨q,i⟩
  rcases v with ⟨r,j⟩
  obtain ⟨k,e,f,rfl⟩ := ask_split h
  have qr : q=r := key_inj (i:=i) (j:=j) (Prod.ext e f)
  subst r
  exact ⟨congrArg (Sigma.mk q) (Fin.ext k),rfl⟩

end TTG.Sparse
