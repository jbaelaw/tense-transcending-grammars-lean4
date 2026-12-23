import TTG.Relation

/-! Explicit injectivity on dependent coordinate queries and on relation
queries. In both cases we prove the stronger splitting-with-any-tail law. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense)
namespace TTG.Probe

theorem ask_split {i j : ℕ} {h k a b : Bits} {φ ψ : CNF}
    (e : ask i h φ ++ a = ask j k ψ ++ b) :
    i=j ∧ h=k ∧ φ=ψ ∧ a=b := by
  have e' : pairBits (List.replicate i true) (pairBits h (encodeCNF φ ++ a)) =
      pairBits (List.replicate j true) (pairBits k (encodeCNF ψ ++ b)) := by
    simpa [ask,FO.queried,data,pairBits,List.append_assoc] using e
  obtain ⟨p,q⟩ := pairBits_inj e'
  obtain ⟨r,t⟩ := pairBits_inj q
  exact ⟨by simpa using congrArg List.length p,r,Wire.cnf_split t⟩

theorem task_inj {q r : Query} {i : Fin q.n} {j : Fin r.n}
    (h : task q i = task r j) : q=r := by
  unfold task at h
  by_cases a : ∃ φ, q = Front.query φ [] <;> by_cases b : ∃ ψ, r = Front.query ψ []
  · rw [dite_eq_left a,dite_eq_left b] at h
    have e := (Prod.mk.inj h).2
    exact a.choose_spec.trans ((congrArg (fun φ => Front.query φ []) e).trans b.choose_spec.symm)
  · rw [dite_eq_left a,dite_eq_right b] at h; cases h
  · rw [dite_eq_right a,dite_eq_left b] at h; cases h
  · rw [dite_eq_right a,dite_eq_right b] at h
    exact Query.encode_injective (List.cons.inj (Prod.mk.inj h).1).2

abbrev Addressed := Σ q : Query, Fin q.n
def numbered (p : Addressed) := bitCode p.1 p.2

theorem bit_prefix {u v : Addressed} {a b : Bits}
    (h : numbered u ++ a = numbered v ++ b) : u = v ∧ a = b := by
  rcases u with ⟨q,i⟩
  rcases v with ⟨r,j⟩
  obtain ⟨k,e,f,rfl⟩ := ask_split h
  have qr : q=r := task_inj (i:=i) (j:=j) (Prod.ext e f)
  subst r
  exact ⟨congrArg (Sigma.mk q) (Fin.ext k),rfl⟩

theorem bit_neq {q : Query} {i : Fin q.n} {a b h : Bits} {k : ℕ} {φ : CNF}
    (e : bitCode q i ++ a = ask k (false::h) φ ++ b) : False := by
  have h := (ask_split e).2.1
  change (task q i).1 = _ at h
  unfold task at h
  split at h <;> cases h

end TTG.Probe

namespace TTG.Compare
open Probe

structure Pair where
  n : ℕ
  F : Circuit n
  u : Tense n
  v : Tense n

def pack (p : Pair) := triple p.F p.u p.v

theorem pair_prefix {p r : Pair} {a b : Bits} (h : pack p ++ a = pack r ++ b) :
    p=r ∧ a=b := by
  rcases p with ⟨n,F,u,v⟩
  rcases r with ⟨m,G,s,t⟩
  change triple F u v ++ a = triple G s t ++ b at h
  unfold triple at h
  split at h <;> split at h
  · rename_i e g
    have k := bit_prefix (u:=⟨⟨n,F,u⟩,e.choose⟩) (v:=⟨⟨m,G,s⟩,g.choose⟩) h
    let emit : Addressed → Pair := fun w =>
      ⟨w.1.n,w.1.F,w.1.u,Tense.refine w.1.u w.2 false⟩
    have l : emit ⟨⟨n,F,u⟩,e.choose⟩ = ⟨n,F,u,v⟩ := congrArg (Pair.mk n F u) e.choose_spec.2.symm
    have f : emit ⟨⟨m,G,s⟩,g.choose⟩ = ⟨m,G,s,t⟩ := congrArg (Pair.mk m G s) g.choose_spec.2.symm
    exact ⟨l.symm.trans ((congrArg emit k.1).trans f),k.2⟩
  · exact (bit_neq h).elim
  · exact (bit_neq h.symm).elim
  · obtain ⟨_,hdr,_,eq⟩ := ask_split h
    obtain ⟨e,g⟩ := pairBits_inj (List.cons.inj hdr).2
    have e1 := Query.encode_injective e
    have e2 := Query.encode_injective g
    cases e1
    cases e2
    exact ⟨rfl,eq⟩
end TTG.Compare
