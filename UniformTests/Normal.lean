import UniformTests.Leaf
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation

namespace TraceFO
variable {r n m q : ℕ} {a : Fin r → ℕ} {b : Bool}

def Defines (a : Fin r → ℕ) (b : Bool) (n q : ℕ) (L : NF) (p : Form a b n) :=
  ∀ s : Snap a n, evalF b q s L = true ↔ sat p s

def available (a : Fin r → ℕ) (b : Bool) (n q : ℕ) (t : Tok) :=
  ∃ p : Form a b n, qr p ≤ q ∧ ∀ s : Snap a n, evalT b q s t = true ↔ sat p s

theorem typeNF (L : NF) (h : ∀ t, available a b n q t) :
    ∃ p : Form a b n, qr p ≤ q ∧ Defines a b n q L p := by
  have term (ts : List Tok) : ∃ p : Form a b n, qr p ≤ q ∧
      ∀ s, ts.all (evalT b q s) = true ↔ sat p s := by
    induction ts with
    | nil => exact ⟨.truth,Nat.zero_le _,fun _ => by simp [sat,Formula.Holds]⟩
    | cons i l ih =>
      obtain ⟨p,hp,ep⟩ := h i
      obtain ⟨z,hz,ez⟩ := ih
      refine ⟨.conj p z,max_le hp hz,fun s => ?_⟩
      rw [List.all_cons,Bool.and_eq_true,ep,ez]
      rfl
  induction L with
  | nil => exact ⟨.falsity,Nat.zero_le _,fun _ => by simp [evalF,evaluate,valNF,sat,Formula.Holds]⟩
  | cons l L ih =>
    obtain ⟨p,hp,ep⟩ := term l
    obtain ⟨z,hz,ez⟩ := ih
    refine ⟨.disj p z,max_le hp hz,fun s => ?_⟩
    change (l.all (evalT b q s) || evalF b q s L) = true ↔ _
    rw [Bool.or_eq_true,ep s,ez s]
    rfl

theorem compileNF (a : Fin r → ℕ) (b : Bool) (n q : ℕ) (L : NF) :
    ∃ p : Form a b n, qr p ≤ q ∧ Defines a b n q L p := by
  induction q generalizing n L with
  | zero =>
    apply typeNF
    intro t
    by_cases ht : t.1 < 8
    · obtain ⟨p,h,e⟩ := check_typed a b n t ht
      exact ⟨p,h.le, fun s => by rw [evalT,atom_leaf _ _ _ _ ht]; exact e s⟩
    · exact ⟨.falsity,Nat.zero_le _,fun s => by simp [evalT,atomVal,ht,sat,Formula.Holds]⟩
  | succ q ih =>
    apply typeNF
    intro t
    by_cases ht : t.1 < 8
    · obtain ⟨p,h,e⟩ := check_typed a b n t ht
      exact ⟨p,by omega,fun s => by rw [evalT,atom_leaf _ _ _ _ ht]; exact e s⟩
    let D := decodeNF t.2.1
    obtain ⟨p,h,e⟩ := ih (n+1) D
    by_cases he : t.1 = 8
    · refine ⟨.all p,Nat.succ_le_succ h,fun s => ?_⟩
      have aeq : evalT b (q+1) s t = evalT b (q+1) s (bindTok 8 D) := by
        simp [evalT,atomVal,he,bindTok,D]
      rw [aeq,quant_all]
      exact forall_congr' fun i => e (lifted s i)
    · refine ⟨.ex p,Nat.succ_le_succ h,fun s => ?_⟩
      have aeq : evalT b (q+1) s t = evalT b (q+1) s (bindTok 9 D) := by
        simp [evalT,atomVal,ht,he,bindTok,D]
      rw [aeq,quant_ex]
      exact exists_congr fun i => e (lifted s i)

theorem monotone_dnf {X : Type} (A : List Tok) (P : X → Prop) (f : X → Tok → Bool)
    (h : ∀ x y, (∀ t ∈ A, f x t = true → f y t = true) → P x → P y) :
    ∃ L ∈ dnf A, ∀ x, valNF (f x) L = true ↔ P x := by
  classical
  let good (l : List Tok) := ∀ x, l.all (f x) = true → P x
  let L := (subs A).filter (fun l => decide (good l))
  refine ⟨L,filter_subs _ _,fun x => ?_⟩
  rw [valNF,List.any_eq_true]
  constructor
  · rintro ⟨l,hl,he⟩
    have gh : good l := of_decide_eq_true (List.mem_filter.mp hl).2
    exact gh x he
  · intro hx
    refine ⟨A.filter (f x),List.mem_filter.mpr ⟨filter_subs _ _,decide_eq_true ?_⟩,?_⟩
    · intro y hy
      exact h x y (fun t ht e => List.all_eq_true.mp hy t (List.mem_filter.mpr ⟨ht,e⟩)) hx
    · exact List.all_eq_true.mpr (fun _ h => (List.mem_filter.mp h).2)

end TraceFO
