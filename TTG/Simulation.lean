import TTG.Table
import NPComplete.CookLevin.Tableau.StepsToBridge
import NPComplete.RAMToTM.Generic.Api.ProgramCostBounds

/-! A direct simulation of the finite-support single-tape model.
A cell at distance k at time t depends only on cells at distance ≤ k+t at time 0.
It suffices to prove completeness on that triangle. No boundary cell is invented. -/
noncomputable section
open scoped Classical
open Turing Turing.TM0 NPComplete.CookLevin
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG.FO

abbrev TM := TM0ComputableAux Bool
abbrev State (m : TM) := ↥m.S

def advance (m : TM) (q : State m) (c : Cell) : State m := by
  match e : m.M q.val c with
  | none => exact q
  | some (q',_) => exact ⟨q',m.supports.2 (Option.mem_def.mpr e) q.property⟩

def displacement {Λ : Type} : Option (Λ × Stmt Cell) → ℤ
  | some (_, .move .left) => -1
  | some (_, .move .right) => 1
  | _ => 0

def rewriteHead {Λ : Type} (a : Cell) : Option (Λ × Stmt Cell) → Cell
  | some (_, .write c) => c
  | _ => a

def machine (m : TM) : Control (State m) where
  start := ⟨default,m.supports.1⟩
  next := advance m
  move q c := displacement (m.M q.val c)
  short q c := by unfold displacement; split <;> decide
  write q c a := rewriteHead a (m.M q.val c)
  accept q := m.M q.val (some true) = none

variable (m : TM) (x : Word)
abbrev config (t : ℕ) := runCfg m.M (tapeSymbols x) t
def state (t : ℕ) : State m :=
  ⟨(config m x t).q,runCfg_state_mem m.supports _ t⟩
abbrev sym (t : ℕ) (i : ℤ) := (config m x t).Tape.nth i

theorem start_cell (s : Bool) (k : ℕ) :
    sym m x 0 (offset s k) = initial x s k := by
  have pos (n : ℕ) : sym m x 0 (n : ℤ) = x[n]? := by
    change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (tapeSymbols x))).nth (n:ℤ) = _
    rw [Tape.mk'_nth_nat,ListBlank.nth_mk,List.getI_eq_getElem?_getD,tapeSymbols,
      List.getElem?_map]
    cases x[n]? <;> rfl
  cases s with
  | false => simpa [initial,offset] using pos k
  | true =>
    cases k with
    | zero => simpa [initial,offset] using pos 0
    | succ k =>
      change (ListBlank.mk ([] : List Cell)).nth k = _
      rw [ListBlank.nth_mk, List.getI_eq_default _ (by simp)]
      simp [initial]
      rfl

theorem next_state (t : ℕ) :
    (machine m).next (state m x t) (sym m x t 0) = state m x (t+1) := by
  apply Subtype.ext
  change (advance m (state m x t) _).val = (stepOrStay m.M (config m x t)).q
  unfold advance
  split <;> rename_i e <;>
    simp only [state,sym,Tape.nth_zero] at e ⊢ <;>
    simp [stepOrStay,step,e]

theorem next_cell (t : ℕ) (i : ℤ) :
    let q := state m x t
    let a := sym m x t 0
    let y := sym m x t (i + (machine m).move q a)
    sym m x (t+1) i = if i = 0 then (machine m).write q a y else y := by
  change (stepOrStay m.M (config m x t)).Tape.nth i = _
  simp only [machine,state,sym,Tape.nth_zero,stepOrStay,step]
  cases h : m.M (config m x t).q (config m x t).Tape.head with
  | none => simp [displacement,rewriteHead]
  | some pair =>
    rcases pair with ⟨q,(_|_)⟩
    · rename_i dir
      cases dir <;> simp [displacement,rewriteHead,sub_eq_add_neg]
    · simp [displacement,rewriteHead]

variable {x} {d : ℕ}

def Correct (l : Label (State m)) (t i : Dig d x) : Prop :=
  state m x (num t) = l.1 ∧ sym m x (num t) (offset l.2.2 (num i)) = l.2.1

theorem table_sound :
    ∀ (l : Label (State m)) (t i : Dig (d+1) x),
      addr l t i ∈ (machine m).table d x → Correct m l t i := by
  refine (machine m).sound (P:=Correct m) ?_
  intro S ih l t i ok
  unfold Correct
  rcases ok with ⟨time,start,c⟩|⟨u,z,j,q,a,c,s,time,hz,head,cell,nq,shift,update⟩
  · rw [time,start_cell]
    exact ⟨start.symm,c⟩
  · obtain ⟨e,h⟩ := ih _ _ _ head
    obtain ⟨_,v⟩ := ih _ _ _ cell
    change state m x (num u) = q at e
    change sym m x (num u) (offset false (num z)) = a at h
    change sym m x (num u) (offset s (num j)) = c at v
    rw [hz, (offset_zero false 0).mpr rfl] at h
    rw [←time,←next_state m x,next_cell m x]
    rw [e,h,nq,←shift,v]
    simp only [offset_zero]
    exact ⟨trivial,update.elim (fun p => by rw [ite_eq_left p.1,p.2])
      (fun p => by rw [ite_eq_right p.1,p.2])⟩

/-- Every required cell, including a blank just beyond the input, is derived. -/
theorem table_complete (t k : ℕ) (h : t+k < (x.length+2)^(d+1))
    (u i : Dig (d+1) x) (ht : num u = t) (hi : num i = k) (s : Bool) :
    addr (state m x t,sym m x t (offset s k),s) u i ∈ (machine m).table d x := by
  induction t generalizing k u i s with
  | zero =>
    apply (machine m).closed
    exact Or.inl ⟨ht,rfl,by rw [hi]; exact (start_cell m x s k).symm⟩
  | succ t ih =>
    let q := state m x t
    let a := sym m x t 0
    let p := offset s k + (machine m).move q a
    have hp : p.natAbs ≤ k+1 := by
      have h1 := Int.natAbs_add_le (offset s k) ((machine m).move q a)
      have h2 := (machine m).short q a
      rw [offset_abs] at h1
      unfold p
      omega
    obtain ⟨v,hv⟩ := num_onto (d:=d+1) (m:=x.length+2) (k:=t) (by omega)
    obtain ⟨z,hz⟩ := num_onto (d:=d+1) (m:=x.length+2) (k:=0) (by omega)
    obtain ⟨j,hj⟩ := num_onto (d:=d+1) (m:=x.length+2) (k:=p.natAbs) (by omega)
    obtain ⟨r,hr⟩ := offset_cover p
    have head := ih 0 (by omega) v z hv hz false
    have cell := ih p.natAbs (by omega) v j hv hj r
    rw [hr] at cell
    apply (machine m).closed
    refine Or.inr ⟨v,z,j,q,a,sym m x t p,r,by omega,hz,head,cell,next_state m x t,?_,?_⟩
    · rw [hi,hj,hr]
    · dsimp only
      rw [hi,next_cell m x]
      simp only [offset_zero]
      by_cases zero : k = 0
      · exact Or.inl ⟨zero,by rw [ite_eq_left zero]⟩
      · exact Or.inr ⟨zero,by rw [ite_eq_right zero]⟩

theorem agrees {n : ℕ} {y : Bool}
    (run : MachineOutputsInTime m.M (tapeSymbols x) (tapeSymbols (Computability.encodeBool y)) n)
    (space : n < (x.length+2)^(d+1)) :
    ((machine m).grammar d).output (wordInput x) = y := by
  obtain ⟨out,stop⟩ := runCfg_of_machineOutputsInTime run
  have final : sym m x n 0 = some y := by
    unfold sym config
    rw [out]
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [Control.output]
  constructor
  · rintro ⟨t,z,q,hz,mem,hq⟩
    obtain ⟨e,read⟩ := table_sound m _ _ _ mem
    change state m x (num t) = q at e
    change sym m x (num t) (offset false (num z)) = some true at read
    rw [hz,(offset_zero false 0).mpr rfl] at read
    have halt : step m.M (config m x (num t)) = none := by
      rw [step_eq_none_iff]
      change m.M (state m x (num t)).val (sym m x (num t) 0) = none
      rw [e,read]
      exact hq
    have equal : config m x n = config m x (num t) := by
      rcases le_total (num t) n with h|h
      · exact runCfg_stays_of_halted halt _ h
      · exact (runCfg_stays_of_halted stop _ h).symm
    unfold sym at final read
    rw [equal,read] at final
    exact (Option.some.inj final).symm
  · rintro rfl
    obtain ⟨t,ht⟩ := num_onto space
    obtain ⟨z,hz⟩ := num_onto (d:=d+1) (m:=x.length+2) (k:=0) (by omega)
    have mem := table_complete m n 0 (by omega) t z ht hz false
    rw [(offset_zero false 0).mpr rfl,final] at mem
    refine ⟨t,z,state m x n,hz,mem,?_⟩
    change m.M (state m x n).val (some true) = none
    rw [←final]
    exact step_eq_none_iff.mp stop

theorem power_bound (p : Polynomial ℕ) : ∃ d : ℕ, ∀ n, p.eval n < (n+2)^(d+1) := by
  let A := (p.support.card + 1) * (p.support.sup (fun n => p.coeff n) + 1) *
    (p.support.sup id + 1)
  refine ⟨A+A,fun n => ?_⟩
  have h : p.eval n ≤ A * (n+1)^A := NPComplete.RAMToTM.polynomial_nat_eval_le_power p n
  have u : A < (n+2)^(A+1) := by
    calc
      A < A+1 := Nat.lt_succ_self _
      _ < 2^(A+1) := Nat.lt_two_pow_self
      _ ≤ (n+2)^(A+1) := Nat.pow_le_pow_left (by omega) _
  rw [Nat.add_assoc,pow_add, Nat.mul_comm ((n+2)^A)]
  exact h.trans_lt ((Nat.mul_lt_mul_of_pos_right u (by positivity : 0 < (n+1)^A)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) A)))

end TTG.FO
