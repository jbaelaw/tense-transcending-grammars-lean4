import TTG.SweepProof

/-! Polynomially many adaptive calls. The last invocation may use a different
fixed machine. All inputs have a linear bound and all time bounds are explicit. -/
noncomputable section
open scoped Classical
open Turing Turing.TM0 NPComplete.CookLevin
open EtaVoyage.UniversalSatObservation
namespace TTG.FO
namespace Schedule

variable (P : Schedule) (f : Bool → Word → Bool) (last : Bool) {x : Word} {d : ℕ}

theorem cells {r : Dig (d+1) x} {b : Bool}
    (ready : (P.store x (P.table last d x)).Complete (P.past f x (num r)))
    (size : (P.input f x (num r) b).length < limit (d+1) x)
    (t k : ℕ) (h : t+k < (x.length+2)^(d+1))
    (u i : Dig (d+1) x) (ht : num u = t) (hi : num i = k) (s : Bool) :
    let m := P.tm b
    let y := P.input f x (num r) b
    P.item (some ⟨b,state m y t,sym m y t (offset s k),s⟩) r u i ∈ P.table last d x := by
  intro m y
  induction t generalizing k u i s with
  | zero =>
    apply P.closed last
    simp only [rule]
    refine Or.inl ⟨ht,rfl,?_⟩
    rw [start_cell]
    unfold load
    rw [hi,initial]
    split
    next e => exact Or.inl ⟨e.1,e.2,rfl⟩
    next e =>
      refine Or.inr ⟨by cases s with | false => exact Or.inl rfl | true => exact Or.inr (by by_contra h; exact e ⟨rfl,h⟩),?_⟩
      have length : (P.past f x (num r)).length < (P.store x (P.table last d x)).B := by
        rw [past,history_size]
        exact num_lt _
      have val := Shape.cell_complete ready length (P.tape b) size
        (i:=k) (show k < limit (d+1) x by unfold limit; omega)
      rw [past,history_size] at val
      exact val
  | succ t ih =>
    let q := state m y t
    let a := sym m y t 0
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
    obtain ⟨o,ho⟩ := offset_cover p
    have head := ih 0 (by omega) v z hv hz false
    have cell := ih p.natAbs (by omega) v j hv hj o
    rw [ho] at cell
    apply P.closed last
    simp only [rule]
    refine Or.inr ⟨v,z,j,q,a,sym m y t p,o,by omega,hz,head,cell,next_state m y t,?_,?_⟩
    · rw [hi,hj,ho]
    · rw [hi,next_cell m y]
      simp only [offset_zero]
      by_cases zero : k = 0
      · exact Or.inl ⟨zero,by rw [ite_eq_left zero]⟩
      · exact Or.inr ⟨zero,by rw [ite_eq_right zero]⟩

structure Enough (d : ℕ) (x : Word) : Prop where
  room : x.length < limit (d+1) x
  words : ∀ k ≤ x.length, ∀ b, (P.input f x k b).length < limit (d+1) x
  time : ∀ k ≤ x.length, ∀ b, ∃ n < limit (d+1) x,
    Computes (P.tm b) (P.input f x k b) (f b (P.input f x k b)) n

theorem complete (bound : P.Enough f d x) (k : ℕ) (hk : k ≤ x.length)
    (r : Dig (d+1) x) (hr : num r = k) (b : Bool) :
    P.seen (P.table last d x) b r (f b (P.input f x k b)) := by
  induction k using Nat.strong_induction_on generalizing b r with
  | ind k ih =>
    have ready : (P.store x (P.table last d x)).Complete (P.past f x (num r)) := by
      refine ⟨P.added last,?_⟩
      intro i a e
      rw [hr] at e
      have lt : i < k := by
        have h := (List.getElem?_eq_some_iff.mp e).choose
        simpa [past] using h
      have value := history_at (P.tape false) (f false) x lt
      have same : a = f false (P.input f x i false) := Option.some.inj (e.symm.trans value)
      obtain ⟨u,hu⟩ := num_onto (d:=d+1) (m:=x.length+2) (lt.trans (hk.trans_lt bound.room))
      exact ⟨u,hu,same.symm ▸ ih i lt (lt.le.trans hk) u hu false⟩
    subst k
    obtain ⟨n,lt,run⟩ := bound.time _ hk b
    obtain ⟨out,stop⟩ := runCfg_of_machineOutputsInTime run
    let m := P.tm b
    let y := P.input f x (num r) b
    have final : sym m y n 0 = some (f b y) := by
      unfold sym config m y
      rw [out]
      rfl
    obtain ⟨t,ht⟩ := num_onto lt
    obtain ⟨z,hz⟩ := num_onto (d:=d+1) (m:=x.length+2) (k:=0) (Nat.zero_lt_of_lt lt)
    have mem := P.cells f last (r:=r) (b:=b) ready (bound.words _ hk b) n 0 lt t z ht hz false
    change P.item (some ⟨b,state m y n,sym m y n (offset false 0),false⟩) r t z ∈ P.table last d x at mem
    rw [(offset_zero false 0).mpr rfl,final] at mem
    refine ⟨t,z,state m y n,hz,mem,?_⟩
    change m.M (state m y n).val (some (f b y)) = none
    rw [←final]
    exact step_eq_none_iff.mp stop

theorem computes (total : ∀ b y, ∃ n, Computes (P.tm b) y (f b y) n) (bound : P.Enough f d x) :
    (P.grammar last d).output (wordInput x) =
      f last (P.input f x (if last then x.length else 0) last) := by
  let k := if last then x.length else 0
  have hk : k ≤ x.length := by unfold k; split <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [output]
  constructor
  · rintro ⟨r,e,h⟩
    have v := P.seen_sound f total _ (P.valid f total last) h
    have hr : num r = k := by
      unfold k
      cases last
      · exact e
      · exact Eq.symm e
    rw [hr] at v
    exact v.symm
  · intro e
    obtain ⟨r,hr⟩ := num_onto (d:=d+1) (m:=x.length+2) (hk.trans_lt bound.room)
    refine ⟨r,by rw [hr]; unfold k; cases last <;> simp,?_⟩
    have mem := P.complete f last bound k hk r hr last
    change f last (P.input f x k last) = true at e
    rw [e] at mem
    exact mem

end Schedule

/-- Evaluate the fixed expression for the first call or for the final call
after exactly |x| adaptive binary choices. -/
def cascade (g : Bool → Word → Bool) (s : Bool → Shape) (last : Bool) (x : Word) :=
  g last ((s last).eval x (history (s false) (g false) x (if last then x.length else 0)))

theorem cascade_poly (g : Bool → Word → Bool) (s : Bool → Shape) (last : Bool)
    (p : ∀ b, Poly id (g b)) : Poly id (cascade g s last) := by
  let M := fun b => Classical.choice (p b)
  let P : Schedule := ⟨fun b => (M b).toTM0ComputableAux,s⟩
  have total (b y) : ∃ n, Schedule.Computes (P.tm b) y (g b y) n :=
    ⟨_,(M b).outputsFun y⟩
  let u (b : Bool) : Polynomial ℕ := Polynomial.C (s b).factor * (Polynomial.X + 2)
  let a (b : Bool) := u b + (M b).time.comp (u b)
  obtain ⟨d,e⟩ := power_bound (Polynomial.X + (a false + a true))
  have enough (x : Word) : P.Enough g d x := by
    have room := e x.length
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_add] at room
    have per (b : Bool) : (a b).eval x.length < limit (d+1) x := by
      unfold limit
      cases b <;> omega
    have aux (k : ℕ) (hk : k ≤ x.length) (b : Bool) :
        (P.input g x k b).length ≤ (u b).eval x.length := by
      simp only [u,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,
        Polynomial.eval_X,Polynomial.eval_ofNat]
      exact Shape.length_bound _ _ (by simpa [Schedule.past] using hk) _
    refine ⟨by unfold limit; omega,?_,?_⟩
    · intro k hk b
      have h := per b
      unfold a at h
      rw [Polynomial.eval_add] at h
      exact (aux k hk b).trans_lt (by omega)
    · intro k hk b
      refine ⟨_,?_,(M b).outputsFun (P.input g x k b)⟩
      have h := per b
      unfold a at h
      rw [Polynomial.eval_add,Polynomial.eval_comp] at h
      exact (eval_mono_nat (M b).time (aux k hk b)).trans_lt (by omega)
  have pos : Nonempty P.Key := ⟨none⟩
  let H : Grammar := ⟨_,Fintype.card_pos,_,P.grammar last d⟩
  have eq : H.run = cascade g s last := funext fun x => P.computes g last total (enough x)
  rw [←eq]
  exact H.fast

end TTG.FO
