import TTG.Nine

/-! Observing any one of the successive calls. The unary address in the
framed input is distinguished by the first zero, independent of the suffix. -/
noncomputable section
open scoped Classical
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
open NPComplete.CookLevin
namespace TTG.FO

def queried (j : ℕ) (x : Word) := pairBits (List.replicate j true) x

theorem queried_eq (j : ℕ) (x : Word) : queried j x = List.replicate (j+j) true ++ false::x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show j.succ+j.succ = (j+j)+1+1 by omega,List.replicate_succ,List.replicate_succ]
    exact congrArg (fun z => true::true::z) ih

variable {V : Type} {r d : ℕ} {a : Fin r → ℕ}

def mark (x : Word) (i : ℕ) := x[i]? = some false ∧ ∀ j : Pos x, j.val < i → x[j.val]? = some true

theorem mark_at (j : ℕ) (x : Word) : mark (queried j x) (j+j) := by
  rw [queried_eq]
  constructor
  · simp
  · intro i h; simp [List.getElem?_append_left (show i.val < (List.replicate (j+j) true).length
        by simpa using h),h]

theorem mark_unique (x : Word) {a b : ℕ} (ha : mark x a) (hb : mark x b) : a=b := by
  have le (i j) (p : mark x i) (q : mark x j) : j ≤ i := by
    by_contra! h
    have lt := (List.getElem?_eq_some_iff.mp p.1).choose
    have := q.2 ⟨i,by omega⟩ h
    exact Bool.false_ne_true (Option.some.inj (p.1.symm.trans this))
  exact le_antisymm (le _ _ hb ha) (le _ _ ha hb)

namespace Def
theorem allPos {R : ∀ x, Rows a x → Env V x → Pos x → Prop}
    (p : Def true (a:=a) (V:=Option V) (fun x S v => R x S (v ∘ some) (v none))) :
    Def true (a:=a) (V:=V) (fun x S v => ∀ z, R x S v z) := by
  intro n ι
  let k : Option V → Fin (n+1) := fun v => v.elim 0 (fun i => (ι i).succ)
  obtain ⟨f,hf⟩ := p _ k
  refine ⟨.all f,fun x S v => ?_⟩
  rw [Formula.Holds]
  simp only [hf,Function.comp_def,k,Option.elim_some,Option.elim_none,Fin.cases_succ,Fin.cases_zero]

theorem marked (i : Vec (d+1) V) :
    Def true (a:=a) (V:=V) (fun x _ v => mark x (num (v ∘ i))) := by
  have e : Def true (a:=a) (V:=V)
      (fun x _ v => ∀ j : Pos x, ¬j < v (i 0) ∨ x[j.val]? = some true) := by
    apply allPos
    apply or
    · intro n ι
      exact ⟨.notLess (ι none) (ι (some (i 0))),fun _ _ _ => Iff.rfl⟩
    · exact digitInput none (some true)
  apply (and (zeroNum (i ∘ Fin.succ)) (and (digitInput (i 0) (some false)) e)).iff
  intro x S v
  rw [num_step]
  simp only [Function.comp_assoc,Function.comp_apply]
  by_cases h : num (v ∘ i ∘ Fin.succ) = 0
  · simp only [h,mul_zero,add_zero,true_and,mark,Fin.lt_def,or_iff_not_imp_left,not_not]
  · have le : x.length ≤ (v (i 0)).val + (x.length+2)*num (v ∘ i ∘ Fin.succ) := by
      have := Nat.mul_le_mul_left (x.length+2) (show 1 ≤ num (v ∘ i ∘ Fin.succ) by omega)
      omega
    simp [h,mark,List.getElem?_eq_none le]

end Def

namespace Schedule
variable (P : Schedule)

def lookup {x : Word} (S : P.Rows3 d x) : Prop :=
  ∃ k i : Dig d x, P.item none k k i ∈ S ∧ mark x (num i) ∧ P.seen S false k true

theorem lookupDef (d : ℕ) :
    Def true (a:=P.widths (d+1)) (V:=Fin 0) (fun _ S _ => P.lookup S) := by
  unfold lookup
  apply Def.exVec
  apply Def.exVec
  exact Def.and (P.itemDef none (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) Sum.inl)
    (Def.and (Def.marked Sum.inl) (P.seenDef false true (Sum.inr ∘ Sum.inl)))

def observer (d : ℕ) : Program (wordSignature (P.widths (d+1))) :=
  ⟨(P.grammar false d).rule,(P.lookupDef d _ id).choose⟩

theorem reads {d : ℕ} (f : Bool → Word → Bool)
    (total : ∀ b y, ∃ n, Computes (P.tm b) y (f b y) n)
    (bound : ∀ x, P.Enough f d x) (j : ℕ) (data : Word) :
    (P.observer d).output (wordInput (queried j data)) =
    f false (P.input f (queried j data) j false) := by
  let x := queried j data
  have len : j+j < x.length := (List.getElem?_eq_some_iff.mp (mark_at j data).1).choose
  have same (n : ℕ) : (P.observer d).stage (wordInput x) n =
      (P.grammar false d).stage (wordInput x) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Program.stage,Program.stage,ih]; rfl
  apply Bool.eq_iff_iff.mpr
  rw [Program.output_true_iff,Program.leastFixedPoint,same]
  refine ((P.lookupDef d _ id).choose_spec x (P.table false d x) Fin.elim0).trans ?_
  constructor
  · rintro ⟨k,i,add,e,r⟩
    have ok := P.valid f total false (x:=x) (d:=d)
    have eq := P.seen_sound f total _ ok r
    have h : num k + num k = num i := ok _ _ _ _ add
    have p := mark_unique x e (mark_at j data)
    rw [show num k=j by omega] at eq
    exact eq.symm
  · intro yes
    obtain ⟨k,t,i,hk,ht,hi,a⟩ := P.added false j j (len.trans (bound x).room)
    have eq := num_inj (ht.trans hk.symm)
    subst t
    have seen := P.complete f false (bound x) j (by omega) k hk false
    change f false (P.input f x j false) = true at yes
    rw [yes] at seen
    exact ⟨k,i,a,by rw [hi]; exact mark_at _ _,seen⟩

end Schedule

theorem observe (g : Word → Bool) (shape : Shape) (p : Poly id g) :
    ∃ G : Grammar, ∀ j x, G.run (queried j x) =
      g (shape.eval (queried j x) (history shape g (queried j x) j)) := by
  let s := fun _ : Bool => shape
  let funcs := fun _ : Bool => g
  let M := fun _ : Bool => Classical.choice p
  let P : Schedule := ⟨fun b => (M b).toTM0ComputableAux,s⟩
  have total (b y) : ∃ n, Schedule.Computes (P.tm b) y (funcs b y) n :=
    ⟨_,(M b).outputsFun y⟩
  let u (b : Bool) : Polynomial ℕ := Polynomial.C (s b).factor * (Polynomial.X + 2)
  let a (b : Bool) := u b + (M b).time.comp (u b)
  obtain ⟨d,e⟩ := power_bound (Polynomial.X + (a false + a true))
  have enough (x : Word) : P.Enough funcs d x := by
    have room := e x.length
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_add] at room
    have per (b : Bool) : (a b).eval x.length < limit (d+1) x := by
      unfold limit
      cases b <;> omega
    have aux (k : ℕ) (hk : k ≤ x.length) (b : Bool) :
        (P.input funcs x k b).length ≤ (u b).eval x.length := by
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
      refine ⟨_,?_,(M b).outputsFun (P.input funcs x k b)⟩
      have h := per b
      unfold a at h
      rw [Polynomial.eval_add,Polynomial.eval_comp] at h
      exact (eval_mono_nat (M b).time (aux k hk b)).trans_lt (by omega)
  have pos : Nonempty P.Key := ⟨none⟩
  exact ⟨⟨_,Fintype.card_pos,_,P.observer d⟩,P.reads funcs total enough⟩
end TTG.FO
