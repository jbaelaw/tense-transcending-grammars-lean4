import EtaVoyage.UniversalSatObservation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! First-order definability on the two-marker input of §6.
Variables have names in V. Every witness below is a single syntactic formula,
uniform in the length and in the contents of the records. -/
noncomputable section
open scoped Classical
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG.FO

abbrev Word := List Bool
abbrev Pos (x : Word) := Fin (x.length + 2)
abbrev Vec (d : ℕ) (V : Type) := Fin d → V
abbrev Env (V : Type) (x : Word) := V → Pos x
abbrev Rows {r : ℕ} (a : Fin r → ℕ) (x : Word) := Records (wordSignature a) (x.length+2)
abbrev Pred {r : ℕ} (a : Fin r → ℕ) (V : Type) :=
  ∀ x : Word, Rows a x → Env V x → Prop

variable {V W : Type} {r : ℕ} {a : Fin r → ℕ} {b : Bool} {d : ℕ}

def Def (b : Bool) (P : Pred a V) : Prop :=
  ∀ (n : ℕ) (ι : V → Fin n), ∃ f : Formula (wordSignature a) b n,
    ∀ x S (e : Env (Fin n) x), f.Holds (wordInput x) S e ↔ P x S (e ∘ ι)

namespace Def

variable {P Q : Pred a V}

theorem iff (h : Def b P) (e : ∀ x S v, P x S v ↔ Q x S v) : Def b Q := by
  intro n ι
  obtain ⟨f,hf⟩ := h _ ι
  exact ⟨f,fun x S v => (hf x S v).trans (e _ _ _)⟩

theorem rename (h : Def b P) (j : V → W) :
    Def b (a:=a) (fun x S (v : Env W x) => P x S (v ∘ j)) :=
  fun _ ι => h _ (ι ∘ j)

theorem const (p : Prop) : Def b (a:=a) (V:=V) (fun _ _ _ => p) := by
  intro n ι
  by_cases h : p
  · exact ⟨.truth, by simp [Formula.Holds,h]⟩
  · exact ⟨.falsity, by simp [Formula.Holds,h]⟩

theorem and (h : Def b P) (k : Def b Q) :
    Def b (a:=a) (V:=V) (fun x S v => P x S v ∧ Q x S v) := by
  intro n ι
  obtain ⟨f,hf⟩ := h _ ι
  obtain ⟨g,hg⟩ := k _ ι
  exact ⟨.conj f g,by simp only [Formula.Holds,hf,hg,implies_true]⟩

theorem or (h : Def b P) (k : Def b Q) :
    Def b (a:=a) (V:=V) (fun x S v => P x S v ∨ Q x S v) := by
  intro n ι
  obtain ⟨f,hf⟩ := h _ ι
  obtain ⟨g,hg⟩ := k _ ι
  exact ⟨.disj f g,by simp only [Formula.Holds,hf,hg,implies_true]⟩

theorem someFinite {I : Type} [Fintype I] {R : I → Pred a V}
    (h : ∀ i, Def b (R i)) :
    Def b (a:=a) (V:=V) (fun x S v => ∃ i, R i x S v) := by
  suffices ∀ A : Finset I, Def b (a:=a) (V:=V)
      (fun x S v => ∃ i ∈ A, R i x S v) by simpa using this Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simpa using (const (a:=a) (V:=V) (b:=b) False)
  | insert i A _ ih => exact ((h i).or ih).iff (by simp)

theorem everyFinite {I : Type} [Fintype I] {R : I → Pred a V}
    (h : ∀ i, Def b (R i)) :
    Def b (a:=a) (V:=V) (fun x S v => ∀ i, R i x S v) := by
  suffices ∀ A : Finset I, Def b (a:=a) (V:=V)
      (fun x S v => ∀ i ∈ A, R i x S v) by simpa using this Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simpa using (const (a:=a) (V:=V) (b:=b) True)
  | insert i A _ ih => exact ((h i).and ih).iff (by simp)

/-- Binding a whole address uses exactly d first-order existential quantifiers. -/
theorem exVec {R : ∀ x, Rows a x → Env V x → Vec d (Pos x) → Prop}
    (h : Def b (a:=a) (V:=Fin d ⊕ V) (fun x S v =>
      R x S (v ∘ Sum.inr) (v ∘ Sum.inl))) :
    Def b (a:=a) (V:=V) (fun x S v => ∃ z, R x S v z) := by
  induction d generalizing V with
  | zero =>
    let j : Fin 0 ⊕ V → V := Sum.elim Fin.elim0 id
    apply (h.rename j).iff
    intro x S v
    constructor
    · exact fun p => ⟨_,p⟩
    · rintro ⟨z,p⟩
      rw [Subsingleton.elim z (v ∘ j ∘ Sum.inl)] at p
      exact p
  | succ d ih =>
    let j : Fin (d+1) ⊕ V → Fin d ⊕ Option V :=
      Sum.elim (Fin.cases (.inr none) (fun i => .inl i)) (fun i => .inr (some i))
    have sub : Def b (a:=a) (V:=Option V)
        (fun x S v => ∃ z : Vec d (Pos x), R x S (v ∘ some) (Fin.cases (v none) z)) := by
      apply ih (R:=fun x S (v : Env (Option V) x) z =>
        R x S (v ∘ some) (Fin.cases (v none) z))
      apply (h.rename j).iff
      intro x S v
      have he : (v ∘ j) ∘ Sum.inl =
          (Fin.cases (v (.inr none)) (v ∘ Sum.inl) : Vec (d+1) (Pos x)) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [he]
      rfl
    intro n ι
    let k : Option V → Fin (n+1) := fun v => v.elim 0 (fun i => (ι i).succ)
    obtain ⟨f,hf⟩ := sub _ k
    refine ⟨.ex f,fun x S v => ?_⟩
    rw [Formula.Holds]
    simp only [hf,Function.comp_def,k,Option.elim_some,Option.elim_none,Fin.cases_succ,Fin.cases_zero]
    constructor
    · rintro ⟨u,z,hz⟩
      exact ⟨Fin.cases u z,hz⟩
    · rintro ⟨z,hz⟩
      refine ⟨z 0,fun i => z i.succ,?_⟩
      have e : (Fin.cases (z 0) (fun i : Fin d => z i.succ) : Vec (d+1) (Pos x)) = z := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [e]
      exact hz

theorem digitZero (i : V) : Def b (a:=a) (V:=V) (fun _ _ v => (v i).val = 0) := by
  intro n ι
  exact ⟨.input (1 : Fin 3) (fun _ => ι i),by simp [Formula.Holds,wordInput]⟩

theorem digitLast (i : V) : Def b (a:=a) (V:=V) (fun x _ v => (v i).val = x.length+1) := by
  intro n ι
  exact ⟨.input (2 : Fin 3) (fun _ => ι i),by simp [Formula.Holds,wordInput]⟩

theorem digitNotLast (i : V) : Def b (a:=a) (V:=V) (fun x _ v => (v i).val ≠ x.length+1) := by
  intro n ι
  exact ⟨.notInput (2 : Fin 3) (fun _ => ι i),by simp [Formula.Holds,wordInput]⟩

theorem digitSucc (i j : V) :
    Def b (a:=a) (V:=V) (fun _ _ v => (v i).val + 1 = (v j).val) := by
  intro n ι
  refine ⟨.conj (.less (ι i) (ι j)) (.all
    (.disj (.notLess (ι i).succ 0) (.notLess 0 (ι j).succ))),?_⟩
  intro x S v
  simp only [Formula.Holds, Fin.cases_zero,Fin.cases_succ,Function.comp_apply,Fin.lt_def]
  constructor
  · rintro ⟨lt,h⟩
    specialize h ⟨(v (ι i)).val+1,by omega⟩
    change (¬ (v (ι i)).val < (v (ι i)).val+1) ∨ (¬ (v (ι i)).val+1 < (v (ι j)).val) at h
    omega
  · intro eq
    exact ⟨by omega,fun y => by omega⟩

theorem atom (i : Fin r) (w : Vec (a i) V) :
    Def b (a:=a) (V:=V) (fun _ S v => (⟨i,v ∘ w⟩ : Address (wordSignature a) _) ∈ S) :=
  fun _ ι => ⟨.record i (ι ∘ w),fun _ _ _ => Iff.rfl⟩

end Def

def num {m : ℕ} (z : Vec d (Fin m)) : ℕ := (finFunctionFinEquiv z).val

theorem num_lt {m : ℕ} (z : Vec d (Fin m)) : num z < m^d := (finFunctionFinEquiv z).isLt

theorem num_onto {m k : ℕ} (h : k < m^d) : ∃ z : Vec d (Fin m), num z = k :=
  ⟨finFunctionFinEquiv.symm ⟨k,h⟩,by simp [num]⟩

theorem num_inj {m : ℕ} {z w : Vec d (Fin m)} (h : num z = num w) : z = w :=
  finFunctionFinEquiv.injective (Fin.ext h)

theorem num_step {m : ℕ} (z : Vec (d+1) (Fin m)) :
    num z = (z 0).val + m * num (z ∘ Fin.succ) := by
  simp only [num, finFunctionFinEquiv_apply, Fin.sum_univ_succ,Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, Function.comp_apply, pow_succ', Finset.mul_sum, mul_left_comm m]

namespace Def

theorem eqNum (i j : Vec d V) : Def b (a:=a) (V:=V)
    (fun _ _ v => num (v ∘ i) = num (v ∘ j)) := by
  have h : ∀ k, Def b (a:=a) (V:=V) (fun _ _ v => v (i k) = v (j k)) :=
    fun k _ ι => ⟨.equal (ι (i k)) (ι (j k)), fun _ _ _ => Iff.rfl⟩
  apply (everyFinite h).iff
  exact fun _ _ _ => ⟨fun e => congrArg num (funext e),fun e k => congrFun (num_inj e) k⟩

theorem zeroNum (i : Vec d V) : Def b (a:=a) (V:=V)
    (fun _ _ v => num (v ∘ i) = 0) := by
  apply (everyFinite (a:=a) (b:=b) (fun k => digitZero (i k))).iff
  intro x S v
  have z : num (fun _ : Fin d => (0 : Pos x)) = 0 := by simp [num]
  exact ⟨fun h => (congrArg num (show v ∘ i = (fun _ => 0) from funext
    (fun k => Fin.ext (h k)))).trans z,fun e k => congrArg Fin.val (congrFun (num_inj (e.trans z.symm)) k)⟩

theorem nonzeroNum (i : Vec d V) : Def b (a:=a) (V:=V)
    (fun _ _ v => num (v ∘ i) ≠ 0) := by
  have h : ∀ k, Def b (a:=a) (V:=V) (fun _ _ v => (v (i k)).val ≠ 0) :=
    fun k _ ι => ⟨.notInput (1 : Fin 3) (fun _ => ι (i k)),by simp [Formula.Holds,wordInput]⟩
  apply (someFinite h).iff
  intro x S v
  have z : num (fun _ : Fin d => (0 : Pos x)) = 0 := by simp [num]
  rw [← not_forall_not]
  simp only [not_not]
  exact not_congr ⟨fun h => (congrArg num (show v ∘ i = (fun _ => 0) from funext
    (fun k => Fin.ext (h k)))).trans z,fun e k => congrArg Fin.val (congrFun (num_inj (e.trans z.symm)) k)⟩

private theorem carry {m i j u v : ℕ} (hi : i < m) (hj : j < m) :
    (i+1=j ∧ u=v ∨ i+1=m ∧ j=0 ∧ u+1=v) ↔ i+m*u+1=j+m*v := by
  constructor
  · rintro (⟨e,rfl⟩|⟨e,rfl,rfl⟩)
    · omega
    · rw [Nat.mul_succ]; omega
  · intro h
    rcases lt_trichotomy u v with a|a|a
    · have k := Nat.mul_le_mul_left m a
      rw [Nat.mul_succ] at k
      have eq : u+1=v := by
        by_contra ne
        have k' := Nat.mul_le_mul_left m (show u+1+1 ≤ v by omega)
        rw [Nat.mul_succ,Nat.mul_succ] at k'
        omega
      exact Or.inr ⟨by omega,by omega,eq⟩
    · exact Or.inl ⟨by subst u; omega,a⟩
    · have k := Nat.mul_le_mul_left m a
      rw [Nat.mul_succ] at k
      omega

theorem succNum (i j : Vec d V) : Def b (a:=a) (V:=V)
    (fun _ _ v => num (v ∘ i) + 1 = num (v ∘ j)) := by
  induction d with
  | zero =>
    apply (const False).iff
    simp [num]
  | succ d ih =>
    apply (((digitSucc (i 0) (j 0)).and (eqNum (i ∘ Fin.succ) (j ∘ Fin.succ))).or
      ((digitLast (i 0)).and ((digitZero (j 0)).and (ih (i ∘ Fin.succ) (j ∘ Fin.succ))))).iff
    intro x S v
    rw [num_step (v ∘ i),num_step (v ∘ j)]
    have e : (v (i 0)).val = x.length+1 ↔ (v (i 0)).val+1 = x.length+2 := by omega
    rw [e]
    exact carry (v (i 0)).isLt (v (j 0)).isLt

end Def
end TTG.FO
