import TTG.Capture
import TTG.Logic
/-! Section 6.1. A syntax translation within the grammar formalism.
A fresh tuple consists of data padded on the right by the first point, then
a fixed binary address over the two distinguished endpoints. -/
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
open TTG.FO
open scoped Classical
noncomputable section
namespace Note.Packing
variable {r : ℕ} (a : Fin r → ℕ)
abbrev width := Finset.univ.sup a
abbrev bits (r : ℕ) := Nat.clog 2 r
abbrev size := width a + bits r
def single : Fin 1 → ℕ := fun _ => size a
def tags (r : ℕ) : Fin r ↪ (Fin (bits r) → Bool) :=
  (Function.Embedding.nonempty_of_card_le (α:=Fin r) (β:= Fin (bits r) → Bool)
    (by simpa [Fintype.card_fun,bits] using Nat.le_pow_clog (by decide : 1 < 2) r)).some

def slot {V : Type} (i : Fin r) (u : Fin (a i) → V) (lo hi : V) (j : Fin (size a)) : V :=
  if h : j.val < a i then u ⟨j.val,h⟩
  else if h : j.val < width a then lo
  else if tags r i ⟨j.val - width a,by have := j.isLt;unfold size at this;omega⟩ then hi else lo

def encode (x : Word) (i : Fin r) (u : Fin (a i) → Pos x) : Fin (size a) → Pos x :=
  slot a i u 0 (Fin.last (x.length+1))

theorem map_slot {V W : Type} (f : V → W) (i : Fin r) (u : Fin (a i) → V) (lo hi : V) :
    f ∘ slot a i u lo hi = slot a i (f ∘ u) (f lo) (f hi) := by
  funext j; simp only [Function.comp_apply,slot];split <;> [rfl;split <;> [rfl;split <;> rfl]]

theorem firstData (x : Word) (i : Fin r) (u : Fin (a i) → Pos x) (k : Fin (a i)) :
    encode a x i u ⟨k,lt_of_lt_of_le k.isLt
      (le_trans (Finset.le_sup (f:=a) (Finset.mem_univ i)) (Nat.le_add_right _ _))⟩ = u k := by
  simp [encode,slot,k.isLt]

theorem lastTag (x : Word) (i : Fin r) (u : Fin (a i) → Pos x) (k : Fin (bits r)) :
    encode a x i u ⟨width a + k, Nat.add_lt_add_left k.isLt _⟩ =
       if tags r i k then Fin.last (x.length+1) else 0 := by
  have h : a i ≤ width a := Finset.le_sup (Finset.mem_univ i)
  simp only [encode,slot,dite_eq_right (show ¬width a + (k:ℕ) < a i by omega),
    dite_eq_right (show ¬width a + (k:ℕ) < width a by omega),Nat.add_sub_cancel_left]

theorem uniqueTag (x : Word) {i j : Fin r} {u : Fin (a i) → Pos x} {v : Fin (a j) → Pos x}
    (h : encode a x i u = encode a x j v) : i = j := by
  apply (tags r).injective
  funext k
  have e := congrFun h ⟨width a+k, Nat.add_lt_add_left k.isLt _⟩
  rw [lastTag,lastTag] at e
  cases f : tags r i k <;> cases g : tags r j k <;> simp [f,g] at e ⊢

theorem uniqueData (x : Word) {i : Fin r} {u v : Fin (a i) → Pos x}
    (h : encode a x i u = encode a x i v) : u = v := by
  funext k
  rw [←firstData a x i u k,h,firstData]

def decode (x : Word) (S : Rows (single a) x) : Rows a x :=
  Finset.univ.filter fun p => (⟨(0 : Fin 1),encode a x p.1 p.2⟩ : Address (wordSignature (single a)) _) ∈ S

theorem mem (x : Word) (S : Rows (single a) x) (i : Fin r) (u : Fin (a i) → Pos x) :
    (⟨i,u⟩ : Address (wordSignature a) _) ∈ decode a x S ↔
      (⟨(0 : Fin 1),encode a x i u⟩ : Address (wordSignature (single a)) _) ∈ S := by
  simp [decode]

theorem onRecord {b : Bool} {V : Type} (i : Fin r) (u : Fin (a i) → V) (neg : Bool)
    (h : neg = true → b = true) :
    Def b (a:=single a) (V:=V) (fun x S v =>
      if neg then (⟨i,v ∘ u⟩ : Address (wordSignature a) _) ∉ decode a x S
      else (⟨i,v ∘ u⟩ : Address (wordSignature a) _) ∈ decode a x S) := by
  intro n ι
  let shift (t : V) := (ι t).succ.succ
  let args := slot a i (shift ∘ u) (1 : Fin (n+2)) 0
  let rel : Formula (wordSignature (single a)) b (n+2) :=
    if e : neg then .notRecord (h e) (0 : Fin 1) args else .record (0 : Fin 1) args
  refine ⟨.ex (.ex (.conj (.input (1 : Fin 3) (fun _ => (1 : Fin (n+2)))) (.conj (.input (2 : Fin 3) (fun _ => (0 : Fin (n+2)))) rel))),?_⟩
  intro x S v
  let ev (l m : Pos x) : Fin (n+2) → Pos x := Fin.cases m (Fin.cases l v)
  change (∃ l m : Pos x, (l.val == 0) = true ∧ (m.val == x.length + 1) = true ∧
        rel.Holds (wordInput x) S (ev l m)) ↔ _
  have renv (l m : Pos x) : ev l m ∘ args = slot a i ((v ∘ ι) ∘ u) l m := by
    unfold args
    rw [map_slot]
    have e : ev l m ∘ (shift ∘ u) = (v ∘ ι) ∘ u := by
      funext j; simp only [ev,shift,Function.comp_apply,Fin.cases_succ]
    rw [e]
    rfl
  have fg (l : Pos x) : (l.val == 0) = true ↔ l = 0 :=
    beq_iff_eq.trans ⟨fun h => Fin.ext h, fun e => by rw [e]; rfl⟩
  have gh (m : Pos x) : (m.val == x.length+1) = true ↔ m = Fin.last (x.length+1) :=
    beq_iff_eq.trans ⟨fun h => Fin.ext h, fun e => by rw [e]; rfl⟩
  simp only [fg,gh,exists_eq_left,exists_and_left]
  have z := mem a x S i ((v ∘ ι) ∘ u)
  unfold encode at z
  rw [←renv] at z
  cases neg
  · simp only [rel,Bool.false_eq_true,dite_false,ite_false,Formula.Holds]
    exact z.symm
  · simp only [rel,dite_true,ite_true,Formula.Holds]
    exact not_congr z.symm

variable {a}
theorem translate {n : ℕ} {b : Bool}
    (p : Formula (wordSignature a) b n) :
    Def b (a:=single a) (V:=Fin n) (fun x S e =>
      p.Holds (wordInput x) (decode a x S) e) := by
  induction p with
  | truth => exact Def.const True
  | falsity => exact Def.const False
  | equal i j => exact fun _ f => ⟨.equal (f i) (f j),fun _ _ _ => Iff.rfl⟩
  | unequal i j => exact fun _ f => ⟨.unequal (f i) (f j),fun _ _ _ => Iff.rfl⟩
  | less i j => exact fun _ f => ⟨.less (f i) (f j),fun _ _ _ => Iff.rfl⟩
  | notLess i j => exact fun _ f => ⟨.notLess (f i) (f j),fun _ _ _ => Iff.rfl⟩
  | input i u => exact fun _ f => ⟨.input i (f ∘ u),fun _ _ _ => Iff.rfl⟩
  | notInput i u => exact fun _ f => ⟨.notInput i (f ∘ u),fun _ _ _ => Iff.rfl⟩
  | record i u => exact onRecord a i u false (by simp)
  | notRecord h i u => exact onRecord a i u true (fun _ => h)
  | conj _ _ ih jh => exact ih.and jh
  | disj _ _ ih jh => exact ih.or jh
  | @all n p ih =>
    intro k f
    let f' : Fin (n+1) → Fin (k+1) := Fin.cases 0 (fun i => (f i).succ)
    obtain ⟨q,w⟩ := ih _ f'
    refine ⟨.all q, fun x S v => ?_⟩
    simp only [Formula.Holds]
    apply forall_congr'
    intro z
    have e : (Fin.cases z v) ∘ f' = Fin.cases z (v ∘ f) := by
      funext i;cases i using Fin.cases <;> rfl
    rw [w,e]
  | @ex n p ih =>
    intro k f
    let f' : Fin (n+1) → Fin (k+1) := Fin.cases 0 (fun i => (f i).succ)
    obtain ⟨q,w⟩ := ih _ f'
    refine ⟨.ex q, fun x S v => ?_⟩
    simp only [Formula.Holds]
    apply exists_congr
    intro z
    have e : (Fin.cases z v) ∘ f' = Fin.cases z (v ∘ f) := by
      funext i;cases i using Fin.cases <;> rfl
    rw [w,e]

variable (a)
theorem matchesTuple {V : Type} (i : Fin r) (u : Fin (a i) → V) (z : Fin (size a) → V) :
    Def false (a:=single a) (V:=V) (fun x _ v =>
      v ∘ z = encode a x i (v ∘ u)) := by
  simp only [funext_iff]
  apply Def.everyFinite
  intro j
  by_cases hj : j.val < a i
  · simp only [encode,slot,dite_eq_left hj,Function.comp_apply]
    exact fun _ f => ⟨.equal (f (z j)) (f (u ⟨j,hj⟩)),fun _ _ _ => Iff.rfl⟩
  · simp only [encode,slot,dite_eq_right hj,Function.comp_apply]
    by_cases h : j.val < width a
    · simp only [dite_eq_left h]
      exact (Def.digitZero (a:=single a) (b:=false) (z j)).iff
        (fun _ _ _ => ⟨fun e => Fin.ext e,fun e => by rw [e];rfl⟩)
    · simp only [dite_eq_right h]
      split
      · exact (Def.digitLast (a:=single a) (b:=false) (z j)).iff
          (fun _ _ _ => ⟨fun e => Fin.ext e,fun e => by rw [e];rfl⟩)
      · exact (Def.digitZero (a:=single a) (b:=false) (z j)).iff
          (fun _ _ _ => ⟨fun e => Fin.ext e,fun e => by rw [e];rfl⟩)

variable {a} (P : Program (wordSignature a))
def rule : Pred (single a) (Fin (size a)) := fun x S v =>
  ∃ i : Fin r, ∃ u : Fin (a i) → Pos x,
    v = encode a x i u ∧ (P.rule i).Holds (wordInput x) (decode a x S) u

theorem rule_def : Def false (rule P) := by
  unfold rule
  apply Def.someFinite
  intro i
  apply Def.exVec (d:=a i)
  exact (matchesTuple a i Sum.inl Sum.inr).and ((translate (P.rule i)).rename Sum.inl)

def Correct (Q : Program (wordSignature (single a))) :=
  (∀ x S v, (Q.rule (0 : Fin 1)).Holds (wordInput x) S v ↔ rule P x S v) ∧
  (∀ x S, Q.readout.Holds (wordInput x) S Fin.elim0 ↔
     P.readout.Holds (wordInput x) (decode a x S) Fin.elim0)
theorem program : ∃ Q, Correct P Q := by
  obtain ⟨f,h⟩ := rule_def P _ id
  obtain ⟨q,k⟩ := translate P.readout 0 id
  refine ⟨⟨fun _ => f,q⟩,?_,?_⟩
  · exact fun x S v => h x S v
  · exact fun x S => k x S Fin.elim0

variable {P} {Q : Program (wordSignature (single a))}
theorem step (h : Correct P Q) (x : Word) (S : Rows (single a) x) :
    decode a x (Q.update (wordInput x) S) = P.update (wordInput x) (decode a x S) := by
  ext ⟨i,u⟩
  erw [mem a x _ i u,Program.mem_update_iff,Program.mem_update_iff,mem a x S i u,h.1]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,v,e,w⟩
    obtain rfl := uniqueTag a x e
    obtain rfl := uniqueData a x e
    exact w
  · exact fun w => ⟨i,u,rfl,w⟩

theorem round (h : Correct P Q) (x : Word) (t : ℕ) :
    decode a x (Q.stage (wordInput x) t) = P.stage (wordInput x) t := by
  induction t with
  | zero => ext ⟨i,u⟩;simp [Program.stage,decode]
  | succ t ih => rw [Program.stage,step h,ih,Program.stage]

theorem correct (h : Correct P Q) (x : Word) :
    Q.output (wordInput x) = P.output (wordInput x) := by
  have e := round h x (Program.budget (wordSignature (single a)) (x.length+2) + Program.budget (wordSignature a) (x.length+2))
  have d : decode a x (Q.leastFixedPoint (wordInput x)) = P.leastFixedPoint (wordInput x) := by
    rw [Q.stage_after_budget,add_comm (Program.budget (wordSignature (single a)) (x.length+2)),P.stage_after_budget] at e
    exact e
  apply Bool.eq_iff_iff.mpr
  rw [Program.output_true_iff,Program.output_true_iff,h.2,d]

theorem one_relation (g : TTG.Grammar) :
    ∃ Q : Program (wordSignature (single g.arity)),
      let packed : TTG.Grammar := ⟨1,by decide,single g.arity,Q⟩
      (∀ j, packed.arity j = Finset.univ.sup g.arity + Nat.clog 2 g.count) ∧
      (∀ x t, decode g.arity x (Q.stage (wordInput x) t) =
         g.program.stage (wordInput x) t) ∧ packed.run = g.run := by
  obtain ⟨Q,h⟩ := program g.program
  exact ⟨Q,fun _ => rfl,round h,funext (correct h)⟩
end Note.Packing
end
