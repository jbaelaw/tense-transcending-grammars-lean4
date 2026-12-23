import TTG.ShapeDef
import TTG.Simulation
import TTG.Capture

/-! A positive first-order simulation indexed by three tuples.
The first index is the call number, the other two are time and distance.
A separate record computes addition by the successor recurrence. -/
noncomputable section
open scoped Classical
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG.FO
open Shape

structure Schedule where
  tm : Bool → TM
  tape : Bool → Shape

namespace Schedule
variable (P : Schedule) {x : Word} {d : ℕ}

abbrev Key := Option (Σ b : Bool, Label (State (P.tm b)))
abbrev ix := Fintype.equivFin P.Key
abbrev widths (d : ℕ) := fun _ : Fin (Fintype.card P.Key) => d+(d+d)
abbrev Rows3 (d : ℕ) (x : Word) := Rows (P.widths d) x
abbrev item (l : P.Key) (k t i : Dig d x) :
    Address (wordSignature (P.widths d)) (x.length+2) :=
  ⟨P.ix l, Fin.append k (Fin.append t i)⟩

def seen (S : P.Rows3 d x) (b : Bool) (k : Dig d x) (a : Bool) : Prop :=
  ∃ (t z : Dig d x) (q : State (P.tm b)), num z = 0 ∧
    P.item (some ⟨b,q,some a,false⟩) k t z ∈ S ∧ (P.tm b).M q.val (some a) = none

def store (x : Word) (S : P.Rows3 d x) : Store where
  B := limit d x
  sum i j k := ∃ u v w : Dig d x, num u=i ∧ num v=j ∧ num w=k ∧ P.item none u v w ∈ S
  past i b := ∃ k : Dig d x, num k=i ∧ P.seen S false k b

def load (S : P.Rows3 d x) (b : Bool) (k i : Dig d x) (s : Bool) (a : Cell) : Prop :=
  (s=true ∧ num i ≠ 0 ∧ a=none) ∨ ((s=false ∨ num i=0) ∧
    (P.tape b).cell (P.store x S) x (num k) (num i) a)

def rule (S : P.Rows3 d x) (l : P.Key) (k t i : Dig d x) : Prop :=
  match l with
  | none => (num k = 0 ∧ num t = num i) ∨
      ∃ u v : Dig d x, num u+1 = num k ∧ num v+1 = num i ∧ P.item none u t v ∈ S
  | some ⟨b,l⟩ =>
    let M := machine (P.tm b)
    (num t = 0 ∧ l.1 = M.start ∧ P.load S b k i l.2.2 l.2.1) ∨
    ∃ (u z j : Dig d x) (q : State (P.tm b)) (a c : Cell) (s : Bool),
      num u + 1 = num t ∧ num z = 0 ∧ P.item (some ⟨b,q,a,false⟩) k u z ∈ S ∧
      P.item (some ⟨b,q,c,s⟩) k u j ∈ S ∧ M.next q a = l.1 ∧
      offset s (num j) = offset l.2.2 (num i) + M.move q a ∧
      ((num i = 0 ∧ M.write q a c = l.2.1) ∨ (num i ≠ 0 ∧ c = l.2.1))

theorem itemDef {V : Type} {b : Bool} (l : P.Key) (k t i : Vec d V) :
    Def b (a:=P.widths d) (V:=V)
      (fun _ S v => P.item l (v ∘ k) (v ∘ t) (v ∘ i) ∈ S) := by
  apply (Def.atom (a:=P.widths d) (P.ix l) (Fin.append k (Fin.append t i))).iff
  intro x S v
  have e {m n} (f : Vec m V) (g : Vec n V) : v ∘ Fin.append f g =
      Fin.append (v ∘ f) (v ∘ g) := by
    funext j
    cases j using Fin.addCases <;> simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
  have eq := (e k (Fin.append t i)).trans (congrArg (Fin.append (v ∘ k)) (e t i))
  exact iff_of_eq (congrArg (fun w : Vec (d+(d+d)) (Pos x) =>
    (⟨P.ix l,w⟩ : Address (wordSignature (P.widths d)) _) ∈ S) eq)

theorem seenDef {V : Type} {neg : Bool} (b a : Bool) (k : Vec d V) :
    Def neg (a:=P.widths d) (V:=V) (fun _ S v => P.seen S b (v ∘ k) a) := by
  unfold seen
  apply Def.exVec
  apply Def.exVec
  apply Def.someFinite
  intro q
  exact Def.and (Def.zeroNum Sum.inl) (Def.and
    (P.itemDef (some ⟨b,q,some a,false⟩) (Sum.inr ∘ Sum.inr ∘ k) (Sum.inr ∘ Sum.inl) Sum.inl)
    (Def.const _))

theorem express (d : ℕ) : Express (P.widths d) d (P.store (d:=d)) where
  bound _ _ := rfl
  plus {V} i j k := by
    apply (P.itemDef none i j k).iff
    intro x S v
    constructor
    · exact fun h => ⟨_,_,_,rfl,rfl,rfl,h⟩
    · rintro ⟨u,w,z,e,g,r,h⟩
      rw [num_inj e,num_inj g,num_inj r] at h
      exact h
  history {V} i c := by
    apply (P.seenDef false c i).iff
    intro x S v
    constructor
    · exact fun h => ⟨_,rfl,h⟩
    · rintro ⟨w,e,h⟩
      rw [num_inj e] at h
      exact h

theorem ruleDef {V : Type} (l : P.Key) (k t i : Vec (d+1) V) :
    Def false (a:=P.widths (d+1)) (V:=V)
      (fun _ S v => P.rule S l (v ∘ k) (v ∘ t) (v ∘ i)) := by
  rcases l with _|⟨b,l⟩
  · simp only [rule]
    refine Def.or ((Def.zeroNum k).and (Def.eqNum t i)) ?_
    apply Def.exVec
    apply Def.exVec
    let W := Fin (d+1) ⊕ Fin (d+1) ⊕ V
    let old : V → W := Sum.inr ∘ Sum.inr
    let u : Vec (d+1) W := Sum.inr ∘ Sum.inl
    let j : Vec (d+1) W := Sum.inl
    exact Def.and (Def.succNum u (old ∘ k))
      (Def.and (Def.succNum j (old ∘ i)) (P.itemDef none u (old ∘ t) j))
  · simp only [rule,load]
    apply Def.or
    · refine Def.and (Def.zeroNum t) (Def.and (Def.const _) ?_)
      exact Def.or (Def.and (Def.const _) (Def.and (Def.nonzeroNum i) (Def.const _)))
        (Def.and (Def.or (Def.const _) (Def.zeroNum i)) ((P.express _).cell (P.tape b) k i _))
    apply Def.exVec
    apply Def.exVec
    apply Def.exVec
    apply Def.someFinite
    intro q
    apply Def.someFinite
    intro a
    apply Def.someFinite
    intro c
    apply Def.someFinite
    intro s
    let W := Fin (d+1) ⊕ Fin (d+1) ⊕ Fin (d+1) ⊕ V
    let old : V → W := Sum.inr ∘ Sum.inr ∘ Sum.inr
    let u : Vec (d+1) W := Sum.inr ∘ Sum.inr ∘ Sum.inl
    let z : Vec (d+1) W := Sum.inr ∘ Sum.inl
    let j : Vec (d+1) W := Sum.inl
    refine Def.and (Def.succNum u (old ∘ t)) ?_
    refine Def.and (Def.zeroNum z) ?_
    refine Def.and (P.itemDef (some ⟨b,q,a,false⟩) (old ∘ k) u z) ?_
    refine Def.and (P.itemDef (some ⟨b,q,c,s⟩) (old ∘ k) u j) ?_
    refine Def.and (Def.const _) ?_
    refine Def.and (Def.shift j (old ∘ i) s l.2.2 _ ((machine (P.tm b)).short q a)) ?_
    exact Def.or (Def.and (Def.zeroNum (old ∘ i)) (Def.const _))
      (Def.and (Def.nonzeroNum (old ∘ i)) (Def.const _))

def read (last : Bool) (S : P.Rows3 d x) : Prop :=
  ∃ k : Dig d x, (if last then x.length = num k else num k = 0) ∧ P.seen S last k true

theorem readDef (last : Bool) (d : ℕ) :
    Def true (a:=P.widths (d+1)) (V:=Fin 0) (fun _ S _ => P.read last S) := by
  unfold read
  apply Def.exVec
  refine Def.and ?_ (P.seenDef last true Sum.inl)
  cases last
  · exact Def.zeroNum Sum.inl
  · exact Def.sizeNum Sum.inl

abbrev fst (d : ℕ) : Vec d (Fin (d+(d+d))) := Fin.castAdd (d+d)
abbrev snd (d : ℕ) : Vec d (Fin (d+(d+d))) := Fin.natAdd d ∘ Fin.castAdd d
abbrev trd (d : ℕ) : Vec d (Fin (d+(d+d))) := Fin.natAdd d ∘ Fin.natAdd d

def grammar (last : Bool) (d : ℕ) : Program (wordSignature (P.widths (d+1))) where
  rule i := (P.ruleDef (P.ix.symm i) (fst (d+1)) (snd (d+1)) (trd (d+1)) _ id).choose
  readout := (P.readDef last d _ id).choose

variable (last : Bool)

theorem update (S : P.Rows3 (d+1) x) (l : P.Key) (k t i : Dig (d+1) x) :
    P.item l k t i ∈ (P.grammar last d).update (wordInput x) S ↔
      P.item l k t i ∈ S ∨ P.rule S l k t i := by
  rw [Program.mem_update_iff]
  apply or_congr_right'
  intro _
  refine ((P.ruleDef (P.ix.symm (P.ix l)) (fst (d+1)) (snd (d+1)) (trd (d+1)) _ id).choose_spec
    x S (Fin.append k (Fin.append t i))).trans ?_
  simp only [fst,snd,trd,Function.comp_def,id_eq,Fin.append_left,Fin.append_right,Equiv.symm_apply_apply]

def table (d : ℕ) (x : Word) := (P.grammar last d).leastFixedPoint (wordInput x)

theorem output (d : ℕ) (x : Word) :
    (P.grammar last d).output (wordInput x) = true ↔ P.read last (P.table last d x) :=
  (Program.output_true_iff _ _).trans ((P.readDef last d _ id).choose_spec _ _ _)

theorem closed {l : P.Key} {k t i : Dig (d+1) x} (h : P.rule (P.table last d x) l k t i) :
    P.item l k t i ∈ P.table last d x := by
  have k := (P.update last _ _ _ _ _).mpr (Or.inr h)
  unfold table at k
  rw [Program.update_leastFixedPoint] at k
  exact k

theorem sound {I : P.Key → Dig (d+1) x → Dig (d+1) x → Dig (d+1) x → Prop}
    (step : ∀ S : P.Rows3 (d+1) x,
      (∀ l k t i, P.item l k t i ∈ S → I l k t i) → ∀ l k t i, P.rule S l k t i → I l k t i) :
    ∀ l k t i, P.item l k t i ∈ P.table last d x → I l k t i := by
  suffices ∀ n, ∀ l k t i, P.item l k t i ∈ (P.grammar last d).stage (wordInput x) n →
      I l k t i from this _
  intro n
  induction n with
  | zero => simp [Program.stage]
  | succ n ih =>
    intro l k t i h
    rw [Program.stage,P.update] at h
    exact h.elim (ih l k t i) (step _ ih l k t i)

end Schedule
end TTG.FO
