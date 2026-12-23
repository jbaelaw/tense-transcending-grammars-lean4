import TTG.Address
import Mathlib.Data.Fin.Tuple.Basic

/-! Compilation of a finite control and its relative tape into the positive rules of §6.
The labels are finite. Time and absolute distance each occupy d digits. -/
noncomputable section
open scoped Classical
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG.FO
abbrev Cell := Option Bool
abbrev Label (Q : Type) := Q × Cell × Bool

structure Control (Q : Type) where
  start : Q
  next : Q → Cell → Q
  move : Q → Cell → ℤ
  short : ∀ q c, -1 ≤ move q c ∧ move q c ≤ 1
  write : Q → Cell → Cell → Cell
  accept : Q → Prop

variable {Q : Type} [Fintype Q] {d : ℕ} {x : Word}

abbrev index (Q : Type) [Fintype Q] := Fintype.equivFin (Label Q)
abbrev arity (Q : Type) [Fintype Q] (d : ℕ) :=
  fun _ : Fin (Fintype.card (Label Q)) => d+d
abbrev Data (Q : Type) [Fintype Q] (d : ℕ) (x : Word) := Rows (arity Q d) x
abbrev Dig (d : ℕ) (x : Word) := Vec d (Pos x)
abbrev addr (l : Label Q) (u v : Dig d x) : Address (wordSignature (arity Q d)) (x.length+2) :=
  ⟨index Q l, Fin.append u v⟩

theorem hasDef {V : Type} {b : Bool} (l : Label Q) (t i : Vec d V) :
    Def b (a:=arity Q d) (V:=V) (fun _ S v => addr l (v ∘ t) (v ∘ i) ∈ S) := by
  apply (Def.atom (a:=arity Q d) (index Q l) (Fin.append t i)).iff
  intro x S v
  have e : v ∘ Fin.append t i = Fin.append (v ∘ t) (v ∘ i) := by
    funext j
    cases j using Fin.addCases <;> simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
  exact iff_of_eq (congrArg (fun w : Vec (d+d) (Pos x) =>
    (⟨index Q l,w⟩ : Address (wordSignature (arity Q d)) _) ∈ S) e)

namespace Control
variable (M : Control Q)

def update (S : Data Q d x) (l : Label Q) (t i : Dig d x) : Prop :=
  (num t = 0 ∧ l.1 = M.start ∧ initial x l.2.2 (num i) = l.2.1) ∨
  ∃ (u z j : Dig d x) (q : Q) (a c : Cell) (s : Bool),
    num u + 1 = num t ∧ num z = 0 ∧ addr (q,a,false) u z ∈ S ∧
    addr (q,c,s) u j ∈ S ∧ M.next q a = l.1 ∧
    offset s (num j) = offset l.2.2 (num i) + M.move q a ∧
    ((num i = 0 ∧ M.write q a c = l.2.1) ∨ (num i ≠ 0 ∧ c = l.2.1))

def read (S : Data Q d x) : Prop :=
  ∃ (t z : Dig d x) (q : Q), num z = 0 ∧ addr (q,some true,false) t z ∈ S ∧ M.accept q

theorem updateDef {V : Type} (l : Label Q) (t i : Vec (d+1) V) :
    Def false (a:=arity Q (d+1)) (V:=V)
      (fun _ S v => M.update S l (v ∘ t) (v ∘ i)) := by
  unfold update
  apply Def.or
  · exact (Def.zeroNum t).and ((Def.const _).and (Def.initialNum i _ _))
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
  refine Def.and (hasDef (q,a,false) u z) ?_
  refine Def.and (hasDef (q,c,s) u j) ?_
  refine Def.and (Def.const _) ?_
  refine Def.and (Def.shift j (old ∘ i) s l.2.2 _ (M.short q a)) ?_
  exact Def.or (Def.and (Def.zeroNum (old ∘ i)) (Def.const _))
    (Def.and (Def.nonzeroNum (old ∘ i)) (Def.const _))

theorem readDef (d : ℕ) :
    Def true (a:=arity Q d) (V:=Fin 0) (fun _ S _ => M.read S) := by
  unfold read
  apply Def.exVec
  apply Def.exVec
  apply Def.someFinite
  intro q
  exact Def.and (Def.zeroNum Sum.inl)
    (Def.and (hasDef (q,some true,false) (Sum.inr ∘ Sum.inl) Sum.inl) (Def.const _))

def grammar (d : ℕ) : Program (wordSignature (arity Q (d+1))) where
  rule i := ((M.updateDef ((index Q).symm i)
    (Fin.castAdd (d+1)) (Fin.natAdd (d+1))) _ id).choose
  readout := (M.readDef (d+1) _ id).choose

theorem grammar_update (S : Data Q (d+1) x) (l : Label Q) (t i : Dig (d+1) x) :
    addr l t i ∈ (M.grammar d).update (wordInput x) S ↔
    addr l t i ∈ S ∨ M.update S l t i := by
  rw [Program.mem_update_iff]
  apply or_congr_right'
  intro _
  have e := ((M.updateDef ((index Q).symm (index Q l))
    (Fin.castAdd (d+1)) (Fin.natAdd (d+1))) _ id).choose_spec x S (Fin.append t i)
  refine e.trans ?_
  simp only [Function.comp_def, id_eq, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]

def table (d : ℕ) (x : Word) := (M.grammar d).leastFixedPoint (wordInput x)

theorem output (d : ℕ) (x : Word) :
    (M.grammar d).output (wordInput x) = true ↔ M.read (M.table d x) :=
  (Program.output_true_iff _ _).trans ((M.readDef (d+1) _ id).choose_spec _ _ _)

theorem closed {l : Label Q} {u v : Dig (d+1) x} (h : M.update (M.table d x) l u v) :
    addr l u v ∈ M.table d x := by
  have k := (M.grammar_update _ _ _ _).mpr (Or.inr h)
  unfold table at k
  rw [Program.update_leastFixedPoint] at k
  exact k

/-- Induction principle on the *actual* stages of the compiled grammar. -/
theorem sound {P : Label Q → Dig (d+1) x → Dig (d+1) x → Prop}
    (step : ∀ S : Data Q (d+1) x, (∀ l t i, addr l t i ∈ S → P l t i) →
      ∀ l t i, M.update S l t i → P l t i) :
    ∀ l t i, addr l t i ∈ M.table d x → P l t i := by
  suffices ∀ n, ∀ l t i, addr l t i ∈ (M.grammar d).stage (wordInput x) n → P l t i from this _
  intro n
  induction n with
  | zero => simp [Program.stage]
  | succ n ih =>
    intro l t i h
    rw [Program.stage,M.grammar_update] at h
    exact h.elim (ih l t i) (step _ ih l t i)
end Control
end TTG.FO
