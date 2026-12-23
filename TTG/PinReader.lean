import TTG.Suffix

/-! The suffix test is an actual fixed-arity readout. It uses the addition
relation of the previous simulation, specialized to single positions. -/
noncomputable section
open scoped Classical
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG.Sparse
open FO

def ctrl : Schedule :=
  ⟨fun _ => (Classical.choice reject.fast).toTM0ComputableAux,fun _ => .raw⟩

def Form {V : Type} (A : ∀ x, Env V x → Prop) :=
  ∃ P : Pred (ctrl.widths 1) V, Def true P ∧
    ∀ x v, P x (ctrl.table false 0 x) v ↔ A x v

namespace Form
variable {V : Type} {A B : ∀ x, Env V x → Prop}

theorem base (p : Def true (a:=ctrl.widths 1) (V:=V) (fun x _ v => A x v)) :
    Form A := ⟨_,p,fun _ _ => Iff.rfl⟩

theorem and (a : Form A) (b : Form B) : Form (V:=V) (fun x v => A x v ∧ B x v) := by
  obtain ⟨_,p,s⟩ := a
  obtain ⟨_,q,r⟩ := b
  exact ⟨_,p.and q,fun _ _ => and_congr (s _ _) (r _ _)⟩

theorem or (a : Form A) (b : Form B) : Form (V:=V) (fun x v => A x v ∨ B x v) := by
  obtain ⟨_,p,s⟩ := a
  obtain ⟨_,q,r⟩ := b
  exact ⟨_,p.or q,fun _ _ => or_congr (s _ _) (r _ _)⟩

theorem bind {R : ∀ x, Env V x → Pos x → Prop}
    (a : Form (V:=Option V) (fun x v => R x (v ∘ some) (v none))) :
    Form (V:=V) (fun x v => ∃ i, R x v i) := by
  obtain ⟨P,hp,e⟩ := a
  let j : Option V → Fin 1 ⊕ V := fun i => i.elim (.inl 0) Sum.inr
  have h : Def true (a:=ctrl.widths 1) (V:=V) (fun x S v =>
      ∃ z : Vec 1 (Pos x), P x S (fun t => t.elim (z 0) v)) := by
    apply Def.exVec
    apply (hp.rename j).iff
    intro x S v
    have eq : v ∘ j = fun t => t.elim (v (.inl 0)) (v ∘ Sum.inr) := by
      funext t; cases t <;> rfl
    rw [eq];rfl
  refine ⟨_,h,fun x v => ?_⟩
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,(e _ _).mp hz⟩
  · rintro ⟨y,hy⟩
    exact ⟨fun _ => y,(e _ _).mpr hy⟩

theorem bit {R : Bool → ∀ x, Env V x → Prop} (h : ∀ b, Form (R b)) :
    Form (V:=V) (fun x v => ∃ b, R b x v) := by
  simp only [Bool.exists_bool]
  exact (h false).or (h true)

theorem succ (p q : V) : Form (V:=V) (fun _ v => (v p).val+1=(v q).val) :=
  base (Def.digitSucc _ _)
theorem read (p : V) (b : Bool) : Form (V:=V) (fun x v => x[(v p).val]?=some b) :=
  base (Def.digitInput _ _)
theorem eq (p q : V) : Form (V:=V) (fun _ v => v p = v q) :=
  base fun _ ι => ⟨.equal (ι p) (ι q),fun _ _ _ => Iff.rfl⟩

theorem sum (p q r : V) : Form (V:=V) (fun _ v => (v p).val+(v q).val=(v r).val) := by
  refine ⟨_,ctrl.itemDef (d:=1) (b:=true) none (fun _ => p) (fun _ => q) (fun _ => r),?_⟩
  intro x v
  have num1 (a : Pos x) : num (fun _ : Fin 1 => a) = a.val := by
    simp [num]
  constructor
  · intro h
    have total (b y) : ∃ n, Schedule.Computes (ctrl.tm b) y (reject.run y) n :=
      ⟨_,(Classical.choice reject.fast).outputsFun y⟩
    have z := ctrl.valid (fun _ => reject.run) total false _ _ _ _ h
    simpa only [Schedule.Valid, Function.comp_def,num1] using z
  · intro h
    obtain ⟨u,w,y,hu,hw,hy,t⟩ := ctrl.added (x:=x) (d:=0) false (v p).val (v q).val
      (by rw [h];simp [limit])
    rw [num_inj (hu.trans (num1 (v p)).symm),num_inj (hw.trans (num1 (v q)).symm),
      num_inj (hy.trans (h.trans (num1 (v r)).symm))] at t
    exact t

theorem block (s e i : V) (b : Bool) :
    Form (V:=V) (fun x v => Block x (v s) (v e) (v i) b) := by
  unfold Block
  apply bind
  apply bind
  apply bind
  apply bind
  let W := Option (Option (Option (Option V)))
  let old : V → W := some ∘ some ∘ some ∘ some
  let p : W := some (some (some none))
  let q : W := some (some none)
  let r : W := some none
  let t : W := none
  refine and (succ (old s) p) (and (succ p q) (and (succ q r) ?_))
  refine and (sum r (old i) t) (and (succ t (old e)) ?_)
  refine and (read (old s) false) (and (read p true) (and (read q (!b)) (and (read t true) ?_)))
  apply base
  apply Def.allPos
  refine Def.or ?_ (Def.or ?_ (Def.digitInput none (some false)))
  · exact fun _ ι => ⟨.less (ι none) (ι (some r)),fun _ _ _ => Iff.rfl⟩
  · exact fun _ ι => ⟨.notLess (ι none) (ι (some t)),fun _ _ _ => Iff.rfl⟩

theorem search (k : ℕ) (j e : V) (a : Bool) :
    Form (V:=V) (fun x v => findPin x (v j) a k (v e)) := by
  induction k generalizing V with
  | zero => exact base (Def.const False)
  | succ k ih =>
    simp only [findPin]
    apply bind
    apply bind
    apply bit
    intro b
    exact and (block (some none) (some (some e)) none b)
      (or (and (eq none (some (some j))) (base (Def.const _)))
        (ih (some (some j)) (some none)))

theorem recognition (k : ℕ) (b : Bool) :
    Form (V:=Fin 0) (fun x _ => contains k b x) := by
  unfold contains
  apply bind
  apply bind
  apply bind
  let W := Option (Option (Option (Fin 0)))
  let j : W := some (some none)
  let m : W := some none
  let e : W := none
  refine and (sum j j m) (and ?_ (and ?_ (search k j e b)))
  · apply base
    apply (Def.marked (d:=0) (fun _ => m)).iff
    intro x S v
    simp [num,m]
  · apply base
    apply (Def.sizeNum (d:=0) (fun _ => e)).iff
    intro x S v
    simp [num,e,eq_comm]

theorem computable (k : ℕ) (b : Bool) :
    Poly id (fun x => decide (contains k b x)) := by
  obtain ⟨p,h,e⟩ := recognition k b
  obtain ⟨f,r⟩ := h _ id
  let M := ctrl.grammar false 0
  let G : Program (wordSignature (ctrl.widths 1)) := ⟨M.rule,f⟩
  have pos : Nonempty ctrl.Key := ⟨none⟩
  let g : Grammar := ⟨_,Fintype.card_pos,_,G⟩
  have same (x : Word) (n : ℕ) : G.stage (wordInput x) n = M.stage (wordInput x) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Program.stage,Program.stage,ih];rfl
  have ok : g.run = fun x => decide (contains k b x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    change G.output (wordInput x) = true ↔ _
    rw [Program.output_true_iff,Program.leastFixedPoint,same,decide_eq_true_eq]
    exact (r _ _ _).trans (e _ _)
  exact ok ▸ g.fast
end Form
end TTG.Sparse
