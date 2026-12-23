import TTG.Pool

/-! One bounded coordinate guess, implemented by all rows of a fixed
positive grammar. Success outside the intended range can only witness
the same underlying satisfiability problem with extra unit constraints. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG.Sparse
open FO Front Probe

theorem copy_false (s : Shape) (x : Bits) (k : ℕ) :
    history s (fun _ => false) x k = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [history,ih,List.replicate_succ']

theorem no_machine : Poly id (fun _ => false) := by
  have e : reject.run = fun _ => false := by
    funext x
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,Grammar.run,Program.output_true_iff]
    exact fun h => h
  exact e ▸ reject.fast

theorem guess (f : Bits → Bool) (fast : Poly id f) (shape : Shape) :
    ∃ F : Bits → Bool, Poly id F ∧ ∀ x,
      ((∃ i ≤ x.length, f (shape.eval x (List.replicate i false)) = true) → F x = true) ∧
      (F x = true → ∃ i, f (shape.eval x (List.replicate i false)) = true) := by
  let g := flow (fun _ => false) f
  let s := fun _ : Bool => shape
  have p : ∀ b, Poly id (g b) := fast_flow no_machine fast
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
  have rd : Def true (a:=P.widths (d+1)) (V:=Fin 0) (fun x S _ =>
      ∃ r : Dig (d+1) x, P.seen S true r true) := by
    apply Def.exVec
    exact P.seenDef true true Sum.inl
  obtain ⟨u,hu⟩ := rd _ id
  let base := P.grammar false d
  let H : Program (wordSignature (P.widths (d+1))) := ⟨base.rule,u⟩
  let G : Grammar := ⟨_,Fintype.card_pos,_,H⟩
  refine ⟨G.run,G.fast,fun x => ?_⟩
  have same (n : ℕ) : H.stage (wordInput x) n = base.stage (wordInput x) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Program.stage,Program.stage,ih];rfl
  have test : G.run x = true ↔ ∃ r : Dig (d+1) x, P.seen (P.table false d x) true r true := by
    change H.output (wordInput x) = true ↔ _
    rw [Program.output_true_iff,Program.leastFixedPoint,same]
    exact hu _ _ _
  have val (i) : g true (P.input g x i true) = f (shape.eval x (List.replicate i false)) :=
    congrArg (fun w => f (shape.eval x w)) (copy_false shape x i)
  constructor
  · rintro ⟨i,h,yes⟩
    obtain ⟨r,hr⟩ := num_onto (d:=d+1) (m:=x.length+2) (h.trans_lt (enough x).room)
    have a := P.complete g false (enough x) _ h r hr true
    rw [val,yes] at a
    exact test.mpr ⟨r,a⟩
  · intro yes
    obtain ⟨r,hr⟩ := test.mp yes
    exact ⟨num r,(val _).symm.trans (P.seen_sound g total _ (P.valid g total false) hr).symm⟩

def pinning (b : Bool) : Shape :=
  .cat (.bit false) (.cat .raw (.cat (.bit false) (.cat (.bit true)
    (.cat (.bit (!b)) (.cat .past (.bit true))))))

def addPin (x : Bits) (i : ℕ) (b : Bool) : Bits :=
  false :: (x ++ [false,true,!b] ++ List.replicate i false ++ [true])

theorem pinning_eq (b : Bool) (x : Bits) (i : ℕ) :
    (pinning b).eval x (List.replicate i false) = addPin x i b := by
  simp [pinning,Shape.eval,addPin,List.append_assoc]

theorem pick (f : Bits → Bool) (fast : Poly id f) :
    ∃ F : Bits → Bool, Poly id F ∧ ∀ x,
      (∀ i ≤ x.length, ∀ b, f (addPin x i b) = true → F x = true) ∧
      (F x = true → ∃ i b, f (addPin x i b) = true) := by
  obtain ⟨g,hg,eg⟩ := guess f fast (pinning false)
  obtain ⟨h,hh,eh⟩ := guess f fast (pinning true)
  simp only [pinning_eq] at eg eh
  refine ⟨_,combine hg hh,fun x => ⟨?_,?_⟩⟩
  · intro i hi b win
    rw [Bool.or_eq_true]
    cases b
    · exact .inl ((eg x).1 ⟨i,hi,win⟩)
    · exact .inr ((eh x).1 ⟨i,hi,win⟩)
  · intro y
    rcases Bool.or_eq_true _ _ |>.mp y with y|y
    · obtain ⟨i,ok⟩ := (eg x).2 y; exact ⟨i,false,ok⟩
    · obtain ⟨i,ok⟩ := (eh x).2 y; exact ⟨i,true,ok⟩

end TTG.Sparse
