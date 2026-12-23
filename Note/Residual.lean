import Note.Witness
import Note.Child

noncomputable section
open scoped Classical
open NPComplete.CookLevin EtaVoyage
namespace Note
open TTG.Boolean

def chooseBit (r : Word → Bool) (c : Net) (s : Word) := !r (zeroChild c s)

def byStep (r : Word → Bool) (c : Net) (s : Word) :=
  if gap c.n s < c.n then
    r (pack c (pin c.n s (gap c.n s) (chooseBit r c s)))
  else c.eval (word c.n (fun j => atB s (2*j+1)))

theorem step_eq (r : Word → Bool) (c : Net) (u : Tense c.n) :
    byStep r c (state u) = update c.value (reads r c) u := by
  by_cases h : Open u
  · rw [byStep,chooseBit,zeroChild,first_gap u h,ite_eq_left (first u h).isLt,
      prepend,prepend,update,dite_eq_left h,act,dite_eq_left h]
    rfl
  · simp only [byStep,last_gap _ h,lt_self_iff_false,ite_false,update,dite_eq_right h,state_fill]
    rfl

def errorAt (r : Word → Bool) (c : Net) (u : Tense c.n) : Bool :=
  xor (reads r c u) (update c.value (reads r c) u)

def residualTest (r : Word → Bool) (x w : Word) :=
  let c := Net.parse x
  let s := state (trits c.n w)
  if RawNet x ∧ w.length = 2*c.n then xor (r (pack c s)) (byStep r c s) else false

theorem residual_eval (r : Word → Bool) (c : Net) (v : c.Valid)
    (w : Word) (l : w.length = 2*c.n) :
    residualTest r c.code w = errorAt r c (trits c.n w) := by
  unfold residualTest
  rw [raw_code v]
  simp only [RawNet,raw_code v,l,v,true_and,ite_true,step_eq]
  rfl

variable {A : World} {x w : A.I → Word} {c : A.I → Net}

theorem W.chooseBit (p : N A c) (s : W A w) {f} (fast : TTG.Poly id f) :
    Bit A (fun i => chooseBit f (c i) (w i)) :=
  ((p.pack (s.pin p.n (s.gap p.n) (.const false))).call fast).not

theorem W.byStep (p : N A c) (s : W A w) {f} (fast : TTG.Poly id f) :
    Bit A (fun i => byStep f (c i) (w i)) := by
  have k := s.gap p.n
  exact Bit.ite (k.lt p.n) ((p.pack (s.pin p.n k (s.chooseBit p fast))).call fast)
    (p.eval (s.fill p.n))

theorem Bit.xor {f g : A.I → Bool} (h : Bit A f) (k : Bit A g) :
    Bit A (fun i => Bool.xor (f i) (g i)) :=
  ((h.and k.not).or (h.not.and k)).congr (fun i => by cases f i <;> cases g i <;> rfl)

theorem residual_time (g : TTG.Grammar) :
    WordRule.Efficient (residualTest g.run) := by
  apply pair_machine
  intro A x w a b
  have c := a.parse
  have s := b.canon c.n
  have test := a.net.and (b.len.eq ((Calc.const 2).mul c.n))
  exact Bit.ite test (((c.pack s).grammar g).xor (s.byStep c g.fast)) (.const false)

theorem action_time {r} (fast : TTG.Poly id r) : TTG.Poly id (action r) := by
  have x := raw (id : Word → Word)
  have s := x.tail.canon x.parse.n
  have k := s.gap x.parse.n
  exact (Bit.ite x.valid (Bit.ite (k.lt x.parse.n) (s.chooseBit x.parse fast)
    (.const false)) (.const false)).tm

def ResidualSpec (g : TTG.Grammar) (B : Word → Net) :=
  Printed B ∧ ∀ c : Net, c.Valid →
    (B c.code).Valid ∧ (B c.code).n = 2*c.n ∧
      ∀ w : Word, w.length = 2*c.n →
        (B c.code).eval w = errorAt g.run c (trits c.n w)

/-- One printer per grammar. Its only input is the original circuit file.
The two-bit decoder ignores the second bit when the first bit is zero. -/
theorem residual_unroll (g : TTG.Grammar) : ∃ B, ResidualSpec g B := by
  obtain ⟨B,p,_,e⟩ := print_unroll (length:=fun x => 2*(Net.parse x).n)
    (residual_time g) ((Calc.const 2).mul (raw id).parse.n)
  refine ⟨B,p,fun c ok => ?_⟩
  have h := e c.code
  rw [raw_code ok] at h
  exact ⟨h.1,h.2.1,fun w l => (h.2.2 w l).trans (residual_eval g.run c ok w l)⟩

theorem surjective_trits (n : ℕ) :
    ∀ u : Tense n, ∃ w : Word, w.length=2*n ∧ trits n w = u := by
  intro u
  exact ⟨state u,state_size u,by simpa using trits_state u []⟩

theorem residual_characterization {g : TTG.Grammar} {B : Word → Net}
    (spec : ResidualSpec g B) (c : Net) (v : c.Valid) :
    Truth (B c.code).value Tense.empty = false ↔
      reads g.run c = update c.value (reads g.run c) := by
  obtain ⟨_,l,correct⟩ := spec.2 c v
  have zero (u) : errorAt g.run c u = false ↔
      reads g.run c u = update c.value (reads g.run c) u := by
    unfold errorAt
    cases reads g.run c u <;> cases update c.value (reads g.run c) u <;> decide
  rw [←Bool.not_eq_true,Truth,viableBool_eq_true,viable_empty]
  simp only [not_exists,Bool.not_eq_true]
  constructor
  · intro h
    funext u
    obtain ⟨w,hw,rfl⟩ := surjective_trits c.n u
    let a : Assignment (B c.code).n := fun i => atB w i.val
    have eq : List.ofFn a = w := by
      apply word_ext (by simp [l,hw])
      intro j hj
      simp only [List.length_ofFn] at hj
      simp [a,atB,hj]
    have z := h a
    rw [Net.value,eq,correct w hw] at z
    exact (zero _).mp z
  · intro h a
    rw [Net.value,correct _ (by simp [l])]
    exact (zero _).mpr (congrFun h _)
end Note
