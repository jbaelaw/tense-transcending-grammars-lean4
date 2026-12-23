import TTG.Simulation
import UniversalSatNote.Machine.Turing
import WordRule

/-! Ordered words with two boundary markers. The machine class uses actual finite-support
TM0 computations with a polynomial bound in the input length. -/
noncomputable section
open scoped Classical
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
open NPComplete.CookLevin
namespace TTG
abbrev Bits := List Bool

structure Grammar where
  count : ℕ
  positive : 0 < count
  arity : Fin count → ℕ
  program : Program (wordSignature arity)

def Grammar.run (g : Grammar) (x : Bits) := g.program.output (wordInput x)

def Poly {α : Type} (enc : α → Bits) (f : α → Bool) : Prop :=
  Nonempty (TM0ComputableInPolyTime enc Computability.encodeBool f)

def P := {L : Bits → Prop | InP id L}
def NP := {L : Bits → Prop | InNP id L}

theorem Grammar.fast (g : Grammar) : Poly id g.run :=
  UniversalSatNote.Machine.observer_tm0 g.program

theorem Grammar.stabilization (g : Grammar) (x : Bits) :
    let n := x.length + 2
    let M := Program.budget (wordSignature g.arity) n
    let R := g.program.leastFixedPoint (wordInput x)
    M ≤ g.count * n^(Finset.univ.sup g.arity) ∧
    g.program.stage (wordInput x) (M+1) = R ∧
    (∀ S, g.program.update (wordInput x) S ⊆ S → R ⊆ S) := by
  intro n M R
  refine ⟨?_,g.program.stabilizes _,g.program.leastFixedPoint_least _⟩
  change (∑ i : Fin g.count, n ^ g.arity i) ≤ _
  calc
    _ ≤ ∑ _i : Fin g.count, n ^ Finset.univ.sup g.arity :=
      Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right (by unfold n; omega) (Finset.le_sup hi)
    _ = _ := by simp

/-- In particular, any computation specified only on valid codes extends to one
total grammar on raw words. There is no assumption on the machine off its domain. -/
theorem compile {α : Type} {enc : α → Bits} {f : α → Bool} (fast : Poly enc f) :
    ∃ g : Grammar, ∀ a, g.run (enc a) = f a := by
  obtain ⟨m⟩ := fast
  obtain ⟨d,space⟩ := FO.power_bound m.time
  let M := m.toTM0ComputableAux
  let q : FO.State M := ⟨default,M.supports.1⟩
  have inst : Nonempty (FO.Label (FO.State M)) := ⟨(q,none,false)⟩
  refine ⟨⟨_,Fintype.card_pos,_,(FO.machine M).grammar d⟩,fun a => ?_⟩
  exact FO.agrees M (m.outputsFun a) (space _)

theorem Poly.precomp {α β : Type} {enc : α → Bits} {code : β → Bits}
    {f : β → Bool} (h : Poly code f) (g : α → β) (e : ∀ a, enc a = code (g a)) :
    Poly enc (f ∘ g) := by
  obtain ⟨m⟩ := h
  exact ⟨{ m.toTM0ComputableAux with
    time := m.time
    outputsFun := fun a => by rw [e]; exact m.outputsFun (g a) }⟩

theorem realizes_iff {α : Type} (enc : α → Bits) (f : α → Bool) :
    (∃ g : Grammar, ∀ a, g.run (enc a) = f a) ↔ Poly enc f := by
  refine ⟨?_,compile⟩
  rintro ⟨g,eq⟩
  rw [show f = g.run ∘ enc from (funext eq).symm]
  exact g.fast.precomp enc (fun _ => rfl)

/-- §6, ordered-string Immerman–Vardi, with language equality. -/
theorem lfp_p :
    {L : Bits → Prop | ∃ g : Grammar, ∀ x, g.run x = true ↔ L x} = P := by
  ext L
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g.run,g.fast,h⟩
  · rintro ⟨f,fast,correct⟩
    obtain ⟨g,e⟩ := compile fast
    exact ⟨g, fun x => by rw [←correct x,←e x]; rfl⟩

/-- On arbitrary representations, allow all strings at the intermediate verifier
stage. Both the verifier extension and the final restriction are actual machines. -/
theorem collapse {α : Type} {enc : α → Bits} {L : α → Prop} (eq : P = NP)
    (h : InNP enc L) : InP enc L := by
  obtain ⟨p,V,spec,fast⟩ := h
  obtain ⟨g,read⟩ := compile fast
  let B : Bits → Prop := fun x => ∃ w : Bits, w.length ≤ p.eval x.length ∧
    g.run (pairBits x w) = true
  have inNP : B ∈ NP :=
    ⟨p,fun x w => g.run (pairBits x w),fun _ => Iff.rfl,
      g.fast.precomp (fun xw : Bits × Bits => pairBits xw.1 xw.2) (fun _ => rfl)⟩
  rw [← eq] at inNP
  obtain ⟨f,hf,c⟩ := inNP
  refine ⟨f ∘ enc,Poly.precomp hf enc (fun _ => rfl),fun a => ?_⟩
  rw [Function.comp_apply,c,spec]
  exact exists_congr fun w => and_congr_right fun _ => by rw [show g.run (pairBits (enc a) w)
    = V a w from read (a,w)]

def verifierReader (g : Grammar) : WordRule.Reader :=
  fun x u => g.run (WordRule.code x u)

/-- All polynomial verifiers, with the same grammar at every valid prefix
of every input of a fixed verifier. -/
theorem verifier_iff :
    P = NP ↔ ∀ (p : WordRule.Bound) (V : WordRule.Verifier), WordRule.Efficient V →
      ∃ g : Grammar, WordRule.SelfLaw p V (verifierReader g) := by
  rw [show P = NP ↔ WordRule.SelfObservation from WordRule.class_iff]
  constructor
  · intro build p V fast
    obtain ⟨r,⟨f,m,hf⟩,law⟩ := build p V fast
    obtain ⟨g,e⟩ := compile m
    have er : verifierReader g = r := funext fun x => funext fun u =>
      (e (WordRule.code x u)).trans (hf x u)
    exact ⟨g,er.symm ▸ law⟩
  · intro build p V fast
    obtain ⟨g,law⟩ := build p V fast
    exact ⟨verifierReader g,⟨g.run,g.fast,fun _ _ => rfl⟩,law⟩

end TTG
