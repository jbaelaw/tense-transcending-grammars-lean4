import Side.Layout
import Side.Counting
import TTG.Capture
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open scoped Classical
open TTG Note EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace Side.Experiment

variable {k p t : ℕ}
def board (g : Grammar) (h : List Bool) (x : Data p t) :=
  readAt (a:=g.arity) (span h.length p t) (bitsOf h x)
def graph (g : Grammar) (h : List Bool) (x : Data p t) :=
  g.program.leastFixedPoint (board g h x)

theorem on_word (g : Grammar) (h : List Bool) (x : Data p t) :
    g.program.output (board g h x) = g.run (bitsOf h x) := by
  unfold board
  rw [← length h x,read_eq]
  rfl

/-- Width is tested on the actual record graph of every valid input. -/
def TreeClass (g : Grammar) :=
  ∃ k, ∀ w : List Bool, Note.Valid w →
    Width (g.program.leastFixedPoint (wordInput w)) k

/-- At fixed panel count and fixed interval bound, two entire panels
    can be put on opposite sides. The cut may depend on the input. -/
def WideClass (g : Grammar) :=
  ∃ p k : ℕ, 2 ≤ p ∧ ∀ t (ht : 0 < t) (d : Device p t) (x : Label t),
    (panels d.C.code.length p t ht).Narrow (graph g d.C.code (repeatRow p x)) k

theorem included (g : Grammar) (w : TreeClass g) : WideClass g := by
  obtain ⟨k,h⟩ := w
  refine ⟨k+2,2*k+1,by omega,?_⟩
  intro t ht d x
  apply Panels.fromWidth _ (k:=k) (by omega)
  unfold graph board
  rw [← length d.C.code (repeatRow _ x),read_eq]
  exact h _ (valid_code d.valid (pinned (repeatRow _ x)))

def Matches (g : Grammar) (d : Device p t) :=
  ∀ a : Data p t, reads g.run d.C (pinned a) = true ↔
    sol d.C.value (partialRow a) = sol d.C.value (pinned a)

def Separates (g : Grammar) :=
  ∀ {p t} (d : Device p t), Matches g d

theorem narrow_count (g : Grammar) (k : ℕ) :
    ∃ b : ℕ, ∀ {p t : ℕ} (ht : 0 < t) (d : Device p t), Matches g d →
      (∀ x : Label t, (panels d.C.code.length p t ht).Narrow
        (graph g d.C.code (repeatRow p x)) k) →
      2^t ≤ b * (span d.C.code.length p t + 1)^k := by
  obtain ⟨b,H⟩ := counting g.program k
  refine ⟨b,?_⟩
  intro p t ht d correct small
  have spec (a : Data p t) : g.program.output (board g d.C.code a) = true ↔ Identical a := by
    rw [on_word]
    exact (correct a).trans (binding d a).1
  let u (x : Label t) := board g d.C.code (repeatRow p x)
  have yes (x : Label t) : g.program.output (u x) = true :=
    (spec _).mpr (agree _ _)
  have bound := H u yes
  rw [show Fintype.card (Label t) = 2^t by simp [Label]] at bound
  apply bound
  intro x
  obtain ⟨D,loc,split⟩ := small x
  refine ⟨D,loc,mix_id _ _,?_⟩
  intro y hy
  unfold u board at hy
  rw [mix_word] at hy
  exact distinguishes split _ _ ((spec _).mp hy)

def poly (p : ℕ) := (17*p+16)*(48*p+30) + (20*p+50)

theorem size_bound (ht : 0 < t) (d : Device p t) :
    span d.C.code.length p t + 1 ≤ poly p * t^2 := by
  simp only [span,Device.C,Board.net,Net.code,List.length_append,unary_len,
    encodeFields,word_len,Net.width,d.size,List.length_cons,List.length_nil]
  have h1 : p*t+1+(16*(p*t)+9)+5 ≤ (17*p+16)*t := by
    rw [Nat.add_mul,Nat.mul_assoc];omega
  have h2 : 3*(16*(p*t)+9)+1 ≤ (48*p+30)*t := by
    rw [Nat.add_mul,Nat.mul_assoc];omega
  have le := Nat.mul_le_mul h1 h2
  have lin := Nat.mul_le_mul_left (20*p+50) (show t ≤ t^2 by
    simpa [pow_two] using Nat.mul_le_mul_left t ht)
  have a : ((17*p+16)*t)*((48*p+30)*t) = (17*p+16)*(48*p+30)*t^2 := by ring
  rw [a] at le
  rw [poly,Nat.add_mul _ (20*p+50) (t^2)]
  rw [Nat.add_mul,Nat.mul_assoc] at lin
  omega

theorem lower (g : Grammar) (p k : ℕ) (hp : 0 < p) :
    ∃ t : ℕ, ∃ ht : 0 < t, ∃ d : Device p t,
      Matches g d → ∃ x : Label t, ¬ (panels d.C.code.length p t ht).Narrow
        (graph g d.C.code (repeatRow p x)) k := by
  obtain ⟨b,h⟩ := narrow_count g k
  obtain ⟨t,ht,large⟩ := outgrow (b * poly p ^ k) (2*k)
  obtain ⟨d⟩ := exists_device p t hp
  refine ⟨t,ht,d,fun good => ?_⟩
  by_contra! all
  have w := (h ht d good all).trans (Nat.mul_le_mul_left b
    (Nat.pow_le_pow_left (size_bound ht d) k))
  rw [mul_pow,← pow_mul,← Nat.mul_assoc] at w
  exact large.not_ge w

theorem excluded (g : Grammar) (w : WideClass g) : ¬ Separates g := by
  intro accurate
  obtain ⟨p,k,hp,h⟩ := w
  obtain ⟨t,ht,d,a⟩ := lower g p k (by omega)
  obtain ⟨x,bad⟩ := a (accurate d)
  exact bad (h _ ht _ x)

theorem not_exact (g : Grammar) (w : WideClass g) :
    ¬ ∀ c : Net, c.Valid → reads g.run c = TTG.Boolean.Truth c.value := by
  intro h
  apply excluded g w
  intro p t d a
  rw [h _ d.valid]
  exact (binding d a).2.trans (binding d a).1.symm

end Side.Experiment
