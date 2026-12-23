import EtaVoyage.Tense

/-! One fixed verifier reads the written CNF as data. The number of
original variables is part of that input. A single reader with the
endpoint and split laws gives a correct SAT decision by using the
empty tense. -/
namespace EtaVoyage.UniversalSatKernel

abbrev Instance := Σ n : ℕ, CNF.Syntax n

def verify (x : Instance) (a : Assignment x.1) : Bool :=
  CNF.eval x.2 a

theorem verify_iff (x : Instance) (a : Assignment x.1) :
    verify x a = true ↔ ∀ c ∈ x.2, ∃ l ∈ c, a l.1 = l.2 :=
  CNF.eval_eq_true x.2 a

def satisfiable (x : Instance) : Prop :=
  ∃ a : Assignment x.1, CNF.eval x.2 a = true

abbrev Reader := (x : Instance) → Tense x.1 → Bool

def Correct (reader : Reader) : Prop :=
  ∀ x u, reader x u = true ↔ viable (verify x) u

def Laws (reader : Reader) : Prop :=
  ∀ x, TenseLaws (verify x) (fun u => reader x u = true)

theorem laws_iff_correct (reader : Reader) : Laws reader ↔ Correct reader := by
  constructor
  · intro h x u
    exact Iff.of_eq (congrFun ((tense_laws_iff _ _).mp (h x)) u)
  · intro h x
    exact (tense_laws_iff _ _).mpr (funext fun u => propext (h x u))

def decideSat (reader : Reader) (x : Instance) : Bool :=
  reader x Tense.empty

theorem decideSat_correct {reader : Reader} (h : Correct reader) (x : Instance) :
    decideSat reader x = true ↔ satisfiable x :=
  (h x Tense.empty).trans (viable_empty (verify x))

theorem decideSat_correct_of_laws {reader : Reader} (h : Laws reader) (x : Instance) :
    decideSat reader x = true ↔ satisfiable x :=
  decideSat_correct ((laws_iff_correct reader).mp h) x

end EtaVoyage.UniversalSatKernel
