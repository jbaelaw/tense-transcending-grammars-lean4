import EtaVoyage.Observation
import EtaVoyage.UniversalSatTime

/-! One fixed observation program evaluated over the original binary
input positions has an intrinsic polynomial formula-visit bound. -/
namespace EtaVoyage.UniversalSatObservation

open UniversalSatTime (Bits encodedSat)

/-- The fixed input vocabulary has unary relations for one-bits, the
start marker, and the end marker. Order is part of the observation model. -/
def wordSignature {r : ℕ} (arity : Fin r → ℕ) : Observation.Signature where
  inputCount := 3
  recordCount := r
  inputArity := fun _ => 1
  recordArity := arity

variable {r : ℕ} {arity : Fin r → ℕ}

/-- Present the original bits directly between two distinguished positions. -/
def wordInput (x : Bits) : Observation.Input (wordSignature arity) (x.length + 2) :=
  fun symbol args =>
    let pos := (args ⟨0, Nat.zero_lt_one⟩).val
    if symbol.val = 0 then
      pos != 0 && (x[pos - 1]?).getD false
    else if symbol.val = 1 then pos == 0
    else pos == x.length + 1

def run (P : Observation.Program (wordSignature arity)) (x : Bits) : Bool × ℕ :=
  P.outputWithVisits (wordInput x)

noncomputable def visitsPolynomial (P : Observation.Program (wordSignature arity)) :
    Polynomial ℕ :=
  P.totalVisitsPolynomial.comp (Polynomial.X + 2)

theorem bound (P : Observation.Program (wordSignature arity)) (x : Bits) :
    (run P x).2 ≤ (visitsPolynomial P).eval x.length := by
  unfold visitsPolynomial
  rw [Polynomial.eval_comp]
  simpa [run] using P.outputWithVisits_bound (wordInput x)

/-- The exact output and the bound concern a single program on the original bits. -/
theorem sat_with_polynomial_visits_of_correct
    (P : Observation.Program (wordSignature arity))
    (correct : ∀ x : Bits, P.output (wordInput x) = true ↔ encodedSat x) :
    ∃ p : Polynomial ℕ, ∀ x : Bits,
      ((run P x).1 = true ↔ encodedSat x) ∧ (run P x).2 ≤ p.eval x.length := by
  refine ⟨visitsPolynomial P, fun x => ⟨?_, bound P x⟩⟩
  change (P.outputWithVisits (wordInput x)).1 = true ↔ encodedSat x
  exact (congrArg (· = true) (P.outputWithVisits_correct (wordInput x))).to_iff.trans (correct x)

/-- The endpoint/split laws supply semantic agreement with SAT. -/
theorem sat_with_polynomial_visits (P : Observation.Program (wordSignature arity))
    (reader : UniversalSatKernel.Reader) (laws : UniversalSatKernel.Laws reader)
    (agrees : ∀ x : Bits, P.output (wordInput x) = UniversalSatTime.run reader x) :
    ∃ p : Polynomial ℕ, ∀ x : Bits,
      ((run P x).1 = true ↔ encodedSat x) ∧ (run P x).2 ≤ p.eval x.length := by
  apply sat_with_polynomial_visits_of_correct P
  intro x
  rw [agrees x]
  exact UniversalSatTime.run_correct laws x

/-- Append a unit clause for each fixed variable that occurs in the formula. -/
def writtenPins {n : ℕ} (F : CNF.Syntax n) (u : Tense n) : CNF.Syntax n :=
  F.flatten.filterMap fun l => (u l.1).map fun b => [(l.1, b)]

@[simp] theorem writtenPins_empty {n : ℕ} (F : CNF.Syntax n) :
    writtenPins F Tense.empty = [] := by
  simp only [writtenPins, Tense.empty, Option.map_none, List.filterMap_none]

private theorem eval_writtenPins_iff {n : ℕ} (F : CNF.Syntax n) (u : Tense n)
    (a : Assignment n) :
    CNF.eval (writtenPins F u) a = true ↔
      ∀ l ∈ F.flatten, ∀ b, u l.1 = some b → a l.1 = b := by
  rw [CNF.eval_eq_true]
  constructor
  · intro h l hl b hb
    have mem : ([(l.1, b)] : CNF.Clause n) ∈ writtenPins F u :=
      List.mem_filterMap.mpr ⟨l, hl, by simp [hb]⟩
    simpa using h [(l.1, b)] mem
  · intro h C mem
    obtain ⟨l, hl, selected⟩ := List.mem_filterMap.mp mem
    cases pin : u l.1 with
    | none => simp [pin] at selected
    | some b =>
        have same : [(l.1, b)] = C := by simpa [pin] using selected
        subst C
        exact ⟨(l.1, b), List.mem_singleton.mpr rfl, h l hl b pin⟩

/-- Express a query in the original CNF encoding by adding its unit clauses. -/
def queryInput (F : UniversalSatKernel.Instance) (u : Tense F.1) :
    UniversalSatKernel.Instance :=
  ⟨F.1, F.2 ++ writtenPins F.2 u⟩

@[simp] theorem queryInput_empty (F : UniversalSatKernel.Instance) :
    queryInput F Tense.empty = F := by
  cases F
  simp [queryInput]

theorem queryInput_satisfiable_iff (F : UniversalSatKernel.Instance) (u : Tense F.1) :
    UniversalSatKernel.satisfiable (queryInput F u) ↔
      viable (UniversalSatKernel.verify F) u := by
  rw [UniversalSatKernel.satisfiable, viable_iff]
  change (∃ a : Assignment F.1, CNF.eval (F.2 ++ writtenPins F.2 u) a = true) ↔
    ∃ a : Assignment F.1, CNF.eval F.2 a = true ∧ Tense.Extends u a
  have split (a : Assignment F.1) :
      CNF.eval (F.2 ++ writtenPins F.2 u) a = true ↔
        CNF.eval F.2 a = true ∧ CNF.eval (writtenPins F.2 u) a = true := by
    simp only [CNF.eval, List.all_append, Bool.and_eq_true]
  constructor
  · rintro ⟨a, accepted⟩
    obtain ⟨original, fixed⟩ := (split a).mp accepted
    let fill : Assignment F.1 := fun i => (u i).getD (a i)
    have same (l : CNF.Literal F.1) (hl : l ∈ F.2.flatten) :
        fill l.1 = a l.1 := by
      cases pin : u l.1 with
      | none => simp [fill, pin]
      | some b =>
          have hit := (eval_writtenPins_iff F.2 u a).mp fixed l hl b pin
          simp [fill, pin, hit]
    refine ⟨fill, (CNF.eval_eq_true _ _).mpr ?_, ?_⟩
    · intro c hc
      obtain ⟨l, hl, hit⟩ := (CNF.eval_eq_true F.2 a).mp original c hc
      exact ⟨l, hl, (same l (List.mem_flatten.mpr ⟨c, hc, hl⟩)).trans hit⟩
    · intro i b pin
      simp [fill, pin]
  · rintro ⟨a, original, fixed⟩
    exact ⟨a, (split a).mpr ⟨original, (eval_writtenPins_iff F.2 u a).mpr
      (fun l _ b pin => fixed l.1 b pin)⟩⟩

/-- The observation program's own output is the all-tense evaluator. -/
def queryOutput (P : Observation.Program (wordSignature arity))
    (F : UniversalSatKernel.Instance) (u : Tense F.1) : Bool :=
  P.output (wordInput (UniversalSatCode.encode (queryInput F u)))

def Laws (P : Observation.Program (wordSignature arity)) : Prop :=
  ∀ F, TenseLaws (UniversalSatKernel.verify F) (fun u => queryOutput P F u = true)

theorem laws_iff_correct (P : Observation.Program (wordSignature arity)) :
    Laws P ↔ ∀ F : UniversalSatKernel.Instance,
      P.output (wordInput (UniversalSatCode.encode F)) = true ↔
        UniversalSatKernel.satisfiable F := by
  constructor
  · intro laws F
    have h := UniversalSatKernel.decideSat_correct_of_laws (reader := queryOutput P) laws F
    change queryOutput P F Tense.empty = true ↔ UniversalSatKernel.satisfiable F at h
    unfold queryOutput at h
    rw [queryInput_empty] at h
    exact h
  · intro correct
    apply (UniversalSatKernel.laws_iff_correct (queryOutput P)).mpr
    intro F u
    exact (correct (queryInput F u)).trans (queryInput_satisfiable_iff F u)

/-- On each valid input, the all-free query is the observation program
on precisely the original binary word. -/
theorem ttg_sat_with_polynomial_visits (P : Observation.Program (wordSignature arity))
    (laws : Laws P) :
    ∃ p : Polynomial ℕ, ∀ F : UniversalSatKernel.Instance,
      ((run P (UniversalSatCode.encode F)).1 = true ↔ UniversalSatKernel.satisfiable F) ∧
        (run P (UniversalSatCode.encode F)).2 ≤ p.eval (UniversalSatCode.encode F).length := by
  refine ⟨visitsPolynomial P, fun F => ⟨?_, bound P (UniversalSatCode.encode F)⟩⟩
  rw [run, P.outputWithVisits_correct]
  exact (laws_iff_correct P).mp laws F

/-- The canonical decoder provides the syntax guard. Valid words are
passed directly to the same observation program. -/
def guardedRun (P : Observation.Program (wordSignature arity)) (x : Bits) : Bool × ℕ :=
  match UniversalSatCode.decode x with
  | none => (false, 0)
  | some _ => run P x

theorem guarded_sat_with_polynomial_visits (P : Observation.Program (wordSignature arity))
    (laws : Laws P) :
    ∃ p : Polynomial ℕ, ∀ x : Bits,
      ((guardedRun P x).1 = true ↔ encodedSat x) ∧
        (guardedRun P x).2 ≤ p.eval x.length := by
  refine ⟨visitsPolynomial P, fun x => ?_⟩
  cases decoded : UniversalSatCode.decode x with
  | none => simp [guardedRun, decoded, encodedSat]
  | some F =>
      have same := (UniversalSatCode.decode_eq_some_iff x F).mp decoded
      simp only [guardedRun, decoded]
      refine ⟨?_, bound P x⟩
      rw [← same, UniversalSatTime.encodedSat_encode, run, P.outputWithVisits_correct]
      exact (laws_iff_correct P).mp laws F

end EtaVoyage.UniversalSatObservation
