import TTG.Nested
import TTG.Lookup
import TTG.Returns

noncomputable section
open scoped Classical
open NPComplete.CookLevin
open NPComplete.SAT (Literal)
namespace TTG.Probe
open FO Front Boolean
abbrev Val := Literal.Assignment
def valid (φ : CNF) (z : Val) := ∀ c ∈ φ.clauses, Clause.Satisfied z c

def least (φ : CNF) (z : Val) := valid φ z ∧
  ∀ w, valid φ w → ∀ i < width φ, (∀ j < i, w j = z j) → z i = true → w i = true

def stream : Shape := .cat (.cat (.bit true) .ones)
  (.cat (.bit false) (.cat (.cat .past (.bit false)) .raw))

theorem stream_eq (x u : Bits) : stream.eval x u = WordRule.code x (u++[false]) := by
  simp only [stream,Shape.eval,WordRule.code,List.length_append,List.length_singleton,
    List.replicate_succ,List.cons_append,List.nil_append]

def data (h : Bits) (φ : CNF) := pairBits h (encodeCNF φ)
def ask (i : ℕ) (h : Bits) (φ : CNF) := queried i (data h φ)

def response (φ : CNF) (i : ℕ) (bit : Bool) :=
  (SAT φ → ∃ z, least φ z ∧ z i = bit) ∧ (¬ SAT φ → bit = true)

theorem raw_correct (φ : CNF) (w : Bits) (lim : w.length ≤ width φ) :
    (query φ w).yes = true ↔
    ∃ z, valid φ z ∧ ∀ i < w.length, w[i]? = some (z i) := by
  change Truth (circuit φ).eval (pin _ w) = true ↔ _
  rw [Truth,EtaVoyage.viableBool_eq_true,EtaVoyage.viable_iff]
  constructor
  · rintro ⟨a,h,ext⟩
    obtain ⟨z,rfl⟩ := Circuit.based a
    refine ⟨z,(Circuit.agrees_on_cnf _ (cnfVarBound_le_encodeCNF _) z).mp h,?_⟩
    intro i hi
    have e := ext ⟨i,hi.trans_le lim⟩ _ (List.getElem?_eq_getElem hi)
    exact (List.getElem?_eq_getElem hi).trans (congrArg some e.symm)
  · rintro ⟨z,hz,h⟩
    refine ⟨restrict (width φ) z,(Circuit.agrees_on_cnf _ (cnfVarBound_le_encodeCNF _) z).mpr hz,?_⟩
    intro i b e
    change w[i.val]? = some b at e
    exact Option.some.inj ((h _ (List.getElem?_eq_some_iff.mp e).choose).symm.trans e)

theorem uniform (eq : P = NP) :
    ∃ g : Bits → Bool, Poly id g ∧
      ∀ i h φ (w : Bits), w.length ≤ width φ →
      (g (WordRule.code (ask i h φ) w) = false ↔ (query φ w).yes = true) := by
  obtain ⟨v,p,spec⟩ := Nested.verifier
  obtain ⟨r,⟨f,m,hf⟩,law⟩ := WordRule.observation_of_equality eq Polynomial.X v p
  refine ⟨fun x => !(f x),Transport.neg m,?_⟩
  intro i h φ w lim
  have big : width φ ≤ (ask i h φ).length := by
    simp only [width,ask,queried,data,pairBits_length]
    omega
  have legal : WordRule.valid Polynomial.X (ask i h φ) w := by
    simpa [WordRule.valid,WordRule.clock] using lim.trans big
  rw [Bool.not_eq_false',hf,WordRule.exact_of_law _ _ _ law _ _ legal]
  simp only [WordRule.possible,WordRule.clock,Polynomial.eval_X,ask,queried,data,spec]
  constructor
  · rintro ⟨u,_,h⟩
    rw [raw_correct _ _ lim]
    refine ⟨decodeAssignment (w++u),(cnfSatBool_iff _ _).mp h,?_⟩
    intro j hj
    simp [decodeAssignment,List.getD_eq_getElem?_getD,List.getElem?_append_left hj,hj]
  · intro a
    obtain ⟨u,hu,ok⟩ := (possible φ w lim).mp a
    exact ⟨u,hu.trans big,ok⟩

theorem probe (eq : P = NP) :
    ∃ G : Grammar, ∀ i h φ, i < width φ → response φ i (G.run (ask i h φ)) := by
  obtain ⟨g,p,spec⟩ := uniform eq
  obtain ⟨G,e⟩ := observe g stream p
  refine ⟨G,fun i h φ hi => ?_⟩
  let x := ask i h φ
  let w := history stream g x
  let b := fun k => g (stream.eval x (w k))
  have size (k) : (w k).length = k := history_size _ _ _ _
  have decision (k) (hk : k < width φ) :
      b k = false ↔ (query φ (w k ++ [false])).yes = true := by
    unfold b
    rw [stream_eq]
    exact spec _ _ _ _ (by simp [size]; omega)
  have val : G.run (ask i h φ) = b i := e i _
  rw [val]
  constructor
  · intro sat
    have ok (k : ℕ) (lim : k ≤ width φ) : (query φ (w k)).yes = true := by
      induction k with
      | zero => exact (root_yes φ).mpr sat
      | succ k ih =>
        have lt : (w k).length < width φ := by rw [size]; exact lim
        have a := available lt
        have win := ih (by omega)
        change Truth (circuit φ).eval (pin _ (w k)) = true at win
        rw [split_truth _ _ a,Bool.or_eq_true,extend a,extend a] at win
        change (query φ (w k ++ [b k])).yes = true
        have dis : b k = false ∨ b k = true := by cases b k <;> simp
        rcases dis with bit|bit
        · rw [bit]; exact (decision _ lim).mp bit
        · rw [bit]; exact win.resolve_left (fun yes => Bool.false_ne_true
            (((decision _ lim).mpr yes).symm.trans bit))
    obtain ⟨z,hz,matchAll⟩ := (raw_correct _ _ (size (width φ)).le).mp (ok _ le_rfl)
    have bit (j : ℕ) (hj : j < width φ) : z j = b j := by
      have a := matchAll j (by rw [size]; exact hj)
      exact Option.some.inj (a.symm.trans (history_at stream g x hj))
    refine ⟨z,⟨hz,?_⟩,bit i hi⟩
    intro y vy j hj earlier one
    by_contra no
    have yes : (query φ (w j ++ [false])).yes = true := by
      apply (raw_correct _ _ (by simp [size]; omega)).mpr
      refine ⟨y,vy,fun k hk => ?_⟩
      simp only [List.length_append,size,List.length_singleton] at hk
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|lt
      · have zero : y k = false := Bool.eq_false_iff.mpr no
        rw [List.getElem?_append_right (by rw [size]),size,zero]
        simp
      · rw [List.getElem?_append_left (by rw [size];exact lt),earlier k lt,bit k (lt.trans hj)]
        exact history_at stream g x lt
    exact Bool.false_ne_true (((decision _ hj).mpr yes).symm.trans ((bit j hj).symm.trans one))
  · intro no
    apply Bool.eq_true_of_not_eq_false
    intro zero
    obtain ⟨z,vz,_⟩ := (raw_correct _ _ (by simp [size]; omega)).mp ((decision i hi).mp zero)
    exact no ⟨z,vz⟩

end TTG.Probe
