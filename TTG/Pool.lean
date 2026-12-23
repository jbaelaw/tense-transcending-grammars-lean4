import TTG.Bit
import TTG.Patch

/-! Finite menus of bit grammars at the root, with no bound on the size
of a circuit or on the number of candidate programs. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense)
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG.Probe
open FO Front Boolean

theorem combine {f h : Bits → Bool} (pf : Poly id f) (ph : Poly id h) :
    Poly id (fun x => f x || h x) := by
  let g := flow f h
  let s := fun _ : Bool => Shape.raw
  have p : ∀ b, Poly id (g b) := fast_flow pf ph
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
  let L := P.grammar false d
  let R := P.grammar true d
  let U : Program (wordSignature (P.widths (d+1))) := ⟨L.rule,.disj L.readout R.readout⟩
  let G : Grammar := ⟨_,Fintype.card_pos,_,U⟩
  have out (x : Bits) : G.run x = (f x || h x) := by
    have leq (n : ℕ) : U.stage (wordInput x) n = L.stage (wordInput x) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Program.stage,Program.stage,ih]; rfl
    have req (n : ℕ) : U.stage (wordInput x) n = R.stage (wordInput x) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Program.stage,Program.stage,ih]; rfl
    have lf : L.output (wordInput x) = f x := P.computes g false total (enough x)
    have rh : R.output (wordInput x) = h x := P.computes g true total (enough x)
    apply Bool.eq_iff_iff.mpr
    change U.output (wordInput x) = true ↔ _
    rw [←lf,←rh,Bool.or_eq_true,Program.output_true_iff,Program.output_true_iff,Program.output_true_iff]
    change (L.readout.Holds _ (U.leastFixedPoint _) Fin.elim0 ∨
      R.readout.Holds _ (U.leastFixedPoint _) Fin.elim0) ↔ _
    apply or_congr
    · rw [Program.leastFixedPoint,leq]; rfl
    · rw [Program.leastFixedPoint,req]; rfl
  exact (funext out) ▸ G.fast

theorem single_check (g : Grammar) :
    ∃ f : Bits → Bool, Poly id f ∧ ∀ φ, f (encodeCNF φ) =
        (circuit φ).eval (point g (circuit φ) (pin _ [])) := by
  obtain ⟨v,hv,ev⟩ := evaluator
  let s : Bool → Shape := fun b => if b then .pair .raw .past else rootScript
  have fast := cascade_poly (flow g.run v) s true (fast_flow g.fast hv)
  refine ⟨_,fast,fun φ => ?_⟩
  let x := encodeCNF φ
  let w := history rootScript g.run x x.length
  change v (pairBits x w) = _
  rw [ev]
  have eq : w = List.ofFn (point g (circuit φ) (pin _ [])) := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < width φ
    · let j : Fin (width φ) := ⟨i,h⟩
      have e := history_at rootScript g.run x h
      have a : rootScript.eval x (history rootScript g.run x i) = bitCode (query φ []) j := by
        rw [bit_root]
        simp only [rootScript,Shape.eval_pair,Shape.eval,history_size,queried,x,j,List.cons_append,
          List.nil_append]
      rw [a] at e
      rw [List.getElem?_eq_getElem (l:=List.ofFn _) (i:=i) (by simp [h]),List.getElem_ofFn]
      exact e
    · rw [List.getElem?_eq_none (show w.length ≤ i by simpa [w,x,width] using not_lt.mp h),
        List.getElem?_eq_none (by simpa using not_lt.mp h)]
  rw [eq]
  rfl

theorem pool_check (C : Finset Grammar) :
    ∃ f : Bits → Bool, Poly id f ∧ ∀ φ, f (encodeCNF φ) = true ↔
        ∃ g ∈ C, (circuit φ).eval (point g (circuit φ) (pin _ [])) = true := by
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨reject.run,reject.fast,fun φ => ?_⟩
    simp only [Grammar.run,Program.output_true_iff]
    simp [reject,Formula.Holds]
  | insert g C _ ih =>
    obtain ⟨f,p,e⟩ := single_check g
    obtain ⟨h,q,a⟩ := ih
    refine ⟨_,combine p q,fun φ => ?_⟩
    simp [e,a]

def Fails (C : Finset Grammar) (b : ℕ) :=
  ∃ (n : ℕ) (F : Circuit n), Truth F.eval Tense.empty = true ∧
    ∀ g ∈ C, ∀ u : Tense n, n - (Tense.holes u).card ≤ b → F.eval (point g F u) = false

def Eligible (C : Finset Grammar) := ∀ g ∈ C, ∀ n (F : Circuit n), Saves (point g F)
def ConditionB := ∀ C, Eligible C → ∀ b, Fails C b

theorem at_root :
    P ≠ NP ↔ ∀ C, Eligible C → Fails C 0 := by
  constructor
  · intro neg C _
    by_contra no
    obtain ⟨f,fast,e⟩ := pool_check C
    apply neg
    apply sat_iff.mpr
    refine ⟨_,fast.precomp encodeCNF (fun _ => rfl),fun φ => ?_⟩
    rw [Function.comp_apply,e]
    constructor
    · rintro ⟨g,_,ok⟩
      exact (root_yes φ).mp ((EtaVoyage.viableBool_eq_true _ _).mpr
        ⟨_,ok,EtaVoyage.Tense.extends_empty _⟩)
    · intro sat
      by_contra! fail
      apply no
      refine ⟨_,circuit φ,(root_yes φ).mpr sat,fun g hg u k => ?_⟩
      have size : (Tense.holes u).card = (Finset.univ : Finset (Fin (width φ))).card :=
        le_antisymm (Finset.card_le_univ _) (by simp; omega)
      have top := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) size.ge
      have same : u = pin _ [] := by
        funext i
        have mem : i ∈ Tense.holes u := top.symm ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp mem).2
      rw [same]
      exact Bool.eq_false_iff.mpr (fail g hg)
  · intro fail eq
    obtain ⟨g,h⟩ := bit_equiv.mp eq
    obtain ⟨n,F,sat,no⟩ := fail {g} (by simpa [Eligible] using (show ∀ n (F : Circuit n), Saves (point g F)
      from fun n F => (h _ _).1))
    have zero := no g (Finset.mem_singleton_self _) Tense.empty
      (by simp [Tense.holes,Tense.empty])
    exact Bool.false_ne_true (zero.symm.trans ((h n F).2 _ sat))

theorem conditionB_implies (h : ConditionB) : P ≠ NP :=
  at_root.mpr (fun C ok => h C ok 0)

end TTG.Probe
