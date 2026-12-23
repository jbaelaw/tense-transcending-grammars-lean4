import TTG.Probe
import TTG.CanonicalReturn

noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense Assignment)
namespace TTG.Probe
open FO Front Boolean

def stamped (φ : CNF) (j : ℕ) : CNF := ⟨⟨[.pos j,.neg j]⟩::φ.clauses⟩

theorem stamp_bound (φ : CNF) (j : ℕ) : j < width (stamped φ j) :=
  (show j < cnfVarBound (stamped φ j) from
    cnfVarBound_gt _ ⟨[.pos j,.neg j]⟩ (by simp [stamped]) (.pos j) (by simp)).trans_le
    (cnfVarBound_le_encodeCNF _)

theorem stamp_valid (φ : CNF) (j : ℕ) (z : Val) :
    valid (stamped φ j) z ↔ valid φ z := by
  have a : Clause.Satisfied z ⟨[.pos j,.neg j]⟩ := by
    cases e : z j <;> simp [Clause.Satisfied,NPComplete.SAT.Literal.eval,e]
  simp only [valid,stamped,List.forall_mem_cons,a,true_and]

theorem represents (q : Query) (z : Val) (h : valid q.body z) :
    Wins q.F.eval q.u (restrict q.n z) := by
  simp only [valid,Query.body,Circuit.query,List.mem_append,or_imp,forall_and,Circuit.pins_iff] at h
  exact ⟨(q.F.tseitin _).mpr ⟨z,rfl,h.1⟩,h.2⟩

theorem realize (q : Query) {w : Assignment q.n} (h : Wins q.F.eval q.u w) :
    ∃ z, valid q.body z ∧ restrict q.n z = w := by
  obtain ⟨z,e,hz⟩ := (q.F.tseitin _).mp h.1
  refine ⟨z,?_,e⟩
  simp only [valid,Query.body,Circuit.query,List.mem_append,or_imp,forall_and,Circuit.pins_iff,e]
  exact ⟨hz,h.2⟩

theorem response_bit (q : Query) (j : Fin q.n) (φ : CNF) (v : Bool)
    (repr : ∀ z, valid φ z ↔ valid q.body z) (bound : q.n ≤ width φ)
    (free : q.u j = none) (r : response φ j.val v) :
    v = canonical q.F.eval q.u j := by
  by_cases sat : SAT φ
  · obtain ⟨z,l,e⟩ := r.1 sat
    have win := represents q z ((repr z).mp l.1)
    have eq : canonical q.F.eval q.u = restrict q.n z := by
      apply canonical_eq _ win
      intro w h i earlier yes
      obtain ⟨t,hv,rfl⟩ := realize q h
      exact l.2 t ((repr _).mpr hv) i (i.isLt.trans_le bound)
        (fun k hk => earlier ⟨k,hk.trans i.isLt⟩ hk) yes
    rw [eq,←e]
  · have no : ¬ EtaVoyage.viable q.F.eval q.u := by
      rintro ⟨w,h⟩
      obtain ⟨z,hz,_⟩ := realize q h
      exact sat ⟨z,(repr z).mpr hz⟩
    simp [canonical,no,free,r.2 sat]

def unit (k : ℕ) (b : Bool) : CNF := ⟨[⟨[if b then .pos k else .neg k]⟩]⟩

theorem unit_valid (k : ℕ) (b : Bool) (z : Val) :
    valid (unit k b) z ↔ z k = b := by
  cases b <;> simp [valid,unit,Clause.Satisfied,NPComplete.SAT.Literal.eval]

def task (q : Query) (j : Fin q.n) : Bits × CNF :=
  if h : ∃ φ, q = query φ [] then ([], h.choose) else
  let φ := match q.u j with
    | some b => unit j.val b
    | none => q.body
  (true::q.encode,stamped φ q.n)

theorem task_root (φ : CNF) (j : Fin (width φ)) :
    task (query φ []) j = ([],φ) := by
  have e : ∃ ψ, query φ [] = query ψ [] := ⟨φ,rfl⟩
  unfold task
  rw [dite_eq_left e]
  exact congrArg (fun y => ([],y)) (unique (u:=[]) (v:=[]) (by simp) (by simp) e.choose_spec).1.symm

def bitCode (q : Query) (j : Fin q.n) := ask j.val (task q j).1 (task q j).2

theorem bit_root (φ : CNF) (j : Fin (width φ)) :
    bitCode (query φ []) j = queried j.val (false::encodeCNF φ) := by
  unfold bitCode
  erw [task_root]
  rfl

theorem certified (G : Grammar) (ok : ∀ i h φ, i < width φ → response φ i (G.run (ask i h φ)))
    (q : Query) (j : Fin q.n) :
    G.run (bitCode q j) = canonical q.F.eval q.u j := by
  unfold bitCode
  by_cases e : ∃ φ, q = query φ []
  · obtain ⟨φ,rfl⟩ := e
    erw [task_root]
    have r : ∀ z, valid φ z ↔ valid (query φ []).body z := by
      intro z
      have flat (l : List (Fin (width φ))) : l.flatMap (fun _ => ([] : List Clause)) = [] := by
        induction l <;> simp_all
      simp [query,Query.body,Circuit.query,circuit,Circuit.checks,Circuit.pins,pin,flat]
    exact response_bit _ _ φ _ r le_rfl (by simp [query,pin]) (ok _ _ _ j.isLt)
  · rw [task,dite_eq_right e]
    cases u : q.u j with
    | none =>
      exact response_bit q j (stamped q.body q.n) _ (stamp_valid _ _)
        (stamp_bound _ _).le u (ok _ _ _ (j.isLt.trans (stamp_bound _ _)))
    | some b =>
      let φ := unit j.val b
      have sat : SAT (stamped φ q.n) :=
        ⟨fun _ => b,(stamp_valid _ _ _).mpr ((unit_valid _ _ _).mpr rfl)⟩
      obtain ⟨z,l,r⟩ := (ok j.val (true::q.encode) _ (j.isLt.trans
        (stamp_bound _ _))).1 sat
      exact r.symm.trans (((unit_valid _ _ z).mp ((stamp_valid _ _ _).mp l.1)).trans
        (canonical_ext _ _ _ b u).symm)

def point (g : Grammar) {n : ℕ} (F : Circuit n) (u : Tense n) : Assignment n :=
  fun i => g.run (bitCode ⟨n,F,u⟩ i)

def BitRealized := ∃ g : Grammar, ∀ n (F : Circuit n),
  Saves (point g F) ∧ Solves F.eval (point g F)

def rootScript : Shape := .pair .ones (.cat (.bit false) .raw)

theorem test_roots {g : Grammar}
    (ok : ∀ φ, SAT φ → (circuit φ).eval (point g (circuit φ) (pin _ [])) = true) :
    P = NP := by
  obtain ⟨v,hv,ev⟩ := evaluator
  let s : Bool → Shape := fun b => if b then .pair .raw .past else rootScript
  have fast := cascade_poly (flow g.run v) s true (fast_flow g.fast hv)
  apply sat_iff.mpr
  refine ⟨_,fast.precomp encodeCNF (fun _ => rfl),fun φ => ?_⟩
  let x := encodeCNF φ
  let w := history rootScript g.run x x.length
  change v (pairBits x w) = true ↔ SAT φ
  rw [ev]
  refine ⟨sat_of_cnfSatBool _ _,fun sat => ?_⟩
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
  exact ok _ sat

theorem bit_equiv : P = NP ↔ BitRealized := by
  constructor
  · intro eq
    obtain ⟨G,h⟩ := probe eq
    refine ⟨G,fun n F => ?_⟩
    have e : point G F = canonical F.eval := funext fun u => funext fun i =>
      certified G h ⟨n,F,u⟩ i
    rw [e]
    exact ⟨canonical_saves _,canonical_solves _⟩
  · rintro ⟨g,h⟩
    exact test_roots (g:=g) (fun φ sat => (h _ _).2 _ ((root_yes φ).mpr sat))

end TTG.Probe
