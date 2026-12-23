import TTG.Canonical
import TTG.Iteration

/-! All nine clauses on one and the same ordered binary input.
All complexity predicates below quantify over a single finite machine or
one grammar, before the arity, circuit and state are supplied. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense)
namespace TTG.Front
open Boolean FO

private theorem codeSplit {φ ψ : CNF} {u v x y : Bits}
    (h : WordRule.code (encodeCNF φ) u ++ x = WordRule.code (encodeCNF ψ) v ++ y) :
    x=y := by
  have e : WordRule.code (encodeCNF φ ++ x) u = WordRule.code (encodeCNF ψ ++ y) v := by
    simpa [WordRule.code,List.append_assoc] using h
  exact (Wire.cnf_split (by simpa using congrArg WordRule.input e :
    encodeCNF φ ++ x = encodeCNF ψ ++ y)).2

private theorem leftCode (q : Query) :
    ∃ (φ : CNF) (u : Bits), (fields q).left = WordRule.code (encodeCNF φ) u := by
  unfold fields
  split
  · exact ⟨_,_,rfl⟩
  · exact ⟨_,_,rfl⟩

theorem prefix_free {q r : Query} {x y : Bits} (h : encode q ++ x = encode r ++ y) :
    q=r ∧ x=y := by
  have e : pairBits (fields q).header (pairBits (fields q).main ((fields q).left ++ x)) =
      pairBits (fields r).header (pairBits (fields r).main ((fields r).left ++ y)) := by
    simpa [encode,pack,pairBits,List.append_assoc] using h
  have k := (pairBits_inj (pairBits_inj e).2).2
  obtain ⟨φ,u,a⟩ := leftCode q
  obtain ⟨ψ,v,b⟩ := leftCode r
  rw [a,b] at k
  obtain rfl := codeSplit k
  exact ⟨encode_inj (List.append_cancel_right h),rfl⟩

def request : Shape :=
  let h := Shape.cat (.bit false) (.cat (.cat .raw (.plane true)) (.plane false))
  let main := Shape.cat .ones (.cat (.bit false) (.cat .past .raw))
  let left := Shape.cat (.cat (.bit true) .ones) (.cat (.bit false)
    (.cat (.cat .past (.bit false)) .raw))
  .pair h (.pair main left)

def scripts (b : Bool) : Shape := if b then .pair .raw .past else request

theorem request_correct (φ : CNF) (w : Bits) (hw : w.length ≤ width φ) :
    request.eval (encodeCNF φ) w = encode (query φ w) := by
  have mask (i : Fin (width φ)) :
      (w[i.val]?).elim false (fun b => true || b) = w[i.val]?.isSome := by
    cases w[i.val]? <;> rfl
  have data (i : Fin (width φ)) :
      (w[i.val]?).elim false (fun b => false || b) = w[i.val]?.getD false := by
    cases w[i.val]? <;> rfl
  rw [encode,at_front _ _ hw]
  simp only [request,Shape.eval_pair,Shape.eval,pack,fieldsFront,WordRule.code,List.length_append,
    List.length_singleton,List.replicate_succ, List.cons_append,List.nil_append,mask,data]

def flow (d v : Bits → Bool) (b : Bool) := if b then v else d

theorem fast_flow {d v : Bits → Bool} (p : Poly id d) (q : Poly id v) :
    ∀ b, Poly id (flow d v b) := by
  intro b
  cases b
  · exact p
  · exact q

theorem root_reduction (solver : Poly encode Query.yes) : InP encodeCNF SAT := by
  obtain ⟨g,h⟩ := compile solver
  have p := cascade_poly (flow g.run g.run) scripts false (fast_flow g.fast g.fast)
  refine ⟨_,p.precomp encodeCNF (fun _ => rfl),fun φ => ?_⟩
  change g.run (request.eval (encodeCNF φ) []) = true ↔ SAT φ
  rw [request_correct _ _ (by simp),h,root_yes]

/-- The polynomial-time composition of |x| adaptive calls is proved by
the positive grammar of TTG.Iteration. The invariant uses all intermediate
partial assignments, and the last step invokes the actual CNF verifier. -/
theorem weak_reduction {d : Query → Bool} (p : Poly encode d) (weak : Selects d) :
    InP encodeCNF SAT := by
  obtain ⟨g,hg⟩ := compile p
  obtain ⟨v,hv,ev⟩ := evaluator
  have run := cascade_poly (flow g.run v) scripts true (fast_flow g.fast hv)
  refine ⟨_,run.precomp encodeCNF (fun _ => rfl),fun φ => ?_⟩
  let vAt := history request g.run (encodeCNF φ)
  have size (k : ℕ) : (vAt k).length = k := history_size _ _ _ _
  have inv (k : ℕ) (hk : k ≤ width φ) (ok : SAT φ) : (query φ (vAt k)).yes = true := by
    induction k with
    | zero => exact (root_yes φ).mpr ok
    | succ k ih =>
      have len : (vAt k).length < width φ := by rw [size]; exact hk
      have openNow := available len
      have choice := weak _ (circuit φ) (pin _ (vAt k)) openNow (ih (by omega))
      rw [extend openNow] at choice
      have step : vAt (k+1) = vAt k ++ [d (query φ (vAt k))] := by
        change vAt k ++ [g.run (request.eval (encodeCNF φ) (vAt k))] = _
        rw [request_correct φ _ len.le,hg]
      rw [step]
      exact choice
  change v (pairBits (encodeCNF φ) (vAt (width φ))) = true ↔ SAT φ
  rw [ev,←exact_length φ _ (size _)]
  constructor
  · intro yes
    rw [exact_length φ _ (size _)] at yes
    exact sat_of_cnfSatBool _ φ yes
  · exact inv _ le_rfl

def Decide := Poly encode Query.yes
def WeakChoice := ∃ d, Poly encode d ∧ Selects d
def Shift := Poly encode (fun q => !q.yes)
def Direct := ∃ g : Grammar, reads g = Query.yes
def Fixed := ∃ g : Grammar, reads g = S (reads g)
def ActionOnly := ∃ g : Grammar, Acts (reads g)
def NoResidual := ∃ g : Grammar, ∀ n (F : Circuit n),
  Truth (residual F.eval (sectionAt (reads g) F)) Tense.empty = false
def ZeroDistance := ∃ g : Grammar, rho (reads g) (S (reads g)) = 0
def SelfReturn := ∃ g : Grammar, ∀ n (F : Circuit n),
  sectionAt (reads g) F = returned F.eval (act (sectionAt (reads g) F))

theorem decide_iff : P = NP ↔ Decide :=
  ⟨correct,fun h => sat_iff.mpr (root_reduction h)⟩

theorem weak_iff : P = NP ↔ WeakChoice := by
  constructor
  · intro eq
    obtain ⟨g,law⟩ := actions eq
    exact ⟨_,g.fast.precomp encode (fun _ => rfl),selects law⟩
  · rintro ⟨d,p,h⟩
    exact sat_iff.mpr (weak_reduction p h)

theorem action_iff : P = NP ↔ ActionOnly := by
  refine ⟨actions,?_⟩
  rintro ⟨g,h⟩
  exact weak_iff.mpr ⟨_,g.fast.precomp encode (fun _ => rfl),selects h⟩

theorem direct_iff : P = NP ↔ Direct := by
  rw [decide_iff,Decide,←realizes_iff]
  exact exists_congr fun g => (funext_iff (f:=reads g) (g:=Query.yes)).symm

theorem fixed : P = NP ↔ Fixed := by
  simp only [Fixed,TTG.fixed_iff]
  exact direct_iff

theorem shift : P = NP ↔ Shift := by
  rw [decide_iff]
  exact ⟨Transport.neg,fun h => by simpa only [Bool.not_not,Decide] using Transport.neg h⟩

theorem residual_zero : P = NP ↔ NoResidual := by
  rw [direct_iff]
  apply exists_congr
  intro g
  rw [sections]
  exact forall_congr' fun _ => forall_congr' fun F => (Boolean.residual_iff F.eval _).symm

theorem metric_zero : P = NP ↔ ZeroDistance := by
  simp only [ZeroDistance,rho_zero]
  exact fixed

theorem self_return : P = NP ↔ SelfReturn := by
  rw [direct_iff]
  apply exists_congr
  intro g
  rw [sections]
  exact forall_congr' fun _ => forall_congr' fun F => (semantic_unique F.eval _).2.symm

/-- All eight equivalences have exactly the same left side. -/
theorem nine :
    (P = NP ↔ Decide) ∧ (P = NP ↔ WeakChoice) ∧ (P = NP ↔ Shift) ∧
    (P = NP ↔ Direct) ∧ (P = NP ↔ Fixed) ∧ (P = NP ↔ ActionOnly) ∧
    (P = NP ↔ NoResidual) ∧ (P = NP ↔ ZeroDistance) :=
  ⟨decide_iff,weak_iff,shift,direct_iff,fixed,action_iff,residual_zero,metric_zero⟩

end TTG.Front
