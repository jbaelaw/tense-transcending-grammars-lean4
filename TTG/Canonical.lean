import TTG.Prefix

noncomputable section
open scoped Classical
open NPComplete.CookLevin
namespace TTG.Front
open Boolean

/-- The actual verified evaluator extends to a total polynomial-time function
on words. No parsing or running-time hypothesis is required of a grammar. -/
theorem evaluator :
    ∃ f : Bits → Bool, Poly id f ∧
      ∀ φ w, f (pairBits (encodeCNF φ) w) = cnfSatBool w φ := by
  have p : Poly (fun x : CNF × Bits => pairBits (encodeCNF x.1) x.2)
      (fun x => cnfSatBool x.2 x.1) :=
    TM0ComputableInPolyTime.nonempty_of_boundedWhileDecider satVerifierDecider
      (fun _ => Iff.rfl)
  obtain ⟨g,h⟩ := compile p
  exact ⟨g.run,g.fast,fun φ w => h (φ,w)⟩

theorem answers (eq : P = NP) :
    ∃ f : Bits → Bool, Poly id f ∧
      ∀ φ w, w.length ≤ width φ → f (WordRule.code (encodeCNF φ) w) = (query φ w).yes := by
  obtain ⟨v,fast,spec⟩ := evaluator
  let V : WordRule.Verifier := fun x w => v (pairBits x w)
  have eff : WordRule.Efficient V :=
    fast.precomp WordRule.paired (fun _ => rfl)
  obtain ⟨r,⟨f,m,h⟩,law⟩ := WordRule.observation_of_equality eq Polynomial.X V eff
  refine ⟨f,m,fun φ w hw => ?_⟩
  have ok : WordRule.valid Polynomial.X (encodeCNF φ) w := by
    simpa [WordRule.valid,WordRule.clock] using hw
  apply Bool.eq_iff_iff.mpr
  rw [h,WordRule.exact_of_law _ _ _ law _ _ ok,possible _ _ hw]
  simp only [WordRule.possible,WordRule.clock,Polynomial.eval_X,V,spec,width]

def asPair (q : Query) := ((fields q).main,(fields q).left)
def joinPair (p : Bits × Bits) := pairBits p.1 p.2

def outer : TM0ComputableInPolyTime encode joinPair asPair :=
  Transport.skip (fun q => (fields q).header) joinPair asPair

theorem projections {f : Bits → Bool} (p : Poly id f) :
    Poly encode (fun q => f (fields q).main) ∧ Poly encode (fun q => f (fields q).left) := by
  obtain ⟨m⟩ := p
  let fst : TM0ComputableInPolyTime joinPair id Prod.fst := WordRule.certificateProjection id
  let snd : TM0ComputableInPolyTime joinPair id Prod.snd :=
    Transport.skip Prod.fst id Prod.snd
  exact ⟨⟨(outer.comp fst).comp m⟩,⟨(outer.comp snd).comp m⟩⟩

theorem main_bit {f : Bits → Bool}
    (spec : ∀ φ (w : Bits), w.length ≤ width φ →
      f (WordRule.code (encodeCNF φ) w) = (query φ w).yes) (q : Query) :
    f (fields q).main = q.yes := by
  by_cases ex : ∃ a, FrontOf q a
  · obtain ⟨⟨φ,w⟩,lim,rfl⟩ := ex
    rw [at_front _ _ lim]
    exact spec φ w lim
  · rw [fields,dite_eq_right ex]
    have e := spec q.body [] (by simp)
    exact e.trans (Bool.eq_iff_iff.mpr ((root_yes _).trans q.sat))

theorem left_bit {f : Bits → Bool}
    (spec : ∀ φ (w : Bits), w.length ≤ width φ →
      f (WordRule.code (encodeCNF φ) w) = (query φ w).yes)
    (q : Query) (h : Open q.u) :
    f (fields q).left = (closedLeft q).yes := by
  by_cases ex : ∃ a, FrontOf q a
  · obtain ⟨⟨φ,w⟩,lim,rfl⟩ := ex
    rw [at_front _ _ lim,closedLeft,dite_eq_left h]
    change Open (pin (width φ) w) at h
    have k := (first _ h).isLt
    rw [first_hole h] at k
    change f (WordRule.code (encodeCNF φ) (w++[false])) =
        (Query.mk _ (circuit φ) (child (pin (width φ) w) h false)).yes
    rw [extend h]
    exact spec φ _ (by simp; omega)
  · rw [fields,dite_eq_right ex]
    have e := spec (closedLeft q).body [] (by simp)
    exact e.trans (Bool.eq_iff_iff.mpr ((root_yes _).trans (closedLeft q).sat))

def reads (g : Grammar) (q : Query) := g.run (encode q)
def Acts (d : Query → Bool) := ∀ n (F : Circuit n), ActionLaw F.eval (sectionAt d F)
def Selects (d : Query → Bool) := ∀ n (F : Circuit n), Weak F.eval (sectionAt d F)

theorem correct (eq : P = NP) : Poly encode Query.yes := by
  obtain ⟨f,p,spec⟩ := answers eq
  rw [show Query.yes = (fun q => f (fields q).main) from (funext (main_bit spec)).symm]
  exact (projections p).1

theorem actions (eq : P = NP) : ∃ g, Acts (reads g) := by
  obtain ⟨f,p,spec⟩ := answers eq
  obtain ⟨g,h⟩ := compile (Transport.neg (projections p).2)
  refine ⟨g,fun n F => (action_iff _ _).mpr ?_⟩
  intro u hu
  let q : Query := ⟨n,F,u⟩
  change g.run (encode q) = _
  rw [h,left_bit spec q hu,closedLeft,dite_eq_left hu,act,dite_eq_left hu]
  rfl

theorem selects {d : Query → Bool} (a : Acts d) : Selects d := by
  intro n F u h yes
  have e := (action_iff _ _).mp (a n F) u h
  have k := congrFun (truth_fixed F.eval) u
  rw [update,dite_eq_left h] at k
  rw [e]
  exact k.symm.trans yes

end TTG.Front
