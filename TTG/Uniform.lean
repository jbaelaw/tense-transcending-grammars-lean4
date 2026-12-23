import TTG.Encoding
import TTG.Transport
import NPComplete.CookLevin.GeneralSAT
import NPComplete.CookLevin.Verifier.SATVerifier

/-! Theorem 6, uniform realization. No polynomial-time premise is placed
on a grammar and no assumption is made about a SAT oracle. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense)
namespace TTG
open Boolean

theorem sat_iff : P = NP ↔ InP encodeCNF SAT := by
  refine ⟨fun eq => collapse eq sat_inNP, fun h => ?_⟩
  ext L
  exact ⟨WordRule.inNP_of_inP, sat_InP_implies_PeqNP h id L⟩

/-- The proof works on the topologically ordered input, whose header is
discarded by a constructed TM0 machine. -/
theorem p_eq_np_iff_ttg : P = NP ↔ Poly Query.encode Query.yes := by
  rw [sat_iff]
  constructor
  · rintro ⟨f,⟨m⟩,correct⟩
    have e : Query.yes = f ∘ Query.body := by
      funext q
      exact Bool.eq_iff_iff.mpr (q.sat.symm.trans (correct q.body).symm)
    rw [e]
    exact ⟨(Transport.skip Query.header encodeCNF Query.body).comp m⟩
  · rintro ⟨m⟩
    let enter : TM0ComputableInPolyTime encodeCNF Query.encode Query.root :=
      { WordRule.prepend.toTM0ComputableAux with
        time := WordRule.prepend.time
        outputsFun := fun φ => by
          rw [Query.code_root]
          exact WordRule.prepend.outputsFun (encodeCNF φ) }
    refine ⟨_,⟨enter.comp m⟩,fun φ => ?_⟩
    change (Query.root φ).yes = true ↔ _
    rw [←Query.sat]
    exact (congrArg SAT (Circuit.fromCNF_query φ)).to_iff

def read (g : Grammar) (q : Query) := g.run q.encode
def sectionAt (r : Query → Bool) {n : ℕ} (F : Circuit n) : Rule n := fun u => r ⟨n,F,u⟩
def S (r : Query → Bool) (q : Query) := update q.F.eval (sectionAt r q.F) q.u
def X : Prop := ∃ g : Grammar, read g = S (read g)
def Direct : Prop := ∃ g : Grammar, ∀ q : Query, g.run q.encode = q.yes

theorem sections (r s : Query → Bool) :
    r = s ↔ ∀ n (F : Circuit n), sectionAt r F = sectionAt s F :=
  ⟨fun e _ _ => by rw [e],fun h => funext fun q => congrFun (h q.n q.F) q.u⟩

theorem fixed_iff (r : Query → Bool) : r = S r ↔ r = Query.yes := by
  rw [sections,sections r Query.yes]
  exact forall_congr' fun _ => forall_congr' fun F => (semantic_unique F.eval (sectionAt r F)).1

theorem direct_iff : Direct ↔ X := by
  unfold Direct X
  exact exists_congr fun g => (funext_iff (f:=read g) (g:=Query.yes)).symm.trans (fixed_iff _).symm

/-- Both sides are concrete. The same finite syntax must work for every n,
every circuit and every partial assignment. -/
theorem main_equiv :
    {L : List Bool → Prop | InP id L} = {L : List Bool → Prop | InNP id L} ↔
    ∃ g : Grammar, ∀ n (F : Circuit n),
      sectionAt (read g) F = update F.eval (sectionAt (read g) F) := by
  change P = NP ↔ _
  rw [p_eq_np_iff_ttg,←realizes_iff]
  exact direct_iff.trans (exists_congr fun g => sections (read g) (S (read g)))

theorem p_eq_np_iff_X : P = NP ↔ X :=
  p_eq_np_iff_ttg.trans ((realizes_iff _ _).symm.trans direct_iff)

def Shift : Prop := Poly Query.encode (fun q => !q.yes)

theorem shift_iff : P = NP ↔ Shift := by
  rw [p_eq_np_iff_ttg]
  exact ⟨Transport.neg,fun h => by simpa only [Bool.not_not] using Transport.neg h⟩

def Reports : Prop := ∃ g : Grammar, ∀ n (F : Circuit n),
  sectionAt (read g) F = returned F.eval (act (sectionAt (read g) F))

theorem reports_iff : P = NP ↔ Reports := by
  rw [p_eq_np_iff_X]
  apply exists_congr
  intro g
  rw [fixed_iff,sections]
  exact forall_congr' fun _ => forall_congr' fun F => (semantic_unique F.eval _).2.symm

def Vanishes : Prop := ∃ g : Grammar, ∀ n (F : Circuit n),
  Truth (residual F.eval (sectionAt (read g) F)) Tense.empty = false

theorem residual_iff : P = NP ↔ Vanishes := by
  rw [p_eq_np_iff_X]
  apply exists_congr
  intro g
  rw [fixed_iff,sections]
  exact forall_congr' fun _ => forall_congr' fun F => (Boolean.residual_iff F.eval _).symm

def Disagrees (r s : Query → Bool) (k : ℕ) :=
  ∃ q : Query, (Tense.holes q.u).card = k ∧ r q ≠ s q

def rho (r s : Query → Bool) : ℚ :=
  if h : ∃ k, Disagrees r s k then 1 / (2:ℚ)^(Nat.find h) else 0

theorem rho_zero (r s : Query → Bool) : rho r s = 0 ↔ r = s := by
  unfold rho
  split
  next h =>
    obtain ⟨k,q,_,ne⟩ := h
    exact iff_of_false (by positivity) (fun e => ne (congrFun e q))
  next h =>
    exact iff_of_true rfl (funext fun q => by
      by_contra ne
      exact h ⟨_,q,rfl,ne⟩)

theorem metric_iff : P = NP ↔ ∃ g : Grammar, rho (read g) (S (read g)) = 0 := by
  simp only [rho_zero]
  exact p_eq_np_iff_X

theorem chain :
    (P = NP ↔ Poly Query.encode Query.yes) ∧ (P = NP ↔ Shift) ∧
    (P = NP ↔ Direct) ∧ (P = NP ↔ X) ∧ (P = NP ↔ Reports) ∧
    (P = NP ↔ Vanishes) ∧ (P = NP ↔ ∃ g : Grammar, rho (read g) (S (read g)) = 0) :=
  ⟨p_eq_np_iff_ttg,shift_iff,p_eq_np_iff_X.trans direct_iff.symm,p_eq_np_iff_X,
    reports_iff,residual_iff,metric_iff⟩

end TTG
