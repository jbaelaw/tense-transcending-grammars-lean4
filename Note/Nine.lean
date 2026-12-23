import Note.Selection

/-! Theorem main-equiv, §§6.1–6.3. All nine clauses use the same gate
syntax and the same input strings. Each class P, NP concerns all words. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense Assignment)
namespace Note
open TTG.Boolean

def Clean (r : Word → Bool) := ∀ x, ¬ Valid x → r x = false
def Accurate (r : Word → Bool) := ∀ c : Net, c.Valid → reads r c = Truth c.value
def FixedAt (r : Word → Bool) :=
  ∀ c : Net, c.Valid → reads r c = update c.value (reads r c)

theorem clean_total : Clean total := fun x e => by simp [total,e]
theorem total_good : Accurate total := fun _ h => funext fun u => total_exact h u

theorem clean_unique (r : Word → Bool) (h : Clean r) (ok : Accurate r) : r = total := by
  funext x
  by_cases v : Valid x
  · obtain ⟨⟨c,u⟩,a,rfl⟩ := (valid_iff x).mp v
    exact (congrFun (ok c a) u).trans (total_exact a u).symm
  · rw [h x v,clean_total x v]

theorem exact_fixed (r : Word → Bool) : Accurate r ↔ FixedAt r :=
  forall_congr' fun c => forall_congr' fun _ => (semantic_unique c.value _).1.symm

def shift (x : Word) := if Valid x then !(total x) else false

theorem minimum (c : Net) (ok : c.Valid) (u : Tense c.n) :
    IsLeast {v : ℕ | ∃ w : Assignment c.n, Tense.Extends u w ∧ v = 1 - (c.value w).toNat}
      (shift (query c u)).toNat := by
  rw [shift,query,ite_eq_left (valid_code ok u),total_exact ok]
  by_cases a : EtaVoyage.viable c.value u
  · obtain ⟨w,win,ext⟩ := (EtaVoyage.viable_iff _ _).mp a
    rw [show Truth c.value u = true from (EtaVoyage.viableBool_eq_true _ _).mpr a]
    exact ⟨⟨w,ext,by simp [win]⟩,fun _ _ => Nat.zero_le _⟩
  · have all (w) (h : Tense.Extends u w) : c.value w = false :=
      Bool.eq_false_iff.mpr (fun t => a ⟨_,t,h⟩)
    have e : Tense.Extends u (fill u) := fun i b h => by simp [fill,h]
    rw [show Truth c.value u = false from Bool.eq_false_iff.mpr
      (fun h => a ((EtaVoyage.viableBool_eq_true _ _).mp h))]
    refine ⟨⟨fill u,e,by simp [all _ e]⟩,?_⟩
    rintro _ ⟨w,h,rfl⟩
    simp [all _ h]

def Disagree (r : Word → Bool) (j : ℕ) :=
  ∃ (c : Net), c.Valid ∧ ∃ u : Tense c.n, u.holes.card = j ∧
    reads r c u ≠ update c.value (reads r c) u

def rho (r : Word → Bool) : ℚ :=
  if h : ∃ j, Disagree r j then 1 / (2:ℚ)^(Nat.find h) else 0

theorem metric (r : Word → Bool) : rho r = 0 ↔ FixedAt r := by
  unfold rho
  split
  next h =>
    obtain ⟨j,c,ok,u,_,e⟩ := h
    exact iff_of_false (by positivity) (fun f => e (congrFun (f c ok) u))
  next h =>
    exact iff_of_true rfl (fun c ok => funext fun u => by
      by_contra e
      exact h ⟨_,c,ok,u,rfl,e⟩)

/-- (2) Every word is in the machine's domain. -/
def Decide := TTG.Poly id total
/-- (3) One weak choice rule for all incomplete inputs. -/
def WeakChoice := ∃ d, TTG.Poly id d ∧ Clean d ∧ Selects d
/-- (4) The minimum endpoint cost, zero on malformed words. -/
def Shift := TTG.Poly id shift
/-- (5) Direct realization by one grammar. -/
def Direct := ∃ g : TTG.Grammar, g.run = total
/-- (6) The semantic fixed point. -/
def X := ∃ g : TTG.Grammar, Clean g.run ∧ FixedAt g.run
/-- (7) The terminal test is made on the action's own return point. -/
def Actions := ∃ g : TTG.Grammar, Clean g.run ∧
  ∀ c : Net, c.Valid → ActionLaw c.value (reads g.run c)
/-- (8) A TM0 printer and actual circuits on twice the input arity. -/
def Vanishing := ∃ g : TTG.Grammar, Clean g.run ∧ ∃ B,
  ResidualSpec g B ∧ ∀ c : Net, c.Valid → Truth (B c.code).value Tense.empty = false
/-- (9) Dyadic ultrametric zero. -/
def Zero := ∃ g : TTG.Grammar, Clean g.run ∧ rho g.run = 0

theorem choose_law (r : Word → Bool) (ok : Accurate r) :
    Clean (action r) ∧ ∀ c : Net, c.Valid → ActionLaw c.value (reads (action r) c) := by
  refine ⟨fun x bad => by simp [action,bad],fun c v => (action_iff _ _).mpr ?_⟩
  intro u _
  rw [←ok c v]
  exact action_eq _ _ v _

theorem law_weak (r : Word → Bool)
    (h : ∀ c : Net, c.Valid → ActionLaw c.value (reads r c)) : Selects r := by
  intro c ok u free yes
  rw [(action_iff _ _).mp (h c ok) u free]
  have e := congrFun (truth_fixed c.value) u
  rw [update,dite_eq_left free] at e
  exact e.symm.trans yes

theorem decide_weak (h : Decide) : WeakChoice :=
  ⟨action total,action_time h,(choose_law _ total_good).1,law_weak _ (choose_law _ total_good).2⟩

theorem weak_eq (h : WeakChoice) : TTG.P = TTG.NP := by
  obtain ⟨_,m,_,s⟩ := h
  exact weak_reduction m s

theorem decision : TTG.P = TTG.NP ↔ Decide :=
  ⟨of_equality,fun h => weak_eq (decide_weak h)⟩

theorem complement {f : Word → Bool} (p : TTG.Poly id f) :
    TTG.Poly id (fun x => if Valid x then !(f x) else false) := by
  have a := raw (id : Word → Word)
  exact (Bit.ite a.valid (a.call p).not (.const false)).tm

theorem shifted : Decide ↔ Shift := by
  refine ⟨complement,fun h => ?_⟩
  have e : (fun x => if Valid x then !(shift x) else false) = total := by
    funext x
    by_cases v : Valid x
    · simp [shift,v]
    · simp [v,clean_total x v]
  unfold Decide; exact e ▸ complement h

theorem direct : Decide ↔ Direct := by
  constructor
  · intro h
    obtain ⟨g,p⟩ := TTG.compile h
    exact ⟨g,funext p⟩
  · rintro ⟨g,e⟩; unfold Decide; exact e ▸ g.fast

theorem semantic : Direct ↔ X := by
  constructor
  · rintro ⟨g,e⟩
    exact ⟨g,by rw [e];exact clean_total,by rw [e];exact (exact_fixed _).mp total_good⟩
  · rintro ⟨g,h,e⟩
    exact ⟨g,clean_unique _ h ((exact_fixed _).mpr e)⟩

theorem actions : X ↔ Actions := by
  constructor
  · intro h
    obtain ⟨g,e⟩ := TTG.compile (action_time (direct.mpr (semantic.mpr h)))
    have eq : g.run = action total := funext e
    refine ⟨g,?_⟩
    rw [eq]
    exact choose_law _ total_good
  · rintro ⟨g,clean,p⟩
    exact semantic.mp (direct.mp (decision.mp (weak_eq ⟨_,g.fast,clean,law_weak _ p⟩)))

theorem residual : X ↔ Vanishing := by
  constructor
  · rintro ⟨g,clean,ok⟩
    obtain ⟨B,h⟩ := residual_unroll g
    exact ⟨g,clean,B,h,fun c v => (residual_characterization h c v).mpr (ok c v)⟩
  · rintro ⟨g,clean,B,h,e⟩
    exact ⟨g,clean,fun c v => (residual_characterization h c v).mp (e c v)⟩

theorem zero : X ↔ Zero := by simp only [Zero,X,metric]

theorem main_equiv : TTG.P = TTG.NP ↔ X := decision.trans (direct.trans semantic)

/-- All eight biconditionals with the exact same raw bit-string classes. -/
theorem nine :
    (TTG.P = TTG.NP ↔ Decide) ∧
    (TTG.P = TTG.NP ↔ WeakChoice) ∧
    (TTG.P = TTG.NP ↔ Shift) ∧
    (TTG.P = TTG.NP ↔ Direct) ∧
    (TTG.P = TTG.NP ↔ X) ∧
    (TTG.P = TTG.NP ↔ Actions) ∧
    (TTG.P = TTG.NP ↔ Vanishing) ∧
    (TTG.P = TTG.NP ↔ Zero) :=
  ⟨decision,⟨fun e => decide_weak (decision.mp e),weak_eq⟩,decision.trans shifted,
   decision.trans direct,main_equiv,main_equiv.trans actions,
   main_equiv.trans residual,main_equiv.trans zero⟩
end Note
