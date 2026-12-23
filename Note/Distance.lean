import Note.Nine
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open EtaVoyage (Tense)
open TTG.Boolean
open scoped Classical
noncomputable section
namespace Note.Distance
abbrev Rule := Word → Bool

def S (r : Rule) (x : Word) :=
  if Valid x then byStep r (Net.parse x) (state (parse x).u) else false

theorem step (r : Rule) {c : Net} (hc : c.Valid) :
    reads (S r) c = update c.value (reads r c) := by
  funext u
  have e : Net.parse (query c u) = c := congrArg Request.c (parse_exact hc u)
  unfold query at e
  rw [reads,S,query,ite_eq_left (valid_code hc u),parse_exact hc u]
  simp only [e];exact step_eq r c u

theorem fixed : S total = total := by
  funext x
  by_cases v : Valid x
  · obtain ⟨⟨c,u⟩,ok,rfl⟩ := (valid_iff _).mp v
    exact congrFun ((step total ok).trans (((exact_fixed _).mp total_good c ok).symm)) u
  · simp [S,v,clean_total x v]

theorem fast {r : Rule} (h : TTG.Poly id r) : TTG.Poly id (S r) := by
  have x := raw (id : Word → Word)
  exact (Bit.ite x.valid ((x.tail.canon x.parse.n).byStep x.parse h) (.const false)).tm

def diff (r s : Rule) (j : ℕ) := ∃ c : Net, c.Valid ∧ ∃ u : Tense c.n,
    u.holes.card = j ∧ reads r c u ≠ reads s c u

def weight (n : ℕ) : ℚ := 1/(2:ℚ)^n

def D (r s : Rule) : ℚ :=
  if h : ∃ j, diff r s j then weight (Nat.find h) else 0

theorem residual_eq (r : Rule) : rho r = D r (S r) := by
  have eq : Disagree r = diff r (S r) := by
    funext j
    apply propext
    exact exists_congr fun c => and_congr_right fun ok => by rw [step r ok]
  unfold rho D
  simp only [eq,weight]

theorem pos (n : ℕ) : 0 < weight n := by unfold weight;positivity
theorem anti : Antitone weight := by
  intro m n le
  unfold weight
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) le)

theorem nn (r s) : 0 ≤ D r s := by unfold D;split;exact (pos _).le;rfl

theorem upper {r s : Rule} {b : ℚ} (z : 0 ≤ b)
    (p : ∀ j, diff r s j → weight j ≤ b) : D r s ≤ b := by
  unfold D
  split
  next h => exact p _ (Nat.find_spec h)
  exact z

theorem lower {r s : Rule} {j} (p : diff r s j) : weight j ≤ D r s := by
  have e : ∃ k, diff r s k := ⟨_,p⟩
  rw [D,dite_eq_left e]
  exact anti (Nat.find_min' e p)

theorem zero {r s : Rule} (a : Clean r) (b : Clean s) : D r s = 0 ↔ r = s := by
  constructor
  · intro h
    funext x
    by_cases v : Valid x
    · obtain ⟨⟨c,u⟩,ok,rfl⟩ := (valid_iff _).mp v
      by_contra e
      exact (pos _).not_ge ((lower (r:=r) (s:=s) ⟨c,ok,u,rfl,e⟩).trans_eq h)
    · rw [a x v,b x v]
  · rintro rfl
    exact le_antisymm (upper le_rfl (by simp [diff])) (nn _ _)

theorem symm (r s) : D r s = D s r := by
  have e : diff r s = diff s r := by
    funext j
    exact propext (exists_congr fun c => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => ne_comm)
  unfold D;rw [e]

theorem triangle (r s t) : D r t ≤ max (D r s) (D s t) := by
  apply upper (le_max_of_le_left (nn _ _))
  rintro j ⟨c,ok,u,l,e⟩
  by_cases a : reads r c u = reads s c u
  · exact le_max_of_le_right (lower ⟨c,ok,u,l,fun b => e (a.trans b)⟩)
  · exact le_max_of_le_left (lower ⟨c,ok,u,l,a⟩)

theorem contract (r s : Rule) : D (S r) (S s) ≤ D r s / 2 := by
  apply upper (div_nonneg (nn _ _) (by norm_num))
  rintro j ⟨c,ok,u,rfl,ne⟩
  rw [step r ok,step s ok] at ne
  by_cases h : Open u
  · rw [TTG.Boolean.join _ _ h,TTG.Boolean.join _ _ h] at ne
    have someBit : ∃ b, reads r c (child u h b) ≠ reads s c (child u h b) := by
      by_contra! a
      exact ne (by rw [a,a])
    obtain ⟨b,e⟩ := someBit
    have a := lower (r:=r) (s:=s) ⟨c,ok,child u h b,rfl,e⟩
    refine (anti (fewer u h b)).trans ?_
    rw [show weight ((child u h b).holes.card + 1) = weight ((child u h b).holes.card) / 2 by
      unfold weight;rw [pow_succ,div_mul_eq_div_div]]
    exact div_le_div_of_nonneg_right a (by norm_num)
  · simp [update,h] at ne

theorem exact_distance (r : Rule) : rho r = D r total := by
  rw [residual_eq]
  have a := triangle r (S r) total
  have b := triangle r total (S r)
  have u := contract r total
  rw [fixed] at u
  rw [symm total (S r)] at b
  apply le_antisymm (b.trans (max_le le_rfl (by linarith [nn r total])))
  rcases le_max_iff.mp a with h|h
  · exact h
  · linarith [nn r (S r)]

def approx : ℕ → Rule
  | 0 => fun _ => false
  | n+1 => S (approx n)

theorem approximations (n) :
    Clean (approx n) ∧ TTG.Poly id (approx n) ∧ rho (approx n) ≤ weight n := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => rfl,(Bit.const (A:=_) false).tm,?_⟩
    rw [exact_distance]
    exact upper (pos _).le (fun _ _ => anti (Nat.zero_le _))
  | succ n ih =>
    refine ⟨fun x h => by simp [approx,S,h],fast ih.2.1,?_⟩
    rw [exact_distance,approx]
    have h := contract (approx n) total
    rw [fixed] at h
    rw [show weight (n+1) = weight n / 2 by unfold weight;rw [pow_succ,div_mul_eq_div_div]]
    exact h.trans (div_le_div_of_nonneg_right ((exact_distance _).symm.le.trans ih.2.2) (by norm_num))

def distances := {q | ∃ g : TTG.Grammar, Clean g.run ∧ rho g.run = q}

theorem grammar_approx (n : ℕ) : ∃ g : TTG.Grammar, Clean g.run ∧ g.run = approx n ∧
    rho g.run ≤ weight n := by
  obtain ⟨a,b,c⟩ := approximations n
  obtain ⟨g,h⟩ := TTG.compile b
  exact ⟨g,by rw [show g.run = approx n from funext h];exact ⟨a,rfl,c⟩⟩

theorem infimum : IsGLB distances 0 ∧ (0 ∈ distances ↔ TTG.P = TTG.NP) := by
  refine ⟨⟨?_,?_⟩,Note.nine.2.2.2.2.2.2.2.symm⟩
  · rintro _ ⟨g,_,rfl⟩
    rw [exact_distance];exact nn _ _
  · intro q h
    by_contra! bad
    obtain ⟨n,e⟩ := exists_pow_lt_of_lt_one bad (show (1:ℚ)/2 < 1 by norm_num)
    obtain ⟨g,c,_,w⟩ := grammar_approx n
    rw [div_pow,one_pow] at e
    exact e.not_ge ((h (show rho g.run ∈ distances from ⟨g,c,rfl⟩)).trans w)

end Note.Distance
