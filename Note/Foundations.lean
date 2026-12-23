import TTG.BooleanOrders
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-! Section 2, including arbitrary visiting orders and the inversion test. -/
open EtaVoyage EtaVoyage.Tense
namespace Note.Foundations
open TTG.Boolean
variable {n : ℕ}

def observe {Ω S : Type*} (Z : Ω → S) (F : Ω → Bool) (a : Ω) :=
  ∃ b, Z b = Z a ∧ F b = true

theorem obs_kernel {Ω S T : Type*} (Z : Ω → S) (Y : Ω → T) :
    (∀ F, observe Z F = observe Y F) ↔ ∀ a b, Z a = Z b ↔ Y a = Y b := by
  classical
  constructor
  · intro h a b
    have e := congrFun (h (fun c => decide (c=a))) b
    simpa [observe] using e.to_iff
  · intro h f
    funext a
    exact propext (exists_congr fun b => and_congr_left fun _ => h b a)

theorem substitution {Y : Type*} (F : Bool → Y → Bool) (y : Y) :
    F (!(F false y)) y = (F false y || F true y) ∧
    (F (!(F false y)) y = true ↔ ∃ t, F t y = true) := by
  have e : F (!(F false y)) y = (F false y || F true y) := by
    cases h : F false y <;> simp [h]
  rw [e];simp

def next (r : Rule n) (u : Tense n) (i : Fin n) :=
  if u i = none then Tense.refine u i (!(r (Tense.refine u i false))) else u

theorem next_complete (r : Rule n) (w : Assignment n) (i : Fin n) :
    next r (complete w) i = complete w := by
  simp [next, complete]

theorem next_known (r : Rule n) (u : Tense n) (i : Fin n) (e : u i ≠ none) :
    next r u i = u := ite_eq_right e

theorem holes_next (r : Rule n) (u : Tense n) (i : Fin n) :
    holes (next r u i) = (holes u).erase i := by
  by_cases e : u i = none
  · rw [next, ite_eq_left e, holes_refine]
  · rw [next_known _ _ _ e, Finset.erase_eq_of_notMem (by simp [holes,e])]

theorem join_at (r : Rule n) (u : Tense n) (i : Fin n) (e : u i = none) :
    r (next r u i) = (r (Tense.refine u i false) || r (Tense.refine u i true)) := by
  rw [next, ite_eq_left e]
  exact (substitution (fun b (_ : Unit) => r (Tense.refine u i b)) ()).1

theorem truth_at (F : Formula n) (u : Tense n) (i : Fin n) (e : u i = none) :
    Truth F u = (Truth F (Tense.refine u i false) || Truth F (Tense.refine u i true)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Truth,viableBool_eq_true,Bool.or_eq_true];exact viable_split F e

theorem preserve (F : Formula n) (u : Tense n) (i : Fin n) (e : u i = none) :
    Truth F (next (Truth F) u i) = Truth F u := (join_at _ _ _ e).trans (truth_at _ _ _ e).symm

theorem uniqueness (F : Formula n) (r : Rule n)
    (endpt : ∀ w, r (complete w) = F w)
    (rec : ∀ u, Open u → ∃ i, u i=none ∧ r u = (r (Tense.refine u i false) || r (Tense.refine u i true))) :
    r = Truth F := by
  funext u
  induction k : u.holes.card using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases h : Open u
    · obtain ⟨i,e,f⟩ := rec u h
      have both (b : Bool) : r (Tense.refine u i b) = Truth F (Tense.refine u i b) := by
        refine ih _ ?_ _ rfl
        rw [holes_refine,←k]
        exact Finset.card_erase_lt_of_mem (by simp [holes,e])
      rw [f,both,both,truth_at _ _ _ e]
    · obtain ⟨w,rfl⟩ := exists_complete_of_holes_empty (Finset.not_nonempty_iff_eq_empty.mp h)
      rw [endpt,full F h];rfl

def visits (u : Tense n) (l : List (Fin n)) := l.Nodup ∧ l.toFinset = holes u
def run (r : Rule n) : Tense n → List (Fin n) → Assignment n
  | u,[] => fill u
  | u,i::t => run r (next r u i) t

theorem visits_cons (r : Rule n) (u : Tense n) (i : Fin n) (l : List (Fin n)) :
    visits u (i::l) ↔ u i=none ∧ visits (next r u i) l := by
  simp only [visits,List.nodup_cons,List.toFinset_cons,holes_next]
  constructor
  · rintro ⟨⟨fresh,nod⟩,eq⟩
    have mem : i ∈ u.holes := eq ▸ Finset.mem_insert_self i _
    exact ⟨(Finset.mem_filter.mp mem).2,nod,by rw [←eq,Finset.erase_insert (by simp [fresh])]⟩
  · rintro ⟨e,nod,eq⟩
    have mem : i ∈ u.holes := by simp [holes,e]
    refine ⟨⟨?_,nod⟩,by rw [eq,Finset.insert_erase mem]⟩
    exact fun h => Finset.notMem_erase i u.holes (eq ▸ List.mem_toFinset.mpr h)

theorem every_order (F : Formula n) (u : Tense n) {l} (ok : visits u l) :
    F (run (Truth F) u l) = Truth F u := by
  induction l generalizing u with
  | nil =>
    have e : u.holes = ∅ := by simpa [eq_comm] using ok.2
    exact (full F (Finset.not_nonempty_iff_eq_empty.mpr e)).symm
  | cons i l ih =>
    obtain ⟨e,h⟩ := (visits_cons (Truth F) _ _ _).mp ok
    exact (ih _ h).trans (preserve _ _ _ e)

theorem self_ref (H : Rule n → Formula n) (r : Rule n) :
    r = Truth (H r) ↔ ∀ u l, visits u l → r u = H r (run r u l) := by
  constructor
  · intro h u l v
    exact (congrFun h u).trans ((every_order (H r) _ v).symm.trans
      (congrArg (fun q => H r (run q u l)) h.symm))
  · intro e
    apply uniqueness
    · intro w
      exact e (complete w) [] (by simp [visits,holes,complete])
    · intro u h
      let i := first u h
      let z := next r u i
      have v : visits z z.holes.toList := ⟨Finset.nodup_toList _,Finset.toList_toFinset _⟩
      have step := e u _ ((visits_cons r u i _).mpr ⟨vacant u h,v⟩)
      exact ⟨i,vacant u h,step.trans ((e z _ v).symm.trans (join_at _ _ _ (vacant u h)))⟩

theorem binary_sym : ¬∃ d : Bool → Bool → Bool, ∀ a b, d b a = !(d a b) := by
  rintro ⟨d,h⟩
  specialize h false false
  cases d false false <;> simp_all

def parity (a : Assignment 2) : Bool := Bool.xor (a 0) (a 1)
def permute (p : Equiv.Perm (Fin n)) (a : Assignment n) := a ∘ p.symm
def action (p : Equiv.Perm (Fin n)) (F : Formula n) : Formula n := F ∘ permute p.symm
def onState (p : Equiv.Perm (Fin n)) (u : Tense n) := u ∘ p.symm

theorem xor_table (u : Tense 2) :
    Truth parity u = true ↔ u 0 = none ∨ u 1 = none ∨ u 0 ≠ u 1 := by
  rw [Truth,viableBool_eq_true,viable_iff]
  constructor
  · rintro ⟨w,h,e⟩
    by_contra! bad
    obtain ⟨b,eq⟩ := Option.ne_none_iff_exists'.mp bad.1
    have z := e 1 b (bad.2.2.symm.trans eq)
    simp [parity,z,e _ _ eq] at h
  · intro a
    have make (b : Bool) (zero : u 0 = none ∨ u 0 = some b)
        (one : u 1 = none ∨ u 1 = some (!b)) :
        ∃ w, parity w = true ∧ Extends u w := by
      refine ⟨fun i => if i=0 then b else !b,by cases b <;> decide,?_⟩
      intro i c h
      fin_cases i <;> simp_all
    cases h : u 0 with
    | none =>
      cases k : u 1 with
      | none => exact make false (.inl h) (.inl k)
      | some b => exact make (!b) (.inl h) (.inr (by simp [k]))
    | some b =>
      apply make b (.inr h)
      cases k : u 1 with
      | none => simp
      | some c => cases b <;> cases c <;> simp_all

theorem not_equivariant :
    ¬∃ E : Formula 2 → Tense 2 → Assignment 2,
      (∀ F u, viable F u → Wins F u (E F u)) ∧
      (∀ p F u, viable F u → E (action p F) (onState p u) = permute p (E F u)) := by
  rintro ⟨E,sol,sym⟩
  let p := Equiv.swap (0:Fin 2) 1
  have ok : viable parity Tense.empty := (viableBool_eq_true _ _).mp
    ((xor_table Tense.empty).mpr (.inl rfl))
  have invariant : action p parity = parity := by
    funext w
    simp [action,parity,permute,p,Bool.xor_comm]
  have eq := sym p parity Tense.empty ok
  rw [invariant,show onState p Tense.empty = Tense.empty from rfl] at eq
  have zero := congrFun eq 0
  simp [permute,p] at zero
  have a := (sol parity Tense.empty ok).1
  simp [parity,zero] at a

end Note.Foundations
