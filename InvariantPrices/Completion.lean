module

public import InvariantPrices.Elimination

@[expose] public section

/-! A maximal consistent family decides all rational tests. The proof below
works with actual real infima and arbitrary object and symmetry types. -/
noncomputable section
namespace Prices
open scoped Classical

variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable {R S : Rel A} {a b : A} {q : ℝ}

/-- Every nonempty chain of safe transition systems has its union as an upper bound.
Each composition already occurs in one member of the chain. -/
theorem maximal_system (l : Rules G R) (h : Safe R) :
    ∃ S : Rel A, R ≤ S ∧ Rules G S ∧ Safe S ∧
       ∀ T : Rel A, Rules G T → Safe T → S ≤ T → T ≤ S := by
  let K := {S : Rel A | Rules G S ∧ Safe S}
  have chains : ∀ c ⊆ K, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ K, ∀ z ∈ c, z ≤ ub := by
    intro c sub line y hy
    let U : Rel A := fun a b q => ∃ S ∈ c, S a b q
    have into : ∀ z ∈ c, z ≤ U :=
      fun z hz a b q v => ⟨z,hz,v⟩
    have ul : Rules G U := by
      constructor
      · rintro a b d p q ⟨v,hv,r⟩ ⟨w,hw,s⟩
        have both : v ≤ w ∨ w ≤ v := by
          by_cases e : v = w
          · exact .inl e.le
          · exact line hv hw e
        rcases both with e|e
        · exact ⟨w,hw,(sub hw).1.trans (e _ _ _ r) s⟩
        · exact ⟨v,hv,(sub hv).1.trans r (e _ _ _ s)⟩
      · rintro a b p ⟨v,hv,r⟩ d
        exact ⟨v,hv,(sub hv).1.frame r d⟩
      · rintro a b p ⟨v,hv,r⟩ g
        exact ⟨v,hv,(sub hv).1.act r g⟩
      · intro a
        obtain ⟨p,r⟩ := (sub hy).1.build a
        exact ⟨p,y,hy,r⟩
      · exact fun a => ⟨y,hy,(sub hy).1.erase a⟩
    have good : Safe U := by
      rintro p ⟨v,hv,r⟩
      exact (sub hv).2 r
    exact ⟨U,⟨ul,good⟩,into⟩
  obtain ⟨S,rs,hs,maxi⟩ := zorn_le_nonempty₀ K chains R ⟨l,h⟩
  exact ⟨S,rs,hs.1,hs.2,fun _ a b => maxi ⟨a,b⟩⟩

def Decided (R : Rel A) : Prop := ∀ (a : A) (q : ℚ), R 0 a q ∨ R a 0 (-q)

theorem complete_system (lf : LF G) (l : Rules G R) (h : Safe R) :
    ∃ S : Rel A, R ≤ S ∧ Rules G S ∧ Safe S ∧ Decided S := by
  obtain ⟨S,sub,ls,gs,maxi⟩ := maximal_system l h
  refine ⟨S,sub,ls,gs,?_⟩
  intro a q
  rcases split lf ls gs 0 a q with u|v
  · exact Or.inl ((maxi _ (ls.extend 0 a q) u (Extend.contains G S 0 a q)) _ _ _
      (Extend.single G S 0 a q))
  · exact Or.inr ((maxi _ (ls.extend a 0 (-q)) v (Extend.contains G S a 0 (-q))) _ _ _
      (Extend.single G S a 0 (-q)))

def raw (R : Rel A) (a : A) : ℝ := sInf {p : ℝ | R 0 a p}

theorem Rules.floor (l : Rules G R) (h : Safe R) (a : A) :
    BddBelow {p : ℝ | R 0 a p} := by
  refine ⟨0,?_⟩
  intro p v
  simpa only [add_zero] using h (l.trans v (l.erase a))

theorem Rules.upper (l : Rules G R) (h : Safe R) (v : R 0 a q) :
    raw R a ≤ q := csInf_le (l.floor h a) v

theorem Rules.raw_zero (l : Rules G R) (h : Safe R) : raw R 0 = 0 := by
  exact le_antisymm (l.upper h (l.erase 0))
    (le_csInf (l.build 0) (fun _ r => h r))

theorem Rules.diff (l : Rules G R) (h : Safe R) (v : R a b q) :
    raw R b - raw R a ≤ q := by
  have z : raw R b - q ≤ raw R a := by
    apply le_csInf (show {p : ℝ | R 0 a p}.Nonempty from l.build a)
    intro p t
    have w := l.upper h (l.trans t v)
    linarith
  linarith

theorem Rules.raw_inv_le (l : Rules G R) (h : Safe R) (g : G) (a : A) :
    raw R (g • a) ≤ raw R a := by
  apply le_csInf (show {p : ℝ | R 0 a p}.Nonempty from l.build a)
  intro c w
  exact l.upper h (by simpa only [smul_zero] using l.act w g)

theorem Rules.raw_inv (l : Rules G R) (h : Safe R) (g : G) (a : A) :
    raw R (g • a) = raw R a := by
  apply le_antisymm (l.raw_inv_le h g a)
  simpa using l.raw_inv_le h g⁻¹ (g • a)

theorem Rules.raw_plus (l : Rules G R) (h : Safe R) (cut : Decided R) (a b : A) :
    raw R (a+b) = raw R a + raw R b := by
  have one : raw R (a+b) - raw R b ≤ raw R a := by
    apply le_csInf (show {p : ℝ | R 0 a p}.Nonempty from l.build a)
    intro c w
    simpa only [zero_add] using l.diff h (l.frame w b)
  apply le_antisymm (by linarith)
  by_contra! bad
  obtain ⟨q,u,v⟩ := exists_rat_btwn (show raw R (a+b) - raw R b < raw R a by linarith)
  rcases cut a q with left|right
  · exact (not_lt_of_ge (l.upper h left)) v
  · have w := l.diff h (l.frame right b)
    rw [zero_add] at w
    linarith

theorem Rules.read (l : Rules G R) (h : Safe R) (cut : Decided R) : Value G R (raw R) :=
  ⟨l.raw_zero h,l.raw_plus h cut,l.raw_inv h,l.diff h⟩

/-- The two rational sides of a full consistent record recover the same real number. -/
theorem read_cuts (l : Rules G R) (h : Safe R) (cut : Decided R) (a : A) :
    IsLUB {r : ℝ | ∃ q : ℚ, r = q ∧ R a 0 (-q)} (raw R a) ∧
    IsGLB {r : ℝ | ∃ q : ℚ, r = q ∧ R 0 a q} (raw R a) := by
  have hi {q : ℚ} (v : R a 0 (-q)) : (q : ℝ) ≤ raw R a := by
    have r := l.diff h v
    rw [l.raw_zero h] at r
    linarith
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨q,rfl,w⟩
    exact hi w
  · intro z w
    by_contra! bad
    obtain ⟨q,u,v⟩ := exists_rat_btwn bad
    rcases cut a q with a1|a2
    · exact (not_lt_of_ge (l.upper h a1)) v
    · exact (not_lt_of_ge (w (show (q : ℝ) ∈ {r : ℝ | ∃ s : ℚ, r = s ∧ R a 0 (-s)}
        from ⟨q,rfl,a2⟩))) u
  · rintro _ ⟨q,rfl,w⟩
    exact l.upper h w
  · intro z w
    by_contra! bad
    obtain ⟨q,u,v⟩ := exists_rat_btwn bad
    rcases cut a q with a1|a2
    · exact (not_lt_of_ge (w (show (q : ℝ) ∈ {r : ℝ | ∃ s : ℚ, r = s ∧ R 0 a s}
        from ⟨q,rfl,a1⟩))) v
    · exact (not_lt_of_ge (hi a2)) u

/-- The price criterion with locally finite symmetries. -/
theorem price_theorem (lf : LF G) (l : Rules G R) : Safe R ↔ ∃ f : A → ℝ, Value G R f := by
  constructor
  · intro safe
    obtain ⟨S,inc,ls,h,dec⟩ := complete_system lf l safe
    exact ⟨raw S,(ls.read h dec).restrict inc⟩
  · rintro ⟨f,h⟩
    exact h.safe

/-- Exact semantics of testing a new inequality before admitting it. -/
theorem extend_iff (lf : LF G) (l : Rules G R) (a b : A) (q : ℝ) :
    Safe (Extend G R a b q) ↔ ∃ f : A → ℝ, Value G R f ∧ f b - f a ≤ q := by
  rw [price_theorem lf (l.extend a b q)]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,h.restrict (Extend.contains G R a b q), h.pay (Extend.single G R a b q)⟩
  · rintro ⟨f,h,v⟩
    exact ⟨f,h.extend v⟩
end Prices
