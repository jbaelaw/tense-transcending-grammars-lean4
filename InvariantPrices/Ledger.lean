module

public import InvariantPrices.Duality

@[expose] public section

/-! Arbitrary sets of comparisons. Every failed set has a finite obstruction
which is an original conversion, not a conversion using the new comparisons. -/
noncomputable section
namespace Prices
open scoped Classical
variable {G A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]

structure Test (A : Type*) where
  src : A
  dst : A
  fee : ℝ

def Respects (f : A → ℝ) (U : Set (Test A)) :=
  ∀ w ∈ U, f w.dst - f w.src ≤ w.fee

inductive Ledger (G : Type*) [Group G] [DistribMulAction G A]
    (R : Rel A) (U : Set (Test A)) : Rel A
  | old {x y r} : R x y r → Ledger G R U x y r
  | ask (w : Test A) : w ∈ U → (g : G) → Ledger G R U (g • w.src) (g • w.dst) w.fee
  | chain {x y z r t} : Ledger G R U x y r → Ledger G R U y z t →
      Ledger G R U x z (r+t)
  | beside {x y r} : Ledger G R U x y r → (w : A) → Ledger G R U (x+w) (y+w) r

/-- A finite sum of translated tests. Multiplicities and the empty sum are allowed. -/
inductive Batch (G : Type*) [Group G] [DistribMulAction G A] (U : Set (Test A)) : Rel A
  | nil : Batch G U 0 0 0
  | single (w : Test A) : w ∈ U → (g : G) → Batch G U (g • w.src) (g • w.dst) w.fee
  | combine {x y u v r t} : Batch G U x y r → Batch G U u v t →
      Batch G U (x+u) (y+v) (r+t)

variable {R : Rel A} {U : Set (Test A)} {x y a b : A} {c q : ℝ} {f : A → ℝ}

theorem Ledger.move (l : Rules G R) (p : Ledger G R U x y c) (g : G) :
    Ledger G R U (g • x) (g • y) c := by
  induction p with
  | old u => exact .old (l.act u g)
  | ask w hw k => simpa only [mul_smul] using Ledger.ask (R:=R) w hw (g*k)
  | chain _ _ i j => exact .chain i j
  | beside _ z i => simpa only [smul_add] using Ledger.beside i (g • z)

theorem Rules.ledger (l : Rules G R) (U : Set (Test A)) : Rules G (Ledger G R U) where
  trans := .chain
  frame := .beside
  act := fun h g => h.move l g
  build x := by obtain ⟨c,h⟩ := l.build x; exact ⟨c,.old h⟩
  erase x := .old (l.erase x)

theorem Value.ledger (h : Value G R f) (u : Respects f U) :
    Value G (Ledger G R U) f := by
  refine ⟨h.zero,h.plus,h.inv,?_⟩
  intro x y c z
  induction z with
  | old t => exact h.pay t
  | ask w hw g => simpa only [h.inv] using u w hw
  | chain _ _ i j => linarith
  | beside _ _ i => rw [h.plus,h.plus]; linarith

theorem ledger_iff (lf : LF G) (l : Rules G R) (U : Set (Test A)) :
    Safe (Ledger G R U) ↔ ∃ f : A → ℝ, Value G R f ∧ Respects f U := by
  rw [price_theorem lf (l.ledger U)]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f,h.restrict (fun _ _ _ e => .old e),?_⟩
    intro w hw
    simpa using h.pay (Ledger.ask w hw (1:G))
  · rintro ⟨f,h,u⟩
    exact ⟨f,h.ledger u⟩

/-- Eliminate all new arrows at once. The two aggregate endpoints appear in
reverse order in the original relation. This uses no group finiteness. -/
theorem Ledger.eraseNew (l : Rules G R) (t : Ledger G R U x y c) :
    ∃ a b p, Batch G U a b p ∧ R (x+b) (y+a) (c-p) := by
  induction t with
  | old h => exact ⟨0,0,0,.nil,by simpa using h⟩
  | ask w h g =>
    refine ⟨_,_,_,.single w h g,?_⟩
    rw [sub_self,add_comm]
    exact l.refl _
  | @beside x y r h z ih =>
    obtain ⟨a,b,p,batch,e⟩ := ih
    refine ⟨a,b,p,batch,?_⟩
    rw [add_right_comm x,add_right_comm y]
    exact l.frame e z
  | @chain x y z r t h k ih jh =>
    obtain ⟨a,b,p,u,e⟩ := ih
    obtain ⟨d,f,q,v,g⟩ := jh
    have g' := l.frame g a
    rw [add_right_comm y,add_right_comm z] at g'
    have res := l.trans (l.frame e f) g'
    refine ⟨_,_,_,.combine u v,?_⟩
    rw [← add_assoc x,← add_assoc z,show r+t-(p+q)=r-p+(t-q) by ring]
    exact res

theorem Batch.toLedger (l : Rules G R) (b : Batch G U x y c) : Ledger G R U x y c := by
  induction b with
  | nil => exact .old (l.erase 0)
  | single t u g => exact .ask t u g
  | combine _ _ i j => exact (l.ledger U).pair i j

theorem batch_test (l : Rules G R) (U : Set (Test A)) :
    Safe (Ledger G R U) ↔
    ∀ a b p c, Batch G U a b p → R b a c → 0 ≤ p+c := by
  constructor
  · intro safe a b p c h v
    exact (l.ledger U).loop safe (.chain (h.toLedger l) (.old v))
  · intro t c w
    obtain ⟨a,b,p,v,z⟩ := w.eraseNew l
    rw [zero_add,zero_add] at z
    linarith [t a b p (c-p) v z]

theorem finite_obstruction (lf : LF G) (l : Rules G R) (U : Set (Test A)) :
    (¬ ∃ f : A → ℝ, Value G R f ∧ Respects f U) ↔
    ∃ a b p c, Batch G U a b p ∧ R b a c ∧ p+c < 0 := by
  rw [← ledger_iff lf l, batch_test l]
  push Not
  rfl

/-- The failure can always be witnessed by a finite subset of the requested tests. -/
theorem Batch.finite_support (h : Batch G U x y c) :
    ∃ V : Finset (Test A), (∀ t ∈ V, t ∈ U) ∧
      ∀ W : Set (Test A), (∀ t ∈ V, t ∈ W) → Batch G W x y c := by
  induction h with
  | nil => exact ⟨∅,by simp, fun _ _ => .nil⟩
  | single t ht g => exact ⟨{t},by simpa, fun _ h => .single t (h t (by simp)) g⟩
  | combine _ _ ih jh =>
    obtain ⟨u,hu,i⟩ := ih
    obtain ⟨v,hv,j⟩ := jh
    refine ⟨u ∪ v,?_,?_⟩
    · intro t h
      exact (Finset.mem_union.mp h).elim (hu t) (hv t)
    · intro W w
      exact .combine (i W (fun t h => w t (Finset.mem_union_left _ h)))
        (j W (fun t h => w t (Finset.mem_union_right _ h)))

theorem finite_tests (lf : LF G) (l : Rules G R) (U : Set (Test A))
    (localFits : ∀ V : Finset (Test A), (∀ t ∈ V, t ∈ U) →
      ∃ f : A → ℝ, Value G R f ∧ Respects f (V : Set (Test A))) :
    ∃ f : A → ℝ, Value G R f ∧ Respects f U := by
  by_contra no
  obtain ⟨a,b,p,c,v,z,neg⟩ := (finite_obstruction lf l U).mp no
  obtain ⟨V,sub,h⟩ := v.finite_support
  exact ((finite_obstruction lf l (V : Set (Test A))).mpr
    ⟨a,b,p,c,h _ (fun _ x => x),z,neg⟩) (localFits V sub)

theorem signedSplit (lf : LF G) (l : Rules G R) (U : Set (Test A)) (a b : A) (q : ℝ) :
    Safe (Ledger G R U) ↔ Safe (Ledger G R (insert ⟨a,b,q⟩ U)) ∨
      Safe (Ledger G R (insert ⟨b,a,-q⟩ U)) := by
  have ins (x y : A) (r : ℝ) : Safe (Ledger G R (insert ⟨x,y,r⟩ U)) ↔
      ∃ f, Value G R f ∧ Respects f U ∧ f y - f x ≤ r := by
    rw [ledger_iff lf l]
    simp [Respects,and_left_comm,and_comm]
  rw [ins,ins,ledger_iff lf l]
  constructor
  · rintro ⟨f,h,u⟩
    rcases le_total (f b - f a) q with low|up
    · exact .inl ⟨f,h,u,low⟩
    · exact .inr ⟨f,h,u,by linarith⟩
  · rintro (⟨f,h,u,_⟩|⟨f,h,u,_⟩) <;> exact ⟨f,h,u⟩

end Prices
