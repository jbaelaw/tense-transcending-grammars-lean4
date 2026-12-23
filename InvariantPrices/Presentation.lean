module

public import InvariantPrices.Completion

@[expose] public section

/-! Direct sum before the quotient is allowed to commute and rebracket
only up to free conversions. The action need only preserve those operations
up to free conversion. -/
noncomputable section
namespace Prices

variable {G : Type*} [Group G] {X : Type*} [Zero X] [Add X] [MulAction G X]

def SafeAtZero (R : Rel X) : Prop := ∀ {c : ℝ}, R 0 0 c → 0 ≤ c

def Equiv0 (R : Rel X) (x y : X) := R x y 0 ∧ R y x 0

structure Presented (G : Type*) [Group G] [MulAction G X] (R : Rel X) : Prop where
  trans : ∀ {x y z u v}, R x y u → R y z v → R x z (u+v)
  frame : ∀ {x y c}, R x y c → ∀ z, R (x+z) (y+z) c
  swap : ∀ x y z, R ((x+y)+z) ((x+z)+y) 0
  unit : ∀ x, Equiv0 R (0+x) x
  build : ∀ x, ∃ c, R 0 x c
  erase : ∀ x, R x 0 0
  act : ∀ {x y c}, R x y c → ∀ g : G, R (g • x) (g • y) c
  gzero : ∀ g : G, Equiv0 R (g • (0:X)) 0
  gadd : ∀ (g : G) (x y : X), Equiv0 R (g • (x+y)) (g • x + g • y)

namespace Presented
variable {R : Rel X} (l : Presented G R) {x y z u v : X}

include l in
theorem follow (h : R x y 0) (k : R y z 0) : R x z 0 := by
  simpa only [zero_add] using l.trans h k

include l in
theorem id0 (x : X) : R x x 0 := l.follow (l.unit x).2 (l.unit x).1

include l in
theorem comm0 (x y : X) : R (x+y) (y+x) 0 :=
  l.follow (l.frame (l.unit x).2 y) (l.follow (l.swap 0 x y) (l.frame (l.unit y).1 x))

include l in
theorem assoc0 (x y z : X) : Equiv0 R ((x+y)+z) (x+(y+z)) :=
  ⟨l.follow (l.frame (l.comm0 x y) z) (l.follow (l.swap y x z) (l.comm0 (y+z) x)),
   l.follow (l.comm0 x (y+z)) (l.follow (l.swap y z x) (l.frame (l.comm0 y x) z))⟩

include l in
theorem both (h : R x y 0) (k : R u v 0) : R (x+u) (y+v) 0 :=
  l.follow (l.frame h u)
    (l.follow (l.comm0 y u) (l.follow (l.frame k y) (l.comm0 v y)))

def setoid (l : Presented G R) : Setoid X where
  r := Equiv0 R
  iseqv := {
    refl := fun x => ⟨l.id0 x,l.id0 x⟩
    symm := fun h => ⟨h.2,h.1⟩
    trans := fun h k => ⟨l.follow h.1 k.1,l.follow k.2 h.2⟩
  }

def Space (l : Presented G R) := Quotient l.setoid
def tag (x : X) : l.Space := Quotient.mk l.setoid x

theorem equal (h : Equiv0 R x y) : l.tag x = l.tag y := Quotient.sound h

theorem reps (a : l.Space) : ∃ x, l.tag x = a := Quotient.exists_rep a

instance zeroSpace : Zero l.Space := ⟨l.tag 0⟩
instance sumSpace : Add l.Space := ⟨Quotient.lift₂ (fun x y => l.tag (x+y))
  (fun _ _ _ _ h k => l.equal ⟨l.both h.1 k.1,l.both h.2 k.2⟩)⟩

theorem tag_add (x y : X) : l.tag (x+y) = l.tag x + l.tag y := rfl

instance monoid : AddCommMonoid l.Space where
  add_comm a b := by
    obtain ⟨x,rfl⟩ := l.reps a
    obtain ⟨y,rfl⟩ := l.reps b
    exact l.equal ⟨l.comm0 x y,l.comm0 y x⟩
  zero_add a := by
    obtain ⟨x,rfl⟩ := l.reps a
    exact l.equal (l.unit x)
  add_zero a := by
    obtain ⟨x,rfl⟩ := l.reps a
    exact l.equal ⟨l.follow (l.comm0 x 0) (l.unit x).1,l.follow (l.unit x).2 (l.comm0 0 x)⟩
  add_assoc a b c := by
    obtain ⟨x,rfl⟩ := l.reps a
    obtain ⟨y,rfl⟩ := l.reps b
    obtain ⟨z,rfl⟩ := l.reps c
    exact l.equal (l.assoc0 x y z)
  nsmul := nsmulRec

instance action : SMul G l.Space where
  smul g := Quotient.lift (fun x => l.tag (g • x))
    (fun _ _ h => l.equal ⟨l.act h.1 g,l.act h.2 g⟩)

theorem tag_smul (g : G) (x : X) : l.tag (g • x) = g • l.tag x := rfl

instance distrib : DistribMulAction G l.Space where
  one_smul a := by
    obtain ⟨x,rfl⟩ := l.reps a
    rw [←tag_smul,one_smul]
  mul_smul g h a := by
    obtain ⟨x,rfl⟩ := l.reps a
    rw [←tag_smul,←tag_smul,←tag_smul,mul_smul]
  smul_zero g := l.equal (l.gzero g)
  smul_add g a b := by
    obtain ⟨x,rfl⟩ := l.reps a
    obtain ⟨y,rfl⟩ := l.reps b
    exact l.equal (l.gadd g x y)

include l in
theorem transport {c : ℝ} (p : Equiv0 R x y) (t : Equiv0 R u v) (r : R x u c) :
    R y v c := by
  simpa only [zero_add, add_zero] using l.trans (l.trans p.2 r) t.1

def relation : Rel l.Space :=
  Quotient.lift₂ (fun x y => R x y)
    (fun _ _ _ _ p t => funext fun _ =>
      propext ⟨l.transport p t, l.transport ⟨p.2,p.1⟩ ⟨t.2,t.1⟩⟩)

theorem represented (x y : X) (c : ℝ) : l.relation (l.tag x) (l.tag y) c ↔ R x y c := Iff.rfl

theorem rules : Rules G l.relation := by
  constructor
  · intro a b d p q v w
    obtain ⟨x,rfl⟩ := l.reps a
    obtain ⟨y,rfl⟩ := l.reps b
    obtain ⟨z,rfl⟩ := l.reps d
    exact l.trans (x:=x) (y:=y) (z:=z) v w
  · intro a b p v d
    obtain ⟨x,rfl⟩ := l.reps a
    obtain ⟨y,rfl⟩ := l.reps b
    obtain ⟨z,rfl⟩ := l.reps d
    exact l.frame (x:=x) (y:=y) v z
  · intro a b p v g
    obtain ⟨x,rfl⟩ := l.reps a
    obtain ⟨y,rfl⟩ := l.reps b
    exact l.act (x:=x) (y:=y) v g
  · intro a
    obtain ⟨x,rfl⟩ := l.reps a
    exact l.build x
  · intro a
    obtain ⟨x,rfl⟩ := l.reps a
    exact l.erase x

theorem quotient_safe : Safe l.relation ↔ SafeAtZero R := by
  exact Iff.rfl

end Presented

variable {R : Rel X}

def Compatible (G : Type*) [Group G] [MulAction G X] (R : Rel X) (h : X → ℝ) :=
  h 0 = 0 ∧ (∀ x y, h (x+y) = h x + h y) ∧ (∀ (g : G) x, h (g • x) = h x) ∧
  ∀ x y c, R x y c → h y - h x ≤ c

theorem presented_iff (lf : LF G) (l : Presented G R) :
    SafeAtZero R ↔ ∃ h : X → ℝ, Compatible G R h := by
  constructor
  · intro s
    obtain ⟨f,h⟩ := (price_theorem lf l.rules).mp (l.quotient_safe.mpr s)
    exact ⟨f ∘ l.tag,h.zero,fun x y => h.plus (l.tag x) (l.tag y),
      fun g x => h.inv g (l.tag x),fun x y c p => h.pay ((l.represented x y c).mpr p)⟩
  · rintro ⟨f,_,_,_,h⟩ c p
    simpa using h 0 0 c p

/-- The construction-stage height law. The grade of a generator and
the price and loss of every cut are inputs, not assumptions on the height. -/
theorem height_of_prices {S Q : Type*} (lf : LF G) (l : Presented G R) (s : SafeAtZero R)
    (stepCost : ℝ) (step : S → X) (src cut : Q → X) (size loss : Q → ℝ)
    (generate : ∀ i, R 0 (step i) (stepCost))
    (impose : ∀ i, R (src i) (cut i) (size i - loss i)) :
    ∃ f : X → ℝ, Compatible G R f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ i, f (step i) ≤ stepCost) ∧
      (∀ i, f (cut i) + loss i ≤ f (src i) + size i) := by
  obtain ⟨f,h⟩ := (presented_iff lf l).mp s
  refine ⟨f,h,?_,?_,?_⟩
  · intro x
    have u := h.2.2.2 _ _ _ (l.erase x)
    linarith [h.1]
  · intro i
    have u := h.2.2.2 _ _ _ (generate i)
    linarith [h.1]
  · intro i
    have u := h.2.2.2 _ _ _ (impose i)
    linarith

end Prices
