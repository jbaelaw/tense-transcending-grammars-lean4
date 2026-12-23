import Side.Rows
open EtaVoyage.Observation
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace Side

inductive Zone where
  | left | right | wall
  deriving DecidableEq

instance : Fintype Zone :=
  ⟨{.left,.right,.wall},by intro z; cases z <;> simp⟩

/-- A cut of an ordered word into at most k monochromatic intervals.
    A wall interval contains at most one point, available on both sides. -/
structure Cut (k m : ℕ) where
  tone : Fin m → Fin k
  mono : Monotone tone
  kind : Fin k → Zone
  single : ∀ i j, tone i = tone j → kind (tone i) = .wall → i = j

variable {k m n : ℕ} {X Y : Type} {L : Signature}
namespace Cut
variable (D : Cut k m)

def Lft {n : ℕ} (v : Fin n → Fin m) := ∀ j, D.kind (D.tone (v j)) ≠ .right
def Rgt {n : ℕ} (v : Fin n → Fin m) := ∀ j, D.kind (D.tone (v j)) ≠ .left

/-- The assignment of each variable has a fixed interval. Positions
    on either side depend on that side alone. -/
structure Env (c : Fin n → Fin k) (X Y : Type) where
  val : X → Y → Fin n → Fin m
  color : ∀ x y j, D.tone (val x y j) = c j
  left : ∀ j, D.kind (c j) ≠ .right → ∀ x y z, val x y j = val x z j
  right : ∀ j, D.kind (c j) ≠ .left → ∀ y x z, val x y j = val z y j

variable {D} {c : Fin n → Fin k}
def Env.sub {a : ℕ} (e : D.Env c X Y) (f : Fin a → Fin n) : D.Env (c ∘ f) X Y where
  val x y := e.val x y ∘ f
  color _ _ _ := e.color _ _ _
  left _ := e.left _
  right _ := e.right _

abbrev Site (D : Cut k m) (a : Fin k) := {i // D.tone i = a}

def Env.moreL (e : D.Env c X Y) (a : Fin k) (ha : D.kind a ≠ .right) :
    D.Env (Fin.cases a c) (X × D.Site a) Y where
  val x y := Fin.cases x.2.val (e.val x.1 y)
  color x y := Fin.cases x.2.property (e.color x.1 y)
  left j := by
    cases j using Fin.cases
    · exact fun _ _ _ _ => rfl
    · exact fun h x y z => e.left _ h x.1 y z
  right j := by
    cases j using Fin.cases
    · intro h y x z
      change D.kind a ≠ .left at h
      have eq : D.kind a = .wall := by cases u : D.kind a <;> simp_all
      exact D.single _ _ (x.2.property.trans z.2.property.symm)
        ((congrArg D.kind x.2.property).trans eq)
    · exact fun h y x z => e.right _ h y x.1 z.1

def Env.moreR (e : D.Env c X Y) (a : Fin k) (ha : D.kind a = .right) :
    D.Env (Fin.cases a c) X (Y × D.Site a) where
  val x y := Fin.cases y.2.val (e.val x y.1)
  color x y := Fin.cases y.2.property (e.color x y.1)
  left j := by
    cases j using Fin.cases
    · exact fun h => (h ha).elim
    · exact fun h x y z => e.left _ h x y.1 z.1
  right j := by
    cases j using Fin.cases
    · exact fun _ _ _ _ => rfl
    · exact fun h y x z => e.right _ h y.1 x z

/-- Extend a bound for open formulae by an existential quantifier. -/
theorem existsRows (e : D.Env c X Y)
    (R : X → Y → (Fin (n+1) → Fin m) → Prop) (b : ℕ)
    (hL : ∀ a (p : D.kind a ≠ .right),
      Rows b (fun (x : X × D.Site a) y => R x.1 y ((e.moreL a p).val x y)))
    (hR : ∀ a (p : D.kind a = .right),
      Rows b (fun x (y : Y × D.Site a) => R x y.1 ((e.moreR a p).val x y))) :
    Rows ((2^b+b)^k) (fun x y => ∃ i, R x y (Fin.cases i (e.val x y))) := by
  let P := fun a x y => ∃ i : D.Site a, R x y (Fin.cases i.val (e.val x y))
  have low : ∀ a, Rows (2^b+b) (P a) := by
    intro a
    by_cases h : D.kind a = .right
    · exact (hR a h).exR.weaken (Nat.le_add_left _ _)
    · exact (hL a h).exL.weaken (Nat.le_add_right _ _)
  have u := Rows.union P _ low
  rw [Fintype.card_fin] at u
  exact u.cong (fun x y => ⟨fun ⟨i,v⟩ => ⟨D.tone i,⟨i,rfl⟩,v⟩,
    fun ⟨_,i,v⟩ => ⟨i.val,v⟩⟩)

variable (D)
/-- Both sides may contribute tuples supported entirely on the wall. -/
def join (u v : Records L m) : Records L m := Finset.univ.filter (fun z =>
  D.Lft z.2 ∧ z ∈ u ∨ D.Rgt z.2 ∧ z ∈ v)

theorem mem (u v : Records L m) (z : Address L m) :
    z ∈ D.join u v ↔ (D.Lft z.2 ∧ z ∈ u ∨ D.Rgt z.2 ∧ z ∈ v) := by simp [join]

def Local (t : Records L m) := ∀ z ∈ t, D.Lft z.2 ∨ D.Rgt z.2

theorem same {t : Records L m} (h : D.Local t) : D.join t t = t := by
  ext z
  rw [D.mem]
  exact ⟨fun u => u.elim And.right And.right,fun hz =>
    (h z hz).elim (fun v => .inl ⟨v,hz⟩) (fun v => .inr ⟨v,hz⟩)⟩

theorem subset_join {u v : Records L m} (t : Records L m)
    (h : t ⊆ D.join u v) : D.join (u ∩ t) (v ∩ t) = t := by
  ext z
  simp only [D.mem,Finset.mem_inter]
  constructor
  · exact fun e => e.elim (fun a => a.2.2) (fun a => a.2.2)
  · intro hz
    exact ((D.mem ..).mp (h hz)).elim
      (fun a => .inl ⟨a.1,a.2,hz⟩) (fun a => .inr ⟨a.1,a.2,hz⟩)

def mix (p q : Input L m) : Input L m := fun i v =>
  decide ((D.Lft v ∧ p i v = true) ∨ (D.Rgt v ∧ q i v = true))

variable {D}

theorem atom (e : D.Env c X Y)
    (p : X → (Fin n → Fin m) → Prop) (q : Y → (Fin n → Fin m) → Prop) :
    Rows 4 (fun x y => D.Lft (e.val x y) ∧ p x (e.val x y) ∨
                      D.Rgt (e.val x y) ∧ q y (e.val x y)) := by
  have a := Rows.left (Y:=Y) (fun x => ∃ y, D.Lft (e.val x y) ∧ p x (e.val x y))
  have b := Rows.right (X:=X) (fun y => ∃ x, D.Rgt (e.val x y) ∧ q y (e.val x y))
  refine (a.binary b Or).cong (fun x y => ⟨fun t => t.elim
    (fun h => .inl ⟨y,h⟩) (fun h => .inr ⟨x,h⟩),?_⟩)
  rintro (⟨z,h,w⟩|⟨z,h,w⟩)
  · have eq : e.val x z = e.val x y := funext fun j =>
      e.left j (by simpa only [← e.color x z j] using h j) x z y
    exact .inl (eq ▸ (show D.Lft (e.val x z) ∧ p x (e.val x z) from ⟨h,w⟩))
  · have eq : e.val z y = e.val x y := funext fun j =>
      e.right j (by simpa only [← e.color z y j] using h j) y z x
    exact .inr (eq ▸ (show D.Rgt (e.val z y) ∧ q y (e.val z y) from ⟨h,w⟩))

theorem order (e : D.Env c X Y) (i j : Fin n) (r : Fin m → Fin m → Prop)
    (fixed : ∀ a b a' b' : Fin m, D.tone a = D.tone a' → D.tone b = D.tone b' →
      D.tone a ≠ D.tone b → (r a b ↔ r a' b')) :
    Rows 2 (fun x y => r (e.val x y i) (e.val x y j)) := by
  by_cases ht : c i = c j
  · by_cases z : D.kind (c j) = .right
    · have h : D.kind (c j) ≠ .left := by simp [z]
      refine (Rows.right (X:=X) (fun y => ∃ x, r (e.val x y i) (e.val x y j))).cong
        (fun x y => ⟨fun t => ⟨x,t⟩,?_⟩)
      rintro ⟨x',p⟩
      rwa [e.right i (ht.symm ▸ h) y x x',e.right j h y x x']
    · refine (Rows.left (Y:=Y) (fun x => ∃ y, r (e.val x y i) (e.val x y j))).cong
        (fun x y => ⟨fun t => ⟨y,t⟩,?_⟩)
      rintro ⟨y',p⟩
      rwa [e.left i (ht.symm ▸ z) x y y',e.left j z x y y']
  · refine ⟨fun _ => 0,fun x x' _ y => fixed _ _ _ _ ?_ ?_ ?_⟩ <;> simp only [e.color,ht,ne_eq,not_false_eq_true]

end Cut
end Side
