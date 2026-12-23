import Side.Cut

/-! A direct two-sided formula bound. Arbitrary quantification is handled
    by splitting the possible positions into finitely many intervals. -/
set_option autoImplicit false
open EtaVoyage.Observation
open scoped Classical
noncomputable section
namespace Side

structure View (L : Signature) (m : ℕ) where
  inp : Input L m
  recs : Bool → Records L m

variable {L : Signature} {k m n : ℕ}

def Cut.splice (D : Cut k m) (u v : View L m) : View L m where
  inp := D.mix u.inp v.inp
  recs i := D.join (u.recs i) (v.recs i)

abbrev Test (L : Signature) (n : ℕ) :=
  ∀ m, View L m → (Fin n → Fin m) → Prop

def Bounded (k : ℕ) (R : Test L n) : Prop :=
  ∃ b : ℕ, ∀ {m : ℕ} {X Y : Type} (D : Cut k m) (p : X → View L m) (q : Y → View L m)
    (c : Fin n → Fin k) (e : D.Env c X Y),
    Rows b (fun x y => R m (D.splice (p x) (q y)) (e.val x y))

namespace Bounded
variable {R S : Test L n}

theorem const (k : ℕ) (z : Prop) :
    Bounded k (L:=L) (n:=n) (fun _ _ _ => z) :=
  ⟨2,fun _ _ _ _ _ => Rows.left (fun _ => z)⟩

theorem change (h : Bounded k R) (eq : ∀ m v x, S m v x ↔ R m v x) : Bounded k S := by
  obtain ⟨b,f⟩ := h
  exact ⟨b,fun D p q c e => (f D p q c e).cong (fun _ _ => eq _ _ _)⟩

theorem neg (h : Bounded k R) : Bounded k (fun m v x => ¬ R m v x) := by
  obtain ⟨b,f⟩ := h
  exact ⟨b,fun D p q c e => (f D p q c e).unary Not⟩

theorem combine (h : Bounded k R) (g : Bounded k S) (f : Prop → Prop → Prop) :
    Bounded k (fun m v x => f (R m v x) (S m v x)) := by
  obtain ⟨a,u⟩ := h
  obtain ⟨b,v⟩ := g
  exact ⟨a*b,fun D p q c e => (u D p q c e).binary (v D p q c e) f⟩

theorem existsOne {R : Test L (n+1)} (h : Bounded k R) :
    Bounded k (n:=n) (fun m v x => ∃ j, R m v (Fin.cases j x)) := by
  obtain ⟨b,f⟩ := h
  refine ⟨(2^b+b)^k,?_⟩
  intro m X Y D p q c e
  exact Cut.existsRows e (fun x y => R m (D.splice (p x) (q y))) b
    (fun a h => f D (fun x => p x.1) q _ (e.moreL a h))
    (fun a h => f D p (fun y => q y.1) _ (e.moreR a h))

theorem forallOne {R : Test L (n+1)} (h : Bounded k R) :
    Bounded k (n:=n) (fun m v x => ∀ j, R m v (Fin.cases j x)) :=
  h.neg.existsOne.neg.change (by simp)

theorem close (h : Bounded k R) :
    Bounded k (n:=0) (fun m v _ => ∀ x, R m v x) := by
  induction n with
  | zero =>
    apply h.change
    intro m v x
    exact ⟨fun f => f x,fun p y => (Subsingleton.elim x y) ▸ p⟩
  | succ n ih =>
    apply (ih h.forallOne).change
    intro m v x
    refine ⟨fun h _ _ => h _,fun h y => ?_⟩
    have eq : Fin.cases (motive:=fun _ : Fin (n+1) => Fin m) (y 0) (fun j => y j.succ) = y := by
      funext j; cases j using Fin.cases <;> rfl
    exact eq ▸ h (fun j => y j.succ) (y 0)

theorem every {I : Type} [Fintype I] (r : I → Test L n) (h : ∀ i, Bounded k (r i)) :
    Bounded k (fun m v x => ∀ i, r i m v x) := by
  unfold Bounded at h
  choose b h using h
  refine ⟨∏ i, b i,?_⟩
  intro m X Y D p q c e
  exact Rows.finite (fun i x y => r i m (D.splice (p x) (q y)) (e.val x y))
    b (fun i => h i D p q c e)

theorem input (k : ℕ) (i : Fin L.inputCount) (v : Fin (L.inputArity i) → Fin n) :
    Bounded k (L:=L) (n:=n) (fun _ u x => u.inp i (x ∘ v) = true) := by
  refine ⟨4,?_⟩
  intro m X Y D p q c e
  exact (Cut.atom (e.sub v) (fun x t => (p x).inp i t = true) (fun y t => (q y).inp i t = true)).cong
    (fun _ _ => decide_eq_true_iff)

theorem record (k : ℕ) (d : Bool) (i : Fin L.recordCount) (v : Fin (L.recordArity i) → Fin n) :
    Bounded k (L:=L) (n:=n) (fun _ u x => (⟨i,x ∘ v⟩ : Address L _) ∈ u.recs d) := by
  refine ⟨4,?_⟩
  intro m X Y D p q c e
  exact (Cut.atom (e.sub v) (fun x t => (⟨i,t⟩ : Address L _) ∈ (p x).recs d)
    (fun y t => (⟨i,t⟩ : Address L _) ∈ (q y).recs d)).cong (fun _ _ => D.mem _ _ _)

theorem equal (k : ℕ) (i j : Fin n) :
    Bounded k (L:=L) (n:=n) (fun _ _ x => x i = x j) := by
  refine ⟨2,?_⟩
  intro m X Y D p q c e
  apply Cut.order e i j Eq
  intro a b a' b' u v neq
  exact iff_of_false (fun h => neq (congrArg _ h))
    (fun h => neq (u.trans ((congrArg D.tone h).trans v.symm)))

theorem less (k : ℕ) (i j : Fin n) :
    Bounded k (L:=L) (n:=n) (fun _ _ x => x i < x j) := by
  refine ⟨2,?_⟩
  intro m X Y D p q c e
  apply Cut.order e i j (· < ·)
  intro a b a' b' u v neq
  constructor
  · intro h
    exact lt_of_not_ge (fun h' => (lt_of_le_of_ne (D.mono h.le) neq).not_ge
      (v.le.trans ((D.mono h').trans u.ge)))
  · intro h
    exact lt_of_not_ge (fun h' => (lt_of_le_of_ne (u.le.trans ((D.mono h.le).trans v.ge)) neq).not_ge
      (D.mono h'))

theorem holds (k : ℕ) (d : Bool) {r : Bool} (f : Formula L r n) :
    Bounded k (L:=L) (n:=n) (fun _ u x => f.Holds u.inp (u.recs d) x) := by
  induction f with
  | truth => exact const k True
  | falsity => exact const k False
  | equal x y => exact equal k x y
  | unequal x y => exact (equal k x y).neg
  | less x y => exact less k x y
  | notLess x y => exact (less k x y).neg
  | input i args => exact input k i args
  | notInput i args => exact (input k i args).neg.change (by simp [Formula.Holds])
  | record i args => exact record k d i args
  | notRecord _ i args => exact (record k d i args).neg
  | conj _ _ u v => exact u.combine v And
  | disj _ _ u v => exact u.combine v Or
  | all _ u => exact u.forallOne
  | ex _ u => exact u.existsOne

end Bounded
end Side
