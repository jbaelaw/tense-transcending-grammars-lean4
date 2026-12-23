import Note.Loops

noncomputable section
open scoped Classical
open NPComplete.BoundedWhile NPComplete.RAMToTM NPComplete.CookLevin Polynomial
namespace Note

def atB (x : Word) (j : ℕ) := x[j]?.getD false
def word (n : ℕ) (f : ℕ → Bool) : Word := List.ofFn (fun i : Fin n => f i.val)
@[simp] theorem word_len (n : ℕ) (f : ℕ → Bool) : (word n f).length = n := by simp [word]
theorem word_at {n j} {f} (h : j < n) : atB (word n f) j = f j := by simp [word,atB,h]
theorem inB (x : Word) (j) (h : j < x.length) : atB x j = x[j] :=
  by simp [atB,h]
theorem outB (x : Word) (j) (h : x.length ≤ j) : atB x j = false :=
  by simp [atB,List.getElem?_eq_none h]

theorem word_ext {x y : Word} (e : x.length = y.length)
    (h : ∀ i < x.length, atB x i = atB y i) : x=y := by
  refine List.ext_getElem e ?_
  intro i hi hj
  rw [←inB x i hi,←inB y i hj]; exact h i hi

theorem etaWord (x : Word) : word x.length (atB x) = x := by
  refine word_ext (by simp) fun i hi => word_at (by simpa using hi)

structure W (A : World) (x : A.I → Word) : Prop where
  len : Calc A (fun i => (x i).length)
  at' : ∀ {D : World} (m : Map A D) (j : D.I → ℕ), Calc D j →
    Bit D (fun i => atB (x (m i)) (j i))

variable {A D : World} {x y : A.I → Word} {k : A.I → ℕ}
theorem W.atB' (h : W A x) (c : Calc A k) : Bit A (fun i => atB (x i) (k i)) :=
  h.at' (Map.id A) k c
theorem W.pull (h : W A x) (m : Map A D) : W D (fun i => x (m i)) :=
  ⟨h.len.pull m,fun f j => h.at' (m.comp f) j⟩
theorem W.congr (h : W A x) (e : ∀ i, x i=y i) : W A y := funext e ▸ h

theorem W.make (size : Calc A (fun i => (x i).length))
    (access : ∀ {D : World} (m : Map A D) (j : D.I → ℕ), Calc D j →
      (∀ i, j i < (x (m i)).length) → Bit D (fun i => atB (x (m i)) (j i))) :
    W A x := by
  refine ⟨size,?_⟩
  intro D m j hj
  let P := fun i => j i < (x (m i)).length
  apply Bit.cases (hj.lt (size.pull m))
  · let r := restrict D P
    exact access (m.comp r) _ (hj.pull r) (fun i => i.property)
  · apply (Bit.const false).congr
    intro i
    exact (outB _ _ (not_lt.mp i.property)).symm

theorem W.form {n : A.I → ℕ} {f : A.I → ℕ → Bool}
    (size : Calc A n) (access : ∀ {D : World} (m : Map A D) (j : D.I → ℕ), Calc D j →
      (∀ i, j i < n (m i)) → Bit D (fun i => f (m i) (j i))) :
    W A (fun i => word (n i) (f i)) := by
  refine make (size.congr (by simp)) ?_
  intro D m j hj lt
  simp only [word_len] at lt
  exact (access m j hj lt).congr (fun i => (word_at (lt i)).symm)

theorem W.nil : W A (fun _ => []) :=
  make (.const 0) (fun _ _ _ lt => (Bit.const false).congr (fun i => (Nat.not_lt_zero _ (lt i)).elim))

theorem W.single {b : A.I → Bool} (h : Bit A b) : W A (fun i => [b i]) := by
  apply make (.const 1)
  intro D m j hj l
  exact (h.pull m).congr fun i => by
    have e : j i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (l i))
    rw [e];rfl

theorem W.cat (u : W A x) (v : W A y) : W A (fun i => x i ++ y i) := by
  refine ⟨(u.len.add v.len).congr (by simp),?_⟩
  intro D m j hj
  have s := u.len.pull m
  apply (Bit.ite (hj.lt s) (u.at' m _ hj) (v.at' m _ (hj.sub s))).congr
  intro i
  unfold atB
  split
  next h => rw [List.getElem?_append_left h]
  next h => rw [List.getElem?_append_right (not_lt.mp h)]

theorem W.cons (u : Bool) (h : W A x) : W A (fun i => u::x i) := (W.single (.const u)).cat h
theorem W.repeatBits (v : Bool) (c : Calc A k) : W A (fun i => List.replicate (k i) v) := by
  apply make (c.congr (by simp))
  intro D m j hj l
  simp only [List.length_replicate] at l
  exact (Bit.const v).congr (fun i => by simp [atB,l i])

theorem W.drop (h : W A x) (c : Calc A k) : W A (fun i => (x i).drop (k i)) := by
  refine ⟨(h.len.sub c).congr (by simp),?_⟩
  intro D m j hj
  exact (h.at' m _ ((c.pull m).add hj)).congr (fun _ => by simp [atB])

theorem W.take (h : W A x) (c : Calc A k) : W A (fun i => (x i).take (k i)) := by
  apply make ((Calc.ite (c.le h.len) c h.len).congr (fun i => by simp [min_def]))
  intro D m j hj l
  simp only [List.length_take,lt_min_iff] at l
  exact (h.at' m _ hj).congr (fun i => by simp [atB,(l i).1])

theorem W.eq (u : W A x) (v : W A y) : Test A (fun i => x i = y i) := by
  have body : Each A (fun i => (x i).length) (fun i j => atB (x i) j = atB (y i) j) :=
    fun m _ c _ => (u.at' m _ c).eq (v.at' m _ c)
  apply ((u.len.eq v.len).and (Test.ball (P:=fun i j => atB (x i) j = atB (y i) j) u.len @body)).iff
  exact fun i => ⟨fun h => word_ext h.1 h.2,fun e => by simp [e]⟩

theorem W.ite {p : A.I → Prop} [DecidablePred p] (h : Test A p) (u : W A x) (v : W A y) :
    W A (fun i => if p i then x i else y i) := by
  refine ⟨(Calc.ite h u.len v.len).congr (by intro; split <;> rfl),?_⟩
  intro D m j hj
  exact (Bit.ite (h.pull m) (u.at' m j hj) (v.at' m j hj)).congr
    (fun i => by by_cases s : p (m i) <;> simp [s])

def input {α : Type} (e : α → Word) : World where
  I := α
  size a := (e a).length
  cap := X+1
  pos _ := by simp
  ok a σ := Same ((e a).length+1) (bitInputStore (e a)) σ
  len h := h 0 (by omega)
  keep h k := h.trans k (by simp)

theorem raw {α : Type} (e : α → Word) : W (input e) e := by
  let A := input e
  refine W.make (Calc.size (input e)) ?_
  intro D m j c lt
  apply Calc.read (c.add (.const 1)) (oneSmall (by intro;split <;> decide))
  intro i σ ok
  have s := m.ok ok
  change Same ((e (m i)).length+1) (bitInputStore (e (m i))) σ at s
  rw [s _ (Nat.add_lt_add_right (lt i) 1)]
  exact congrArg (fun b : Bool => if b then (1:ℕ) else 0) (List.getD_eq_getElem?_getD (l:=e (m i)) (i:=j i) (a:=false))

end Note
