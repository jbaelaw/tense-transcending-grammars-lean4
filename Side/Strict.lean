import Side.Bound

/-! Strict inclusion of the classes of actual grammar presentations.
    A binary rule fills the initial clique up through the first 1. -/
set_option autoImplicit false
open scoped Classical
open TTG Note EtaVoyage.Observation EtaVoyage.UniversalSatObservation
noncomputable section
namespace Side.Experiment
namespace Dense

def ar : Fin 1 → ℕ := fun _ => 2
abbrev lang := wordSignature ar
local instance : NeZero lang.inputCount := ⟨by decide⟩
local instance : NeZero lang.recordCount := ⟨by decide⟩
local instance (i : Fin lang.recordCount) : NeZero (lang.recordArity i) := ⟨by change 2 ≠ 0;decide⟩
def rule : Formula lang false 2 :=
  .all (.disj (.notInput 0 (fun _ => 0)) (.conj (.notLess 0 1) (.notLess 0 2)))

def P : Program lang where
  rule _ := rule
  readout := .ex (.ex (.conj (.unequal 0 1) (.record 0 (fun j => j))))

def g : Grammar := ⟨1,by decide,ar,P⟩

variable {m : ℕ}

def starts (u : Input lang m) (z : Address lang m) :=
  ∀ j : Fin m, u 0 (fun _ => j) = false ∨ (¬ j < z.2 0) ∧ (¬ j < z.2 1)

theorem fixed (u : Input lang m) (z : Address lang m) :
    z ∈ P.leastFixedPoint u ↔ starts u z := by
  let T := Finset.univ.filter (starts u)
  have closed : P.update u T ⊆ T := by
    intro x hx
    rcases (P.mem_update_iff _ _ _).mp hx with h|h
    · exact h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  constructor
  · exact fun e => (Finset.mem_filter.mp (P.leastFixedPoint_least u T closed e)).2
  · intro s
    rw [← P.update_leastFixedPoint u]
    exact (P.mem_update_iff u _ _).mpr (.inr s)

def firstBit (u : Input lang m) (n : ℕ) :=
  (∃ j : Fin m, j.val = n+1 ∧ u 0 (fun _ => j) = true) ∧
    ∀ j : Fin m, j.val ≤ n → u 0 (fun _ => j) = false

theorem header (c : Net) (tail : List Bool) (m : ℕ) (large : c.n+1 < m) :
    firstBit (readAt (a:=ar) m (c.code ++ tail)) c.n := by
  obtain ⟨rest,eq⟩ : ∃ rest, c.code ++ tail = unary c.n ++ rest :=
    by unfold Net.code; rw [List.append_assoc]; exact ⟨_,rfl⟩
  rw [eq]
  constructor
  · refine ⟨⟨c.n+1,large⟩,rfl,?_⟩
    change (((c.n+1) != 0) && atB (unary c.n ++ rest) (c.n+1-1)) = true
    have v : c.n < (unary c.n).length := by simp
    simp [atB,List.getElem?_append_left v]
    simp [unary]
  · intro j hj
    change ((j.val != 0) && atB (unary c.n ++ rest) (j.val-1)) = false
    by_cases e : j.val = 0
    · simp [e]
    have lt : j.val-1 < (List.replicate c.n false).length := by simp;omega
    simp [atB,unary,List.append_assoc,List.getElem?_append_left lt]

theorem large_clique {n : ℕ} {u : Input lang m} (h : firstBit u n) {k : ℕ}
    (w : Width (P.leastFixedPoint u) k) : n ≤ k+1 := by
  obtain ⟨⟨j,e,_⟩,lo⟩ := h
  let S := Finset.univ.filter (fun i : Fin m => i.val ≤ n)
  have complete (x) (hx : x ∈ S) (y) (hy : y ∈ S) (_ : x ≠ y) :
      edge (P.leastFixedPoint u) x y := by
    have sx := (Finset.mem_filter.mp hx).2
    have sy := (Finset.mem_filter.mp hy).2
    let z : Address lang m := ⟨0,(Fin.cases x (fun _ => y) : Fin 2 → Fin m)⟩
    refine .inr (.inr ⟨z,(fixed ..).mpr ?_,0,1,rfl,rfl⟩)
    intro i
    by_cases hi : i.val ≤ n
    · exact .inl (lo i hi)
    · right
      change (¬ i < x) ∧ (¬ i < y)
      omega
  let embed (x : Fin n) : ↥S := ⟨⟨x.val,by omega⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,x.isLt.le⟩⟩
  have lower := Fintype.card_le_of_injective embed (fun a b eq =>
    Fin.ext (congrArg (fun i : ↥S => i.val.val) eq))
  rw [Fintype.card_fin,Fintype.card_coe] at lower
  exact lower.trans (clique w S ⟨⟨0,by omega⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Nat.zero_le _⟩⟩ complete)

theorem unbounded : ¬ TreeClass g := by
  rintro ⟨k,h⟩
  obtain ⟨d⟩ := exists_device 2 (k+2) (by decide)
  let x : Data 2 (k+2) := fun _ => false
  let w := bitsOf d.C.code x
  have valid : Note.Valid w := valid_code d.valid (pinned x)
  have big : d.C.n+1 < w.length+2 := by
    have a := d.C.code_size.2
    unfold w bitsOf
    simp only [List.length_append];omega
  have first : firstBit (wordInput (arity:=ar) w) d.C.n :=
    header d.C (state (pinned x) ++ [true]) _ big
  have le := large_clique first (h _ valid)
  change 2*(k+2)+1 ≤ k+1 at le
  omega

def mid (m a : ℕ) : Cut 2 m where
  tone i := if i.val < a then 0 else 1
  mono := by
    intro i j le
    dsimp only
    split_ifs <;> first | decide | omega
  kind j := if j = 0 then .left else .right
  single := by intro i j _ u; split at u <;> contradiction

theorem broad : WideClass g := by
  refine ⟨2,2,by omega,?_⟩
  intro t ht d x
  let h := d.C.code.length
  let a := h+3+2*t
  let M := span h 2 t
  let D := mid M a
  have l (i : Fin M) (h : i.val < a) : D.kind (D.tone i) = .left := by
    simp [D,mid,h]
  have r (i : Fin M) (h : a ≤ i.val) : D.kind (D.tone i) = .right := by
    simp [D,mid,not_lt.mpr h]
  refine ⟨D,?_,⟨0,?_⟩,1,?_⟩
  · have n := d.C.code_size.2
    have big : d.C.n+1 < M := by unfold M span h;omega
    let data := repeatRow 2 x
    let u : Input lang M := board g d.C.code data
    have first : firstBit u d.C.n := header d.C (state (pinned data) ++ [true]) _ big
    obtain ⟨j,e,hj⟩ := first.1
    intro z hz
    have p := ((fixed u z).mp hz j).resolve_left (by simp [hj])
    left
    intro b
    have bd : (z.2 b).val ≤ j.val := by
      change Fin 2 at b
      have cases2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases cases2 b with rfl|rfl
      · exact le_of_not_gt p.1
      · exact le_of_not_gt p.2
    rw [l _ (by unfold a h;omega)]
    decide
  · intro i hi
    apply l
    have up := (Finset.mem_filter.mp hi).2.2
    change i.val < h+3+2*(t*0+t) at up
    simpa [a] using up
  · intro i hi
    apply r
    have lo := (Finset.mem_filter.mp hi).2.1
    change h+3+2*(t*1) ≤ i.val at lo
    simpa [a] using lo

end Dense

theorem problem_four :
    (∀ g, TreeClass g → WideClass g) ∧
    (∃ g, WideClass g ∧ ¬ TreeClass g) ∧
    ∀ g, WideClass g → ¬ Separates g :=
  ⟨included,⟨Dense.g,Dense.broad,Dense.unbounded⟩,excluded⟩

end Side.Experiment
