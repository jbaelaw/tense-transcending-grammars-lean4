import Note.Blocks
import TTG.Unroll

/-! Circuit compiler for the actual single-tape verifier.
Columns carry a state, symbol, sign and relative distance. -/
noncomputable section
open scoped Classical
open TTG.FO NPComplete.CookLevin
namespace Note.Gen

abbrev Lab (m : TM) := Label (State m)
abbrev Rule (m : TM) := State m × Cell × Cell
instance (m : TM) : Nonempty (State m) := ⟨(machine m).start⟩

def rank {α : Type} [Fintype α] (j : α) := (Fintype.equivFin α j).val
def unrank (α : Type) [Fintype α] [Nonempty α] (j : ℕ) :=
  (Fintype.equivFin α).symm ⟨j % Fintype.card α,Nat.mod_lt _ Fintype.card_pos⟩

theorem rank_lt {α : Type} [Fintype α] (a : α) : rank a < Fintype.card α :=
  (Fintype.equivFin α a).isLt

theorem from_rank {α : Type} [Fintype α] [Nonempty α] (a : α) :
    unrank α (rank a) = a := by
  have h : (⟨rank a % Fintype.card α,Nat.mod_lt _ Fintype.card_pos⟩ : Fin (Fintype.card α)) =
      Fintype.equivFin α a := Fin.ext (Nat.mod_eq_of_lt (rank_lt a))
  unfold unrank
  rw [h,Equiv.symm_apply_apply]

variable (m : TM)
abbrev L := Fintype.card (Lab m)
def col (i : ℕ) (l : Lab m) := i * L m + rank l
def tag (j : ℕ) := unrank (Lab m) j
def dist (j : ℕ) := j / L m

theorem col_lt {T i : ℕ} (h : i ≤ T) (l : Lab m) : col m i l < (T+1)*L m := by
  have e := Nat.mul_le_mul_right (L m) (Nat.succ_le_succ h)
  rw [Nat.succ_mul] at e
  exact (Nat.add_lt_add_left (rank_lt l) _).trans_le e

@[simp] theorem read_dist (i) (l : Lab m) : dist m (col m i l) = i := (Plan.parts (rank_lt l)).1
@[simp] theorem read_tag (i) (l : Lab m) : tag m (col m i l) = l := by
  unfold tag unrank col
  have e : (⟨(i * L m + rank l) % L m,Nat.mod_lt _ Fintype.card_pos⟩ : Fin (L m)) =
      Fintype.equivFin _ l := Fin.ext (Plan.parts (rank_lt l)).2
  rw [e,Equiv.symm_apply_apply]

def start (x : Word) (n j : ℕ) (l : Lab m) : Gate :=
  if l.1 = (machine m).start then
    if l.2.2 = true ∧ j ≠ 0 then lit (decide (l.2.1 = none))
    else if j < x.length then lit (decide (l.2.1 = some (atB x j)))
    else if j - x.length < n then
      match l.2.1 with
      | none => off
      | some true => copy (j-x.length)
      | some false => inv (j-x.length)
    else lit (decide (l.2.1 = none))
  else off

def shift (i : ℕ) (l : Lab m) (e : Rule m) := offset l.2.2 i + (machine m).move e.1 e.2.1

def enabled (T t i : ℕ) (l : Lab m) (e : Rule m) : Bool :=
  if t = T then decide (e.2.1 = some true)
  else decide ((machine m).next e.1 e.2.1 = l.1 ∧
    (if i = 0 then (machine m).write e.1 e.2.1 e.2.2 else e.2.2) = l.2.1)

def head (e : Rule m) := col m 0 (e.1,e.2.1,false)

def source (T t i : ℕ) (l : Lab m) (e : Rule m) :=
  if t=T then head m e else
  col m (shift m i l e).natAbs (e.1,e.2.2,decide (shift m i l e < 0))

def build (x : Word) (n T : ℕ) : Plan where
  inputs := n
  cols := (T+1) * L m
  steps := T+1
  choices := Fintype.card (Rule m)
  seed j := start m x n (dist m j) (tag m j)
  active t j k := enabled m T t (dist m j) (tag m j) (unrank (Rule m) k)
  fst _ _ k := head m (unrank (Rule m) k)
  snd t j k := source m T t (dist m j) (tag m j) (unrank (Rule m) k)

def generate (x : Word) (n T : ℕ) := (build m x n T).net

theorem generated_valid (x : Word) (n T : ℕ) : (generate m x n T).Valid :=
  (build m x n T).valid (Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos)

theorem lit_good (b : Bool) (n : ℕ) : (lit b).valid n := by
  cases b <;> simp [lit,off,Gate.valid]
theorem lit_val (b y z : Bool) : (lit b).run y z = b := by cases b <;> rfl

theorem good (x : Word) (n j : ℕ) (l : Lab m) : (start m x n j l).valid n := by
  unfold start
  split_ifs <;> first | apply lit_good | simp [off,Gate.valid]
  cases l.2.1 with
  | none => simp
  | some b => cases b <;> simp [inv,copy] <;> assumption

theorem enter (x w : Word) (j : ℕ) (l : Lab m) (V : ℕ → Bool)
    (input : ∀ i < w.length, V i = atB w i) :
    let g := start m x w.length j l
    g.run (V g.a) (V g.b) = true ↔
      state m (x++w) 0 = l.1 ∧ sym m (x++w) 0 (offset l.2.2 j) = l.2.1 := by
  rw [start_cell]
  change _ ↔ (machine m).start = l.1 ∧ _
  unfold start
  split
  next eq =>
    rw [and_iff_right eq.symm]
    unfold initial
    split
    · simp [lit_val,eq_comm]
    next h =>
      split
      next lt => simp [lit_val,List.getElem?_append_left lt,atB,lt,eq_comm]
      next ge =>
        rw [List.getElem?_append_right (not_lt.mp ge)]
        split
        next lt =>
          cases l.2.1 with
          | none => simp [off,Gate.run,lt]
          | some b =>
            cases b <;> simp [copy,inv,Gate.run,input _ lt,atB,lt]
        next le => simp [lit_val,List.getElem?_eq_none (not_lt.mp le),eq_comm]
  next ne => simp [off,Gate.run,Ne.symm ne]

theorem close (j : ℕ) (l : Lab m) (e : Rule m) :
    (shift m j l e).natAbs ≤ j+1 := by
  have a := (machine m).short e.1 e.2.1
  have b := Int.natAbs_add_le (offset l.2.2 j) ((machine m).move e.1 e.2.1)
  rw [offset_abs] at b
  unfold shift
  omega
end Note.Gen
