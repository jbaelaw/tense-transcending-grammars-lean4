import Note.Net

/-! Flattening a time-indexed local rule into a topological gate list.
Each output cell gets one seed gate and two gates per alternative. -/
noncomputable section
open scoped Classical
namespace Note

def off : Gate := ⟨0,0,0⟩
def lit (b : Bool) : Gate := if b then ⟨1,0,0⟩ else off
def copy (i : ℕ) : Gate := ⟨3,i,i⟩
def inv (i : ℕ) : Gate := ⟨2,i,0⟩
def meet (i j : ℕ) : Gate := ⟨3,i,j⟩
def join (i j : ℕ) : Gate := ⟨4,i,j⟩

def safe (k : ℕ) (g : Gate) := if g.valid k then g else off

structure Plan where
  inputs : ℕ
  cols : ℕ
  steps : ℕ
  choices : ℕ
  seed : ℕ → Gate
  active : ℕ → ℕ → ℕ → Bool
  fst : ℕ → ℕ → ℕ → ℕ
  snd : ℕ → ℕ → ℕ → ℕ

namespace Plan
variable (p : Plan)
def stride := 2*p.choices + 1
def count := (p.steps+1)*p.cols*p.stride
def idx (t j s : ℕ) := (t*p.cols+j)*p.stride+s
def ptr (t j : ℕ) := p.inputs + p.idx t j (2*p.choices)

def term (t j k : ℕ) : Gate :=
  if t=0 then off else if p.active (t-1) j k then
    meet (p.ptr (t-1) (p.fst (t-1) j k)) (p.ptr (t-1) (p.snd (t-1) j k)) else off

def cell (t j s : ℕ) : Gate :=
  if s=0 then (if t=0 then p.seed j else off) else
  if s%2=1 then p.term t j (s/2) else
    join (p.inputs+p.idx t j (s-2)) (p.inputs+p.idx t j (s-1))

def raw (i : ℕ) :=
  p.cell (i / p.stride / p.cols) (i / p.stride % p.cols) (i % p.stride)
def net : Net :=
  ⟨p.inputs,p.count,fun i => safe (p.inputs+i.val) (p.raw i.val),p.ptr p.steps 0⟩

theorem idx_lt {t j s} (time : t ≤ p.steps) (hj : j < p.cols) (hs : s ≤ 2*p.choices) :
    p.idx t j s < p.count := by
  have e : t*p.cols+j < (p.steps+1)*p.cols := by
    have a := Nat.mul_le_mul_right p.cols (show t+1 ≤ p.steps+1 by omega)
    rw [Nat.succ_mul] at a;omega
  have a := Nat.mul_le_mul_right p.stride e
  rw [Nat.succ_mul] at a
  unfold idx count
  have : s < p.stride := Nat.lt_succ_of_le hs
  omega

theorem back (t j : ℕ) {k} (h : k < p.cols) (s : ℕ) :
    p.ptr t k < p.inputs + p.idx (t+1) j s := by
  unfold ptr idx
  have e := Nat.mul_le_mul_right p.stride (show t*p.cols+k+1 ≤ (t+1)*p.cols+j by rw [Nat.succ_mul];omega)
  rw [Nat.succ_mul] at e
  have : 2*p.choices < p.stride := Nat.lt_succ_self _
  omega

theorem valid (h : 0 < p.cols) : p.net.Valid := by
  refine ⟨Nat.add_lt_add_left (p.idx_lt le_rfl h le_rfl) _,?_⟩
  intro i hi
  rw [Net.at_lt _ hi]
  change (safe (p.inputs+i) (p.raw i)).valid (p.inputs+i)
  unfold safe
  split
  · assumption
  · simp [off,Gate.valid]

theorem parts {a b m : ℕ} (h : b<m) :
    (a*m+b)/m = a ∧ (a*m+b)%m = b := by
  have pos : 0 < m := by omega
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt h,zero_add,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem locate {t j s} (time : t ≤ p.steps) (hj : j < p.cols) (hs : s ≤ 2*p.choices)
    (good : (p.cell t j s).valid (p.inputs+p.idx t j s)) :
    p.net.atG (p.idx t j s) = p.cell t j s := by
  rw [Net.at_lt _ (p.idx_lt time hj hs)]
  change safe _ (p.raw _) = _
  have e : p.raw (p.idx t j s) = p.cell t j s := by
    unfold raw idx
    obtain ⟨x,y⟩ := parts (a:=t*p.cols+j) (show s < p.stride from Nat.lt_succ_of_le hs)
    obtain ⟨u,v⟩ := parts (a:=t) hj
    rw [x,y,u,v]
  rw [e,safe,ite_eq_left good]

def read (w : ℕ → Bool) (t j s : ℕ) := p.net.wire w (p.inputs+p.idx t j s)
def result (w : ℕ → Bool) (t j : ℕ) := p.read w t j (2*p.choices)

theorem read_cell (w : ℕ → Bool) {t j s} (time : t ≤ p.steps) (hj : j < p.cols)
    (hs : s ≤ 2*p.choices) {g : Gate} (eq : p.cell t j s = g)
    (good : g.valid (p.inputs+p.idx t j s)) :
    p.read w t j s = g.run (p.net.wire w g.a) (p.net.wire w g.b) := by
  have e := p.net.gate_spec w (p.idx t j s)
  rw [p.locate time hj hs (eq.symm ▸ good),eq] at e
  change p.read w t j s = _ at e
  rw [e]
  change g.run (if g.a < p.inputs+p.idx t j s then _ else _) (if g.b < p.inputs+p.idx t j s then _ else _) = _
  unfold Gate.run
  unfold Gate.valid at good
  split_ifs at good ⊢ <;> first | rfl | omega

theorem combine (w : ℕ → Bool) {t j k} (time : t ≤ p.steps) (hj : j < p.cols) (lt : k < p.choices) :
    p.read w t j (2*(k+1)) =
      (p.read w t j (2*k) || p.read w t j (2*k+1)) := by
  let u := p.inputs+p.idx t j (2*k)
  let v := p.inputs+p.idx t j (2*k+1)
  have e : p.cell t j (2*(k+1)) = join u v := by
    have a : 2*(k+1) ≠ 0 := by omega
    have b : 2*(k+1)%2 ≠ 1 := by omega
    rw [cell,ite_eq_right a,ite_eq_right b,show 2*(k+1)-2=2*k by omega,show 2*(k+1)-1=2*k+1 by omega]
  refine (p.read_cell w time hj (by omega) e ?_).trans rfl
  simp [join,Gate.valid,u,v,idx]; omega

theorem disjunction (w : ℕ → Bool) {t j} (time : t ≤ p.steps) (hj : j < p.cols) :
    p.result w t j = true ↔ p.read w t j 0 = true ∨
      ∃ k < p.choices, p.read w t j (2*k+1) = true := by
  suffices ∀ n ≤ p.choices, p.read w t j (2*n) = true ↔ p.read w t j 0 = true ∨
      ∃ k < n, p.read w t j (2*k+1) = true from this _ le_rfl
  intro n h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [p.combine w time hj h,Bool.or_eq_true,ih (by omega),Nat.exists_lt_succ_right,or_assoc]

theorem choice (w : ℕ → Bool) {t j k}
    (time : t+1 ≤ p.steps) (hj : j < p.cols) (hk : k < p.choices)
    (src : p.active t j k = true → p.fst t j k < p.cols ∧ p.snd t j k < p.cols) :
    p.read w (t+1) j (2*k+1) = true ↔
      p.active t j k = true ∧ p.result w t (p.fst t j k) = true ∧ p.result w t (p.snd t j k) = true := by
  have e : p.cell (t+1) j (2*k+1) =
      if p.active t j k then meet (p.ptr t (p.fst t j k)) (p.ptr t (p.snd t j k)) else off := by
    simp [cell,term,show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega]
  rw [p.read_cell w time hj (by omega) e]
  · split
    next h => simp only [h,meet,Gate.run, result,read,ptr];simp
    next h => simp [off,Gate.run,h]
  · split
    next h =>
      exact ⟨show 3<5 by decide,p.back t j (src h).1 _,p.back t j (src h).2 _⟩
    next => simp [off,Gate.valid]

theorem next (w : ℕ → Bool) {t j} (time : t+1 ≤ p.steps) (hj : j < p.cols)
    (src : ∀ k < p.choices, p.active t j k = true → p.fst t j k < p.cols ∧ p.snd t j k < p.cols) :
    p.result w (t+1) j = true ↔ ∃ k < p.choices, p.active t j k = true ∧
      p.result w t (p.fst t j k) = true ∧ p.result w t (p.snd t j k) = true := by
  have zero : p.read w (t+1) j 0 = false := p.read_cell w time hj (by omega)
    (g:=off) (by simp [cell]) (by simp [off,Gate.valid])
  rw [p.disjunction w time hj,zero]
  simp only [Bool.false_eq_true,false_or]
  exact exists_congr fun k => and_congr_right fun lt => p.choice w time hj lt (src k lt)

theorem init (w : ℕ → Bool) {j} (hj : j < p.cols) (good : (p.seed j).valid p.inputs) :
    p.result w 0 j =
      (p.seed j).run (p.net.wire w (p.seed j).a) (p.net.wire w (p.seed j).b) := by
  have first := p.read_cell w (Nat.zero_le _) hj (s:=0) (by omega) (g:=p.seed j) (by simp [cell])
  have valid' : (p.seed j).valid (p.inputs+p.idx 0 j 0) := by
    unfold Gate.valid at *
    split_ifs at * <;> omega
  have no (k) (h : k < p.choices) : p.read w 0 j (2*k+1) = false := by
    exact p.read_cell w (Nat.zero_le _) hj (s:=2*k+1) (by omega) (g:=off)
      (by simp [cell,term,show (2*k+1)%2=1 by omega]) (by simp [off,Gate.valid])
  apply Bool.eq_iff_iff.mpr
  rw [p.disjunction w (Nat.zero_le _) hj,first valid']
  simp only [or_iff_left_iff_imp]
  rintro ⟨k,h,a⟩
  exact (Bool.false_ne_true ((no k h).symm.trans a)).elim

end Plan
end Note
