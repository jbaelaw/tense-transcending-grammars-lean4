import Note.Child

/-! Construction of the test circuits inside the original five-gate syntax. -/
set_option autoImplicit false
open Note
noncomputable section
namespace Side
inductive Term (n : ℕ) where
  | var : Fin n → Term n
  | yes
  | neg : Term n → Term n
  | both : Term n → Term n → Term n

variable {n : ℕ}
namespace Term
def sem (w : Fin n → Bool) : Term n → Bool
  | .var i => w i
  | .yes => true
  | .neg f => !(sem w f)
  | .both f g => sem w f && sem w g

def cost : Term n → ℕ
  | .var _ => 0
  | .yes => 1
  | .neg f => cost f+1
  | .both f g => cost f+cost g+1

def same (a b : Term n) : Term n :=
  .both (.neg (.both a (.neg b))) (.neg (.both (.neg a) b))

theorem same_ok (a b : Term n) (w : Fin n → Bool) :
    sem w (same a b) = true ↔ sem w a = sem w b := by
  simp only [same,sem]
  cases sem w a <;> cases sem w b <;> decide
end Term

structure Board (n : ℕ) where
  size : ℕ
  gate : ℕ → Note.Gate
  good : ∀ j, j < size → (gate j).valid (n+j)

namespace Board
def net (s : Board n) (i : ℕ) : Net := ⟨n,s.size,fun j => s.gate j.val,i⟩
def val (s : Board n) (w : Fin n → Bool) (i : ℕ) : Bool :=
  (s.net 0).wire (atB (List.ofFn w)) i

theorem prior {a b : Net} (nn : a.n = b.n) (k : ℕ)
    (same : ∀ j < k, a.atG j = b.atG j) (w : ℕ → Bool) {i : ℕ}
    (h : i < a.n + k) : a.wire w i = b.wire w i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases ip : i < a.n
    · rw [a.input_spec _ ip,b.input_spec _ (nn ▸ ip)]
    rw [Net.wire,Net.wire,← nn,same (i-a.n) (by omega)]
    simp only [ip,↓reduceIte]
    congr 1 <;> split <;> first | rfl | apply ih <;> omega

theorem gate_at (s : Board n) (o j : ℕ) (h : j < s.size) :
    (s.net o).atG j = s.gate j := by
  rw [Net.at_lt (h:=h)]
  rfl

def push (s : Board n) (g : Gate) (h : g.valid (n+s.size)) : Board n where
  size := s.size+1
  gate j := if j < s.size then s.gate j else g
  good j hj := by
    split
    · exact s.good _ ‹_›
    · have : j = s.size := by omega
      exact this.symm ▸ h

theorem keep (s : Board n) (g : Gate) (h : g.valid (n+s.size))
    (w : Fin n → Bool) (i : ℕ) (hi : i < n+s.size) :
    s.val w i = (s.push g h).val w i := by
  apply prior (a:=s.net 0) (b:=(s.push g h).net 0) rfl s.size _ _ hi
  intro j l
  rw [gate_at s _ j l,gate_at (s.push g h) _ j (by change j < s.size+1; omega)]
  simp [push,l]

theorem added (s : Board n) (g : Gate) (h : g.valid (n+s.size)) (w : Fin n → Bool) :
    (s.push g h).val w (n+s.size) =
      g.run (if g.a < n+s.size then s.val w g.a else false)
        (if g.b < n+s.size then s.val w g.b else false) := by
  let t := s.push g h
  have eq : (t.net 0).atG s.size = g := by
    rw [gate_at t _ _ (show s.size < s.size+1 by omega)]
    simp [t,push]
  have z := Net.gate_spec (t.net 0) (atB (List.ofFn w)) s.size
  rw [eq] at z
  refine z.trans ?_
  change g.run (if g.a < n+s.size then t.val w g.a else false)
    (if g.b < n+s.size then t.val w g.b else false) = _
  congr 1 <;> split <;> first | rfl | exact (s.keep g h w _ ‹_›).symm

theorem append (a : Term n) (s : Board n) :
    ∃ (t : Board n) (i : ℕ), t.size = s.size+a.cost ∧ i < n+t.size ∧
      (∀ w, t.val w i = a.sem w) ∧
      ∀ w j, j < n+s.size → s.val w j = t.val w j := by
  induction a generalizing s with
  | var i =>
    refine ⟨s,i,by simp [Term.cost],by omega,?_,fun _ _ _ => rfl⟩
    intro w
    unfold val
    rw [Net.input_spec (h:=i.isLt)]
    simp [atB,i.isLt,Term.sem]
  | yes =>
    let g : Gate := ⟨1,0,0⟩
    have h : g.valid (n+s.size) := by simp [Gate.valid,g]
    exact ⟨s.push g h,n+s.size,rfl,by simp [push],fun w => (added s g h w).trans rfl,
      keep s g h⟩
  | neg a ih =>
    obtain ⟨t,i,sz,hi,eq,prev⟩ := ih s
    let g : Gate := ⟨2,i,0⟩
    have h : g.valid (n+t.size) := by simp [Gate.valid,g,hi]
    refine ⟨t.push g h,n+t.size,by simp [push,sz,Term.cost,Nat.add_assoc],by simp [push],?_,?_⟩
    · intro w
      rw [added]
      simp [Gate.run,g,hi,eq,Term.sem]
    · exact fun w j hj => (prev w j hj).trans (t.keep g h w j (by omega))
  | both a b ih ik =>
    obtain ⟨t,i,st,hi,fa,prev⟩ := ih s
    obtain ⟨u,j,tu,hj,fb,last⟩ := ik t
    have x : i < n+u.size := by omega
    let g : Gate := ⟨3,i,j⟩
    have h : g.valid (n+u.size) := by simp [Gate.valid,g,x,hj]
    refine ⟨u.push g h,n+u.size,by simp [push,st,tu,Term.cost,Nat.add_assoc],by simp [push],?_,?_⟩
    · intro w
      rw [added]
      simp [Gate.run,g,x,hj,fb,← last w i hi,fa,Term.sem]
    · exact fun w l hl => (prev w l hl).trans ((last w l (by omega)).trans
        (u.keep g h w l (by omega)))

theorem realize (a : Term n) :
    ∃ (s : Board n) (o : ℕ), s.size = a.cost ∧ (s.net o).Valid ∧
      ∀ w : Fin n → Bool, (s.net o).value w = a.sem w := by
  let empty : Board n := ⟨0,fun _ => ⟨0,0,0⟩,by simp⟩
  obtain ⟨s,o,size,ho,ok,_⟩ := append a empty
  refine ⟨s,o,by simpa [empty] using size,⟨ho,?_⟩,?_⟩
  · intro j hj
    rw [gate_at _ _ _ hj]
    exact s.good j hj
  · intro w
    refine Eq.trans ?_ (ok w)
    apply prior (a:=s.net o) (b:=s.net 0) rfl s.size _ _ ho
    exact fun _ _ => rfl

end Board
end Side
