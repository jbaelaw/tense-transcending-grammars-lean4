import Note.Free
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-! The four directions in the Cayley tree of the free group. A reduced
infinite word is acted on by adjoining one letter or cancelling it. -/
noncomputable section
namespace Note.Tree
open Note.Free Prices
abbrev G := FreeGroup Bool
abbrev Dir := Bool × Bool
def rev (s : Dir) : Dir := (s.1,!s.2)
@[simp] theorem flip (s) : rev (rev s) = s := by simp [rev]
def step (s : Dir) : G := if s.2 then FreeGroup.of s.1 else (FreeGroup.of s.1)⁻¹
abbrev Ray := {x : ℕ → Dir // ∀ n, x (n+1) ≠ rev (x n)}
def tail (x : Ray) : Ray := ⟨fun n => x.val (n+1),fun n => x.property (n+1)⟩
def push (s : Dir) (x : Ray) (h : x.val 0 ≠ rev s) : Ray :=
  ⟨fun n => match n with | 0 => s | n+1 => x.val n,
    fun n => by cases n with | zero => exact h | succ n => exact x.property n⟩
def move (s : Dir) (x : Ray) : Ray :=
  if h : x.val 0 = rev s then tail x else push s x h

theorem cancel (s : Dir) (x : Ray) : move (rev s) (move s x) = x := by
  by_cases h : x.val 0 = rev s
  · have n : (tail x).val 0 ≠ rev (rev s) := by rw [←h];exact x.property 0
    have m : move s x = tail x := by unfold move;exact dite_eq_left h
    rw [m,move,dite_eq_right n]
    apply Subtype.ext
    funext k
    cases k
    · exact h.symm
    · rfl
  · have m : move s x = push s x h := by unfold move;exact dite_eq_right h
    rw [m,move,dite_eq_left (show (push s x h).val 0 = rev (rev s)
      from (flip _).symm)]
    rfl

def letter (b : Bool) : Equiv.Perm Ray where
  toFun := move (b,true)
  invFun := move (b,false)
  left_inv := cancel (b,true)
  right_inv := cancel (b,false)
def act : G →* Equiv.Perm Ray := FreeGroup.lift letter
def ray : Ray := ⟨fun _ => (true,true),fun _ => by change (true,true) ≠ rev (true,true);decide⟩
def toward (g : G) := (act (g⁻¹) ray).val 0
theorem step_move (s : Dir) (x) : act (step s)⁻¹ x = move (rev s) x := by
  rcases s with ⟨i,b⟩
  cases b <;> simp only [act,step,Bool.false_eq_true,ite_false,ite_true,inv_inv,
    map_inv,FreeGroup.lift_apply_of] <;> rfl

theorem complementary (g : G) (s : Dir) : toward (g*step s) = rev s ↔ toward g ≠ s := by
  let x := act g⁻¹ ray
  unfold toward
  rw [mul_inv_rev,map_mul,Equiv.Perm.mul_apply,step_move]
  change (move (rev s) x).val 0 = rev s ↔ x.val 0 ≠ s
  by_cases h : x.val 0 = s
  · rw [move,dite_eq_left (h.trans (flip _).symm)]
    exact iff_of_false (by rw [←h];exact x.property 0) (not_not.mpr h)
  · rw [move,dite_eq_right (show x.val 0 ≠ rev (rev s) by simpa)]
    exact iff_of_true rfl h

abbrev X := G × Dir
abbrev A := Bag X
def shift (h : G) (x : X) : X := (h*x.1,x.2)
local instance translates : DistribMulAction G A where
  smul h a := a.map (shift h)
  one_smul a := by change a.map (shift 1) = _;simp [show shift 1 = id by funext x; simp [shift]]
  mul_smul g h a := by
    change a.map (shift (g*h)) = (a.map (shift h)).map (shift g)
    rw [Multiset.map_map,show shift g ∘ shift h = shift (g*h) by funext x;simp [shift,mul_assoc]]
  smul_zero _ := rfl
  smul_add g x y := Multiset.map_add _ _ _

def e (g : G) (s : Dir) : A := gen (g,s)
def star (g : G) := e g (true,true)+e g (true,false)+e g (false,true)+e g (false,false)
def rest (g : G) (s : Dir) := e g s + e g (!s.1,true) + e g (!s.1,false)
theorem split (g : G) (s : Dir) : star g = e g (rev s) + rest g s := by
  rcases s with ⟨i,j⟩
  cases i <;> cases j <;> simp only [star,rest,rev,Bool.not_true,Bool.not_false] <;> ac_rfl

@[simp] theorem shift_e (h g : G) (s : Dir) : h • e g s = e (h*g) s := rfl
@[simp] theorem shift_star (h g : G) : h • star g = star (h*g) := by simp [star,smul_add]
@[simp] theorem shift_rest (h g : G) (s) : h • rest g s = rest (h*g) s := by simp [rest,smul_add]

inductive Move : Rel A where
  | out (g s) : Move (e g s) (rest (g*step s) s) 0
  | back (g s) : Move (rest (g*step s) s) (e g s) 0
  | buy (g) : Move 0 (star g) 1
  | sell (g) : Move (star g) 0 (-1)
  | unit (g s) : Move 0 (e g s) 1
abbrev R := Generated Move

theorem rules : Rules G R := by
  apply Generated.rules (bag_build (fun i => Move.unit i.1 i.2))
  intro a b c m h
  cases m with
  | out g s => simpa [mul_assoc] using Move.out (h*g) s
  | back g s => simpa [mul_assoc] using Move.back (h*g) s
  | buy g => simpa using Move.buy (h*g)
  | sell g => simpa using Move.sell (h*g)
  | unit g s => simpa using Move.unit (h*g) s

def w (x : X) : ℝ := if toward x.1 = x.2 then 1 else 0
abbrev η := total w
theorem e_add (a b) : η (a+b) = η a + η b := total_add w _ _
theorem e_zero : η 0 = 0 := total_zero _
theorem eval (g s) : η (e g s) = if toward g = s then 1 else 0 := total_gen _ _
theorem unit (g) : η (star g) = 1 := by
  unfold star η
  simp only [total_add]
  change η (e g _) + η (e g _) + η (e g _) + η (e g _) = 1
  rw [eval,eval,eval,eval]
  generalize toward g = s
  rcases s with ⟨b,c⟩
  cases b <;> cases c <;> norm_num

theorem partition (g s) : η (e g s) = η (rest (g*step s) s) := by
  have h := unit (g*step s)
  rw [split _ s,e_add,eval] at h
  simp only [complementary] at h
  rw [eval]
  by_cases b : toward g = s <;> simp [b] at h ⊢ <;> linarith

theorem consistent : Safe R := by
  have pay : ∀ {a b c}, Move a b c → η b - η a ≤ c := by
    intro a b c m
    cases m with
    | out g s | back g s => rw [partition];simp
    | buy g | sell g => rw [unit,e_zero];norm_num
    | unit g s => rw [eval,e_zero];split <;> norm_num
  intro c h
  have d := Generated.pay η (total_zero _) (total_add _)
    (total_nonneg (fun i => by unfold w;split <;> norm_num)) pay h
  simpa using d

theorem no_invariant : ¬∃ f, Value G R f := by
  rintro ⟨f,v⟩
  have one (g) : f (star g) = 1 := by
    have a := v.pay (.step (.buy g))
    have b := v.pay (.step (.sell g))
    rw [v.zero] at a b;linarith
  have pair (s : Dir) : f (e 1 s) + f (e 1 (rev s)) = 1 := by
    have a := v.pay (.step (.out 1 s))
    have b := v.pay (.step (.back 1 s))
    have c := one (1*step s)
    rw [split _ s,v.plus] at c
    have d := v.inv (1*step s) (e 1 (rev s))
    rw [shift_e,mul_one] at d
    linarith
  have t := one 1
  simp only [star,v.plus] at t
  have p := pair (true,true)
  have q := pair (false,true)
  simp only [rev,Bool.not_true] at p q
  linarith

end Note.Tree
