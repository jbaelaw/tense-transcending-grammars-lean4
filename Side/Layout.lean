import Side.Panels
import Side.TestNet
import EtaVoyage.UniversalSatObservation

noncomputable section
set_option autoImplicit false
open scoped Classical
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation Note
namespace Side.Experiment
variable {k p t m : ℕ} {a : Fin m → ℕ}

def span (h p t : ℕ) := h + 2*(p*t+1) + 3

def port (h : ℕ) (x : Fin (p*t)) : Fin (span h p t) :=
  ⟨h+4+2*x.val,by unfold span;omega⟩

def panels (h p t : ℕ) (ht : 0 < t) : Panels p (span h p t) where
  row i := Finset.univ.filter fun r =>
      h+3+2*(t*i.val) ≤ r.val ∧ r.val < h+3+2*(t*i.val + t)
  live i := by
    have hle : t*i.val+t ≤ p*t := by
      rw [← Nat.mul_succ, Nat.mul_comm p]
      exact Nat.mul_le_mul_left _ i.isLt
    exact ⟨⟨h+3+2*(t*i.val),by unfold span; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,by dsimp;omega⟩⟩
  separate i j x bi bj := by
    simp only [Finset.mem_filter] at bi bj
    rcases lt_trichotomy i.val j.val with e|e|e
    · have r := Nat.mul_le_mul_left t e
      rw [Nat.mul_succ] at r
      omega
    · exact Fin.ext e
    · have r := Nat.mul_le_mul_left t e
      rw [Nat.mul_succ] at r
      omega
  convex i x y z hx hz l r := by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx hz ⊢
    omega

theorem port_mem (h : ℕ) (ht : 0 < t) (i : Fin p) (j : Fin t) :
    port h (index i j) ∈ (panels h p t ht).row i := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change h + 3 + 2*(t*i.val) ≤ h+4+2*(j.val+t*i.val) ∧
    h+4+2*(j.val+t*i.val) < h+3+2*(t*i.val+t)
  omega

def choose (b : Zone) (x y : Bool) : Bool :=
  decide ((b ≠ .right ∧ x = true) ∨ (b ≠ .left ∧ y = true))

@[simp] theorem idem (b : Zone) (x : Bool) : choose b x x = x := by
  cases b <;> cases x <;> decide

def cross {h : ℕ} (D : Cut k (span h p t)) (x y : Data p t) : Data p t :=
  fun i => choose (D.kind (D.tone (port h i))) (x i) (y i)

theorem distinguishes {h : ℕ} {ht : 0 < t} {D : Cut k (span h p t)}
    (split : (panels h p t ht).Split D) (x y : Label t)
    (ok : Identical (cross D (repeatRow p x) (repeatRow p y))) : x = y := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := split
  funext l
  have eq := ok i j l
  simp [cross,hi _ (port_mem h ht i l),hj _ (port_mem h ht j l), choose] at eq
  exact eq

def readAt (m : ℕ) (w : List Bool) : Input (wordSignature a) m :=
  fun i r =>
    let x := (r ⟨0, Nat.zero_lt_one⟩).val
    if i.val = 0 then x != 0 && atB w (x-1)
    else if i.val = 1 then x == 0 else x == w.length + 1

theorem read_eq (w : List Bool) : readAt (a:=a) (w.length+2) w = wordInput w := rfl

theorem mix_one (D : Cut k p) (u v : Input (wordSignature a) p) (i : Fin 3)
    (r : Fin 1 → Fin p) :
    D.mix u v i r = choose (D.kind (D.tone (r 0))) (u i r) (v i r) := by
  simp [Cut.mix,Cut.Lft,Cut.Rgt,choose,wordSignature,Fin.forall_fin_one]

theorem mix_id (D : Cut k p) (u : Input (wordSignature a) p) : D.mix u u = u := by
  funext i r
  exact (mix_one D u u i r).trans (idem _ _)

def bitsOf (w : List Bool) (x : Data p t) := w ++ (state (pinned x) ++ [true])

theorem length (w : List Bool) (x : Data p t) :
    (bitsOf w x).length + 2 = span w.length p t := by
  simp [bitsOf,span];omega

theorem mix_bit (w : List Bool) (D : Cut k (span w.length p t)) (x y : Data p t)
    (j : ℕ) (v : Fin (span w.length p t)) (hv : v.val = j+1) :
    choose (D.kind (D.tone v)) (atB (bitsOf w x) j) (atB (bitsOf w y) j) =
      atB (bitsOf w (cross D x y)) j := by
  by_cases hw : j < w.length
  · simp [atB,bitsOf,List.getElem?_append_left hw]
  let r := j - w.length
  have rj : j = w.length+r := by dsimp [r];omega
  have next (z : Data p t) : atB (bitsOf w z) j = atB (state (pinned z) ++ [true]) r := by
    simp [bitsOf,atB,List.getElem?_append_right (Nat.le_of_not_lt hw),r]
  rw [next,next,next]
  by_cases endR : 2*(p*t+1) ≤ r
  · have tail (z : Data p t) : atB (state (pinned z) ++ [true]) r =
        atB [true] (r - 2*(p*t+1)) := by
       simp [atB,List.getElem?_append_right (show (state (pinned z)).length ≤ r by simpa using endR)]
    rw [tail,tail,tail,idem]
  have first (z : Data p t) : atB (state (pinned z) ++ [true]) r = atB (state (pinned z)) r :=
    by simp [atB,List.getElem?_append_left (show r < (state (pinned z)).length by simp;omega)]
  rw [first,first,first]
  let i : Fin (p*t+1) := ⟨r/2,by omega⟩
  have vi : i.val = r/2 := rfl
  by_cases par : r = 2*i.val
  · rw [par,flag,flag,flag]
    simp [pinned,EtaVoyage.Tense.complete]
  have odd : r = 2*i.val+1 := by omega
  rw [odd,value_bit,value_bit,value_bit]
  simp only [pinned,EtaVoyage.Tense.complete,Option.getD_some]
  cases ei : i using Fin.cases with
  | zero => exact idem _ _
  | succ i =>
    have e : v = port w.length i := by
      apply Fin.ext
      have iu : r/2 = i.val+1 := congrArg Fin.val ei
      change v.val = w.length+4+2*i.val
      omega
    rw [e]
    rfl

theorem mix_word (w : List Bool) (D : Cut k (span w.length p t)) (x y : Data p t) :
    D.mix (readAt (a:=a) _ (bitsOf w x)) (readAt _ (bitsOf w y)) =
      readAt _ (bitsOf w (cross D x y)) := by
  funext i r
  refine (mix_one D (readAt (a:=a) _ (bitsOf w x)) (readAt _ (bitsOf w y)) i r).trans ?_
  change Fin 1 → Fin (span w.length p t) at r
  dsimp only [readAt]
  by_cases h : i.val = 0
  · simp only [h,↓reduceIte]
    have jump (v : Fin (span w.length p t)) :
        choose (D.kind (D.tone v))
          ((v.val != 0) && atB (bitsOf w x) (v.val-1))
          ((v.val != 0) && atB (bitsOf w y) (v.val-1)) =
          ((v.val != 0) && atB (bitsOf w (cross D x y)) (v.val-1)) := by
      by_cases z : v.val = 0
      · simp [z]
      · have nz : (v.val != 0) = true := by simp [z]
        simp only [nz,Bool.true_and]
        exact mix_bit w D x y _ _ (by omega)
    exact jump (r 0)
  · have e (z : Data p t) : (bitsOf w z).length + 1 = span w.length p t - 1 := by
      have := length w z;omega
    simp only [h,↓reduceIte,e,idem]

end Side.Experiment
