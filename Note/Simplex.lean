import InvariantPrices.Joint
import InvariantPrices.Exchange
import TTG.Simultaneous
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

open scoped Prices.Exchange Classical
open Prices Prices.Exchange TTG Finset
noncomputable section
namespace Note.Simplex
variable {d : ℕ}
abbrev X (d : ℕ) := Fin d → ℕ
def e (i : Fin d) : X d := fun j => if j=i then 1 else 0
def size (x : X d) := ∑ i, (x i : ℝ)
def f (i : Fin d) (x : X d) := size x - x i
def R (d : ℕ) : Rel (X d) := fun x y c => ∀ i, f i y - f i x ≤ c
@[simp] theorem zero (i : Fin d) : f i 0 = 0 := by simp [f,size]
@[simp] theorem add (i : Fin d) (x y : X d) : f i (x+y) = f i x + f i y := by
  simp [f,size,sum_add_distrib];ring
@[simp] theorem coord (i j : Fin d) : f i (e j) = if i=j then 0 else 1 := by
  simp [f,size,e];split <;> simp
theorem nonneg (i : Fin d) (x : X d) : 0 ≤ f i x :=
  sub_nonneg.mpr (single_le_sum (f:=fun j => (x j:ℝ)) (fun _ _ => by positivity) (mem_univ i))

theorem rules (d) : Rules Single (R d) where
  trans p q i := by linarith [p i,q i]
  frame p z i := by rw [add,add];linarith [p i]
  act p _ := p
  build x := ⟨size x,fun i => by rw [zero,sub_zero,f];exact sub_le_self _ (by positivity)⟩
  erase x i := by simpa using nonneg i x

theorem vertex (i : Fin d) : Value Single (R d) (f i) :=
  ⟨zero _,add _,fun _ _ => rfl,fun p => p _⟩

theorem safe (d) [NeZero d] : Safe (R d) := (vertex (0 : Fin d)).safe
def model (d : ℕ) [NeZero d] := TTG.System.direct (rules d) trivialLF (safe d)
variable {h : X d → ℝ}
theorem linear (v : Value Single (R d) h) (x : X d) :
    h x = ∑ i, (x i:ℝ)*h (e i) := by
  have eq : ∑ i, x i • e i = x := by
    funext j
    simp [e]
  calc
    _ = h (∑ i, x i • e i) := congrArg h eq.symm
    _ = _ := by rw [v.finsum];simp only [v.scale]

theorem upper (v : Value Single (R d) h) (i : Fin d) : h (e i) ≤ 1 := by
  have p : R d 0 (e i) 1 := fun j => by rw [zero,coord];split <;> norm_num
  simpa [v.zero] using v.pay p

theorem sum [NeZero d] (v : Value Single (R d) h) : ∑ i, h (e i) = (d:ℝ)-1 := by
  let t : X d := fun _ => 1
  have eq (i) : f i t = (d:ℝ)-1 := by simp [t,f,size]
  have a := v.pay (a:=0) (b:=t) (c:=(d:ℝ)-1) (fun i => by rw [zero,eq,sub_zero])
  have b := v.pay (a:=t) (b:=0) (c:=-((d:ℝ)-1)) (fun i => by rw [zero,eq,zero_sub])
  rw [v.zero,linear v t] at a b
  simp only [t,Nat.cast_one,one_mul] at a b
  linarith

def bary (p : Fin d → ℝ) (x : X d) := ∑ i, p i * f i x

theorem mix (p : Fin d → ℝ) (pos : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) :
    Value Single (R d) (bary p) := by
  refine ⟨by simp [bary],by intros;simp [bary,mul_add,sum_add_distrib],fun _ _ => rfl,?_⟩
  intro x y c w
  rw [bary,bary,←sum_sub_distrib]
  calc
    _ ≤ ∑ i, p i * c := sum_le_sum fun i _ => by
      rw [←mul_sub];exact mul_le_mul_of_nonneg_left (w i) (pos i)
    _ = c := by rw [←Finset.sum_mul,one,one_mul]

theorem bary_e {p : Fin d → ℝ} (one : ∑ i,p i = 1) (i) : bary p (e i) = 1 - p i := by
  have r (j) : p j * f j (e i) = p j - if j=i then p j else 0 := by rw [coord];split <;> simp
  simp only [bary,r,sum_sub_distrib,one];simp

theorem hull [NeZero d] : Value Single (R d) h ↔
    ∃ p : Fin d → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i,p i) = 1 ∧ h = bary p := by
  constructor
  · intro v
    let p := fun i => 1 - h (e i)
    have pos : ∀ i, 0 ≤ p i := fun i => sub_nonneg.mpr (upper v i)
    have one : ∑ i, p i = 1 := by simp [p,sum_sub_distrib,sum v]
    refine ⟨p,pos,one,?_⟩
    funext x;rw [linear v,linear (mix p pos one)]
    simp [bary_e one,p]
  · rintro ⟨p,a,b,rfl⟩;exact mix _ a b

theorem incomparable [NeZero d] {k : X d → ℝ}
    (v : Value Single (R d) h) (w : Value Single (R d) k) (ord : h ≤ k) : h=k := by
  have all (i) : h (e i) = k (e i) := by
    exact le_antisymm (ord _) (by
      by_contra! b
      have a := sum_lt_sum (s:=univ) (f:=fun i => h (e i)) (g:=fun i => k (e i))
        (fun _ _ => ord _) ⟨i,mem_univ _,b⟩
      rw [sum v,sum w] at a;exact a.false)
  funext x;rw [linear v,linear w];simp only [all]

theorem every_output [NeZero d] (v : Value Single (R d) h) : ∃ π, (model d).η π = h := by
  have eq : (model d).H = {g | Value Single (R d) g} := TTG.System.direct_H _ _ _
  obtain ⟨π,k⟩ := (model d).below (h:=h) (by rw [eq];exact v)
  exact ⟨π,incomparable (by have a := ((model d).record π).1;rw [eq] at a;exact a) v k⟩

theorem two {t : ℝ} (pos : 0 ≤ t) (hi : t ≤ 1) :
    ∃ π, (model 2).η π (e 0) = t ∧ (model 2).η π (e 1) = 1-t := by
  let p : Fin 2 → ℝ := ![1-t,t]
  have one : ∑ i,p i = 1 := by simp [Fin.sum_univ_two,p]
  have v := mix p (fun i => by fin_cases i <;> simp [p,hi,pos]) one
  obtain ⟨π,h⟩ := every_output v
  exact ⟨π,by simp [h,bary_e one,p]⟩

theorem first_zero {G A B : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
    (M : TTG.System G B A) (x : B) (π : Visit (B × ℚ)) (ini : π.Initial {(x,0)})
    (h : B → ℝ) (v : h ∈ M.H) (z : h x = 0) : M.η π x ≤ 0 := by
  have a : TTG.Fits M.family {(x,0)} := by
    refine ⟨_,⟨h,v,rfl⟩,Set.singleton_subset_iff.mpr ?_⟩
    change h x ≤ ((0:ℚ):ℝ)
    rw [z,Rat.cast_zero]
  have b := (M.actual_run π).first ini a (Set.mem_singleton (x,(0:ℚ)))
  change M.η π x ≤ ((0:ℚ):ℝ) at b
  rwa [Rat.cast_zero] at b

theorem complementary {g : X 2 → ℝ} (v : Value Single (R 2) g)
    (i j : Fin 2) (ne : i ≠ j) (z : g (e i) ≤ 0) : g (e i) = 0 ∧ g (e j) = 1 := by
  have k := le_antisymm z (v.nonneg (rules 2) _)
  refine ⟨k,?_⟩
  have t := sum v
  norm_num [Fin.sum_univ_two] at t
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | (simp at k ⊢;linarith)

theorem first (i j : Fin 2) (ne : i ≠ j)
    (π : Visit ((X 2) × ℚ)) (ini : π.Initial {(e i,0)}) :
    (model 2).η π (e i) = 0 ∧ (model 2).η π (e j) = 1 := by
  have eq : (model 2).H = {g | Value Single (R 2) g} := TTG.System.direct_H _ _ _
  have v := ((model 2).record π).1
  rw [eq] at v
  exact complementary v i j ne (first_zero (model 2) (e i) π ini (f i)
    (by rw [eq];exact vertex i) (by simp))

theorem min_e [NeZero d] (i : Fin d) : (model d).m (e i) = 0 := by
  have eq : (model d).H = {g | Value Single (R d) g} := TTG.System.direct_H _ _ _
  obtain ⟨g,v,p⟩ := (model d).attained (e i)
  rw [eq] at v
  exact le_antisymm (by simpa using (model d).lower (h:=f i) (by rw [eq];exact vertex i) (e i))
    (p ▸ Value.nonneg v (rules d) (e i))

theorem defect : (model 2).defect (e 0) (e 1) = 1 ∧ ¬(model 2).Sim := by
  obtain ⟨g,v,p⟩ := (model 2).attained (e 0 + e 1)
  rw [model,TTG.System.direct_H] at v
  have s := sum v
  norm_num [Fin.sum_univ_two] at s
  rw [Value.plus v] at p
  have h : (model 2).defect (e 0) (e 1) = 1 := by
    rw [TTG.System.defect,min_e,min_e];linarith
  exact ⟨h,fun a => by linarith [(((model 2).sim_equiv (fun _ _ => rfl)).1.mpr a) (e 0) (e 1)]⟩

theorem three :
    (∀ i j : Fin 3, ∃ g, Value Single (R 3) g ∧ g (e i)=1 ∧ g (e j)=1) ∧
    (¬∃ g, Value Single (R 3) g ∧ ∀ i, g (e i)=1) ∧
    ∀ i j : Fin 3, i ≠ j → ¬∃ g, Value Single (R 3) g ∧ g (e i)=0 ∧ g (e j)=0 := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have h : ∀ i j : Fin 3, ∃ k, k≠i ∧ k≠j := by decide
    obtain ⟨k,a,b⟩ := h i j
    exact ⟨_,vertex k,by simp [a,b]⟩
  · rintro ⟨g,v,h⟩
    have a := sum v
    norm_num [h] at a
  · rintro i j ne ⟨g,v,p,q⟩
    have a := sum v
    norm_num [Fin.sum_univ_three] at a
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | (simp at p q;linarith [upper v 0,upper v 1,upper v 2])
end Note.Simplex
