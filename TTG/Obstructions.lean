import TTG.Homology
import TTG.Second
import TTG.CanonicalReturn
import TTG.Prices

noncomputable section
open scoped Classical
open Finset
namespace TTG.Top

variable {I : Type*} {J : Finset I → Prop} {D : Finset I}

/-- No compactness hypothesis is needed inside one finite face. -/
theorem obstruction (empty : J ∅) (bad : ¬ J D) :
    ∃ B : Finset I, B ⊆ D ∧ B.Nonempty ∧ Missing J B := by
  let s := D.powerset.filter fun A => ¬ J A
  have mem (A) : A ∈ s ↔ A ⊆ D ∧ ¬ J A := by simp [s]
  obtain ⟨B,bs,h⟩ := s.exists_min_image Finset.card ⟨D,(mem D).mpr ⟨by simp,bad⟩⟩
  obtain ⟨sub,no⟩ := (mem _).mp bs
  refine ⟨B,sub,Finset.nonempty_iff_ne_empty.mpr (fun e => no (e.symm ▸ empty)),no,?_⟩
  intro A a
  by_contra n
  exact (Finset.card_lt_card a).not_ge (h _ ((mem _).mpr ⟨a.1.trans sub,n⟩))

variable [DecidableEq I]

/-- A finite product is the finite direct sum. Each summand uses its own
top degree and the restricted complex. -/
abbrev ObstructionGroup (J : Finset I → Prop) (D : Finset I) :=
  (B : ↥(D.powerset.erase ∅)) → Relative ℤ J B.val

theorem detected (down : Down J) (empty : J ∅) :
    Nontrivial (ObstructionGroup J D) ↔ ¬ J D := by
  constructor
  · intro nt ok
    have all (B : ↥(D.powerset.erase ∅)) : Subsingleton (Relative ℤ J B.val) :=
      nonmissing down _ fun m => m.1 (down (mem_powerset.mp (mem_erase.mp B.property).2) ok)
    obtain ⟨x,y,h⟩ := nt
    exact h (funext fun B => (all B).allEq _ _)
  · intro bad
    obtain ⟨B,sub,n,m⟩ := obstruction empty bad
    let i : ↥(D.powerset.erase ∅) := ⟨B,mem_erase.mpr ⟨n.ne_empty,mem_powerset.mpr sub⟩⟩
    have h : Nontrivial (Relative ℤ J i.val) := (relative_iff down ℤ).mpr m
    obtain ⟨a,b,ne⟩ := h
    refine ⟨Function.update (0 : ObstructionGroup J D) i a,
      Function.update (0 : ObstructionGroup J D) i b,fun eq => ne ?_⟩
    simpa using congrFun eq i

theorem minor_detect (down : Down J) (empty : J ∅) :
    (∃ B : Finset I, B ⊆ D ∧ B.Nonempty ∧ |(H J B).det| = 1) ↔ ¬ J D := by
  constructor
  · rintro ⟨B,sub,ne,e⟩ ok
    exact ((unit_iff down ne).mp e).1 (down sub ok)
  · intro bad
    obtain ⟨B,sub,n,m⟩ := obstruction empty bad
    exact ⟨B,sub,n,(unit_iff down n).mpr m⟩
end TTG.Top

namespace TTG.Boolean
open EtaVoyage EtaVoyage.Tense TTG.Top
variable {n : ℕ} (F : Formula n) (u : Tense n)

def joint (S : Finset (Fin n × Bool)) :=
  ∃ w, Wins F u w ∧ ∀ p ∈ S, w p.1 = p.2

theorem joint_down : Down (joint F u) :=
  fun _ _ sub ⟨w,h,v⟩ => ⟨w,h,fun p e => v p (sub e)⟩

def literals (z : Assignment n) := (holes u).image (fun i => (i,z i))

theorem all_fixed (z : Assignment n) (e : Extends u z) :
    joint F u (literals u z) ↔ F z = true := by
  constructor
  · rintro ⟨w,⟨h,s⟩,agree⟩
    have eq : w=z := by
      funext i
      cases hu : u i with
      | none => exact agree (i,z i) (mem_image.mpr ⟨i,by simp [holes,hu],rfl⟩)
      | some b => exact (s i b hu).trans (e i b hu).symm
    exact eq ▸ h
  · intro h
    refine ⟨z,⟨h,e⟩,fun p hp => ?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rfl

theorem return_error (ok : viable F u) (z : Assignment n) (e : Extends u z) :
    (Truth F u = true ∧ F z = false ↔
      Nontrivial (ObstructionGroup (joint F u) (literals u z))) ∧
    (F z = false ↔ ∃ B ⊆ literals u z, B.Nonempty ∧ |(H (joint F u) B).det| = 1) := by
  have empty : joint F u ∅ := by
    obtain ⟨w,h⟩ := ok
    exact ⟨w,h,by simp⟩
  rw [detected (joint_down _ _) empty,minor_detect (joint_down _ _) empty,all_fixed _ _ _ e]
  simp [Truth,viableBool_eq_true,ok]

end TTG.Boolean

namespace TTG.System
open TTG.Top
variable {G X A : Type*} [Group G] [AddCommMonoid A] [DistribMulAction G A]
variable (M : System G X A)

def feasible (B : Finset (Q X)) := Fits M.family B

theorem divergence_top (π : Visit (Q X)) (t : Q X) :
    M.emptyJ t ∧ ¬ M.J π t ↔ ∃ B : Finset (Q X), t ∈ B ∧ 2 ≤ B.card ∧
      (↑B : Set (Q X)) \ {t} ⊆ M.prior π t ∧
      |(Top.H M.feasible B).det| = 1 ∧ Nontrivial (Relative ℤ M.feasible B) := by
  have down : Down M.feasible :=
    fun _ _ s f => Fits.restrict f (Finset.coe_subset.mpr s)
  rw [M.divergence_bundle]
  refine exists_congr fun B => and_congr_right fun m => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  rw [unit_iff down ⟨t,m⟩,relative_iff down ℤ,and_self,←M.boundary_iff]
  exact boundary_eq.symm
end TTG.System

namespace TTG.Listing
open TTG.Top
variable (L : Listing)

def pool (b : ℕ) (B : Finset Problem) := ∃ j < b, ∀ p ∈ B, p ∈ passSet (L.grammars j)

theorem down (b : ℕ) : Down (L.pool b) :=
  fun _ _ s ⟨j,h,f⟩ => ⟨j,h,fun p a => f p (s a)⟩

theorem dissolves (B : Finset Problem) :
    ∃ b, ∀ c ≥ b, Subsingleton (Relative ℤ (L.pool c) B) := by
  obtain ⟨g,h⟩ := enlarge reject B
  obtain ⟨j,rfl⟩ := L.coversG g
  refine ⟨j+1,fun c le => nonmissing (L.down c) _ ?_⟩
  exact fun m => m.1 ⟨j,le,fun p hp => h (.inr hp)⟩

theorem uniform_obstruction :
    P ≠ NP ↔ ∀ b : ℕ, 1 ≤ b → ∃ B : Finset Problem, 1 ≤ B.card ∧ B.card ≤ b ∧
      Nontrivial (Relative ℤ (L.pool b) B) := by
  rw [ne_eq,Front.fixed,universal]
  constructor
  · intro h b hb
    push Not at h
    choose p fail using (fun i : Fin b => h (L.grammars i))
    let s := Finset.univ.image p
    have bad : ¬ L.pool b s := by
      rintro ⟨j,lt,ok⟩
      exact fail ⟨j,lt⟩ (ok _ (Finset.mem_image_of_mem p (Finset.mem_univ (⟨j,lt⟩ : Fin b))))
    obtain ⟨B,sub,n,m⟩ := obstruction (J:=L.pool b) ⟨0,hb,by simp⟩ bad
    have k : s.card ≤ b := by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=p))
    exact ⟨B,Finset.card_pos.mpr n,(Finset.card_le_card sub).trans k,(relative_iff (L.down b) _).mpr m⟩
  · rintro h ⟨g,ok⟩
    obtain ⟨j,rfl⟩ := L.coversG g
    obtain ⟨B,_,_,nt⟩ := h (j+1) (by omega)
    exact ((relative_iff (L.down _) _).mp nt).1 ⟨j,by omega,fun p _ => ok p⟩

def window (n : ℕ) := (Finset.range n).image L.circuits

theorem window_pool (b n : ℕ) : L.pool b (L.window n) ↔ L.cumulative n b := by
  simp [pool,window,cumulative,accepts]

theorem replacement_obstruction (n : ℕ) :
    L.replace n = 1 ↔ ∃ B ⊆ L.window (n+1), L.circuits n ∈ B ∧
      Nontrivial (Relative ℤ (L.pool (L.minimum n)) B) := by
  let b := L.minimum n
  have fit := (L.window_pool _ _).mpr (L.feasible n)
  rw [replace]
  split
  next ok =>
    refine iff_of_false (by decide) ?_
    rintro ⟨B,s,_,nt⟩
    exact ((relative_iff (L.down _) _).mp nt).1 (L.down _ s ((L.window_pool _ _).mpr ok))
  next no =>
    have bad := mt (L.window_pool b (n+1)).mp no
    obtain ⟨B,sub,_,m⟩ := obstruction (L.down _ (empty_subset _) fit) bad
    have mem : L.circuits n ∈ B := by
      by_contra ne
      apply m.1
      apply L.down _ _ fit
      intro p h
      have s := sub h
      rw [window,range_add_one,image_insert,mem_insert] at s
      exact s.resolve_left (fun e => ne (e ▸ h))
    exact iff_of_true rfl ⟨B,sub,mem,(relative_iff (L.down _) _).mpr m⟩

end TTG.Listing
