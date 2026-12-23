import TTG.Selection
import TTG.CanonicalReturn

noncomputable section
open scoped Classical
open EtaVoyage EtaVoyage.Tense
namespace TTG.Boolean
variable {n : ℕ} (F : Formula n) (u : Tense n)

def zeros (w : Assignment n) := {i | w i = false}

theorem reverse (v w : Assignment n) : v ≤ w ↔ zeros w ⊆ zeros v := by
  constructor
  · intro h i e
    change w i = false at e
    have := h i
    change v i = false
    rw [e] at this
    exact le_bot_iff.mp this
  · intro h i
    cases e : w i with
    | true => simp
    | false => rw [show v i = false from h e]

theorem zeros_inj : Function.Injective (zeros (n:=n)) := by
  intro v w h
  exact le_antisymm ((reverse v w).mpr (le_of_eq h.symm)) ((reverse w v).mpr (le_of_eq h))

def offers := zeros '' {w | Wins F u w}

def greedy (π : Visit (Fin n)) : Assignment n := fun i =>
  if i ∈ select (offers F u) π then false else true

theorem zeros_greedy (π : Visit (Fin n)) : zeros (greedy F u π) = select (offers F u) π := by
  ext i
  simp [zeros,greedy]

theorem finite_choices : FiniteCharacter (offers F u) := by
  intro S h
  have e := h S.toFinset (by simp)
  simpa using e

theorem reachable (a : viable F u) :
    Set.range (greedy F u) = {w | Wins F u w ∧ ∀ v, Wins F u v → v ≤ w → v=w} := by
  obtain ⟨z,p⟩ := a
  have ne : (offers F u).Nonempty := ⟨_,z,p,rfl⟩
  have char (w : Assignment n) : w ∈ Set.range (greedy F u) ↔
      MaximalMember (offers F u) (zeros w) := by
    change _ ↔ zeros w ∈ {D | MaximalMember (offers F u) D}
    rw [←(unified_selection (finite_choices F u) ne).1]
    exact ⟨fun ⟨π,e⟩ => ⟨π,(zeros_greedy _ _ _).symm.trans (congrArg zeros e)⟩,
      fun ⟨π,e⟩ => ⟨π,zeros_inj ((zeros_greedy _ _ _).trans e)⟩⟩
  ext w
  rw [char]
  constructor
  · rintro ⟨⟨v,h,eq⟩,mx⟩
    have e := zeros_inj eq
    subst v
    exact ⟨h,fun y hy le => zeros_inj (mx _ ⟨y,hy,rfl⟩ ((reverse _ _).mp le))⟩
  · rintro ⟨h,m⟩
    refine ⟨⟨w,h,rfl⟩,?_⟩
    rintro _ ⟨y,p,rfl⟩ sub
    exact congrArg zeros (m y p ((reverse _ _).mpr sub))

/-- The selection on zero coordinates has the original SOT semantics even
with the previously written ones included in the history. -/
theorem actual_choice (sat : viable F u) (π : Visit (Fin n)) (i : Fin n) :
    greedy F u π i = false ↔ ∃ w, Wins F u w ∧ w i = false ∧
      ∀ j, π.lt j i → w j = greedy F u π j := by
  have win : Wins F u (greedy F u π) := by
    have mem : greedy F u π ∈ Set.range (greedy F u) := ⟨π,rfl⟩
    rw [reachable F u sat] at mem
    exact mem.1
  constructor
  · exact fun h => ⟨_,win,h,fun _ _ => rfl⟩
  · rintro ⟨w,h,e,prev⟩
    change i ∈ zeros (greedy F u π)
    rw [zeros_greedy,select_run _ _ i]
    refine ⟨_,⟨w,h,rfl⟩,Set.insert_subset e ?_⟩
    intro j hj
    change w j = false
    rw [prev j hj.1]
    change j ∈ zeros (greedy F u π)
    rw [zeros_greedy]
    exact hj.2

theorem order_independent :
    (∀ u, viable F u → ∀ π τ, greedy F u π = greedy F u τ) ↔
    (∀ v w, F v = true → F w = true → F (fun i => v i && w i) = true) := by
  constructor
  · intro ind v w hv hw
    let t : Tense n := fun i => if v i = w i then some (v i) else none
    have vwin : Wins F t v := ⟨hv,by
      intro i b h; unfold t at h; split at h <;> simp_all⟩
    have wwin : Wins F t w := ⟨hw,by
      intro i b h; unfold t at h; split at h <;> simp_all⟩
    have ne : viable F t := ⟨_,vwin⟩
    let π : Visit (Fin n) := Classical.arbitrary _
    let a := greedy F t π
    have va : Wins F t a := by
      have m : a ∈ Set.range (greedy F t) := ⟨π,rfl⟩
      rw [reachable F t ne] at m; exact m.1
    have le (y) (win : Wins F t y) : a ≤ y := by
      obtain ⟨q,first⟩ := Visit.putFirst (zeros y)
      unfold a
      rw [ind t ne π q,reverse,zeros_greedy]
      exact (select_run _ _).first first ⟨_,⟨_,win,rfl⟩,Set.Subset.rfl⟩
    have eq : a = fun i => v i && w i := by
      funext i
      have p := le v vwin i
      have q := le w wwin i
      have r (e : v i = w i) := va.2 i (v i) (by simp [t,e])
      have and_rule : ∀ a b c : Bool, a ≤ b → a ≤ c → (b=c → a=b) → a = (b && c) := by decide
      exact and_rule _ _ _ p q r
    exact eq ▸ va.1
  · intro closed v sat p q
    have win (t) : Wins F v (greedy F v t) ∧
        ∀ y, Wins F v y → y ≤ greedy F v t → y = greedy F v t := by
      have m : greedy F v t ∈ Set.range (greedy F v) := ⟨_,rfl⟩
      rw [reachable F v sat] at m; exact m
    let z : Assignment n := fun i => greedy F v p i && greedy F v q i
    have sol : Wins F v z := by
      refine ⟨closed _ _ (win p).1.1 (win q).1.1,fun i b h => ?_⟩
      simp [z,(win p).1.2 i b h,(win q).1.2 i b h]
    have le : z ≤ greedy F v p ∧ z ≤ greedy F v q := by
      have xy : ∀ a b : Bool, (a && b) ≤ a ∧ (a && b) ≤ b := by decide
      exact ⟨fun i => (xy _ _).1, fun i => (xy _ _).2⟩
    exact ((win p).2 _ sol le.1).symm.trans ((win q).2 _ sol le.2)

end TTG.Boolean
