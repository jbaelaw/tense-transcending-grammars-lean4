import Side.Formula
open EtaVoyage.Observation
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace Side

variable {L : Signature} {k m : ℕ} {X Y : Type}
namespace Cut

def blank (D : Cut k m) (X Y : Type) : D.Env (Fin.elim0 : Fin 0 → Fin k) X Y where
  val _ _ := Fin.elim0
  color _ _ j := Fin.elim0 j
  left j := Fin.elim0 j
  right j := Fin.elim0 j

theorem limit (P : Program L) (k : ℕ) (d : Bool) :
    Bounded k (L:=L) (n:=0) (fun _ u _ => P.update u.inp (u.recs d) ⊆ u.recs d) := by
  let F := fun i : Fin L.recordCount =>
    (fun m (u : View L m) (_ : Fin 0 → Fin m) => ∀ v : Fin (L.recordArity i) → Fin m,
      (P.rule i).Holds u.inp (u.recs d) v → (⟨i,v⟩ : Address L m) ∈ u.recs d)
  have each (i) : Bounded k (F i) :=
    ((Bounded.holds k d (P.rule i)).combine
      (Bounded.record (L:=L) k d i id) (fun a b => a → b)).close
  apply (Bounded.every F each).change
  intro m u _
  constructor
  · exact fun h i v a => h ((P.mem_update_iff _ _ ⟨i,v⟩).mpr (.inr a))
  · rintro h ⟨i,v⟩ a
    exact ((P.mem_update_iff _ _ ⟨i,v⟩).mp a).elim id (h i v)

theorem contained (L : Signature) (k : ℕ) :
    Bounded k (L:=L) (n:=0) (fun _ u _ => u.recs false ⊆ u.recs true) := by
  let F := fun i : Fin L.recordCount =>
    (fun m (u : View L m) (_ : Fin 0 → Fin m) => ∀ v : Fin (L.recordArity i) → Fin m,
      (⟨i,v⟩ : Address L m) ∈ u.recs false → (⟨i,v⟩ : Address L m) ∈ u.recs true)
  have each (i) : Bounded k (F i) :=
    ((Bounded.record (L:=L) k false i id).combine
      (Bounded.record (L:=L) k true i id) (fun a b => a → b)).close
  apply (Bounded.every F each).change
  exact fun _ _ _ => ⟨fun h _ _ => fun a => h a,fun h z hz => h z.1 z.2 hz⟩

/-- The right side names all possible subrecords, using independent subsets
    of the two local sets. This also works when some tuples lie on the wall. -/
def certify (P : Program L) (D : Cut k m)
    (u v : Input L m) (t s : Records L m) : Prop :=
  let I := D.mix u v
  let T := D.join t s
  P.update I T ⊆ T ∧ P.readout.Holds I T Fin.elim0 ∧
  ¬ ∃ A B : Records L m, let Q := D.join (t ∩ A) (s ∩ B)
                       P.update I Q ⊆ Q ∧ ¬ T ⊆ Q

theorem certify_iff (P : Program L) (D : Cut k m)
    (u v : Input L m) (t s : Records L m) :
    D.certify P u v t s ↔ D.join t s = P.leastFixedPoint (D.mix u v) ∧
      P.output (D.mix u v) = true := by
  let I := D.mix u v
  let T := D.join t s
  let Q := P.leastFixedPoint I
  constructor
  · rintro ⟨cl,ok,least⟩
    have sub : Q ⊆ T := P.leastFixedPoint_least I T cl
    have back : T ⊆ Q := by
      by_contra bad
      apply least
      refine ⟨Q,Q,?_⟩
      rw [D.subset_join _ sub]
      exact ⟨(P.update_leastFixedPoint I).subset,bad⟩
    have eq : T = Q := Finset.Subset.antisymm back sub
    refine ⟨eq,(P.output_true_iff I).mpr ?_⟩
    change P.readout.Holds I Q Fin.elim0
    rw [← eq]
    exact ok
  · rintro ⟨e,h⟩
    refine ⟨?_,?_,?_⟩
    · rw [e]
      exact (P.update_leastFixedPoint I).subset
    · rw [e]
      exact (P.output_true_iff I).mp h
    · rintro ⟨A,B,ok,bad⟩
      exact bad (e.symm ▸ P.leastFixedPoint_least I _ ok)

theorem row_bound (P : Program L) (k : ℕ) :
    ∃ b : ℕ, ∀ {m : ℕ} {X Y : Type} (D : Cut k m) (u : X → Input L m) (v : Y → Input L m)
      (t : X → Records L m) (s : Y → Records L m),
      Rows b (fun x y => D.certify P (u x) (v y) (t x) (s y)) := by
  obtain ⟨a,h⟩ := (limit P k false).combine (Bounded.holds k false P.readout) And
  obtain ⟨b,w⟩ := (limit P k true).combine (contained L k).neg And
  refine ⟨a*(2^b),?_⟩
  intro m X Y D u v t s
  let left : X × Records L m → View L m := fun z =>
    ⟨u z.1,fun j => if j then t z.1 ∩ z.2 else t z.1⟩
  let right : Y × Records L m → View L m := fun z =>
    ⟨v z.1,fun j => if j then s z.1 ∩ z.2 else s z.1⟩
  have f := h D (fun x => ⟨u x,fun _ => t x⟩) (fun y => ⟨v y, fun _ => s y⟩) _ (D.blank X Y)
  have g := w D left right _ (D.blank _ _)
  exact (f.binary (g.exR.exL.unary Not) And).cong
    (fun _ _ => and_assoc.symm)

/-- Distinct yes inputs with the same cut can be cross-spliced without
    changing the output if their finite left codes coincide. -/
theorem diagonal (P : Program L) (k : ℕ) :
    ∃ b : ℕ, ∀ {m : ℕ} {X : Type} (D : Cut k m) (u : X → Input L m),
      ∃ tag : X → Fin b, ∀ x y, tag x = tag y →
        D.mix (u y) (u y) = u y → P.output (u y) = true →
        D.Local (P.leastFixedPoint (u y)) → P.output (D.mix (u x) (u y)) = true := by
  obtain ⟨b,h⟩ := row_bound P k
  refine ⟨b,?_⟩
  intro m X D u
  obtain ⟨tag,ht⟩ := h D u u (fun x => P.leastFixedPoint (u x)) (fun x => P.leastFixedPoint (u x))
  refine ⟨tag,fun x y eq same ok loc => (D.certify_iff P _ _ _ _).mp
    ((ht x y eq y).mpr ((D.certify_iff P _ _ _ _).mpr ?_)) |>.2⟩
  rw [same]
  exact ⟨D.same loc,ok⟩

end Cut
end Side
