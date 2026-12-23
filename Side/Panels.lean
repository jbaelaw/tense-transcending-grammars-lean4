import Side.Partitions
open EtaVoyage.Observation Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace Side

/-- Distinct, nonempty, contiguous stretches of input positions. -/
structure Panels (p m : ℕ) where
  row : Fin p → Finset (Fin m)
  live : ∀ i, (row i).Nonempty
  separate : ∀ i j x, x ∈ row i → x ∈ row j → i = j
  convex : ∀ i x y z, x ∈ row i → z ∈ row i → x ≤ y → y ≤ z → y ∈ row i

variable {k p m : ℕ} {L : Signature}
namespace Panels

def Split (B : Panels p m) (D : Cut k m) :=
  (∃ i, ∀ x ∈ B.row i, D.kind (D.tone x) = .left) ∧
  ∃ j, ∀ x ∈ B.row j, D.kind (D.tone x) = .right

def Narrow (B : Panels p m) (t : Records L m) (k : ℕ) :=
  ∃ D : Cut k m, D.Local t ∧ B.Split D

theorem paints (B : Panels p m) {t : Records L m} {A S : Finset (Fin m)}
    (step : ∀ i ∈ A, ∀ j, edge t i j → j ∈ A ∨ j ∈ S)
    (i : Fin p) (free : ∀ r ∈ B.row i, r ∉ S)
    (a b : Fin m) (ha : a ∈ B.row i) (hb : b ∈ B.row i) :
    colors A S a = colors A S b := by
  rcases le_total a b with ab|ba
  · exact constant_between step ab (fun r lo hi => free _ (B.convex _ _ _ _ ha hb lo hi))
  · exact (constant_between step ba (fun r lo hi => free _ (B.convex _ _ _ _ hb ha lo hi))).symm

theorem untouched (B : Panels p m) (S : Finset (Fin m)) (i : Fin p)
    (bound : S.card + 1 < p) :
    ∃ j, j ≠ i ∧ ∀ r ∈ B.row j, r ∉ S := by
  let owner (x : Fin m) := if h : ∃ a, x ∈ B.row a then h.choose else i
  have bad : (insert i (S.image owner)).card < (univ : Finset (Fin p)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)) bound
  obtain ⟨j,_,out⟩ := exists_mem_notMem_of_card_lt_card bad
  have z := not_or.mp (mt mem_insert.mpr out)
  refine ⟨j,z.1,fun r h hr => z.2 (mem_image.mpr ⟨r,hr,?_⟩)⟩
  have ex : ∃ a, r ∈ B.row a := ⟨j,h⟩
  unfold owner
  rw [dite_eq_left ex]
  exact B.separate _ _ _ ex.choose_spec h

/-- The row completed first in an elimination order has a small exterior
    vertex boundary. At least one other entire row avoids that boundary. -/
theorem fromWidth (B : Panels p m) {t : Records L m} (size : k + 1 < p)
    (w : Width t k) : B.Narrow t (2*k+1) := by
  obtain ⟨f,inj,all⟩ := w
  choose last mem hi using fun i => exists_max_image (B.row i) f (B.live i)
  obtain ⟨i,_,early⟩ := exists_min_image (univ : Finset (Fin p)) (fun i => f (last i))
    ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨A,S,main,low,wall,small,step⟩ := all (last i)
  obtain ⟨D,loc,eq⟩ := makeCut small step
  have free : ∀ x ∈ B.row i, x ∉ S := fun x hx u => (wall x u).not_ge (hi i x hx)
  obtain ⟨j,ne,away⟩ := B.untouched S i (by omega)
  refine ⟨D,loc,⟨i,?_⟩,j,?_⟩
  · intro x hx
    rw [eq,B.paints step i free x (last i) hx (mem i)]
    simp [colors,main,free _ (mem i)]
  · intro x hx
    have out : last j ∉ A := by
      intro h
      have e := inj (le_antisymm (low _ h) (early j (mem_univ _)))
      exact ne (B.separate _ _ _ (mem j) (e.symm ▸ mem i))
    rw [eq,B.paints step j away x (last j) hx (mem j)]
    simp [colors,out,away _ (mem j)]

end Panels

theorem clique {t : Records L m} (w : Width t k) (A : Finset (Fin m))
    (ne : A.Nonempty) (complete : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → edge t i j) :
    A.card ≤ k+1 := by
  obtain ⟨f,inj,all⟩ := w
  obtain ⟨v,hv,first⟩ := exists_min_image A f ne
  obtain ⟨V,S,mem,low,_,card,step⟩ := all v
  have sub : A ⊆ insert v S := by
    intro j hj
    by_cases e : j = v
    · exact mem_insert.mpr (.inl e)
    · have no : j ∉ V := fun h => e (inj (le_antisymm (low _ h) (first _ hj)))
      exact mem_insert.mpr (.inr ((step _ mem _ (complete _ hv _ hj (Ne.symm e))).resolve_left no))
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right card 1))

end Side
