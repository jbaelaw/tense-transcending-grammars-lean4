import UniformTests.Normal
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation

namespace TraceFO
variable {r n q N : ℕ} {a : Fin r → ℕ} {b : Bool}

def Up (p : Form a b n) (N q : ℕ) : Prop :=
  ∀ x y : Snap a n,
    (∀ t ∈ alphabet N q, evalT b q x t = true → evalT b q y t = true) →
    sat p x → sat p y

theorem cover_of_up (p : Form a b n) (h : Up p N q) :
    ∃ L ∈ dnf (alphabet N q), Defines a b n q L p :=
  monotone_dnf (alphabet N q) (sat p) (evalT b q) h

theorem up_check {p : Form a b n} {t : Tok} (ht : t.1 < 8) (hm : t ∈ atoms N)
    (he : AtomSpec a b n t p) : Up p N q := by
  intro x y rel hx
  specialize rel t (atoms_present N q hm)
  rw [evalT,evalT,atom_leaf _ _ _ _ ht,atom_leaf _ _ _ _ ht] at rel
  exact (he y).mp (rel ((he x).mpr hx))

theorem all_up (p : Form a b n) (hN : 3 ≤ N) (hr : r ≤ N)
    (ha : ∀ i, a i ≤ N) (size : n+q ≤ N) (depth : qr p ≤ q) :
    Up p N q := by
  induction p generalizing q with
  | truth => exact fun _ _ _ _ => trivial
  | falsity => exact fun _ _ _ h => False.elim h
  | equal i j =>
    exact up_check (t:=(0,i.val,[j.val])) (by simp)
      (atoms_mem (by decide) (by omega) (by simp;omega) (by simp;omega))
      (compare_spec i j [j.val] rfl).1
  | unequal i j =>
    exact up_check (t:=(1,i.val,[j.val])) (by simp)
      (atoms_mem (by decide) (by omega) (by simp;omega) (by simp;omega))
      (compare_spec i j [j.val] rfl).2.1
  | less i j =>
    exact up_check (t:=(2,i.val,[j.val])) (by simp)
      (atoms_mem (by decide) (by omega) (by simp;omega) (by simp;omega))
      (compare_spec i j [j.val] rfl).2.2.1
  | notLess i j =>
    exact up_check (t:=(3,i.val,[j.val])) (by simp)
      (atoms_mem (by decide) (by omega) (by simp;omega) (by simp;omega))
      (compare_spec i j [j.val] rfl).2.2.2
  | input i v =>
    let z : Fin ((wordSignature a).inputArity i) := ⟨0, Nat.one_pos⟩
    have hv : v = fun _ => v z := funext fun j => congrArg v (Subsingleton.elim (α := Fin 1) j z)
    rw [hv]
    exact up_check (t:=(4,i.val,[(v z).val])) (by simp)
      (atoms_mem (by decide) (i.isLt.le.trans hN) (by simp;omega)
        (by simp;exact (v z).isLt.le.trans (by omega)))
      (input_spec i (v z) [(v z).val] rfl).1
  | notInput i v =>
    let z : Fin ((wordSignature a).inputArity i) := ⟨0, Nat.one_pos⟩
    have hv : v = fun _ => v z := funext fun j => congrArg v (Subsingleton.elim (α := Fin 1) j z)
    rw [hv]
    exact up_check (t:=(5,i.val,[(v z).val])) (by simp)
      (atoms_mem (by decide) (i.isLt.le.trans hN) (by simp;omega)
        (by simp;exact (v z).isLt.le.trans (by omega)))
      (input_spec i (v z) [(v z).val] rfl).2
  | record i v =>
    exact up_check (t:=(6,i.val,vec v)) (by simp)
      (atoms_mem (by decide) (i.isLt.le.trans hr) (by rw [vec_len];exact ha i)
        (fun _ hj => (vec_lt hj).le.trans (by omega))) (positive_spec i v)
  | notRecord hb i v =>
    exact up_check (t:=(7,i.val,vec v)) (by simp)
      (atoms_mem (by decide) (i.isLt.le.trans hr) (by rw [vec_len];exact ha i)
        (fun _ hj => (vec_lt hj).le.trans (by omega))) (negative_spec hb i v)
  | conj p z hp hz =>
    obtain ⟨dp,dz⟩ := max_le_iff.mp depth
    intro x y h e
    exact ⟨hp size dp x y h e.1,hz size dz x y h e.2⟩
  | disj p z hp hz =>
    obtain ⟨dp,dz⟩ := max_le_iff.mp depth
    intro x y h e
    exact Or.imp (hp size dp x y h) (hz size dz x y h) e
  | all p ih =>
    rw [qr] at depth
    cases q with
    | zero => omega
    | succ d =>
      obtain ⟨L,hl,he⟩ := cover_of_up p (ih (q:=d) (by omega) (by omega))
      intro x y h hx
      specialize h (bindTok 8 L) (by
        rw [alphabet]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hl,rfl⟩)))
      rw [quant_all,quant_all] at h
      exact fun i => (he (lifted y i)).mp (h (fun j => (he (lifted x j)).mpr (hx j)) i)
  | ex p ih =>
    rw [qr] at depth
    cases q with
    | zero => omega
    | succ d =>
      obtain ⟨L,hl,he⟩ := cover_of_up p (ih (q:=d) (by omega) (by omega))
      intro x y h hx
      specialize h (bindTok 9 L) (by
        rw [alphabet]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hl,rfl⟩))
      rw [quant_ex,quant_ex] at h
      obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := h ⟨i,(he (lifted x i)).mpr hi⟩
      exact ⟨j,(he (lifted y j)).mp hj⟩
end TraceFO
