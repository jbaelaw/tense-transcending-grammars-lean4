module
public import AdelicRecords

@[expose] public section
/-! The shift and Hadamard results on the actual definable subspaces, §§4–5.
The local induction in moves is extracted from hadamardBound in the supplied
abc-lean source, revision 6b1a33c. See NOTICE and ATTRIBUTION.md. -/
noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  Finset GlobalLattices MetricLattice GaussianModel.Definable Prices AdelicRecords
namespace Note.Arithmetic
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd
variable {K : Type} [Field K] [NumberField K]

def shifted (M : AdelicModel K) (t : ℝ) : AdelicModel K :=
  { M with
    η := fun A => M.η A + t * Fintype.card A.ι
    η_add := by
      intro A B
      change M.η (A.directSum B) + t * Fintype.card (A.ι ⊕ B.ι) = _
      rw [M.η_add,Fintype.card_sum,Nat.cast_add];ring
    η_smul := by
      intro g A
      rw [M.η_smul]
      rfl
    η_infKer_add_le := by
      intro A κ inst p s n
      change M.η (A.infKer p) + t * Fintype.card A.ι + M.lattices.index s n p A.sub ≤ _
      linarith [M.η_infKer_add_le A p s n] }

theorem unbounded (M : AdelicModel K) (A : M.Definable) (ha : 1 ≤ Fintype.card A.ι) (b : ℝ) :
    ∃ t : ℝ, (shifted M t).η A < b := by
  have nz : (Fintype.card A.ι : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card A.ι ≠ 0 by omega)
  refine ⟨(b-1-M.η A)/(Fintype.card A.ι : ℝ),?_⟩
  change M.η A + _ / _ * (Fintype.card A.ι : ℝ) < b
  rw [div_mul_cancel₀ _ nz];linarith

variable (h : LocalLogVolumeFamily K)

def C (A : h.model.Definable) (y : ℝ) :=
  ∀ ⦃μ : Type⦄ [Fintype μ] (V : μ → h.model.steps),
    h.IsHadamardConst h.localLattices (A.directSum (box V)) (y + Fintype.card μ * Real.log 2)

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix Sum.elim_eq_iff Sum.comp_elim Sum.elim_comp_map

theorem moves {A B x y} (built : Builds h.localLattices A B x) (bound : C h A y) :
    C h B (x+y) := by
  induction built generalizing y with
  | trans _ _ first second => simpa only [add_assoc] using second (first bound)
  | @box ν _ B U =>
    intro μ _ V
    have regrouped : h.IsHadamardConst h.localLattices ((B.directSum (box U)).directSum (box V))
        (y + Fintype.card (ν ⊕ μ) * Real.log 2) :=
      (bound (Sum.elim U V)).map (Equiv.sumAssoc ..)
        (by simp [Equiv.sumAssoc, ← Function.comp_assoc, and_assoc])
    simpa [add_mul, add_assoc, add_left_comm y] using regrouped
  | map f eq =>
    intro μ _ V
    simpa only [zero_add] using (bound V).map _ (directSum_eq_map eq (box V))
  | infKer p s n =>
    intro μ _ V
    rw [← infKer_fromCols_zero, ← price_fromCols_zero p s n (box V), add_assoc]
    exact (bound V).infKer ..

theorem nonneg {A y} (v : C h A y) : 0 ≤ y := by
  simpa using (v (nofun : Empty → _)).nonneg

def copies (A : h.model.Definable) : List LocalPerm → h.model.Definable
  | [] => zero
  | g::l => (g • A).directSum (copies A l)

abbrev P := presentation h.localLattices

theorem copies_tag (A : h.model.Definable) (l : List LocalPerm) :
    (P h).tag (copies h A l) = (l.map (fun g => g • (P h).tag A)).sum := by
  induction l with
  | nil => exact (List.sum_nil (α:=(P h).Space)).symm
  | cons g l ih =>
    rw [copies,List.map_cons,List.sum_cons,←ih]
    rfl

def minimum (A : h.model.Definable) : ℝ :=
  -Prices.ceiling LocalPerm (P h).relation ((P h).tag A) 0

theorem hadamard_upper (A : h.model.Definable) (c : ℝ)
    (all : ∀ l : List LocalPerm, 0 < l.length → C h (copies h A l) (l.length*c)) :
    minimum h A ≤ c := by
  let p := P h
  have safe : Safe p.relation := p.quotient_safe.mpr (fun {_} t => h.hadamardBound _ t)
  by_contra! bad
  let x := p.tag A
  have forbid : ¬ Safe (Extend LocalPerm p.relation 0 x (-(-c))) := by
    intro ok
    obtain ⟨f,v,b⟩ := (extend_iff finiteSites p.rules _ _ _).mp ok
    have upper := v.bound p.rules x 0
    change -Prices.ceiling LocalPerm p.relation x 0 > c at bad
    rw [v.zero] at b upper
    linarith
  obtain ⟨s,bs,n,hn,r,paid,cheap⟩ :=
    (certificate finiteSites p.rules safe x 0 (-c)).mp forbid
  have z : orb s (0 : p.Space) = 0 := by simp [orb]
  rw [z,smul_zero] at paid
  let l := (List.replicate n s.toList).flatten
  have count : l.length = n*s.card := by simp [l,List.length_flatten]
  have key : p.tag (copies h A l) = n • orb s x := by
    rw [copies_tag]
    simp only [l,List.map_flatten,List.map_replicate,List.sum_flatten,List.sum_replicate]
    simp [orb,x]
  have used : Builds h.localLattices (copies h A l) zero r := by
    apply (p.represented _ _ _).mp
    rw [key]
    exact paid
  have pos : 0 < s.card := Finset.card_pos.mpr ⟨1,bs.unit⟩
  have a := nonneg h (moves h used (all l (by rw [count];exact Nat.mul_pos hn pos)))
  rw [count,Nat.cast_mul] at a
  linarith

end Note.Arithmetic
