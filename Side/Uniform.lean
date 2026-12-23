import Side.Bound
import UniformTests.Trace

/-! The syntax count, maximum arity and quantifier ranks of both updates
    and readout are simultaneously bounded as in the side conversation. -/
noncomputable section
set_option autoImplicit false
open TTG Note TraceFO EtaVoyage.Observation EtaVoyage.UniversalSatObservation
open scoped Classical
namespace Side.Experiment
variable {p t q k : ℕ}

/-- The covered set is defined using the true stable records of g. -/
def covered (g : Grammar) (k : ℕ) (ht : 0 < t) (d : Device p t) : Finset (Label t) :=
  Finset.univ.filter fun x => Matches g d ∧
    (panels d.C.code.length p t ht).Narrow (graph g d.C.code (repeatRow p x)) k

theorem covered_card (g : Grammar) (k : ℕ) :
    ∃ b : ℕ, ∀ {p t} (ht : 0 < t) (d : Device p t),
      (covered g k ht d).card ≤ b * (span d.C.code.length p t + 1)^k := by
  obtain ⟨b,H⟩ := counting g.program k
  refine ⟨b,?_⟩
  intro p t ht d
  let B := covered g k ht d
  let u (x : ↥B) := board g d.C.code (repeatRow p x.val)
  have spec (x : ↥B) (a : Data p t) :
      g.program.output (board g d.C.code a) = true ↔ Identical a := by
    rw [on_word]
    have cor := (Finset.mem_filter.mp x.property).2.1
    exact (cor a).trans (binding d a).1
  have yes (x : ↥B) : g.program.output (u x) = true := (spec x _).mpr (agree _ _)
  have bound := H u yes
  rw [Fintype.card_coe] at bound
  apply bound
  intro x
  obtain ⟨D,loc,split⟩ := (Finset.mem_filter.mp x.property).2.2
  refine ⟨D,loc,mix_id _ _,?_⟩
  intro y hy
  unfold u board at hy
  rw [mix_word] at hy
  exact Subtype.ext (distinguishes split _ _ ((spec x _).mp hy))

/-- Equal code in the finite pool preserves the output AND the actual
    stabilization table. The proof uses both halves of the trace theorem. -/
theorem same_pool {s : TraceFO.Spec} {g g' : Grammar} (h : Compiles q s g)
    (h' : Compiles q s g') (k : ℕ) (ht : 0 < t) (d : Device p t) :
    covered g k ht d = covered g' k ht d := by
  have eq := h.1.symm.trans h'.1
  have n := congrArg List.length eq
  rcases g with ⟨m,hp,a,P⟩
  rcases g' with ⟨m',hp',a',P'⟩
  simp only [List.length_ofFn] at n
  change m = m' at n
  subst m'
  have ea : a = a' := List.ofFn_injective eq
  subst a'
  let G : Grammar := ⟨m,hp,a,P⟩
  let H : Grammar := ⟨m,hp',a,P'⟩
  have out : G.run = H.run := funext fun w => (run_correct h w).symm.trans (run_correct h' w)
  have records (w : List Bool) (l : ℕ) :
      P.stage (wordInput w) l = P'.stage (wordInput w) l := by
    ext z
    exact ((stages_correct h w l) z.1 z.2).symm.trans ((stages_correct h' w l) z.1 z.2)
  have ge (x : Label t) : P.leastFixedPoint
      (readAt (a:=a) (span d.C.code.length p t) (bitsOf d.C.code (repeatRow p x))) =
      P'.leastFixedPoint
      (readAt (a:=a) (span d.C.code.length p t) (bitsOf d.C.code (repeatRow p x))) := by
    rw [← length d.C.code (repeatRow p x),read_eq]
    exact records _ _
  have matchEq : Matches G d = Matches H d := by unfold Matches; rw [out]
  change covered G k ht d = covered H k ht d
  unfold covered
  apply Finset.filter_congr
  intro x _
  rw [matchEq]
  have ee : graph G d.C.code (repeatRow p x) = graph H d.C.code (repeatRow p x) := ge x
  rw [ee]

theorem simultaneous (q k p : ℕ) (hp : 0 < p) :
    ∃ t : ℕ, ∃ ht : 0 < t, ∃ d : Device p t, ∃ x : Label t,
      ∀ g : Grammar, Within q g → Matches g d →
        ¬ (panels d.C.code.length p t ht).Narrow (graph g d.C.code (repeatRow p x)) k := by
  let I := Fin (pool q).length
  choose G comp _using using fun i : I => pool_sound (List.get_mem (pool q) i)
  choose b h using fun i => covered_card (G i) k
  let B := ∑ i, b i
  obtain ⟨t,ht,large⟩ := outgrow (B * poly p ^ k) (2*k)
  obtain ⟨d⟩ := exists_device p t hp
  let C (i : I) := covered (G i) k ht d
  have upper : (Finset.univ.biUnion C).card < Fintype.card (Label t) := by
    have le := Finset.card_biUnion_le (s:=Finset.univ) (t:=C)
    have w := le.trans (Finset.sum_le_sum (fun i _ => h i ht d))
    rw [← Finset.sum_mul] at w
    have z := w.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (size_bound ht d) k))
    rw [mul_pow,← pow_mul,← Nat.mul_assoc] at z
    simpa [Label] using z.trans_lt large
  refine ⟨t,ht,d,?_⟩
  obtain ⟨x,_,no⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.biUnion C).card < (Finset.univ : Finset (Label t)).card by simpa using upper)
  refine ⟨x,?_⟩
  intro g hg good small
  obtain ⟨s,mem,rep⟩ := cover_program q g hg
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  apply no
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,?_⟩
  unfold C
  rw [same_pool (comp i) rep]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good,small⟩
end Side.Experiment
