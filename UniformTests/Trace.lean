import UniformTests.Match
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation

namespace TraceFO
variable {r n m q : ℕ} {a : Fin r → ℕ} {x : Word} {s : Spec} {g : TTG.Grammar}

theorem vec_id {i j : Fin r} {v : Fin (a i) → Fin m} {w : Fin (a j) → Fin m}
    (e : (i.val,vec v) = (j.val,vec w)) :
    (⟨i,v⟩ : Address (wordSignature a) m) = ⟨j,w⟩ := by
  have h := Fin.ext (Prod.mk.inj e).1
  subst j
  rw [vec_inj (Prod.mk.inj e).2]

theorem addr_mem (x : Word) (a : Fin r → ℕ) (i : Fin r) (v : Fin (a i) → Fin (x.length+2)) :
    (i.val,vec v) ∈ heads x (List.ofFn a) := by
  refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr (by simp),List.mem_map.mpr
    ⟨vec v,(choices_mem _ _ _).mpr ⟨?_,?_⟩,rfl⟩⟩
  · simp
  · exact fun _ h => List.mem_range.mpr (vec_lt h)

theorem next_correct (h : Compiles q s g) (x : Word)
    (R : List Row) (S : Records (wordSignature g.arity) (x.length+2)) (hr : RowsOK S R) :
    RowsOK (g.program.update (wordInput x) S) (next q s x R) := by
  intro i v
  let z : Snap g.arity (g.arity i) := ⟨x,S,v,R,hr⟩
  have he := h.2.1 i z
  let test (w : Row) := evaluate q (x,s.1,false,R) w.2 (s.2.1.getD w.1 [])
  have ee : test (i.val,vec v) = true ↔
      (g.program.rule i).Holds (wordInput x) S v := by
    unfold test
    rw [h.1]
    exact he
  rw [next,List.mem_append,hr,Program.mem_update_iff]
  apply or_congr Iff.rfl
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨w,_,hw⟩
    change (i.val,vec v) ∈ (if test w then [w] else []) at hw
    split at hw
    · rename_i e
      rw [List.mem_singleton] at hw
      subst w
      exact ee.mp e
    · contradiction
  · intro hv
    refine ⟨(i.val,vec v),by rw [h.1];exact addr_mem _ _ _ _,?_⟩
    change (i.val,vec v) ∈ (if test (i.val,vec v) then [_] else [])
    simp [ee.mpr hv]

theorem stages_correct (h : Compiles q s g) (x : Word) (t : ℕ) :
    RowsOK (g.program.stage (wordInput x) t) (stages q s x t) := by
  induction t with
  | zero => intro i v; simp [Program.stage,stages]
  | succ t ih => exact next_correct h x _ _ ih

theorem run_correct (h : Compiles q s g) (x : Word) : run q s x = g.run x := by
  have e : fuel x s.1 = Program.budget (wordSignature g.arity) (x.length+2) := by
    rw [h.1,fuel,List.map_ofFn,Fin.sum_ofFn]
    rfl
  let R := stages q s x (fuel x s.1)
  have hr : RowsOK (g.program.leastFixedPoint (wordInput x)) R := by
    unfold R; rw [e]
    exact stages_correct h x _
  let z : Snap g.arity 0 := ⟨x,_,Fin.elim0,R,hr⟩
  apply Bool.eq_iff_iff.mpr
  rw [TTG.Grammar.run,Program.output_true_iff]
  have he := h.2.2 z
  unfold run
  change evaluate q (x,s.1,true,R) [] s.2.2 = true ↔ _
  rw [h.1]
  simpa only [evalF,z,vec,List.ofFn_zero,ctx,sat] using he

theorem within_some (g : TTG.Grammar) : ∃ k, Within k g := by
  let i := Finset.univ.sup g.arity
  let d := Finset.univ.sup (fun j => qr (g.program.rule j))
  refine ⟨g.count + i + d + qr g.program.readout,by omega,fun j => ?_,fun j => ?_,by omega⟩
  · have : g.arity j ≤ i := Finset.le_sup (f:=g.arity) (Finset.mem_univ j)
    omega
  · have : qr (g.program.rule j) ≤ d := Finset.le_sup
      (f:=fun l => qr (g.program.rule l)) (Finset.mem_univ j)
    omega

theorem run_pr (g : TTG.Grammar) : Primrec g.run := by
  obtain ⟨k,h⟩ := within_some g
  obtain ⟨s,_,he⟩ := cover_program k g h
  exact (prRun (Primrec.const k) (Primrec.const s) Primrec.id).of_eq (run_correct he)
end TraceFO
