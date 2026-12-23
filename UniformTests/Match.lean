import UniformTests.Cover
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TraceFO

def Within (k : ℕ) (g : TTG.Grammar) : Prop :=
  g.count ≤ k ∧ (∀ i, g.arity i ≤ k) ∧ (∀ i, qr (g.program.rule i) ≤ k) ∧
    qr g.program.readout ≤ k

def pool (k : ℕ) := (codes k).filter fun s => decide (0 < s.1.length)

theorem pool_pr : Primrec pool := by
  unfold pool
  have h : PrimrecPred fun s : Spec => 0 < s.1.length :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.fst)
  exact (Primrec.listFilter h).comp prCodes

def Compiles (q : ℕ) (s : Spec) (g : TTG.Grammar) : Prop :=
  s.1 = List.ofFn g.arity ∧
  (∀ i, Defines g.arity false (g.arity i) q (s.2.1.getD i.val []) (g.program.rule i)) ∧
  Defines g.arity true 0 q s.2.2 g.program.readout

theorem cover_program (k : ℕ) (g : TTG.Grammar) (h : Within k g) :
    ∃ s ∈ pool k, Compiles k s g := by
  obtain ⟨hr,ha,hp,hq⟩ := h
  let N := 2*k+3
  have h0 : 3 ≤ N := by unfold N; omega
  have hr' : g.count ≤ N := by unfold N; omega
  have ha' (i) : g.arity i ≤ N := by have := ha i; unfold N; omega
  have upd (i : Fin g.count) := cover_of_up (g.program.rule i) (all_up _ h0 hr' ha'
    (show g.arity i+k ≤ N from by have := ha i; unfold N; omega) (hp i))
  choose rules hm he using upd
  obtain ⟨out,ho,hoe⟩ := cover_of_up g.program.readout (all_up _ h0 hr' ha'
    (show 0+k ≤ N from by unfold N; omega) hq)
  refine ⟨(List.ofFn g.arity,List.ofFn rules,out),List.mem_filter.mpr ⟨?_,?_⟩,rfl,?_,hoe⟩
  · apply List.mem_flatMap.mpr
    refine ⟨List.ofFn g.arity,(upto_mem _ _ _).mpr ⟨by simpa using hr,?_⟩,?_⟩
    · intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact List.mem_range.mpr (Nat.lt_succ_of_le (ha i))
    · apply List.mem_flatMap.mpr
      refine ⟨List.ofFn rules,(choices_mem _ _ _).mpr ⟨by simp,?_⟩,
        List.mem_map.mpr ⟨out,ho,rfl⟩⟩
      intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact hm i
  · simp [g.positive]
  · intro i
    change Defines _ _ _ _ ((List.ofFn rules).getD i.val []) _
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact he i

theorem typed_program (q : ℕ) (s : Spec) (h : 0 < s.1.length) :
    ∃ g, Compiles q s g ∧ (∀ i, qr (g.program.rule i) ≤ q) ∧ qr g.program.readout ≤ q := by
  let a := s.1.get
  choose rules hr he using fun i => compileNF a false (a i) q (s.2.1.getD i.val [])
  obtain ⟨out,ho,hoe⟩ := compileNF a true 0 q s.2.2
  exact ⟨⟨_,h,a,⟨rules,out⟩⟩,⟨(List.ofFn_get _).symm,he,hoe⟩,hr,ho⟩

theorem pool_sound {k : ℕ} {s : Spec} (hs : s ∈ pool k) :
    ∃ g, Compiles k s g ∧ Within k g := by
  obtain ⟨hc,h⟩ := List.mem_filter.mp hs
  obtain ⟨g,hg,hp,ho⟩ := typed_program k s (of_decide_eq_true h)
  have ar : s.1 ∈ upto (List.range (k+1)) k := by
    obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨_,_,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    exact hl
  rw [hg.1,upto_mem,List.length_ofFn] at ar
  refine ⟨g,hg,ar.1,fun i => ?_,hp,ho⟩
  exact Nat.le_of_lt_succ (List.mem_range.mp (ar.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))

end TraceFO
