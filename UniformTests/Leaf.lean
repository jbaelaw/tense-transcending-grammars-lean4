import UniformTests.Semantics

open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TraceFO
variable {r n : ℕ} {a : Fin r → ℕ} {b : Bool}

theorem check_typed (a : Fin r → ℕ) (b : Bool) (n : ℕ) (t : Tok) (ht : t.1 < 8) :
    ∃ p : Form a b n, qr p = 0 ∧ AtomSpec a b n t p := by
  rcases t with ⟨o,i,l⟩
  change o < 8 at ht
  by_cases h4 : o < 4
  · by_cases hv : i < n ∧ l.getD 0 0 < n
    · have e := compare_spec (a:=a) (b:=b) ⟨i,hv.1⟩ ⟨_,hv.2⟩ l rfl
      rcases show o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 by omega with rfl | rfl | rfl | rfl
      · exact ⟨_,rfl,e.1⟩
      · exact ⟨_,rfl,e.2.1⟩
      · exact ⟨_,rfl,e.2.2.1⟩
      · exact ⟨_,rfl,e.2.2.2⟩
    refine ⟨.falsity,rfl,fun s => ?_⟩
    simp only [check,h4,ite_true,vec_len,Bool.and_eq_true,decide_eq_true_eq,sat,Formula.Holds]
    tauto
  by_cases h6 : o < 6
  · by_cases hv : i < 3 ∧ l.getD 0 0 < n
    · have e := input_spec (a:=a) (b:=b) ⟨i,hv.1⟩ ⟨_,hv.2⟩ l rfl
      rcases show o = 4 ∨ o = 5 by omega with rfl | rfl
      · exact ⟨_,rfl,e.1⟩
      · exact ⟨_,rfl,e.2⟩
    refine ⟨.falsity,rfl,fun s => ?_⟩
    simp only [check,h4,h6,ite_true,ite_false,vec_len,Bool.and_eq_true,
      decide_eq_true_eq,sat,Formula.Holds]
    tauto
  by_cases hv : (i < r ∧ l.length = (List.ofFn a).getD i 0) ∧ ∀ j ∈ l, j < n
  · let j : Fin r := ⟨i,hv.1.1⟩
    have len : l.length = a j := hv.1.2.trans (by simp [j,hv.1.1])
    obtain ⟨v,e⟩ := vec_of len hv.2
    rw [← e]
    rcases show o = 6 ∨ o = 7 by omega with rfl|rfl
    · exact ⟨_,rfl,positive_spec j v⟩
    cases b
    · refine ⟨.falsity,rfl,fun s => ?_⟩
      rw [fact_spec j v s 7 (by decide)]
      simp [sat,Formula.Holds]
    · exact ⟨_,rfl,negative_spec rfl j v⟩
  refine ⟨.falsity,rfl,fun s => ?_⟩
  simp only [check,ctx,h4,h6,ite_false,vec_len,List.length_ofFn,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,sat,Formula.Holds]
  exact iff_false_intro (fun e => hv ⟨⟨e.1.1.1,of_decide_eq_true e.1.1.2⟩,e.1.2⟩)

theorem quant_all (q : ℕ) (s : Snap a n) (L : NF) :
    evalT b (q+1) s (bindTok 8 L) = true ↔
      ∀ i : Fin (s.x.length+2), evalF b q (lifted s i) L = true := by
  simp only [evalT,atomVal,bindTok,decodeNF_encode,ctx,evalF,evaluate,
    show ¬8 < 8 by decide,ite_false,ite_true,List.all_eq_true,List.mem_range]
  simp only [lifted_env]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩

theorem quant_ex (q : ℕ) (s : Snap a n) (L : NF) :
    evalT b (q+1) s (bindTok 9 L) = true ↔
      ∃ i : Fin (s.x.length+2), evalF b q (lifted s i) L = true := by
  simp only [evalT,atomVal,bindTok,decodeNF_encode,ctx,evalF,evaluate,
    show ¬9 < 8 by decide,show (9:ℕ) ≠ 8 by decide,ite_false,List.any_eq_true,List.mem_range]
  simp only [lifted_env]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩

end TraceFO
