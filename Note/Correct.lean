import Note.Generator

noncomputable section
open scoped Classical
open TTG.FO NPComplete.CookLevin
namespace Note.Gen

variable (m : TM) (x w : Word) (T : ℕ)

def output (t j : ℕ) := (build m x w.length T).result (atB w) t j

theorem step {t j} (time : t ≤ T) (valid : j < (T+1)*L m) (cone : t=T ∨ dist m j < T) :
    output m x w T (t+1) j = true ↔
    ∃ e : Rule m, enabled m T t (dist m j) (tag m j) e = true ∧
      output m x w T t (head m e) = true ∧
      output m x w T t (source m T t (dist m j) (tag m j) e) = true := by
  let p := build m x w.length T
  have src (k) (_ : k<p.choices) (_ : p.active t j k = true) :
      p.fst t j k < p.cols ∧ p.snd t j k < p.cols := by
    let e := unrank (Rule m) k
    have f : head m e < (T+1)*L m := col_lt m (Nat.zero_le _) _
    refine ⟨f,?_⟩
    change source m T t (dist m j) (tag m j) e < (T+1)*L m
    rw [source]
    split
    · exact f
    next neq =>
      apply col_lt
      exact (close m _ _ _).trans (cone.resolve_left neq)
  unfold output
  rw [p.next _ (Nat.succ_le_succ time) valid src]
  constructor
  · rintro ⟨k,_,ok⟩
    exact ⟨unrank (Rule m) k,ok⟩
  · rintro ⟨e,ok⟩
    refine ⟨rank e,rank_lt e,?_⟩
    simpa only [p,build,from_rank] using ok

theorem diagram (t j : ℕ) (l : Lab m) (bound : t+j ≤ T) :
    output m x w T t (col m j l) = true ↔
      state m (x++w) t = l.1 ∧ sym m (x++w) t (offset l.2.2 j) = l.2.1 := by
  let y := x++w
  induction t generalizing j l with
  | zero =>
    have hj := col_lt m (T:=T) (i:=j) (by omega) l
    let p := build m x w.length T
    have seed : p.seed (col m j l) = start m x w.length j l := by
      change start m _ _ (dist m (col m j l)) (tag m (col m j l)) = _
      rw [read_tag,read_dist]
    have ok : (p.seed (col m j l)).valid p.inputs := by rw [seed];exact good _ _ _ _ _
    unfold output
    rw [p.init _ hj ok,seed]
    exact enter m x w j l _ (fun i hi => p.net.input_spec _ hi)
  | succ t ih =>
    rw [step m x w T (by omega) (col_lt m (by omega) _) (.inr (by rw [read_dist];omega)),
      read_dist,read_tag]
    have ne : t ≠ T := by omega
    have tr (e : Rule m) : output m x w T t (source m T t j l e) = true ↔
        state m y t=e.1 ∧ sym m y t (shift m j l e) = e.2.2 := by
      rw [source,ite_eq_right ne]
      have d := close m j l e
      refine (ih _ _ (by omega)).trans ?_
      simp only [TTG.Unroll.offset_sign,y]
    have hd (e : Rule m) : output m x w T t (head m e) = true ↔
        state m y t=e.1 ∧ sym m y t 0=e.2.1 :=
      ih 0 _ (by omega)
    simp only [tr,hd,enabled,ne,ite_false,decide_eq_true_eq,shift]
    rw [←next_state m (x++w),next_cell m (x++w)]
    simp only [offset_zero]
    constructor
    · rintro ⟨⟨q,a,c⟩,⟨s,p⟩,⟨eq,h⟩,_,v⟩
      change state m y t = q at eq
      change sym m y t 0 = a at h
      subst q a
      rw [←v] at p
      exact ⟨s,p⟩
    · rintro ⟨s,p⟩
      exact ⟨(state m y t,sym m y t 0,sym m y t (offset l.2.2 j +
        (machine m).move (state m y t) (sym m y t 0))),⟨s,p⟩,⟨rfl,rfl⟩,rfl,rfl⟩

theorem result {b : Bool} (run : MachineOutputsInTime m.M (tapeSymbols (x++w))
    (tapeSymbols (Computability.encodeBool b)) T) : (generate m x w.length T).eval w = b := by
  obtain ⟨out,_⟩ := runCfg_of_machineOutputsInTime run
  have e : sym m (x++w) T 0 = some b := by
    unfold sym config; rw [out]; rfl
  change output m x w T (T+1) 0 = b
  apply Bool.eq_iff_iff.mpr
  rw [step m x w T le_rfl (Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos) (.inl rfl)]
  have hd (d : Rule m) : output m x w T T (head m d) = true ↔
      state m (x++w) T=d.1 ∧ sym m (x++w) T 0=d.2.1 :=
    diagram m x w T T 0 _ (by omega)
  simp only [source,ite_true,hd,enabled,decide_eq_true_eq,and_self,e]
  constructor
  · rintro ⟨d,c,_,h⟩
    exact Option.some.inj (h.trans c)
  · rintro rfl
    exact ⟨(state m (x++w) T,some true,none),rfl,rfl,rfl⟩
end Note.Gen
