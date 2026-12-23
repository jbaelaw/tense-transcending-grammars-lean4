import TTG.Sweep

noncomputable section
open scoped Classical
open Turing Turing.TM0 NPComplete.CookLevin
namespace TTG.FO

def history (shape : Shape) (f : Word → Bool) (x : Word) : ℕ → Word
  | 0 => []
  | k+1 =>
    let w := history shape f x k
    w ++ [f (shape.eval x w)]

@[simp] theorem history_size (s : Shape) (f : Word → Bool) (x : Word) (k : ℕ) :
    (history s f x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [history,ih]

theorem history_at (s : Shape) (f : Word → Bool) (x : Word) {i k : ℕ} (h : i < k) :
    (history s f x k)[i]? = some (f (s.eval x (history s f x i))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [history]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with e|l
    · subst i
      rw [List.getElem?_append_right (by simp)]
      simp
    · rw [List.getElem?_append_left (by simpa using l)]
      exact ih l

namespace Schedule
variable (P : Schedule) (f : Bool → Word → Bool) {x : Word} {d : ℕ}
abbrev past (x : Word) (k : ℕ) := history (P.tape false) (f false) x k
abbrev input (x : Word) (k : ℕ) (b : Bool) := (P.tape b).eval x (P.past f x k)
abbrev Computes (m : TM) (x : Word) (a : Bool) (n : ℕ) :=
  MachineOutputsInTime m.M (tapeSymbols x) (tapeSymbols (Computability.encodeBool a)) n

def Valid (l : P.Key) (k t i : Dig d x) : Prop :=
  match l with
  | none => num k + num t = num i
  | some ⟨b,l⟩ =>
    let y := P.input f x (num k) b
    state (P.tm b) y (num t) = l.1 ∧ sym (P.tm b) y (num t) (offset l.2.2 (num i)) = l.2.1

variable (total : ∀ b y, ∃ n, Computes (P.tm b) y (f b y) n)

include total in
theorem seen_sound (S : P.Rows3 d x)
    (ih : ∀ l k t i, P.item l k t i ∈ S → P.Valid f l k t i) {b a : Bool} {k : Dig d x}
    (ok : P.seen S b k a) : a = f b (P.input f x (num k) b) := by
  let m := P.tm b
  let y := P.input f x (num k) b
  obtain ⟨n,run⟩ := total b y
  obtain ⟨out,stop⟩ := runCfg_of_machineOutputsInTime run
  have final : sym m y n 0 = some (f b y) := by
    unfold sym config m
    rw [out]
    rfl
  obtain ⟨t,z,q,hz,mem,hq⟩ := ok
  have both : state m y (num t) = q ∧ sym m y (num t) (offset false (num z)) = some a :=
    ih _ _ _ _ mem
  obtain ⟨e,rd⟩ := both
  rw [hz,(offset_zero false 0).mpr rfl] at rd
  have halt : step m.M (config m y (num t)) = none := by
    rw [step_eq_none_iff]
    change m.M (state m y (num t)).val (sym m y (num t) 0) = none
    rw [e,rd]
    exact hq
  have same : config m y n = config m y (num t) := by
    rcases le_total (num t) n with h|h
    · exact runCfg_stays_of_halted halt _ h
    · exact (runCfg_stays_of_halted stop _ h).symm
  unfold sym at final rd
  rw [same,rd] at final
  exact Option.some.inj final

include total in
theorem store_sound (S : P.Rows3 d x)
    (ih : ∀ l k t i, P.item l k t i ∈ S → P.Valid f l k t i) (k : ℕ) :
    (P.store x S).Sound (P.past f x k) := by
  constructor
  · rintro _ _ _ ⟨u,v,w,rfl,rfl,rfl,h⟩
    exact ih _ _ _ _ h
  · rintro _ b lt ⟨u,rfl,h⟩
    rw [P.seen_sound f total S ih h]
    exact history_at _ _ _ (by simpa [past] using lt)

variable (last : Bool)
include total in
theorem valid : ∀ l k t i, P.item l k t i ∈ P.table last d x → P.Valid f l k t i := by
  refine P.sound last (I:=P.Valid f) ?_
  intro S ih l k t i ok
  rcases l with _|⟨b,l⟩
  · simp only [rule] at ok
    change num k + num t = num i
    rcases ok with ⟨a,b⟩|⟨u,v,e,g,h⟩
    · omega
    · have e' : num u + num t = num v := ih _ _ _ _ h
      omega
  let m := P.tm b
  let y := P.input f x (num k) b
  change state m y (num t) = l.1 ∧ sym m y (num t) (offset l.2.2 (num i)) = l.2.1
  simp only [rule] at ok
  rcases ok with ⟨time,start,c⟩|⟨u,z,j,q,a,c,s,time,hz,head,cell,nq,shift,update⟩
  · rw [time,start_cell]
    refine ⟨start.symm,?_⟩
    rcases c with ⟨sg,nz,e⟩|⟨pos,h⟩
    · simp [initial,sg,nz,e]
    · have no : ¬(l.2.2 = true ∧ num i ≠ 0) := by rcases pos with s|s <;> simp [s]
      rw [initial,ite_eq_right no]
      apply Shape.cell_sound (P.store_sound f total S ih (num k)) (P.tape b)
      simpa only [past,history_size] using h
  · have prev (r : Label (State m)) (w : Dig (d+1) x)
        (h : P.item (some ⟨b,r⟩) k u w ∈ S) :
        state m y (num u) = r.1 ∧ sym m y (num u) (offset r.2.2 (num w)) = r.2.1 := ih _ _ _ _ h
    obtain ⟨e,h⟩ := prev _ _ head
    have v := (prev _ _ cell).2
    change state m y (num u) = q at e
    change sym m y (num u) (offset false (num z)) = a at h
    change sym m y (num u) (offset s (num j)) = c at v
    rw [hz,(offset_zero false 0).mpr rfl] at h
    rw [←time,←next_state m y,next_cell m y,e,h]
    change (machine m).next q a = l.1 at nq
    change offset s (num j) = offset l.2.2 (num i) + (machine m).move q a at shift
    rw [nq,←shift,v]
    simp only [offset_zero]
    exact ⟨trivial,update.elim (fun p => by rw [ite_eq_left p.1,p.2])
      (fun p => by rw [ite_eq_right p.1,p.2])⟩

theorem added (a b : ℕ) (lt : a+b < limit (d+1) x) :
    (P.store x (P.table last d x)).sum a b (a+b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add] at lt ⊢
    obtain ⟨u,hu⟩ := num_onto (d:=d+1) (m:=x.length+2) (k:=0) (Nat.zero_lt_of_lt lt)
    obtain ⟨v,hv⟩ := num_onto lt
    exact ⟨u,v,v,hu,hv,hv,P.closed last (l:=none) (.inl ⟨hu,rfl⟩)⟩
  | succ a ih =>
    obtain ⟨u,v,w,hu,hv,hw,h⟩ := ih (by omega)
    obtain ⟨j,hj⟩ := num_onto (d:=d+1) (m:=x.length+2) (k:=a+1) (show a+1 < limit (d+1) x by omega)
    obtain ⟨z,hz⟩ := num_onto lt
    exact ⟨j,v,z,hj,hv,hz,P.closed last (l:=none) (.inr ⟨u,w,by omega,by omega,h⟩)⟩

end Schedule
end TTG.FO
