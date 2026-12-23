import Note.Uniform

noncomputable section
open scoped Classical
open NPComplete.CookLevin Polynomial
open EtaVoyage (Assignment Tense)
namespace Note

abbrev root := input (id : Word → Word)
theorem pair_machine {V : Word → Word → Bool}
    (h : ∀ {A : World} {x w : A.I → Word}, W A x → W A w →
      Bit A (fun i => V (x i) (w i))) : WordRule.Efficient V := by
  have x := raw WordRule.paired
  exact (Bit.congr (h x.first x.second) (g:=fun i : Word × Word => V i.1 i.2) (by
    rintro ⟨i,j⟩
    simp only [WordRule.paired,(pair_undo i j).1,(pair_undo i j).2])).tm

def padTest (V : WordRule.Verifier) (x w : Word) : Bool :=
  decide (∃ i < w.length + 1, V x (w.take i) = true)

theorem pad_machine (V : WordRule.Verifier) (h : WordRule.Efficient V) :
    WordRule.Efficient (padTest V) := by
  obtain ⟨g,e⟩ := TTG.compile h
  apply pair_machine
  intro A x w a b
  apply Test.bit
  apply Test.bex (b.len.add (.const 1))
  intro D m i c _
  exact (((a.pull m).pair ((b.pull m).take c)).grammar g).test.iff (fun d =>
    (congrArg (· = true) (e (x (m d),(w (m d)).take (i d)))).to_iff)

/-- Turn variable-length witnesses into the fixed number of input wires in
the unrolling lemma. Every prefix is checked, including the empty one. -/
theorem reduce_np {L : Word → Prop} (h : InNP id L) :
    ∃ (p : Polynomial ℕ) (C : Word → Net), Printed C ∧ N root C ∧
    ∀ x, (C x).Valid ∧ (C x).n = p.eval x.length ∧
      (L x ↔ ∃ w : Assignment (C x).n, (C x).value w = true) := by
  obtain ⟨p,V,ok,fast⟩ := h
  obtain ⟨c,printed,m,corr⟩ := print_unroll (length:=fun x => p.eval x.length)
    (pad_machine V fast) (Calc.poly p (Calc.size root))
  refine ⟨p,c,printed,m,fun x => ⟨(corr x).1,(corr x).2.1,?_⟩⟩
  have n := (corr x).2.1
  rw [ok]
  constructor
  · rintro ⟨w,len,yes⟩
    change w.length ≤ p.eval x.length at len
    let y := w ++ List.replicate ((c x).n-w.length) false
    have ey : y.length = (c x).n := by simp [y];omega
    let a : Assignment (c x).n := fun i => atB y i
    have ea : List.ofFn a = y := by
      apply word_ext (by simp [ey])
      intro i lt
      simp only [List.length_ofFn] at lt
      simp [a,atB,lt]
    refine ⟨a,?_⟩
    rw [Net.value,ea,(corr x).2.2 _ (ey.trans n),padTest,decide_eq_true_eq]
    exact ⟨w.length,by omega,by simpa [y] using yes⟩
  · rintro ⟨a,win⟩
    rw [Net.value,(corr x).2.2 _ (by simp [n]),padTest,decide_eq_true_eq] at win
    obtain ⟨i,_,t⟩ := win
    exact ⟨_,by simp [n],t⟩

def pinsOK (x w : Word) :=
  ∀ i < (Net.parse x).n, atB (trailer x) (2*i) = true →
    atB w i = atB (trailer x) (2*i+1)

def verify (x w : Word) := decide (Valid x ∧ w.length = (Net.parse x).n ∧
    pinsOK x w ∧ (Net.parse x).eval w = true)

theorem verify_fast : WordRule.Efficient verify := by
  apply pair_machine
  intro A x w a b
  have p := a.parse
  apply Test.bit
  refine a.valid.and ((b.len.eq p.n).and (Test.and ?_ (p.eval b).test))
  unfold pinsOK
  apply Test.ball p.n
  intro D m j c _
  have r := (Calc.const 2).mul c
  exact (a.tail.at' m _ r).test.imp ((b.at' m _ c).eq (a.tail.at' m _ (r.add (.const 1))))

theorem match_correct (x : Word) (a : Assignment (Net.parse x).n) :
    pinsOK x (List.ofFn a) ↔ Tense.Extends (trits (Net.parse x).n (trailer x)) a := by
  have bit (i : Fin (Net.parse x).n) :
      atB (List.ofFn a) i.val = a i := by simp [atB,i.isLt]
  constructor
  · intro ok i b e
    simp only [trits] at e
    split at e
    next h =>
      exact (bit i).symm.trans ((ok _ i.isLt h).trans (Option.some.inj e))
    next => contradiction
  · intro ok j lt h
    rw [bit ⟨j,lt⟩]
    exact ok _ _ (by simp [trits,h])

theorem inNP : InNP id (fun x => total x = true) := by
  refine ⟨X,verify,?_,verify_fast⟩
  intro x
  change total x = true ↔ ∃ w, w.length ≤ Polynomial.eval x.length X ∧ verify x w = true
  rw [total]
  split
  next ok =>
    change TTG.Boolean.Truth (Net.parse x).value (trits _ (trailer x)) = true ↔ _
    rw [TTG.Boolean.Truth,EtaVoyage.viableBool_eq_true,EtaVoyage.viable_iff]
    have lim : (Net.parse x).n ≤ x.length := by
      have size := congrArg List.length ok.2
      simp only [Request.code,parse,pack,List.length_append] at size
      have le := (Net.parse x).code_size.2
      omega
    constructor
    · rintro ⟨a,win,ext⟩
      exact ⟨List.ofFn a,by simp [lim],decide_eq_true ⟨ok,List.length_ofFn,(match_correct x a).mpr ext,win⟩⟩
    · rintro ⟨w,_,v⟩
      rw [verify,decide_eq_true_eq] at v
      obtain ⟨_,len,f,win⟩ := v
      let a : Assignment (Net.parse x).n := fun i => atB w i
      have eq : List.ofFn a = w := by
        apply word_ext (by simp [len])
        intro i lt
        simp only [List.length_ofFn] at lt
        simp [a,atB,lt]
      exact ⟨a,by rw [Net.value,eq];exact win,(match_correct x a).mp (by rw [eq];exact f)⟩
  next no => simp [verify,no]

theorem of_equality (eq : TTG.P = TTG.NP) : TTG.Poly id total := by
  have h : (fun x => total x = true) ∈ TTG.NP := inNP
  rw [←eq] at h
  obtain ⟨f,c,e⟩ := h
  exact (show f = total from funext fun i => Bool.eq_iff_iff.mpr (e i)) ▸ c

end Note
