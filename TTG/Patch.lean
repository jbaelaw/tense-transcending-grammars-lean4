import TTG.Nine
import TTG.Selection

/-! A finite correction actually changes only the readout of a grammar. This
also proves finite satisfiability of every list in the second-order problem. -/
noncomputable section
open scoped Classical
open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TTG
namespace FO.Def
variable {V : Type} {r : ℕ} {a : Fin r → ℕ}

theorem suffix (w : Word) (i : V) (want : Bool) :
    Def true (a:=a) (V:=V) (fun x _ v =>
      (x.drop (v i).val = w ↔ want = true)) := by
  induction w generalizing V want with
  | nil =>
    have l : Def true (a:=a) (V:=V) (fun x _ v =>
        (v i).val = x.length+1 ∨ ∃ y : Vec 1 (Pos x),
          (v i).val + 1 = (y 0).val ∧ (y 0).val = x.length+1) := by
      refine or (digitLast i) ?_
      apply exVec
      exact and (digitSucc (Sum.inr i) (Sum.inl (0:Fin 1))) (digitLast (Sum.inl 0))
    cases want
    · have h : Def true (a:=a) (V:=V) (fun x _ v => ∃ b, x[(v i).val]? = some b) := by
        apply someFinite
        intro b
        exact digitInput i (some b)
      apply h.iff
      intro x S v
      simp [List.drop_eq_nil_iff]
      by_cases e : (v i).val < x.length
      · rw [List.getElem?_eq_getElem e]
        cases x[(v i).val] <;> simp [e]
      · simp [e]
    · apply l.iff
      intro x S v
      simp only [List.drop_eq_nil_iff,iff_true]
      constructor
      · rintro (e|⟨y,e,f⟩) <;> omega
      · intro le
        have := (v i).isLt
        by_cases e : (v i).val = x.length+1
        · exact .inl e
        · exact .inr ⟨fun _ => ⟨x.length+1,by omega⟩,by simp; omega,rfl⟩
  | cons c w ih =>
    have sub (b : Bool) : Def true (a:=a) (V:=V) (fun x _ v =>
        ∃ y : Vec 1 (Pos x), (v i).val+1 = (y 0).val ∧ (x.drop (y 0).val = w ↔ b = true)) := by
      apply exVec
      exact and (digitSucc (Sum.inr i) (Sum.inl (0:Fin 1))) (ih (Sum.inl 0) b)
    have same : ∀ (x : Word) (k : ℕ), x.drop k = c::w ↔
        x[k]? = some c ∧ x.drop (k+1) = w := by
      intro x k
      rw [←List.head?_drop, ←List.drop_drop]
      generalize x.drop k = z
      cases z <;> simp
    have next (x : Word) (p : Pos x) (ok : x[p.val]? = some c) (b : Bool) :
        (∃ y : Vec 1 (Pos x), p.val+1 = (y 0).val ∧ (x.drop (y 0).val = w ↔ b = true)) ↔
          (x.drop (p.val+1) = w ↔ b = true) := by
      have lt : p.val < x.length := (List.getElem?_eq_some_iff.mp ok).choose
      exact ⟨by rintro ⟨y,e,h⟩; rw [e]; exact h,fun h => ⟨fun _ => ⟨_,by omega⟩,rfl,h⟩⟩
    cases want
    · have bad : Def true (a:=a) (V:=V) (fun x _ v => x[(v i).val]? ≠ some c) := by
        apply (or (digitInput i none) (digitInput i (some (!c)))).iff
        intro x S v
        cases x[(v i).val]? with
        | none => simp
        | some d => cases d <;> cases c <;> decide
      apply (bad.or (sub false)).iff
      intro x S v
      rw [same]
      by_cases e : x[(v i).val]? = some c
      · rw [next x _ e]; simp [e]
      · simp [e]
    · apply (and (digitInput i (some c)) (sub true)).iff
      intro x S v
      rw [same]
      simp only [iff_true]
      apply and_congr_right
      intro h
      simpa using next x _ h true

theorem matchesWord (w : Word) (want : Bool) : Def true (a:=a) (V:=Fin 0)
    (fun x _ _ => (x = w ↔ want = true)) := by
  have h : Def true (a:=a) (V:=Fin 0) (fun x _ _ => ∃ y : Vec 1 (Pos x),
      (y 0).val = 0 ∧ (x.drop (y 0).val = w ↔ want = true)) := by
    apply exVec
    exact and (digitZero (Sum.inl (0:Fin 1))) (suffix w (Sum.inl 0) want)
  apply h.iff
  intro x S v
  constructor
  · rintro ⟨z,e,hz⟩
    simpa [e] using hz
  · exact fun hx => ⟨fun _ => 0,rfl,by simpa⟩

end FO.Def

theorem patch (g : Grammar) (w : Bits) (v : Bool) :
    ∃ h : Grammar, ∀ x, h.run x = if x = w then v else g.run x := by
  obtain ⟨Y,hy⟩ := FO.Def.matchesWord (a:=g.arity) w true 0 id
  obtain ⟨N,hn⟩ := FO.Def.matchesWord (a:=g.arity) w false 0 id
  let F := g.program
  let R := Formula.disj (Formula.conj Y (if v then .truth else .falsity)) (.conj N F.readout)
  let H : Program (wordSignature g.arity) := ⟨F.rule,R⟩
  refine ⟨⟨_,g.positive,_,H⟩,fun x => ?_⟩
  have same (n : ℕ) : H.stage (wordInput x) n = F.stage (wordInput x) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Program.stage,Program.stage,ih]; rfl
  apply Bool.eq_iff_iff.mpr
  change H.output (wordInput x) = true ↔ (if x=w then v else F.output (wordInput x)) = true
  rw [Program.output_true_iff,Program.leastFixedPoint,same]
  change R.Holds (wordInput x) (F.leastFixedPoint (wordInput x)) Fin.elim0 ↔ _
  by_cases e : x=w <;> cases v <;>
    simp [R,Formula.Holds,hy,hn,e,Program.output_true_iff]

structure Problem where
  n : ℕ
  F : Circuit n

def passes (g : Grammar) (p : Problem) : Prop :=
  let r := sectionAt (Front.reads g) p.F
  r = Boolean.returned p.F.eval (Boolean.act r)
def passSet (g : Grammar) := {p | passes g p}

theorem passes_iff (g : Grammar) (p : Problem) :
    p ∈ passSet g ↔ ∀ u, Front.reads g ⟨p.n,p.F,u⟩ = Query.yes ⟨p.n,p.F,u⟩ :=
  (Boolean.semantic_unique p.F.eval (sectionAt (Front.reads g) p.F)).2.trans funext_iff

theorem finite_patch (g : Grammar) (s : Finset Query) :
    ∃ h : Grammar, ∀ q, Front.reads h q = if q ∈ s then q.yes else Front.reads g q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g,by simp⟩
  | insert q s _ ih =>
    obtain ⟨h,e⟩ := ih
    obtain ⟨k,hk⟩ := patch h (Front.encode q) q.yes
    refine ⟨k,fun a => ?_⟩
    have he : Front.reads k a = if Front.encode a = Front.encode q then q.yes else Front.reads h a := hk _
    rw [he,e]
    by_cases z : a = q
    · subst a; simp
    · simp [Front.encode_inj.eq_iff,z]

theorem enlarge (g : Grammar) (s : Finset Problem) :
    ∃ h : Grammar, passSet g ∪ (s : Set Problem) ⊆ passSet h := by
  let queries (p : Problem) := Finset.univ.image (fun u : EtaVoyage.Tense p.n => Query.mk p.n p.F u)
  obtain ⟨h,e⟩ := finite_patch g (s.biUnion queries)
  refine ⟨h,fun p hp => (passes_iff _ _).mpr (fun u => ?_)⟩
  rw [e]
  split
  · rfl
  next no =>
    rcases hp with a|a
    · exact (passes_iff _ _).mp a _
    · exact False.elim (no (Finset.mem_biUnion.mpr ⟨p,a,Finset.mem_image.mpr ⟨u,by simp,rfl⟩⟩))

theorem universal : Front.Fixed ↔ ∃ g : Grammar, ∀ p, p ∈ passSet g := by
  apply exists_congr
  intro g
  rw [fixed_iff]
  exact ⟨fun e p => (passes_iff g p).mpr (fun _ => congrFun e _),
    fun h => funext fun q => (passes_iff g ⟨q.n,q.F⟩).mp (h _) q.u⟩

theorem pass_maximality :
    Front.Fixed ↔ ∃ D, MaximalMember (Set.range passSet) D := by
  rw [universal]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨_,⟨g,rfl⟩,fun E _ sub => Set.Subset.antisymm (fun p _ => h p) sub⟩
  · rintro ⟨_,⟨g,rfl⟩,maximal⟩
    refine ⟨g,fun p => ?_⟩
    obtain ⟨h,sub⟩ := enlarge g {p}
    rw [←maximal _ ⟨h,rfl⟩ (fun _ a => sub (.inl a))]
    exact sub (.inr (Finset.mem_singleton_self _))

def reject : Grammar := ⟨1,by decide,fun _ => 0,⟨fun _ => .falsity,.falsity⟩⟩

theorem pass_finite : FiniteCharacter (Set.range passSet) ↔ Front.Fixed := by
  rw [universal]
  constructor
  · intro fc
    have ok : Fits (Set.range passSet) Set.univ := by
      apply fc
      intro s _
      obtain ⟨g,sub⟩ := enlarge reject s
      exact ⟨_,⟨g,rfl⟩,fun _ h => sub (.inr h)⟩
    obtain ⟨_,⟨g,rfl⟩,sub⟩ := ok
    exact ⟨g,fun _ => sub trivial⟩
  · rintro ⟨g,h⟩ D _
    exact ⟨_,⟨g,rfl⟩,fun p _ => h p⟩

end TTG
