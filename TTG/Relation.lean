import TTG.ReturnCNF

noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense Assignment)
namespace TTG.Compare
open Probe Boolean

variable {n : ℕ} {F : Circuit n} {u v : Tense n} {z w : Val}

theorem flag_correct (b : Bool) (blk : Block F u b z)
    (goal : w (flag b) = true ↔ ¬ EtaVoyage.viable F.eval u)
    (le : z (flag b) = true → w (flag b) = true) : w (flag b) = z (flag b) := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun bad => ?_,le⟩
  by_contra no
  exact (goal.mp bad) ⟨_,represents ⟨_,F,u⟩ _ (blk.1 (Bool.eq_false_iff.mpr no))⟩

theorem segment_correct (b : Bool) (blk : Block F u b z)
    (goal : z (flag b) = true ↔ ¬ EtaVoyage.viable F.eval u)
    (eq : view n b w = canonical F.eval u)
    (le : ∀ i : Fin n, (∀ j < i, view n b w j = view n b z j) →
      view n b z i = true → view n b w i = true) :
    view n b w = view n b z := by
  by_cases sat : EtaVoyage.viable F.eval u
  · have zero : z (flag b) = false :=
      Bool.eq_false_iff.mpr (fun e => goal.mp e sat)
    have ok : Wins F.eval u (view n b z) := represents ⟨_,F,u⟩ _ (blk.1 zero)
    have min : toLex (view n b w) ≤ toLex (view n b z) := by
      rw [eq]; exact (canonical_min F.eval sat).2 _ ok
    rcases min.eq_or_lt with e|lt
    · exact toLex.injective e
    · obtain ⟨i,g,h⟩ := lt
      have bits : view n b w i = false ∧ view n b z i = true := Bool.lt_iff.mp h
      exact (Bool.false_ne_true (bits.1.symm.trans (le i g bits.2))).elim
  · rw [blk.2 (goal.mpr sat),eq,canonical,dite_eq_right sat]
    rfl

theorem test_bound (F : Circuit n) (u v : Tense n) : testPos n < Front.width (matrix F u v) :=
  stamp_bound _ _

theorem lookup_correct (h : least (matrix F u v) z) :
    z (testPos n) = false ↔ canonical F.eval u = canonical F.eval v := by
  obtain ⟨w,hw,wu,wv,su,sv,mark⟩ := candidate F u v
  obtain ⟨⟨zu,zv⟩,test⟩ := (valid_iff _ _ _ _).mp h.1
  have low (i : ℕ) (hi : i ≤ testPos n) := h.2 w hw i (hi.trans_lt (test_bound F u v))
  unfold testPos at low
  have a : w 0 = z 0 :=
    flag_correct false zu wu (low 0 (by omega) (by intro j lt;omega))
  have b : w 1 = z 1 :=
    flag_correct true zv wv (low 1 (by omega) (fun j lt => by rw [show j=0 by omega];exact a))
  have two (j) (hj : j < 2) : w j=z j := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> assumption
  have left : view n false w = view n false z := by
    apply segment_correct false zu (by change z 0 = true ↔ _; rw [←a,wu]) su
    intro i prev
    change z (slot n false i.val) = true → w (slot n false i.val) = true
    simp only [slot,i.isLt,ite_true,Bool.false_eq_true,ite_false]
    apply low _ (by omega)
    intro j lt
    by_cases e : j < 2
    · exact two _ e
    · let t : Fin n := ⟨j-2,by omega⟩
      have q : slot n false t = j := by simp [slot,t.isLt]; unfold t; simp; omega
      rw [←q]
      exact prev t (by change j-2 < i.val;omega)
  have early (j) (hj : j < n+2) : w j=z j := by
    by_cases e : j < 2
    · exact two _ e
    · let t : Fin n := ⟨j-2,by omega⟩
      have q : slot n false t = j := by simp [slot,t.isLt]; unfold t; simp; omega
      rw [←q]
      exact congrFun left t
  have right : view n true w = view n true z := by
    apply segment_correct true zv (by change z 1 = true ↔ _; rw [←b,wv]) sv
    intro i prev
    change z (slot n true i.val) = true → w (slot n true i.val) = true
    simp only [slot,i.isLt,ite_true]
    apply low _ (by omega)
    intro j lt
    by_cases e : j < n+2
    · exact early _ e
    · let t : Fin n := ⟨j-(n+2),by omega⟩
      have q : slot n true t = j := by simp [slot,t.isLt]; unfold t; simp; omega
      rw [←q]
      exact prev t (by change j-(n+2) < i.val;omega)
  refine ⟨fun no => su.symm.trans (left.trans ((test no).trans (right.symm.trans sv))),?_⟩
  intro agree
  have zero := mark.mpr agree
  have prior (j) (hj : j < testPos n) : w j=z j := by
    unfold testPos at hj
    by_cases e : j < n+2
    · exact early _ e
    · let t : Fin n := ⟨j-(n+2),by omega⟩
      have q : slot n true t = j := by simp [slot,t.isLt]; unfold t; simp; omega
      rw [←q]
      exact congrFun right t
  exact Bool.eq_false_iff.mpr fun yes =>
    Bool.false_ne_true (zero.symm.trans (low _ le_rfl prior yes))

def Adj (u v : Tense n) (i : Fin n) := u = Tense.empty ∧ v = Tense.refine u i false

def triple (F : Circuit n) (u v : Tense n) : Bits :=
  if h : ∃ i, Adj u v i then bitCode ⟨n,F,u⟩ h.choose else
    ask (testPos n) (false :: pairBits (Query.encode ⟨n,F,u⟩) (Query.encode ⟨n,F,v⟩)) (matrix F u v)

theorem on_child (F : Circuit n) (i : Fin n) :
    triple F Tense.empty (Tense.refine Tense.empty i false) =
      bitCode ⟨n,F,Tense.empty⟩ i := by
  have ex : ∃ j, Adj (Tense.empty : Tense n) (Tense.refine Tense.empty i false) j := ⟨i,rfl,rfl⟩
  have e : ex.choose = i := by
    by_contra ne
    have eq := congrFun ex.choose_spec.2 i
    simp [Tense.refine,Tense.empty,Ne.symm ne] at eq
  rw [triple,dite_eq_left ex,e]

def relates (g : Grammar) (F : Circuit n) (u v : Tense n) := g.run (triple F u v) = true
def UniformRelation := ∃ g : Grammar, ∀ n (F : Circuit n),
    Axioms (relates g F) ∧ Star F.eval (relates g F)

theorem relation_iff : P = NP ↔ UniformRelation := by
  constructor
  · intro eq
    obtain ⟨G,ok⟩ := probe eq
    obtain ⟨g,hg⟩ := compile (Transport.neg G.fast)
    refine ⟨g,fun n F => ?_⟩
    have e : relates g F = related (canonical F.eval) := by
      funext u v
      apply propext
      have neg (x : Bits) : g.run x = !(G.run x) := hg x
      rw [relates,neg,Bool.not_eq_true']
      unfold triple
      split
      next ex =>
        obtain ⟨a,b⟩ := ex.choose_spec
        rw [certified G ok]
        exact (equivalent_child (canonical_saves F.eval) u ex.choose
          (congrFun a ex.choose) false).symm.trans
          (congrArg (related (canonical F.eval) u) b.symm).to_iff
      next =>
        have sat : SAT (matrix F u v) := by
          obtain ⟨z,h,_⟩ := candidate F u v; exact ⟨z,h⟩
        obtain ⟨z,h,l⟩ := (ok _ (false :: pairBits (Query.encode ⟨n,F,u⟩)
          (Query.encode ⟨n,F,v⟩)) _ (test_bound F u v)).1 sat
        rw [←l]
        exact lookup_correct h
    rw [e]
    exact relation_of_selector (canonical_saves _) (canonical_solves _)
  · rintro ⟨g,h⟩
    obtain ⟨b,hb⟩ := compile (Transport.neg g.fast)
    apply test_roots (g:=b)
    intro φ sat
    let F := Front.circuit φ
    obtain ⟨R,law⟩ := h _ F
    have eq : point b F Tense.empty = R.E Tense.empty := by
      funext i
      have neg (x : Bits) : b.run x = !(g.run x) := hb x
      have d := R.direction Tense.empty i rfl false
      rw [relates,on_child] at d
      change b.run (bitCode ⟨_,F,Tense.empty⟩ i) = _
      rw [neg]
      exact Bool.eq_iff_iff.mpr (by simpa using not_congr d)
    change F.eval (point b F Tense.empty) = true
    rw [eq]
    exact R.solves F.eval law Tense.empty ((Front.root_yes φ).mpr sat)

end TTG.Compare
