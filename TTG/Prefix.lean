import TTG.Uniform

/-! The clause-list circuit for an input x has one input wire per bit of x.
Unused input wires are allowed. This permits exactly |x| calls, even when
the input contains no clauses or an empty clause. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
open EtaVoyage (Tense Assignment)
namespace TTG.Front
open Boolean

abbrev width (φ : CNF) := (encodeCNF φ).length
def circuit (φ : CNF) : Circuit (width φ) := .clauses φ (cnfVarBound_le_encodeCNF φ)
def pin (n : ℕ) (w : Bits) : Tense n := fun i => w[i.val]?
def query (φ : CNF) (w : Bits) : Query := ⟨_,circuit φ,pin (width φ) w⟩

theorem take_of_extends {n : ℕ} {w : Bits} {a : Assignment n}
    (h : Tense.Extends (pin n w) a) (lim : w.length ≤ n) :
    (List.ofFn a).take w.length = w := by
  apply List.ext_getElem
  · simp [lim]
  · intro i h1 h2
    have hi : i < n := by omega
    rw [List.getElem_take,List.getElem_ofFn]
    exact h ⟨i,hi⟩ _ (List.getElem?_eq_getElem h2)

theorem pin_injective {n : ℕ} {w v : Bits} (hw : w.length ≤ n) (hv : v.length ≤ n)
    (e : pin n w = pin n v) : w = v := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < n
  · exact congrFun e ⟨i,h⟩
  · simp [List.getElem?_eq_none (show w.length ≤ i by omega),
          List.getElem?_eq_none (show v.length ≤ i by omega)]

theorem first_hole {n : ℕ} {w : Bits} (h : Open (pin n w)) :
    (first (pin n w) h).val = w.length := by
  have lower : w.length ≤ (first (pin n w) h).val :=
    List.getElem?_eq_none_iff.mp (vacant _ h)
  have lt := lower.trans_lt (first (pin n w) h).isLt
  refine Nat.le_antisymm ?_ lower
  have ok : (⟨w.length,lt⟩ : Fin n) ∈ Tense.holes (pin n w) := by
    simp [Tense.holes,pin]
  exact Finset.min'_le _ _ ok

theorem available {n : ℕ} {w : Bits} (h : w.length < n) : Open (pin n w) :=
  ⟨⟨w.length,h⟩,by simp [Tense.holes,pin]⟩

theorem extend {n : ℕ} {w : Bits} (h : Open (pin n w)) (b : Bool) :
    child (pin n w) h b = pin n (w++[b]) := by
  funext i
  rw [child,Tense.refine]
  change (if i = first _ h then some b else w[i.val]?) = (w++[b])[i.val]?
  have e := first_hole h
  split
  next hi => rw [hi,e]; simp
  next hi =>
    have ne : i.val ≠ w.length := fun k => hi (Fin.ext (k.trans e.symm))
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (List.getElem?_append_left lt).symm
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]

theorem end_value {n : ℕ} (F : EtaVoyage.Formula n) (v : Bits) (h : v.length = n) :
    Truth F (pin n v) = F (fill (pin n v)) := by
  apply full
  intro k
  have e := first_hole k
  have := (first (pin n v) k).isLt
  omega

theorem exact_length (φ : CNF) (v : Bits) (h : v.length = width φ) :
    (query φ v).yes = cnfSatBool v φ := by
  change Truth (circuit φ).eval (pin _ v) = _
  rw [end_value _ v h]
  have e : List.ofFn (fill (pin (width φ) v)) = v := by
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp [fill,pin,h2]
  simp [circuit,Circuit.eval,e]

theorem possible (φ : CNF) (w : Bits) (lim : w.length ≤ width φ) :
    (query φ w).yes = true ↔
    ∃ v : Bits, (w++v).length ≤ width φ ∧ cnfSatBool (w++v) φ = true := by
  change Truth (circuit φ).eval (pin _ w) = true ↔ _
  rw [Truth,EtaVoyage.viableBool_eq_true,EtaVoyage.viable_iff]
  constructor
  · rintro ⟨a,h,ext⟩
    refine ⟨(List.ofFn a).drop w.length,?_⟩
    have e : w ++ (List.ofFn a).drop w.length = List.ofFn a := by
      simpa only [take_of_extends ext lim] using List.take_append_drop w.length (List.ofFn a)
    rw [e,List.length_ofFn]
    exact ⟨le_rfl,h⟩
  · rintro ⟨v,_,h⟩
    let a := decodeAssignment (w++v)
    refine ⟨restrict (width φ) a,?_,?_⟩
    · exact (Circuit.agrees_on_cnf φ (cnfVarBound_le_encodeCNF φ) a).mpr
        ((cnfSatBool_iff _ _).mp h)
    · intro i b e
      change w[i.val]? = some b at e
      have lt := (List.getElem?_eq_some_iff.mp e).choose
      simp only [restrict,a,decodeAssignment,List.getD_eq_getElem?_getD,
        List.getElem?_append_left lt,e,Option.getD_some]

theorem root_yes (φ : CNF) : (query φ []).yes = true ↔ SAT φ := by
  have e : (query φ []).body = φ := by
    have flat (l : List (Fin (width φ))) : l.flatMap (fun _ => ([] : List Clause)) = [] := by
      induction l <;> simp_all
    simp [query,Query.body,Circuit.query,circuit,Circuit.checks,Circuit.pins,pin,flat]
  rw [← Query.sat,e]

/-- Two disjoint streams. One gives the current question. The other records
the query with its leftmost vacant input set to zero. -/
structure Fields where
  header : Bits
  main : Bits
  left : Bits

def fieldsFront (x w : Bits) : Fields :=
  ⟨false :: (x ++ (List.ofFn fun i : Fin x.length => (w[i.val]?).isSome) ++
    (List.ofFn fun i : Fin x.length => (w[i.val]?).getD false)),
   WordRule.code x w, WordRule.code x (w++[false])⟩

def closedLeft (q : Query) : Query :=
  if h : Open q.u then ⟨_,q.F,child q.u h false⟩ else q

def fieldsOther (q : Query) : Fields :=
  ⟨true :: q.encode, WordRule.code (encodeCNF q.body) [],
    WordRule.code (encodeCNF (closedLeft q).body) []⟩

def FrontOf (q : Query) (a : CNF × Bits) := a.2.length ≤ width a.1 ∧ q = query a.1 a.2

theorem unique {φ ψ : CNF} {u v : Bits} (hu : u.length ≤ width φ) (hv : v.length ≤ width ψ)
    (e : query φ u = query ψ v) : φ = ψ ∧ u = v := by
  have eq : φ = ψ := by
    let extract : {n : ℕ} → Circuit n → CNF
      | _, .clauses f _ => f
      | _, _ => ⟨[]⟩
    exact congrArg (fun q => extract q.F) e
  subst ψ
  have p : pin (width φ) u = pin (width φ) v := by
    have h := congrArg (fun q => (⟨q.n,q.u⟩ : Σ n, Tense n)) e
    exact eq_of_heq (Sigma.mk.inj h).2
  exact ⟨rfl,pin_injective hu hv p⟩

def fields (q : Query) : Fields :=
  if h : ∃ a, FrontOf q a then fieldsFront (encodeCNF h.choose.1) h.choose.2 else fieldsOther q

theorem at_front (φ : CNF) (w : Bits) (h : w.length ≤ width φ) :
    fields (query φ w) = fieldsFront (encodeCNF φ) w := by
  have ex : ∃ a, FrontOf (query φ w) a := ⟨(φ,w),h,rfl⟩
  unfold fields
  rw [dite_eq_left ex]
  obtain ⟨e,g⟩ := unique h ex.choose_spec.1 ex.choose_spec.2
  rw [←e,←g]

def pack (c : Fields) := pairBits c.header (pairBits c.main c.left)
def encode (q : Query) := pack (fields q)

theorem encode_inj : Function.Injective encode := by
  intro q r e
  obtain ⟨h,t⟩ := pairBits_inj e
  have main := (pairBits_inj t).1
  unfold fields at h main
  split at h <;> split at h
  · rename_i a b
    rw [dite_eq_left a,dite_eq_left b] at main
    have x : encodeCNF a.choose.1 = encodeCNF b.choose.1 := by
      simpa [fieldsFront] using congrArg WordRule.input main
    have v : a.choose.2 = b.choose.2 := by
      simpa [fieldsFront] using congrArg WordRule.past main
    have eq := (Wire.cnf_split (v:=[]) (w:=[]) (by simpa using x)).1
    exact a.choose_spec.2.trans ((congrArg₂ query eq v).trans b.choose_spec.2.symm)
  · cases h
  · cases h
  · exact Query.encode_injective (List.cons.inj h).2

end TTG.Front
