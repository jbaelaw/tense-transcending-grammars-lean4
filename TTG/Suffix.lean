import TTG.Pool
import TTG.Lookup

/-! Recognizing a bounded number of trailing unit clauses directly on the
ordered bit string. The support bound is fixed, the indices are unbounded. -/
noncomputable section
open scoped Classical
open NPComplete.CookLevin
namespace TTG.Sparse
open FO

abbrev Pin := ℕ × Bool
def unit (i : ℕ) (b : Bool) : Clause := ⟨[if b then .pos i else .neg i]⟩
def packet (i : ℕ) (b : Bool) : Bits :=
  [false,true,!b] ++ List.replicate i false ++ [true]

theorem enc (i : ℕ) (b : Bool) : encodeClause (unit i b) = packet i b := by
  have e (n : ℕ) : NPComplete.BitEncoding.encodeNat n = List.replicate n false ++ [true] := by
    induction n with
    | zero => rfl
    | succ k ih => rw [NPComplete.BitEncoding.encodeNat_succ,ih,List.replicate_succ]; rfl
  cases b <;> simp [encodeClause,unit,NPComplete.BitEncoding.encodeList,packet,
    NPComplete.SAT.encodeLiteral,e]

theorem packet_unique {i j : ℕ} {a b : Bool} {s t : Bits}
    (h : s ++ packet i a = t ++ packet j b) : i = j ∧ a = b ∧ s = t := by
  have e := congrArg List.reverse h
  simp [packet,List.append_assoc] at e
  have go : ∀ m n : ℕ, ∀ c d : Bool,
      List.replicate m false ++ c::true::false::s.reverse =
      List.replicate n false ++ d::true::false::t.reverse → m=n ∧ c=d ∧ s=t := by
    intro m
    induction m with
    | zero =>
      rintro (_|n) c d f
      · simpa using f
      · cases n <;> cases c <;> cases d <;> simp [List.replicate_succ] at f
    | succ m ih =>
      rintro (_|n) c d f
      · cases m <;> cases c <;> cases d <;> simp [List.replicate_succ] at f
      · simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at f
        simpa using ih n c d f
  simpa using go i j (!a) (!b) e

def Block (x : Bits) (s e i : Pos x) (b : Bool) : Prop :=
  ∃ p q r t : Pos x, s.val+1=p.val ∧ p.val+1=q.val ∧ q.val+1=r.val ∧
    r.val+i.val=t.val ∧ t.val+1=e.val ∧
    x[s.val]?=some false ∧ x[p.val]?=some true ∧ x[q.val]?=some (!b) ∧
    x[t.val]?=some true ∧
    ∀ z : Pos x, z < r ∨ ¬z < t ∨ x[z.val]?=some false

theorem block_split {x : Bits} {s e i : Pos x} {b : Bool} (h : Block x s e i b)
    (le : e.val ≤ x.length) : x.take e.val = x.take s.val ++ packet i.val b := by
  obtain ⟨p,q,r,t,a,c,d,f,g,hs,hp,hq,ht,z⟩ := h
  have step (j : ℕ) (v : Bool) (k : x[j]? = some v) : x.take (j+1) = x.take j ++ [v] := by
    rw [List.take_add_one,k];rfl
  have zeros : x.take t.val = x.take r.val ++ List.replicate i.val false := by
    have aux (k : ℕ) (hk : k ≤ i.val) :
        x.take (r.val+k) = x.take r.val ++ List.replicate k false := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hz : x[r.val+k]? = some false := by
          let m : Pos x := ⟨r.val+k,by omega⟩
          exact ((z m).resolve_left (by change ¬r.val+k < r.val; omega)).resolve_left
            (not_not.mpr (by change r.val+k < t.val; omega))
        rw [←Nat.add_assoc,step _ _ hz,ih (by omega),List.append_assoc,List.replicate_succ']
    rw [←f,aux _ le_rfl]
  rw [←g,step _ _ ht,zeros,←d,step _ _ hq,←c,step _ _ hp,←a,step _ _ hs]
  simp [packet,List.append_assoc]

theorem split_block {x y : Bits} {e : Pos x} {i : ℕ} {b : Bool}
    (le : e.val ≤ x.length) (eq : x.take e.val = y ++ packet i b) :
    ∃ s j : Pos x, Block x s e j b ∧ s.val = y.length ∧ j.val = i := by
  have len := congrArg List.length eq
  simp [packet,le] at len
  let s : Pos x := ⟨y.length,by omega⟩
  let p : Pos x := ⟨y.length+1,by omega⟩
  let q : Pos x := ⟨y.length+2,by omega⟩
  let r : Pos x := ⟨y.length+3,by omega⟩
  let t : Pos x := ⟨y.length+3+i,by omega⟩
  have get (k : ℕ) (h : y.length+k < e.val) :
      x[y.length+k]? = (packet i b)[k]? := by
    have a : (x.take e.val)[y.length+k]? = x[y.length+k]? := by
      rw [List.getElem?_take]; simp [h]
    rw [←a,eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  refine ⟨s,⟨i,by omega⟩,⟨p,q,r,t,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · unfold t; simp; omega
  · exact (get 0 (by omega)).trans rfl
  · exact (get 1 (by omega)).trans rfl
  · exact (get 2 (by omega)).trans rfl
  · change x[y.length+3+i]? = _
    rw [Nat.add_assoc,get _ (by omega)]
    rw [Nat.add_comm 3 i]
    simp [packet]
  · intro u
    by_cases a : u < r
    · exact .inl a
    by_cases c : u < t
    · right; right
      change ¬ u.val < y.length+3 at a
      change u.val < y.length+3+i at c
      let k := u.val-(y.length+3)
      have lt : k < i := by unfold k; omega
      rw [show u.val = y.length+(3+k) by unfold k; omega,get _ (by omega)]
      rw [Nat.add_comm 3 k]
      simp [packet,List.getElem?_append_left,lt]
    · exact .inr (.inl c)

def findPin (x : Bits) (j : Pos x) (v : Bool) : ℕ → Pos x → Prop
  | 0,_ => False
  | k+1,e => ∃ (s i : Pos x) (b : Bool), Block x s e i b ∧
      ((i = j ∧ b = v) ∨ findPin x j v k s)

def contains (k : ℕ) (v : Bool) (x : Bits) :=
  ∃ j m e : Pos x, j.val+j.val=m.val ∧ mark x m.val ∧ e.val=x.length ∧ findPin x j v k e

def suffix (l : List Pin) := l.flatMap (fun p => packet p.1 p.2)

theorem find_iff (x : Bits) (j : Pos x) (v : Bool) (l : List Pin) (y : Bits)
    (e : Pos x) (le : e.val ≤ x.length) (h : x.take e.val = y ++ suffix l) :
    findPin x j v l.length e ↔ (j.val,v) ∈ l := by
  induction l using List.reverseRecOn generalizing e with
  | nil => simp [findPin]
  | append_singleton l p ih =>
    rcases p with ⟨n,b⟩
    have eq : x.take e.val = (y ++ suffix l) ++ packet n b := by simpa [suffix,List.append_assoc] using h
    rw [List.length_append,List.length_singleton,findPin,List.mem_append,List.mem_singleton]
    constructor
    · rintro ⟨s,i,c,a,d⟩
      obtain ⟨id,ec,ep⟩ := packet_unique ((block_split a le).symm.trans eq)
      rcases d with ⟨rfl,rfl⟩|d
      · exact .inr (Prod.ext id ec)
      · have small : s.val ≤ x.length := by obtain ⟨_,_,_,_,a,c,g,h,f,_⟩ := a; omega
        exact .inl ((ih s small ep).mp d)
    · intro f
      obtain ⟨s,i,a,es,ei⟩ := split_block le eq
      refine ⟨s,i,b,a,?_⟩
      obtain ⟨_,_,_,_,p,q,r,t,g,_⟩ := a
      rcases f with f|f
      · right
        have small : s.val ≤ x.length := by omega
        apply (ih s small ?_).mpr f
        have hh := congrArg (List.take s.val) eq
        rw [List.take_take,min_eq_left (show s.val ≤ e.val by omega),es,List.take_left] at hh
        rw [es]; exact hh
      · obtain ⟨f,k⟩ := Prod.mk.inj f
        exact .inl ⟨Fin.ext (ei.trans f.symm),k.symm⟩

theorem detect (k : ℕ) (v : Bool) {x y : Bits} {l : List Pin} {i : ℕ}
    (count : l.length = k) (e : x=y++suffix l) (m : mark x (i+i)) :
    contains k v x ↔ (i,v) ∈ l := by
  subst k
  have le := (List.getElem?_eq_some_iff.mp m.1).choose
  constructor
  · rintro ⟨j,a,t,s,g,h,p⟩
    have := mark_unique x g m
    have e' : x.take t.val = y++suffix l := by simp [h,e]
    have q := (find_iff x j v l y t h.le e').mp p
    rwa [show j.val=i by omega] at q
  · intro mem
    let j : Pos x := ⟨i,by omega⟩
    let t : Pos x := ⟨x.length,by omega⟩
    exact ⟨j,⟨i+i,by omega⟩,t,rfl,m,rfl,(find_iff x j v l y t le_rfl (by simp [t,e])).mpr mem⟩

end TTG.Sparse
