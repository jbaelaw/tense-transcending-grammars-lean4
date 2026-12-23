import UniformTests.Run
import TTG.Capture

open EtaVoyage.Observation EtaVoyage.UniversalSatObservation
namespace TraceFO
variable {r n m : ℕ} {a : Fin r → ℕ} {b : Bool}

abbrev Form {r : ℕ} (a : Fin r → ℕ) (b : Bool) (n : ℕ) := Formula (wordSignature a) b n

def qr {L : Signature} {z : Bool} {n : ℕ} : Formula L z n → ℕ
  | .conj p q | .disj p q => max (qr p) (qr q)
  | .all p | .ex p => qr p + 1
  | _ => 0

def vec (e : Fin n → Fin m) : List ℕ := List.ofFn (fun i => (e i).val)

@[simp] theorem vec_len (e : Fin n → Fin m) : (vec e).length = n := by simp [vec]

theorem vec_lt {e : Fin n → Fin m} {z} (h : z ∈ vec e) : z < m := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact (e i).isLt

theorem vec_of {l : List ℕ} (hn : l.length = n) (h : ∀ j ∈ l, j < m) :
    ∃ f : Fin n → Fin m, vec f = l := by
  subst n
  exact ⟨fun i => ⟨l[i],h _ (List.getElem_mem _)⟩, List.ofFn_getElem⟩

theorem vec_inj {f g : Fin n → Fin m} (e : vec f = vec g) : f = g := by
  have := List.ofFn_injective e
  exact funext (fun i => Fin.ext (congrFun this i))

@[simp] theorem vec_get (e : Fin n → Fin m) (i : Fin n) :
    (vec e).getD i.val 0 = (e i).val := by simp [vec,List.getD_eq_getElem?_getD]

theorem map_vec {l : ℕ} (e : Fin n → Fin m) (v : Fin l → Fin n) :
    (vec v).map (fun j => (vec e).getD j 0) = vec (e ∘ v) := by
  unfold vec at *
  rw [List.map_ofFn]
  congr 1
  funext i
  exact vec_get e (v i)

def RowsOK (S : Records (wordSignature a) m) (R : List Row) : Prop :=
  ∀ (i : Fin r) (v : Fin (a i) → Fin m), (i.val,vec v) ∈ R ↔ (⟨i,v⟩ : Address _ m) ∈ S

structure Snap {r : ℕ} (a : Fin r → ℕ) (n : ℕ) where
  x : Word
  S : Records (wordSignature a) (x.length+2)
  e : Fin n → Fin (x.length+2)
  R : List Row
  ok : RowsOK S R

def ctx (b : Bool) (s : Snap a n) : Ctx := (s.x,List.ofFn a,b,s.R)
def sat (p : Form a b n) (s : Snap a n) := p.Holds (wordInput s.x) s.S s.e
def evalT (b : Bool) (q : ℕ) (s : Snap a n) := atomVal q (ctx b s) (vec s.e)
def evalF (b : Bool) (q : ℕ) (s : Snap a n) := evaluate q (ctx b s) (vec s.e)
def lifted (s : Snap a n) (i : Fin (s.x.length+2)) : Snap a (n+1) :=
  ⟨s.x,s.S,Fin.cases i s.e,s.R,s.ok⟩

@[simp] theorem lifted_env (s : Snap a n) (i : Fin (s.x.length+2)) :
    vec (lifted s i).e = i.val :: vec s.e := by
  simp [vec,List.ofFn_succ,lifted]

def AtomSpec (a : Fin r → ℕ) (b : Bool) (n : ℕ) (t : Tok) (p : Form a b n) :=
  ∀ s : Snap a n, check (ctx b s) (vec s.e) t = true ↔ sat p s

theorem compare_spec (i j : Fin n) (l : List ℕ) (hl : l.getD 0 0 = j.val) :
    AtomSpec a b n (0,i.val,l) (.equal i j) ∧
    AtomSpec a b n (1,i.val,l) (.unequal i j) ∧
    AtomSpec a b n (2,i.val,l) (.less i j) ∧
    AtomSpec a b n (3,i.val,l) (.notLess i j) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro s <;>
    simp only [check,hl,vec_len,vec_get] <;> simp [cmp,sat,Formula.Holds,i.isLt,j.isLt,Fin.ext_iff]

theorem input_spec (i : Fin 3) (j : Fin n) (l : List ℕ) (hl : l.getD 0 0 = j.val) :
    AtomSpec a b n (4,i.val,l) (.input i (fun _ => j)) ∧
    AtomSpec a b n (5,i.val,l) (.notInput i (fun _ => j)) := by
  refine ⟨?_,?_⟩ <;> intro s <;>
    simp only [check,hl,vec_len,vec_get] <;>
    simp [sat,Formula.Holds,ctx,i.isLt,j.isLt,wordInput,predAt]

theorem fact_spec (i : Fin r) (v : Fin (a i) → Fin n) (s : Snap a n) (o : ℕ)
    (h : 6 ≤ o) :
    check (ctx b s) (vec s.e) (o,i.val,vec v) =
      (if o = 6 then decide ((⟨i,s.e ∘ v⟩ : Address _ _) ∈ s.S)
       else b && !decide ((⟨i,s.e ∘ v⟩ : Address _ _) ∈ s.S)) := by
  have all : (vec v).all (fun j => decide (j < n)) = true :=
    List.all_eq_true.mpr (fun _ hj => decide_eq_true (vec_lt hj))
  have ar : (List.ofFn a).getD i.val 0 = a i := by simp [List.getD_eq_getElem?_getD]
  have mem : s.R.any (fun z => decide (z = (i.val,vec (s.e ∘ v)))) =
      decide ((⟨i,s.e ∘ v⟩ : Address _ _) ∈ s.S) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq, exists_eq_right]
    exact s.ok i (s.e ∘ v)
  simp only [check,ctx,vec_len,List.length_ofFn,ar,all,map_vec,mem]
  simp [show ¬o < 4 by omega,show ¬o < 6 by omega,i.isLt]

theorem positive_spec (i : Fin r) (v : Fin (a i) → Fin n) :
    AtomSpec a b n (6,i.val,vec v) (.record i v) := by
  intro s
  rw [fact_spec i v s 6 (by decide)]
  simp [sat,Formula.Holds]

theorem negative_spec (h : b = true) (i : Fin r) (v : Fin (a i) → Fin n) :
    AtomSpec a b n (7,i.val,vec v) (.notRecord h i v) := by
  subst b
  intro s
  rw [fact_spec i v s 7 (by decide)]
  simp [sat,Formula.Holds]

end TraceFO
