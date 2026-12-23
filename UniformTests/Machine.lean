module
public import UniformTests.Evaluator
@[expose] public section
namespace TraceFO
open Primrec
set_option synthInstance.maxSize 4096
local instance jobDec : DecidableEq Job := Encodable.decidableEqOfEncodable _

def width (j : Job) := j.2.1.1.length + 2
def sub (j : Job) := decodeNF j.2.2.2.2.1
def child (j : Job) (z : ℕ) (t : Tok) : Job := (j.1-1,j.2.1,z :: j.2.2.1,t)

def kids (j : Job) : List Job :=
  if j.1 = 0 then [] else
    (List.range (width j)).flatMap fun z => (sub j).flatten.map (child j z)

def task (j : Job) := atomVal j.1 j.2.1 j.2.2.1 j.2.2.2

def index {α : Type} [DecidableEq α] (x : α) (xs : List α) := xs.idxOf x

theorem prIndex {α : Type} [DecidableEq α] [Primcodable α] : Primrec₂ (@index α _) :=
  list_idxOf

theorem index_read {α : Type} [DecidableEq α] (f : α → Bool) {xs : List α} {a : α}
    (h : a ∈ xs) : (xs.map f).getD (index a xs) false = f a := by
  have ht := List.idxOf_lt_length_of_mem h
  rw [index,List.getD,List.getElem?_map,List.getElem?_eq_getElem ht,List.getElem_idxOf ht]
  rfl

def answer (j : Job) (l : List Bool) : Bool :=
  if j.2.2.2.1 < 8 then check j.2.1 j.2.2.1 j.2.2.2
  else if j.1 = 0 then false else
    let p := fun z => valNF (fun t => l.getD (index (child j z t) (kids j)) false) (sub j)
    if j.2.2.2.1 = 8 then (List.range (width j)).all p else (List.range (width j)).any p

theorem val_congr {p r : Tok → Bool} {L : NF} (e : ∀ t ∈ L.flatten, p t = r t) :
    valNF p L = valNF r L := by
  apply Bool.eq_iff_iff.mpr
  simp only [valNF,List.any_eq_true,List.all_eq_true]
  exact exists_congr fun l => and_congr_right fun h =>
    forall_congr' fun t => forall_congr' fun ht => by rw [e t (List.mem_flatten.mpr ⟨_,h,ht⟩)]

theorem answer_ok (j : Job) : answer j ((kids j).map task) = task j := by
  rcases j with ⟨q,c,e,t⟩
  cases q with
  | zero => simp [task,answer,atomVal]
  | succ q =>
    let j : Job := (q+1,c,e,t)
    let p := fun z => valNF (fun a => ((kids j).map task).getD
      (index (child j z a) (kids j)) false) (sub j)
    let u := fun z => valNF (atomVal q c (z::e)) (sub j)
    have eq (z) (hz : z ∈ List.range (width j)) : p z = u z := by
      apply val_congr
      intro a ha
      have hm : child j z a ∈ kids j := by
        rw [kids,ite_eq_right (by simp [j])]
        exact List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
      exact index_read task hm
    have all : (List.range (width j)).all p = (List.range (width j)).all u := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact forall_congr' fun z => forall_congr' fun h => by rw [eq z h]
    have any : (List.range (width j)).any p = (List.range (width j)).any u := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact exists_congr fun z => and_congr_right fun h => by rw [eq z h]
    simp only [task,answer,atomVal, Nat.succ_ne_zero,ite_false]
    split
    · rfl
    split
    · exact all
    · exact any

variable {A : Type} [Primcodable A]

theorem prChild {j : A → Job} {z : A → ℕ} {t : A → Tok}
    (hj : Primrec j) (hz : Primrec z) (ht : Primrec t) :
    Primrec fun a => child (j a) (z a) (t a) :=
  (nat_sub.comp (fst.comp hj) (const 1)).pair ((fst.comp (snd.comp hj)).pair
    ((list_cons.comp hz (fst.comp (snd.comp (snd.comp hj)))).pair ht))

theorem prWidth : Primrec width := nat_add.comp (list_length.comp (fst.comp (fst.comp snd))) (const 2)
theorem prSub : Primrec sub := prDecode.comp (fst.comp (snd.comp (snd.comp (snd.comp snd))))

theorem prKids : Primrec kids :=
  ite (Primrec.eq.comp fst (const 0)) (const [])
    (list_flatMap (list_range.comp prWidth) (list_map ((list_flatten.comp prSub).comp fst)
      (prChild (fst.comp fst) (snd.comp fst) snd)))

theorem prVal {L : A → NF} {p : A → Tok → Bool} (hL : Primrec L) (h : Primrec₂ p) :
    Primrec fun a => valNF (p a) (L a) :=
  list_any hL (list_all snd (h.comp (fst.comp fst) snd))

set_option maxHeartbeats 800000 in
theorem prAnswer : Primrec₂ answer := by
  have t : Primrec fun a : Job × List Bool => a.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp fst))
  let f (x : Job × List Bool) (z : ℕ) := valNF
    (fun a => x.2.getD (index (child x.1 z a) (kids x.1)) false) (sub x.1)
  have hf : Primrec₂ f := by
    apply Primrec.to₂ (f := Function.uncurry f)
    refine prVal (A:= (Job × List Bool) × ℕ) (L := fun x => sub x.1.1)
      (p := fun x a => x.1.2.getD (index (child x.1.1 x.2 a) (kids x.1.1)) false)
      (prSub.comp (fst.comp fst)) ?_
    exact (list_getD false).comp (snd.comp (fst.comp fst))
      (prIndex.comp (prChild (fst.comp (fst.comp fst)) (snd.comp fst) snd)
        (prKids.comp (fst.comp (fst.comp fst))))
  have r := list_range.comp (prWidth.comp (Primrec.fst (β:=List Bool)))
  exact to₂ <| ite (nat_lt.comp (fst.comp t) (const 8))
    (prCheck (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp fst))) t)
    (ite (Primrec.eq.comp (fst.comp fst) (const 0)) (const false)
    (ite (Primrec.eq.comp (fst.comp t) (const 8)) (list_all r hf) (list_any r hf)))

theorem prTask : Primrec task := by
  refine nat_omega_rec' task (m:=Prod.fst) (l:=kids) (g:=fun j l => some (answer j l))
    fst prKids (option_some.comp₂ prAnswer) ?_ (fun j => congrArg some (answer_ok j))
  intro j y h
  rw [kids] at h
  split at h
  · simp at h
  · rename_i he
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    simp only [child]
    omega

theorem prEval {q : A → ℕ} {c : A → Ctx} {e : A → Env} {f : A → NF}
    (hq : Primrec q) (hc : Primrec c) (he : Primrec e) (hf : Primrec f) :
    Primrec fun x => evaluate (q x) (c x) (e x) (f x) :=
  prVal (p:=fun x => atomVal (q x) (c x) (e x)) hf
    (prTask.comp ((hq.comp fst).pair ((hc.comp fst).pair ((he.comp fst).pair snd))))

end TraceFO
