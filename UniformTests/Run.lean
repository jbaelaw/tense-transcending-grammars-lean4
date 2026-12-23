module
public import UniformTests.Machine
@[expose] public section
namespace TraceFO
set_option synthInstance.maxSize 4096
open Primrec

def heads (x : Word) (a : List ℕ) : List Row :=
  (List.range a.length).flatMap fun i =>
    (choices (List.range (x.length+2)) (a.getD i 0)).map fun l => (i,l)

def next (q : ℕ) (s : Spec) (x : Word) (rows : List Row) :=
  rows ++ (heads x s.1).flatMap fun r =>
    if evaluate q (x,s.1,false,rows) r.2 (s.2.1.getD r.1 []) then [r] else []

def stages (q : ℕ) (s : Spec) (x : Word) (n : ℕ) : List Row :=
  n.rec [] (fun _ R => next q s x R)

def fuel (x : Word) (a : List ℕ) := (a.map (fun k => (x.length+2)^k)).sum

def run (q : ℕ) (s : Spec) (x : Word) :=
  evaluate q (x,s.1,true,stages q s x (fuel x s.1)) [] s.2.2

theorem prPower : Primrec₂ fun a b : ℕ => a^b := by
  refine (Primrec.nat_rec (g:=fun a p => p.2*a) (const 1)
    (nat_mul.comp (snd.comp snd) fst)).of_eq ?_
  intro a b
  induction b with
  | zero => simp
  | succ n ih => simp [ih,pow_succ]

theorem prHeads : Primrec₂ heads :=
  list_flatMap (list_range.comp (list_length.comp snd))
    (list_map (prChoices.comp (list_range.comp (nat_add.comp
      (list_length.comp (fst.comp fst)) (const 2)))
        ((list_getD 0).comp (snd.comp fst) snd))
      ((snd.comp fst).pair snd))

variable {A : Type} [Primcodable A]

theorem prNext {q : A → ℕ} {s : A → Spec} {x : A → Word} {r : A → List Row}
    (pq : Primrec q) (ps : Primrec s) (px : Primrec x) (pr : Primrec r) :
    Primrec fun a => next (q a) (s a) (x a) (r a) := by
  unfold next
  refine list_append.comp pr (list_flatMap (prHeads.comp px (fst.comp ps)) ?_)
  let c := px.pair ((fst.comp ps).pair ((const false).pair pr))
  have z := prEval (pq.comp (fst (β:=Row))) (c.comp fst) (snd.comp snd)
      ((list_getD []).comp ((fst.comp (snd.comp ps)).comp fst) (fst.comp snd))
  exact Primrec.ite (primrecPred_iff_primrec_decide.mpr (by simpa using z))
    (list_cons.comp snd (const [])) (const [])

theorem prStages {q : A → ℕ} {s : A → Spec} {x : A → Word} {n : A → ℕ}
    (pq : Primrec q) (ps : Primrec s) (px : Primrec x) (pn : Primrec n) :
    Primrec fun a => stages (q a) (s a) (x a) (n a) := by
  exact Primrec.nat_rec' (h:=fun a p => next (q a) (s a) (x a) p.2) pn (const [])
    (prNext (pq.comp fst) (ps.comp fst) (px.comp fst) (snd.comp snd))

theorem prFuel : Primrec₂ fuel :=
  list_sum (list_map snd (prPower.comp
    (nat_add.comp (list_length.comp (fst.comp fst)) (const 2)) snd))

theorem prRun {q : A → ℕ} {s : A → Spec} {x : A → Word}
    (pq : Primrec q) (ps : Primrec s) (px : Primrec x) :
    Primrec fun a => run (q a) (s a) (x a) :=
  prEval pq (px.pair ((fst.comp ps).pair ((const true).pair
    (prStages pq ps px (prFuel.comp px (fst.comp ps)))))) (const []) (snd.comp (snd.comp ps))

end TraceFO
