module
public import UniformTests.Codes
@[expose] public section
namespace TraceFO
open Primrec
abbrev Env := List ℕ
abbrev Ctx := Word × List ℕ × Bool × List Row
abbrev Job := ℕ × Ctx × Env × Tok

def predAt (x : Word) (i v : ℕ) : Bool :=
  if i = 0 then v != 0 && x.getD (v-1) false
  else if i = 1 then v == 0 else v == x.length + 1

def cmp (o x y : ℕ) : Bool :=
  if o = 0 then decide (x = y) else if o = 1 then !decide (x = y)
  else if o = 2 then decide (x < y) else !decide (x < y)

def check (c : Ctx) (e : Env) (t : Tok) : Bool :=
  let o := t.1
  let i := t.2.1
  let v := t.2.2
  if o < 4 then
    let j := v.getD 0 0
    decide (i < e.length) && decide (j < e.length) &&
      cmp o (e.getD i 0) (e.getD j 0)
  else if o < 6 then
    let j := v.getD 0 0
    let b := predAt c.1 i (e.getD j 0)
    decide (i < 3) && decide (j < e.length) && (if o = 4 then b else !b)
  else
    let b := c.2.2.2.any (fun z => decide (z = (i,v.map (fun j => e.getD j 0))))
    decide (i < c.2.1.length) && decide (v.length = c.2.1.getD i 0) &&
      v.all (fun j => decide (j < e.length)) &&
      (if o = 6 then b else c.2.2.1 && !b)

def valNF (p : Tok → Bool) (L : NF) := L.any (fun u => u.all p)
def atomVal : ℕ → Ctx → Env → Tok → Bool
  | 0, c, e, t => if t.1 < 8 then check c e t else false
  | q+1,c,e,t =>
    if t.1 < 8 then check c e t else
    let R := List.range (c.1.length + 2)
    let test := fun z => valNF (atomVal q c (z::e)) (decodeNF t.2.1)
    if t.1 = 8 then R.all test else R.any test

def evaluate (q : ℕ) (c : Ctx) (e : Env) (l : NF) := valNF (atomVal q c e) l

theorem atom_leaf (q : ℕ) (c : Ctx) (e : Env) (t : Tok) (h : t.1 < 8) :
    atomVal q c e t = check c e t := by cases q <;> simp [atomVal,h]

theorem atoms_present (b q : ℕ) {t : Tok} (h : t ∈ atoms b) :
    t ∈ alphabet b q := by cases q <;> simp [alphabet,h]

theorem prDecode : Primrec decodeNF := option_getD.comp Primrec.decode (const [])
variable {A : Type} [Primcodable A]

theorem prPred {x : A → Word} {i v : A → ℕ} (hx : Primrec x) (hi : Primrec i) (hv : Primrec v) :
    Primrec fun a => predAt (x a) (i a) (v a) := by
  unfold predAt
  exact ite (Primrec.eq.comp hi (const 0))
    (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp hv (const 0)))
      ((list_getD false).comp hx (nat_sub.comp hv (const 1))))
    (ite (Primrec.eq.comp hi (const 1)) (Primrec.beq.comp hv (const 0))
      (Primrec.beq.comp hv (succ.comp (list_length.comp hx))))

theorem prCmp {o x y : A → ℕ} (ho : Primrec o) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => cmp (o a) (x a) (y a) := by
  have p := Primrec.eq.decide.comp hx hy
  have q := nat_lt.decide.comp hx hy
  exact ite (Primrec.eq.comp ho (const 0)) p
    (ite (Primrec.eq.comp ho (const 1)) (Primrec.not.comp p)
    (ite (Primrec.eq.comp ho (const 2)) q (Primrec.not.comp q)))

theorem prCheck {c : A → Ctx} {e : A → Env} {t : A → Tok}
    (hc : Primrec c) (he : Primrec e) (ht : Primrec t) :
    Primrec fun a => check (c a) (e a) (t a) := by
  have o := fst.comp ht
  have i := fst.comp (snd.comp ht)
  have v := snd.comp (snd.comp ht)
  have j := (list_getD 0).comp v (const 0)
  have z := (list_getD 0).comp he j
  have p := prPred (fst.comp hc) i z
  have a := fst.comp (snd.comp hc)
  have w := snd.comp (snd.comp hc)
  have m : Primrec fun u => (t u).2.2.map (fun l => (e u).getD l 0) :=
    list_map v ((list_getD 0).comp (he.comp fst) snd)
  have b : Primrec fun u => (c u).2.2.2.any (fun r =>
      decide (r = ((t u).2.1,(t u).2.2.map (fun l => (e u).getD l 0)))) :=
    list_any (snd.comp w) (Primrec.eq.decide.comp snd ((i.pair m).comp fst))
  have l := list_length.comp he
  have h := nat_lt.decide.comp j l
  have good : Primrec fun u => (t u).2.2.all fun r => decide (r < (e u).length) :=
    list_all v (nat_lt.decide.comp snd (l.comp fst))
  exact ite (nat_lt.comp o (const 4))
    (Primrec.and.comp (Primrec.and.comp (nat_lt.decide.comp i l) h)
      (prCmp o ((list_getD 0).comp he i) z))
    (ite (nat_lt.comp o (const 6))
      (Primrec.and.comp (Primrec.and.comp (nat_lt.decide.comp i (const 3)) h)
        (ite (Primrec.eq.comp o (const 4)) p (Primrec.not.comp p)))
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (nat_lt.decide.comp i (list_length.comp a))
        (Primrec.eq.decide.comp (list_length.comp v) ((list_getD 0).comp a i))) good)
        (ite (Primrec.eq.comp o (const 6)) b (Primrec.and.comp (fst.comp w) (Primrec.not.comp b)))))

end TraceFO
