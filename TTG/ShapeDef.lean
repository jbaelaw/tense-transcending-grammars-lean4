import TTG.Shape

noncomputable section
open scoped Classical
namespace TTG.FO
open Shape
variable {V : Type} {r d : ℕ} {a : Fin r → ℕ} {b : Bool}

def limit (d : ℕ) (x : Word) := (x.length+2)^d

namespace Def
theorem out {R : ∀ x, Rows a x → Env V x → ℕ → Prop}
    (h : Def b (a:=a) (V:=Fin d ⊕ V) (fun x S v =>
      R x S (v ∘ Sum.inr) (num (v ∘ Sum.inl)))) :
    Def b (a:=a) (V:=V) (fun x S v => Outputs (limit d x) (R x S v)) := by
  have j : Def b (a:=a) (V:=V) (fun x S v => ∃ w : Vec d (Pos x), R x S v (num w)) := by
    apply exVec
    exact h
  apply j.iff
  intro x S v
  constructor
  · rintro ⟨w,e⟩
    exact ⟨_,num_lt w,e⟩
  · rintro ⟨k,bk,e⟩
    obtain ⟨w,rfl⟩ := num_onto bk
    exact ⟨w,e⟩

theorem oneNum (i : Vec d V) : Def b (a:=a) (V:=V)
    (fun _ _ v => num (v ∘ i) = 1) := by
  have g : Def b (a:=a) (V:=V) (fun x _ v => ∃ w : Vec d (Pos x),
      num w = 0 ∧ num w + 1 = num (v ∘ i)) := by
    apply exVec
    exact and (zeroNum Sum.inl) (succNum Sum.inl (Sum.inr ∘ i))
  apply g.iff
  intro x S v
  obtain ⟨w,hw⟩ := num_onto (d:=d) (m:=x.length+2) (k:=0) (by positivity)
  exact ⟨by rintro ⟨u,h,p⟩; omega,fun e => ⟨w,hw,by omega⟩⟩

theorem sizeNum (i : Vec (d+1) V) : Def b (a:=a) (V:=V)
    (fun x _ v => x.length = num (v ∘ i)) := by
  have aux : Def b (a:=a) (V:=V) (fun x _ v => ∃ w : Vec 1 (Pos x),
      (v (i 0)).val + 1 = (w 0).val ∧ (w 0).val = x.length + 1) := by
    apply exVec
    exact and (digitSucc (Sum.inr (i 0)) (Sum.inl (0:Fin 1))) (digitLast (Sum.inl 0))
  apply (and (zeroNum (i ∘ Fin.succ)) aux).iff
  intro x S v
  rw [num_step]
  simp only [Function.comp_assoc,Function.comp_apply]
  constructor
  · rintro ⟨e,y,h,k⟩
    rw [e]; omega
  · intro h
    have e : num (v ∘ i ∘ Fin.succ) = 0 := by
      by_contra! bad
      have := Nat.mul_le_mul_left (x.length+2) (show 1 ≤ num (v ∘ i ∘ Fin.succ) by omega)
      omega
    rw [e] at h
    exact ⟨e,fun _ => ⟨x.length+1,by omega⟩,by simp; omega,rfl⟩
end Def

structure Express (a : Fin r → ℕ) (d : ℕ) (D : ∀ x, Rows a x → Store) : Prop where
  bound : ∀ x S, (D x S).B = limit d x
  plus : ∀ {V : Type} (i j k : Vec d V), Def false (a:=a) (V:=V) (fun x S v =>
    (D x S).sum (num (v ∘ i)) (num (v ∘ j)) (num (v ∘ k)))
  history : ∀ {V : Type} (i : Vec d V) (c : Bool), Def false (a:=a) (V:=V) (fun x S v =>
    (D x S).past (num (v ∘ i)) c)

namespace Express
variable {D : ∀ x, Rows a x → Store} (h : Express a (d+1) D)
include h

theorem less (i k : Vec (d+1) V) : Def false (a:=a) (V:=V)
    (fun x S v => (D x S).lt (num (v ∘ i)) (num (v ∘ k))) := by
  simp only [Store.lt,h.bound]
  apply Def.out
  apply Def.out
  exact Def.and (Def.succNum (Sum.inr ∘ Sum.inl) Sum.inl)
    (h.plus (Sum.inr ∘ Sum.inr ∘ i) Sum.inl (Sum.inr ∘ Sum.inr ∘ k))

theorem le (i k : Vec (d+1) V) : Def false (a:=a) (V:=V)
    (fun x S v => (D x S).le (num (v ∘ i)) (num (v ∘ k))) := by
  simp only [Store.le,h.bound]
  apply Def.out
  exact h.plus (Sum.inr ∘ i) Sum.inl (Sum.inr ∘ k)

theorem len (f : Shape) (k i : Vec (d+1) V) : Def false (a:=a) (V:=V)
    (fun x S v => f.length (D x S) x (num (v ∘ k)) (num (v ∘ i))) := by
  induction f generalizing V with
  | raw | plane => exact Def.sizeNum i
  | past | ones => exact Def.eqNum k i
  | bit b => exact Def.oneNum i
  | cat p q hp hq =>
    simp only [Shape.length,h.bound]
    apply Def.out
    apply Def.out
    exact Def.and (hp (Sum.inr ∘ Sum.inr ∘ k) (Sum.inr ∘ Sum.inl))
      (Def.and (hq (Sum.inr ∘ Sum.inr ∘ k) Sum.inl)
        (h.plus (Sum.inr ∘ Sum.inl) Sum.inl (Sum.inr ∘ Sum.inr ∘ i)))
  | twice p hp =>
    simp only [Shape.length,h.bound]
    apply Def.out
    exact Def.and (hp (Sum.inr ∘ k) Sum.inl)
      (h.plus Sum.inl Sum.inl (Sum.inr ∘ i))

theorem cell (f : Shape) (k i : Vec (d+1) V) (c : Option Bool) : Def false (a:=a) (V:=V)
    (fun x S v => f.cell (D x S) x (num (v ∘ k)) (num (v ∘ i)) c) := by
  induction f generalizing V c with
  | raw => exact Def.inputNum i c
  | plane m =>
    simp only [Shape.cell]
    refine Def.or (Def.and (Def.inputNum i none) (Def.const _))
      (Def.and ?_ (Def.or (Def.and (h.less i k) ?_) (Def.and (h.le k i) (Def.const _))))
    · apply Def.someFinite
      intro b
      exact Def.inputNum i (some b)
    · apply Def.someFinite
      intro z
      exact Def.and (Def.const _) (h.history i z)
  | past =>
    simp only [Shape.cell]
    refine Def.or (Def.and (h.less i k) ?_) (Def.and (h.le k i) (Def.const _))
    apply Def.someFinite
    intro y
    exact Def.and (Def.const _) (h.history i y)
  | ones =>
    simp only [Shape.cell]
    exact Def.or (Def.and (h.less i k) (Def.const _)) (Def.and (h.le k i) (Def.const _))
  | bit z =>
    simp only [Shape.cell]
    exact Def.or (Def.and (Def.zeroNum i) (Def.const _)) (Def.and (Def.nonzeroNum i) (Def.const _))
  | cat p q hp hq =>
    simp only [Shape.cell,h.bound]
    refine Def.or (Def.and (Def.const _) (hp k i c)) ?_
    apply Def.out
    apply Def.out
    exact Def.and (h.len p (Sum.inr ∘ Sum.inr ∘ k) (Sum.inr ∘ Sum.inl))
      (Def.and (h.plus (Sum.inr ∘ Sum.inl) Sum.inl (Sum.inr ∘ Sum.inr ∘ i))
        (hq (Sum.inr ∘ Sum.inr ∘ k) Sum.inl c))
  | twice p hp =>
    simp only [Shape.cell,h.bound]
    apply Def.out
    apply Def.out
    let W := Fin (d+1) ⊕ Fin (d+1) ⊕ V
    let j : Vec (d+1) W := Sum.inr ∘ Sum.inl
    let u : Vec (d+1) W := Sum.inl
    let old : V → W := Sum.inr ∘ Sum.inr
    refine Def.and (h.plus j j u) (Def.or (Def.and (Def.eqNum u (old ∘ i)) ?_)
      (Def.and (Def.succNum u (old ∘ i)) (hp (old ∘ k) j c)))
    apply Def.someFinite
    intro b
    exact Def.and (hp (old ∘ k) j b) (Def.const _)

end Express
end TTG.FO
