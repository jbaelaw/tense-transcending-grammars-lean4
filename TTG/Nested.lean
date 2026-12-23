import TTG.Nine

noncomputable section
open scoped Classical
open Turing NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_cons stepsTo_zero)
namespace TTG.Nested
open Transport (tape erase)

/-- Remove a framed prefix *inside* the instance part of a verifier input. -/
inductive Phase where
  | tag | tMove | test | data | first | fMove | second | sMove | final | halt
  deriving DecidableEq
instance : Inhabited Phase := ⟨.tag⟩

def scan : TM0.Machine (Option Bool) Phase
  | .tag,_ => some (.tMove,.write none)
  | .tMove,_ => some (.test,.move .right)
  | .test,some true => some (.data,.write none)
  | .test,_ => some (.final,.write none)
  | .data,_ => some (.first,.move .right)
  | .first,_ => some (.fMove,.write none)
  | .fMove,_ => some (.second,.move .right)
  | .second,_ => some (.sMove,.write none)
  | .sMove,_ => some (.tag,.move .right)
  | .final,_ => some (.halt,.move .right)
  | .halt,_ => none

theorem run (u x w : Bits) :
    StepsTo (TM0.step scan) ⟨.tag,tape (pairBits (pairBits u x) w)⟩
      ⟨.halt,tape (pairBits x w)⟩ (8*u.length+4) := by
  induction u with
  | nil =>
    let y := pairBits x w
    have a : TM0.step scan ⟨.tag,tape (true::false::y)⟩ =
        some ⟨.tMove,(tape (true::false::y)).write none⟩ := rfl
    have b : TM0.step scan ⟨.tMove,(tape (true::false::y)).write none⟩ =
        some ⟨.test,tape (false::y)⟩ := by simp [TM0.step,scan,erase]
    have c : TM0.step scan ⟨.test,tape (false::y)⟩ =
        some ⟨.final,(tape (false::y)).write none⟩ := rfl
    have d : TM0.step scan ⟨.final,(tape (false::y)).write none⟩ =
        some ⟨.halt,tape y⟩ := by simp [TM0.step,scan,erase]
    exact stepsTo_cons _ a (stepsTo_cons _ b (stepsTo_cons _ c (stepsTo_cons _ d (stepsTo_zero _ _))))
  | cons v u ih =>
    let y := pairBits (pairBits u x) w
    let z := true::v::y
    have a : TM0.step scan ⟨.tag,tape (true::true::z)⟩ =
        some ⟨.tMove,(tape (true::true::z)).write none⟩ := rfl
    have b : TM0.step scan ⟨.tMove,(tape (true::true::z)).write none⟩ =
        some ⟨.test,tape (true::z)⟩ := by simp [TM0.step,scan,erase]
    have c : TM0.step scan ⟨.test,tape (true::z)⟩ =
        some ⟨.data,(tape (true::z)).write none⟩ := rfl
    have d : TM0.step scan ⟨.data,(tape (true::z)).write none⟩ =
        some ⟨.first,tape z⟩ := by simp [TM0.step,scan,erase]
    have e : TM0.step scan ⟨.first,tape (true::v::y)⟩ =
        some ⟨.fMove,(tape (true::v::y)).write none⟩ := rfl
    have f : TM0.step scan ⟨.fMove,(tape (true::v::y)).write none⟩ =
        some ⟨.second,tape (v::y)⟩ := by simp [TM0.step,scan,erase]
    have g : TM0.step scan ⟨.second,tape (v::y)⟩ =
        some ⟨.sMove,(tape (v::y)).write none⟩ := rfl
    have h : TM0.step scan ⟨.sMove,(tape (v::y)).write none⟩ =
        some ⟨.tag,tape y⟩ := by simp [TM0.step,scan,erase]
    rw [show 8*(v::u).length+4 = 8*u.length+4+8 by simp; omega]
    exact stepsTo_cons _ a (stepsTo_cons _ b (stepsTo_cons _ c (stepsTo_cons _ d
      (stepsTo_cons _ e (stepsTo_cons _ f (stepsTo_cons _ g (stepsTo_cons _ h ih)))))))

def skip {α β : Type} (head : α → Bits) (enc : β → Bits) (f : α → β) :
    TM0ComputableInPolyTime
      (fun a : α × Bits => pairBits (pairBits (head a.1) (enc (f a.1))) a.2)
      (fun b : β × Bits => pairBits (enc b.1) b.2) (fun a => (f a.1,a.2)) where
  Λ := Phase
  M := scan
  S := {.tag,.tMove,.test,.data,.first,.fMove,.second,.sMove,.final,.halt}
  supports := by
    refine ⟨by simp [default],?_⟩
    intro _ _ q _ _ _
    cases q <;> simp
  time := 2 * Polynomial.X
  outputsFun a := by
    refine ⟨.halt,_,?_,run _ _ _,rfl⟩
    simp only [pairBits_length,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega

def withTags (a : Bits × Bits × CNF) :=
  pairBits a.1 (pairBits a.2.1 (encodeCNF a.2.2))

theorem verifier :
    ∃ v : WordRule.Verifier, WordRule.Efficient v ∧
      ∀ h m φ w, v (pairBits h (pairBits m (encodeCNF φ))) w = cnfSatBool w φ := by
  obtain ⟨f,⟨p⟩,e⟩ := Front.evaluator
  let M := skip (α:=Bits × Bits) Prod.fst id Prod.snd
  have tot : Poly (fun a : (Bits × Bits) × Bits => pairBits (pairBits a.1.1 a.1.2) a.2)
      (fun a => f (pairBits a.1.2 a.2)) := by
    obtain ⟨t⟩ := Poly.precomp (enc:=WordRule.paired) (f:=f)
      (code:=id) ⟨p⟩ WordRule.paired (fun _ => rfl)
    exact ⟨M.comp t⟩
  obtain ⟨g,eg⟩ := compile tot
  let v : WordRule.Verifier := fun x w => g.run (pairBits x w)
  have fast : WordRule.Efficient v := g.fast.precomp WordRule.paired (fun _ => rfl)
  obtain ⟨m⟩ := fast
  have tot' : Poly (fun a : (Bits × Bits) × Bits => pairBits (pairBits a.1.1 a.1.2) a.2)
      (fun a => v a.1.2 a.2) := ⟨M.comp m⟩
  obtain ⟨g',eg'⟩ := compile tot'
  refine ⟨fun x w => g'.run (pairBits x w),g'.fast.precomp WordRule.paired (fun _ => rfl),?_⟩
  intro h hdr φ w
  exact (eg' ((h,pairBits hdr (encodeCNF φ)),w)).trans
    ((eg ((hdr,encodeCNF φ),w)).trans (e _ _))

end TTG.Nested
