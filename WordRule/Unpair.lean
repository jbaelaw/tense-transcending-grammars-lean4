import NPComplete.CookLevin.Classes

/-!
The certificate verifier of a deterministic decider first unpacks `pairBits`,
then runs the original decider on precisely the decoded instance. The
unpacking is a finite-state single-tape computation with a quadratic bound.

A sentinel marks the left end. At the start of each input pair, the tape
contains the decoded prefix, a gap of blank cells, and the untouched input.
Each visit clears a pair and extends the prefix by one cell. The terminal
pass erases the witness and sentinel before halting on the usual output tape.
-/

namespace WordRule

open NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_cons stepsTo_trans stepsTo_zero)
open Turing
open scoped Polynomial

private inductive UnpairState where
  | start | mark | enter | seekPair | data
  | backMarker (b : Bool) | eraseMarker (b : Bool)
  | seekOutput (b : Bool) | put (b : Bool)
  | advance | erase | eraseNext | finishGap | rewind | unmark | finishMove | done
  deriving DecidableEq, Fintype

private instance : Inhabited UnpairState := ⟨.start⟩

private abbrev BitCell := Option Bool

private def unpairMachine : TM0.Machine BitCell UnpairState
  | .start, _ => some (.mark, .move .left)
  | .mark, _ => some (.enter, .write (some true))
  | .enter, _ => some (.seekPair, .move .right)
  | .seekPair, none => some (.seekPair, .move .right)
  | .seekPair, some true => some (.data, .move .right)
  | .seekPair, some false => some (.eraseNext, .write none)
  | .data, some b => some (.backMarker b, .write none)
  | .data, none => none
  | .backMarker b, _ => some (.eraseMarker b, .move .left)
  | .eraseMarker b, _ => some (.seekOutput b, .write none)
  | .seekOutput b, none => some (.seekOutput b, .move .left)
  | .seekOutput b, some _ => some (.put b, .move .right)
  | .put b, _ => some (.advance, .write (some b))
  | .advance, _ => some (.seekPair, .move .right)
  | .eraseNext, _ => some (.erase, .move .right)
  | .erase, some _ => some (.eraseNext, .write none)
  | .erase, none => some (.finishGap, .write none)
  | .finishGap, none => some (.finishGap, .move .left)
  | .finishGap, some b => some (.rewind, .write (some b))
  | .rewind, some _ => some (.rewind, .move .left)
  | .rewind, none => some (.unmark, .move .right)
  | .unmark, _ => some (.finishMove, .write none)
  | .finishMove, _ => some (.done, .move .right)
  | .done, _ => none

private def tape (left right : List BitCell) : Tape BitCell :=
  Tape.mk' (ListBlank.mk left) (ListBlank.mk right)

private abbrev blanks (n : ℕ) : List BitCell := List.replicate n none

private lemma blank_shift (count : ℕ) (rest : List BitCell) :
    blanks count ++ none :: rest = none :: (blanks count ++ rest) := by
  induction count with
  | zero => rfl
  | succ count ih => simpa only [List.replicate_succ, List.cons_append, List.cons.injEq,
      true_and] using ih

private lemma head_cons (l : List BitCell) (c : BitCell) (r : List BitCell) :
    (tape l (c :: r)).head = c := rfl

private lemma head_nil (l : List BitCell) : (tape l []).head = none := rfl

private lemma move_right (l : List BitCell) (c : BitCell) (r : List BitCell) :
    (tape l (c :: r)).move .right = tape (c :: l) r := by
  simp [tape, Tape.move_right_mk', ListBlank.cons_mk]

private lemma move_left (l : List BitCell) (c : BitCell) (r : List BitCell) :
    (tape (c :: l) r).move .left = tape l (c :: r) := by
  simp [tape, Tape.move_left_mk', ListBlank.cons_mk]

private lemma move_left_nil (r : List BitCell) :
    (tape [] r).move .left = tape [] (none :: r) := by
  simp [tape, Tape.move_left_mk', ListBlank.cons_mk, default]

private lemma write_cons (l : List BitCell) (c d : BitCell) (r : List BitCell) :
    (tape l (c :: r)).write d = tape l (d :: r) := by
  simp [tape, Tape.write_mk']

private lemma write_nil (l : List BitCell) (c : BitCell) :
    (tape l []).write c = tape l [c] := by
  simp [tape, Tape.write_mk']

private lemma tape_trim_right (l r : List BitCell) (n : ℕ) :
    tape l (r ++ blanks n) = tape l r := by
  unfold tape
  apply congrArg (fun rr => Tape.mk' (ListBlank.mk l) rr)
  apply Quotient.sound'
  exact Or.inr ⟨n, by simp [default]⟩

private lemma tape_single_blank (r : List BitCell) :
    tape [none] r = tape [] r := by
  unfold tape
  apply congrArg (fun ll => Tape.mk' ll (ListBlank.mk r))
  apply Quotient.sound'
  exact Or.inr ⟨1, by simp [default]⟩

private abbrev Reaches (p : UnpairState) (l r : List BitCell)
    (q : UnpairState) (l' r' : List BitCell) (steps : ℕ) :=
  StepsTo (TM0.step unpairMachine) ⟨p, tape l r⟩ ⟨q, tape l' r'⟩ steps

private lemma one {p q : UnpairState} {l r l' r' : List BitCell}
    (h : TM0.step unpairMachine ⟨p, tape l r⟩ = some ⟨q, tape l' r'⟩) :
    Reaches p l r q l' r' 1 :=
  stepsTo_cons _ h (stepsTo_zero _ _)

private lemma start_reaches (r : List BitCell) :
    Reaches .start [] r .seekPair [some true] r 3 := by
  have first : Reaches .start [] r .mark [] (none :: r) 1 := by
    apply one
    simp [TM0.step, unpairMachine, move_left_nil]
  have second : Reaches .mark [] (none :: r) .enter [] (some true :: r) 1 := by
    apply one
    simp [TM0.step, unpairMachine, write_cons]
  have third : Reaches .enter [] (some true :: r) .seekPair [some true] r 1 := by
    apply one
    simp [TM0.step, unpairMachine, move_right]
  exact stepsTo_trans _ first (stepsTo_trans _ second third)

private lemma seek_output (b c : Bool) (left right : List BitCell) (gap : ℕ) :
    Reaches (.seekOutput b) (blanks gap ++ some c :: left) (none :: right)
      (.put b) (some c :: left) (blanks (gap + 1) ++ right) (gap + 2) := by
  induction gap generalizing right with
  | zero =>
      have first : Reaches (.seekOutput b) (some c :: left) (none :: right)
          (.seekOutput b) left (some c :: none :: right) 1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, move_left]
      have second : Reaches (.seekOutput b) left (some c :: none :: right)
          (.put b) (some c :: left) (none :: right) 1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, move_right]
      have h := stepsTo_trans _ first second
      simpa using h
  | succ k ih =>
      have first : Reaches (.seekOutput b) (none :: blanks k ++ some c :: left)
          (none :: right) (.seekOutput b) (blanks k ++ some c :: left) (none :: none :: right)
          1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, move_left]
      simpa [List.replicate_succ, blank_shift, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        stepsTo_trans _ first (ih (none :: right))

private lemma skip_to_pair (left right : List BitCell) (gap : ℕ) :
    Reaches .seekPair left (blanks gap ++ right)
      .seekPair (blanks gap ++ left) right gap := by
  induction gap generalizing left with
  | zero => exact stepsTo_zero _ _
  | succ k ih =>
      have first : Reaches .seekPair left (none :: (blanks k ++ right))
          .seekPair (none :: left) (blanks k ++ right) 1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, move_right]
      simpa [List.replicate_succ, blank_shift, List.append_assoc, Nat.add_comm] using
        stepsTo_trans _ first (ih (none :: left))

private lemma read_pair (b c : Bool) (left right : List BitCell) (gap : ℕ) :
    Reaches .seekPair (blanks gap ++ some c :: left) (some true :: some b :: right)
      .seekPair (blanks (gap + 1) ++ some b :: some c :: left) right (2 * gap + 9) := by
  let oldLeft := blanks gap ++ some c :: left
  have first : Reaches .seekPair oldLeft (some true :: some b :: right)
      .data (some true :: oldLeft) (some b :: right) 1 := by
    apply one
    simp [TM0.step, unpairMachine, head_cons, move_right]
  have second : Reaches .data (some true :: oldLeft) (some b :: right)
      (.backMarker b) (some true :: oldLeft) (none :: right) 1 := by
    apply one
    simp [TM0.step, unpairMachine, head_cons, write_cons]
  have third : Reaches (.backMarker b) (some true :: oldLeft) (none :: right)
      (.eraseMarker b) oldLeft (some true :: none :: right) 1 := by
    apply one
    simp [TM0.step, unpairMachine, move_left]
  have fourth : Reaches (.eraseMarker b) oldLeft (some true :: none :: right)
      (.seekOutput b) oldLeft (none :: none :: right) 1 := by
    apply one
    simp [TM0.step, unpairMachine, write_cons]
  have fifth := seek_output b c left (none :: right) gap
  have hblanks :
      blanks (gap + 1) ++ none :: right = none :: (blanks (gap + 1) ++ right) := by
    exact blank_shift _ _
  rw [hblanks] at fifth
  have sixth : Reaches (.put b) (some c :: left) (none :: (blanks (gap + 1) ++ right))
      .advance (some c :: left) (some b :: (blanks (gap + 1) ++ right)) 1 := by
    apply one
    simp [TM0.step, unpairMachine, write_cons]
  have seventh : Reaches .advance (some c :: left) (some b :: (blanks (gap + 1) ++ right))
      .seekPair (some b :: some c :: left) (blanks (gap + 1) ++ right) 1 := by
    apply one
    simp [TM0.step, unpairMachine, move_right]
  have h := stepsTo_trans _ first (stepsTo_trans _ second
    (stepsTo_trans _ third (stepsTo_trans _ fourth (stepsTo_trans _ fifth
      (stepsTo_trans _ sixth
        (stepsTo_trans _ seventh (skip_to_pair (some b :: some c :: left) right (gap + 1))))))))
  convert h using 1; omega

private abbrev cells (bits : List Bool) : List BitCell := bits.map some

private lemma erase_tail (left : List BitCell) (w : List Bool) :
    Reaches .erase left (cells w)
      .erase (blanks w.length ++ left) [] (2 * w.length) := by
  induction w generalizing left with
  | nil => exact stepsTo_zero _ _
  | cons b w ih =>
      have first : Reaches .erase left (some b :: cells w)
          .eraseNext left (none :: cells w) 1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, write_cons]
      have second : Reaches .eraseNext left (none :: cells w)
          .erase (none :: left) (cells w) 1 := by
        apply one
        simp [TM0.step, unpairMachine, move_right]
      have h := stepsTo_trans _ first (stepsTo_trans _ second (ih (none :: left)))
      have hleft : blanks w.length ++ none :: left = blanks (b :: w).length ++ left := by
        change List.replicate w.length (none : BitCell) ++ (none :: left) =
          List.replicate (w.length + 1) none ++ left
        rw [List.replicate_succ, List.cons_append]
        exact blank_shift _ _
      have htime : (2 * w.length + 1) + 1 = 2 * (b :: w).length := by
        simp only [List.length_cons]
        omega
      rw [← hleft, ← htime]
      exact h

private lemma skip_final_gap (b : Bool) (left right : List BitCell) (gap : ℕ) :
    Reaches .finishGap (blanks gap ++ some b :: left) (none :: right)
      .rewind left (some b :: (blanks (gap + 1) ++ right)) (gap + 2) := by
  induction gap generalizing right with
  | zero =>
      have first : Reaches .finishGap (some b :: left) (none :: right)
          .finishGap left (some b :: none :: right) 1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, move_left]
      have second : Reaches .finishGap left (some b :: none :: right)
          .rewind left (some b :: none :: right) 1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, write_cons]
      have h := stepsTo_trans _ first second
      simpa using h
  | succ k ih =>
      have first : Reaches .finishGap (none :: blanks k ++ some b :: left)
          (none :: right) .finishGap (blanks k ++ some b :: left)
          (none :: none :: right) 1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, move_left]
      simpa [List.replicate_succ, blank_shift, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        stepsTo_trans _ first (ih (none :: right))

private lemma rewind_output (left : List Bool) (b : Bool) (right : List BitCell) :
    Reaches .rewind (cells left) (some b :: right)
      .unmark [] (cells left.reverse ++ (some b :: right)) (left.length + 2) := by
  induction left generalizing b right with
  | nil =>
      have first : Reaches .rewind [] (some b :: right)
          .rewind [] (none :: some b :: right) 1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, move_left_nil]
      have second : Reaches .rewind [] (none :: some b :: right)
          .unmark [] (some b :: right) 1 := by
        apply one
        rw [show tape [] (some b :: right) = tape [none] (some b :: right) from
          (tape_single_blank _).symm]
        simp [TM0.step, unpairMachine, head_cons, move_right]
      have h := stepsTo_trans _ first second
      simpa using h
  | cons c left ih =>
      have first : Reaches .rewind (some c :: cells left) (some b :: right)
          .rewind (cells left) (some c :: some b :: right) 1 := by
        apply one
        simp [TM0.step, unpairMachine, head_cons, move_left]
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using
        stepsTo_trans _ first (ih c (some b :: right))

private lemma output_ready (rev : List Bool) (gap : ℕ) :
    Reaches .finishGap (blanks gap ++ cells (rev ++ [true])) [none]
      .unmark [] (some true :: cells rev.reverse ++ blanks (gap + 1)) (gap + rev.length + 4) := by
  obtain ⟨b, left, hleft⟩ : ∃ b left, rev ++ [true] = b :: left :=
    List.exists_cons_of_ne_nil (by simp)
  have skip := skip_final_gap b (cells left) [] gap
  rw [List.append_nil] at skip
  have h := stepsTo_trans _ skip (rewind_output left b (blanks (gap + 1)))
  have hlen : left.length = rev.length := by
    have val := congrArg List.length hleft
    simp at val
    omega
  have hrev : cells left.reverse ++ [some b] = some true :: cells rev.reverse := by
    have val := congrArg (fun xs : List Bool => cells xs.reverse) hleft
    simpa [List.reverse_append, List.reverse_cons] using val.symm
  rw [show cells left.reverse ++ some b :: blanks (gap + 1) =
    (cells left.reverse ++ [some b]) ++ blanks (gap + 1) by simp [List.append_assoc], hrev] at h
  simpa [hleft, hlen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private lemma finish (rev w : List Bool) (gap : ℕ) :
    Reaches .seekPair (blanks gap ++ cells (rev ++ [true])) (some false :: cells w)
      .done [] (cells rev.reverse) (3 * w.length + gap + rev.length + 10) := by
  let left := blanks gap ++ cells (rev ++ [true])
  have first : Reaches .seekPair left (some false :: cells w)
      .eraseNext left (none :: cells w) 1 := by
    apply one
    simp [TM0.step, unpairMachine, head_cons, write_cons]
  have second : Reaches .eraseNext left (none :: cells w)
      .erase (none :: left) (cells w) 1 := by
    apply one
    simp [TM0.step, unpairMachine, move_right]
  have third := erase_tail (none :: left) w
  have fourth : Reaches .erase (blanks w.length ++ none :: left) []
      .finishGap (blanks w.length ++ none :: left) [none] 1 := by
    apply one
    simp [TM0.step, unpairMachine, head_nil, write_nil]
  have hleft : blanks w.length ++ none :: left =
      blanks (w.length + 1 + gap) ++ cells (rev ++ [true]) := by
    simp [left, List.replicate_add, List.append_assoc]
  have fifth := output_ready rev (w.length + 1 + gap)
  rw [← hleft] at fifth
  let trailing := cells rev.reverse ++ blanks (w.length + 1 + gap + 1)
  have sixth : Reaches .unmark [] (some true :: trailing)
      .finishMove [] (none :: trailing) 1 := by
    apply one
    simp [TM0.step, unpairMachine, write_cons]
  have seventh : Reaches .finishMove [] (none :: trailing)
      .done [] (cells rev.reverse) 1 := by
    apply one
    simp [TM0.step, unpairMachine, move_right, tape_single_blank,
      trailing, tape_trim_right]
  have h := stepsTo_trans _ first (stepsTo_trans _ second
    (stepsTo_trans _ third (stepsTo_trans _ fourth (stepsTo_trans _ fifth
      (stepsTo_trans _ sixth seventh)))))
  convert h using 1; omega

private lemma run_pass (n : ℕ) (remaining rev w : List Bool)
    (hlen : rev.length + remaining.length ≤ n) :
    ∃ t ≤ remaining.length * (2 * n + 9) + 3 * w.length + 2 * n + 10,
      Reaches .seekPair (blanks rev.length ++ cells (rev ++ [true]))
        (cells (pairBits remaining w)) .done [] (cells (rev.reverse ++ remaining)) t := by
  induction remaining generalizing rev with
  | nil =>
      refine ⟨3 * w.length + rev.length + rev.length + 10, by simp at hlen ⊢; omega, ?_⟩
      simpa [pairBits] using finish rev w rev.length
  | cons b remaining ih =>
      obtain ⟨c, left, hleft⟩ : ∃ c left, rev ++ [true] = c :: left :=
        List.exists_cons_of_ne_nil (by simp)
      have first :
          Reaches .seekPair (blanks rev.length ++ cells (rev ++ [true]))
            (cells (pairBits (b :: remaining) w)) .seekPair
            (blanks (b :: rev).length ++ cells ((b :: rev) ++ [true]))
            (cells (pairBits remaining w)) (2 * rev.length + 9) := by
        simpa [hleft, pairBits] using
          read_pair b c (cells left) (cells (pairBits remaining w)) rev.length
      obtain ⟨t, ht, second⟩ := ih (b :: rev) (by simpa [Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hlen)
      refine ⟨2 * rev.length + 9 + t, ?_, ?_⟩
      · have mul_split : (b :: remaining).length * (2 * n + 9) =
            remaining.length * (2 * n + 9) + (2 * n + 9) := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        rw [mul_split]
        simp only [List.length_cons] at hlen
        omega
      · simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using
          stepsTo_trans _ first second

private theorem machine_unpairs (x w : List Bool) :
    MachineOutputsInTime unpairMachine (tapeSymbols (pairBits x w)) (tapeSymbols x)
      ((pairBits x w).length * (2 * (pairBits x w).length + 9) +
        5 * (pairBits x w).length + 13) := by
  obtain ⟨t, ht, second⟩ := run_pass x.length x [] w (by simp)
  have first := start_reaches (cells (pairBits x w))
  have all := stepsTo_trans _ first second
  have hx : x.length ≤ (pairBits x w).length := by rw [pairBits_length]; omega
  have hw : w.length ≤ (pairBits x w).length := by rw [pairBits_length]; omega
  have product := Nat.mul_le_mul hx
    (show 2 * x.length + 9 ≤ 2 * (pairBits x w).length + 9 by omega)
  refine ⟨.done, t + 3, by omega, ?_, ?_⟩
  · change StepsTo (TM0.step unpairMachine) ⟨.start, tape [] (cells (pairBits x w))⟩
      ⟨.done, tape [] (cells x)⟩ (t + 3)
    simpa using all
  · cases (Tape.mk₁ (tapeSymbols x)).head <;> simp [TM0.step, unpairMachine]

noncomputable def certificateProjection {α : Type} (enc : α → List Bool) :
    TM0ComputableInPolyTime
      (fun aw : α × List Bool => pairBits (enc aw.1) aw.2) enc Prod.fst where
  Λ := UnpairState
  M := unpairMachine
  S := Finset.univ
  supports := by simp [TM0.Supports]
  time := Polynomial.X * (2 * Polynomial.X + 9) + 5 * Polynomial.X + 13
  outputsFun aw := by
    simpa using machine_unpairs (enc aw.1) aw.2

/-- A polynomial-time decider is a polynomial-time verifier with empty witnesses. -/
theorem inNP_of_inP {α : Type} {enc : α → List Bool} {L : α → Prop} (h : InP enc L) :
    InNP enc L := by
  obtain ⟨decideL, ⟨machine⟩, correct⟩ := h
  refine ⟨0, fun x _ => decideL x, ?_, ⟨(certificateProjection enc).comp machine⟩⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], by simp, (correct x).mpr hx⟩
  · rintro ⟨_, _, hw⟩
    exact (correct x).mp hw

end WordRule
