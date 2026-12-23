import WordRule.Meaning

/-! The no-reversal test uses only outcomes of the very same rule. -/
namespace WordRule
open TensePolicy

/-- On an active state only the first chosen bit is reversed. Every
    subsequent choice uses the same reader. -/
def NoFlip (p : Bound) (V : Verifier) (r : Reader) : Prop :=
  ∀ x u, active p V x u →
    (process p V x).Wins (policy p V r x) (put u (!(selected r x u))) →
      (process p V x).Wins (policy p V r x) u

theorem flip_iff (p : Bound) (V : Verifier) (r : Reader) :
    NoFlip p V r ↔ ∀ x, (process p V x).Observes (policy p V r x) := by
  constructor
  · intro no x u
    rintro _ ⟨go,b,rfl⟩ win
    have write := at_open p V r x u go
    by_cases e : b=selected r x u
    · rw [write,← e]
      exact win
    have diff : b= !(selected r x u) := by
      cases t : selected r x u <;> cases b <;> simp_all
    rw [diff] at win
    exact (World.next_value (legal p V r x)
      (show (process p V x).next u (put u false) from ⟨go,false,rfl⟩)).mp (no x u go win)
  · intro read x u go win
    let y := put u (!(selected r x u))
    have step : (process p V x).next u y := ⟨go,_,rfl⟩
    exact (World.next_value (legal p V r x) step).mpr (read x _ _ step win)

theorem own_path_no_flip (p : Bound) (V : Verifier) (r : Reader)
    (actual : ReportsOwnPath p V r) : NoFlip p V r :=
  (flip_iff _ _ _).mpr (observes p V r actual)

theorem missed_has_flip (p : Bound) (V : Verifier) (r : Reader) :
    (∃ x u, possible p V x u ∧ ¬(process p V x).Wins (policy p V r x) u) ↔
    ∃ x u, active p V x u ∧ ¬(process p V x).Wins (policy p V r x) u ∧
      (process p V x).Wins (policy p V r x) (put u (!(selected r x u))) := by
  constructor
  · rintro ⟨x,u,can,lose⟩
    obtain ⟨s,t,step,old,yes⟩ := (@World.missed_iff_boundary (process p V x)
      (policy p V r x)).mp ⟨u,(path_iff _ _ _ _).mpr can,lose⟩
    have across := World.next_value (legal p V r x) step
    obtain ⟨go,b,rfl⟩ := step
    have different : b≠selected r x s := by
      intro eq
      apply old
      apply across.mpr
      rw [at_open _ _ _ _ _ go,← eq]
      exact yes
    have opposite : b= !(selected r x s) := by
      revert different
      cases selected r x s <;> cases b <;> decide
    exact ⟨x,s,go,old,opposite ▸ yes⟩
  · rintro ⟨x,u,go,fail,win⟩
    exact ⟨x,u,(path_iff _ _ _ _).mp (.via
      ⟨go,!(selected r x u),rfl⟩ (World.sound win)),fail⟩

end WordRule
