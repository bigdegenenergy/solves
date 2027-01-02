import OMAStatements.S_oeis_a152050_c2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open OMA.S_oeis_a152050_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a152050_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨L, hL, hc⟩ := h 5 5 (by decide) (by decide) (by decide)
    interval_cases L <;> exact (by unfold complete; decide : ¬ complete 5 _) hc
  · intro L hc
    obtain ⟨hp, hq, hr⟩ := hc
    rcases hp.eq_two_or_odd with h | h
    · subst L
      exact (by decide : ¬ Nat.Prime 4) hq
    · have hd : 2 ∣ 2 + L + 1 := by omega
      rcases (Nat.dvd_prime hr).mp hd with he | he <;> omega
  · refine ⟨by decide, by unfold complete; decide, ?_⟩
    intro L hc
    by_contra! hL
    interval_cases L <;> exact (by unfold complete; decide : ¬ complete 29 _) hc
