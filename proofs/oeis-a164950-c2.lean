import OMAStatements.S_oeis_a164950_c2
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a164950_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a164950_c2.main := by
  constructor
  · intro n k y hn hp
    have invariant : lives y + k = 3*n ∧ 0 < lives y := by
      induction hp with
      | start =>
        dsimp [lives]
        omega
      | next _ hm ih =>
        cases hm <;> dsimp [lives] at ih ⊢ <;> omega
    exact ⟨invariant.1, by have := invariant.2; omega⟩
  · intro n hlo hhi
    interval_cases n <;> decide
