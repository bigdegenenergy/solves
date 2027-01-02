import OMAStatements.S_oeis_a401377_c2
import Mathlib

open OMA.S_oeis_a401377_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a401377_c2.main := by
  have step (x n : Nat) :
      geom x (n + 6) =
        1 + x + x^2 + x^3 + x^4 + x^5 + x^6 * geom x n := by
    simp only [geom]
    ring
  have h7 (k : Nat) : 7 ∣ geom 2 (6*k+2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      rw [show 6*(k+1)+2 = (6*k+2)+6 by omega, step, hm]
      exact ⟨9 + 64*m, by ring⟩
  have h13 (l : Nat) : 13 ∣ geom 3 (6*l+2) := by
    induction l with
    | zero => decide
    | succ l ih =>
      obtain ⟨m, hm⟩ := ih
      rw [show 6*(l+1)+2 = (6*l+2)+6 by omega, step, hm]
      exact ⟨28 + 729*m, by ring⟩
  have hn (p : Nat) (hp : Nat.Prime p) (h2 : ¬p ∣ 2) (h3 : ¬p ∣ 3)
      (a b : Nat) : ¬p ∣ 2^a * 3^b := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact h2 (hp.dvd_of_dvd_pow h)
    · exact h3 (hp.dvd_of_dvd_pow h)
  intro k l
  dsimp only
  refine ⟨?_, ?_, ?_, dvd_mul_of_dvd_left (h7 k) _, dvd_mul_of_dvd_right (h13 l) _, ?_, ?_⟩
  · refine ⟨2^(3*k+1) * 3^(3*l+1), ?_⟩
    rw [show 6*k+2 = (3*k+1)*2 by omega,
      show 6*l+2 = (3*l+1)*2 by omega, pow_mul, pow_mul, mul_pow]
  · unfold prime; decide
  · unfold prime; decide
  · exact hn 7 (by decide) (by decide) (by decide) _ _
  · exact hn 13 (by decide) (by decide) (by decide) _ _
