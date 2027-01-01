import OMAStatements.S_oeis_a301674_c2
import Mathlib
-- ID: oeis-a301674-c2
-- UTC: 2027-01-01T00:32:26Z
-- SHA: bf9e1b85fa33d1e56b108d83b95470afb46a2e0e
-- Model: GPT-6
open OMA.S_oeis_a301674_c2 Finset

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a301674_c2.main := by
  let t (n k : ℕ) : ℤ := (-1) ^ (n-k) * (Nat.choose k (n-k) : ℤ)
  let S (f : ℕ → ℤ) (n : ℕ) := ∑ k ∈ range (n+1), f k * t n k
  have step (f : ℕ → ℤ) (n : ℕ) :
      S f (n+2) = S (fun k => f (k+1)) (n+1) - S (fun k => f (k+1)) n := by
    unfold S
    rw [sum_range_succ' _ (n+2)]
    have hz : t (n+2) 0 = 0 := by simp [t]
    rw [hz, mul_zero, add_zero, sum_range_succ _ (n+1), sum_range_succ _ (n+1)]
    have top : t (n+2) (n+1+1) = t (n+1) (n+1) := by simp [t]
    rw [top, add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro k hk
    have h := mem_range.mp hk
    have e : n+2-(k+1) = n-k+1 := by omega
    have e' : n+1-k = n-k+1 := by omega
    simp only [t, e, e', Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  let B := S (fun _ => 1)
  have br (n : ℕ) : B (n+2) = B (n+1) - B n := step (fun _ => 1) n
  have aux (n : ℕ) : S (fun k => ((k+1 : ℕ) : ℤ)) n = A076118 n + B n := by
    simp only [S, B, t, A076118, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      mul_assoc, sum_add_distrib]
  have wr (n : ℕ) : A076118 (n+2) = A076118 (n+1) - A076118 n + B (n+2) := by
    have h := step (fun k => (k : ℤ)) n
    rw [aux, aux] at h
    have he : S (fun k => (k : ℤ)) (n+2) = A076118 (n+2) := by
      simp only [S, t, A076118, mul_assoc]
    rw [he] at h
    rw [br]
    linarith
  let R (n : ℕ) := 40 * (n : ℤ) - 18 * (-1) ^ n - 6 * (-1) ^ n * A076118 (n+1)
      + 6 * A049347 n - 4 * A049347 (n-1)
  have per (n : ℕ) : A049347 (n+3) = A049347 n := by simp [A049347]
  have recR (n : ℕ) : R (n+9) = -R (n+8) + 2 * R (n+6) + 2 * R (n+5) -
      R (n+3) - R (n+2) := by
    unfold R
    simp only [Nat.reduceAdd, Nat.add_assoc]
    rw [wr (n+8), wr (n+7), wr (n+6), wr (n+5), wr (n+4), wr (n+3), wr (n+2)]
    rw [br (n+8), br (n+7), br (n+6), br (n+5), br (n+4), br (n+3), br (n+2)]
    have pm (k : ℕ) (hk : 0 < k) : n+k-1 = n+(k-1) := by omega
    simp only [pm 9 (by decide), pm 8 (by decide), pm 6 (by decide), pm 5 (by decide), pm 3 (by decide),
      pm 2 (by decide), Nat.reduceSub]
    rw [per (n+6), per (n+5), per (n+4), per (n+3), per (n+2), per (n+1), per n]
    push_cast
    simp only [pow_add]
    ring
  intro n hn
  change 9 * a n = R n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 9
    · interval_cases n <;> decide
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 9 ≤ n by omega)
    rw [a, recR]
    linear_combination -(ih (m+8) (by omega) (by omega)) +
      2 * ih (m+6) (by omega) (by omega) + 2 * ih (m+5) (by omega) (by omega) -
      ih (m+3) (by omega) (by omega) - ih (m+2) (by omega) (by omega)
