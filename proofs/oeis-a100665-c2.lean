import OMAStatements.S_oeis_a100665_c2
import Mathlib

-- Problem: oeis-a100665-c2: rooted recurrence equals g^(1/x) by strong induction
-- Upstream: statements/oeis-a100665-c2.lean (declaration OMA.S_oeis_a100665_c2.main)
-- Credit: @taka12167
namespace OMA.P_oeis_a100665_c2

theorem key {y c x : ℝ} (hy : 0 ≤ y) (hx : 0 < x) :
    ((y ^ (1 / x)) ^ c) ^ x = y ^ c := by
  rw [← Real.rpow_mul hy, ← Real.rpow_mul hy]
  congr 1
  field_simp

end OMA.P_oeis_a100665_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a100665_c2.main := by
  intro m k hm hmk b c g hb hc g0 g1 grec x hx h
  have hx' : (1 / x) ≠ 0 := by positivity
  -- g is nonnegative
  have gnn : ∀ n, 0 ≤ g n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h0 : n = 0
      · subst h0; rw [g0]
      by_cases hlt : n < k
      · rw [g1 n (by omega) hlt]; norm_num
      · rw [grec n (by omega)]
        apply Finset.sum_nonneg
        intro i _
        have := ih (n - (i.val + 1)) (by omega)
        exact mul_nonneg (hb i).le (Real.rpow_nonneg this _)
  -- the recursion for the rooted sequence
  have step : ∀ n, k ≤ n →
      (∑ i, b i * ((g (n - (i.val + 1)) ^ (1 / x)) ^ c i) ^ x) ^ (1 / x) = g n ^ (1 / x) := by
    intro n hn
    rw [grec n hn]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [OMA.P_oeis_a100665_c2.key (gnn _) hx]
  constructor
  · rintro ⟨h0, h1, hrec⟩
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; rw [h0, g0, Real.zero_rpow hx']
      by_cases hlt : n < k
      · rw [h1 n (by omega) hlt, g1 n (by omega) hlt, Real.one_rpow]
      · rw [hrec n (by omega), ← step n (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [ih (n - (i.val + 1)) (by omega)]
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [g0, Real.zero_rpow hx']
    · intro j hj hjk
      simp only [g1 j hj hjk, Real.one_rpow]
    · intro n hn
      exact (step n hn).symm
