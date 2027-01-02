import OMAStatements.S_oeis_a163250_c2

open OMA.S_oeis_a163250_c2
open Finset

private def row (m k : ℕ) : ℕ :=
  ∑ i ∈ range (k + 1), i ^ 2 * Nat.choose m (k - i)

private theorem row_zero (k : ℕ) : row 0 k = k ^ 2 := by
  rw [row, sum_range_succ]
  have h : (∑ i ∈ range k, i ^ 2 * Nat.choose 0 (k - i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.choose_eq_zero_of_lt (show 0 < k - i by omega), mul_zero]
  simp [h]

private theorem row_pascal (m k : ℕ) :
    row (m + 1) (k + 1) = row m (k + 1) + row m k := by
  simp only [row, sum_range_succ (n := k + 1), Nat.sub_self, Nat.choose_zero_right, mul_one]
  have h : ∀ i ∈ range (k + 1),
      i ^ 2 * Nat.choose (m + 1) (k + 1 - i) =
      i ^ 2 * Nat.choose m (k + 1 - i) + i ^ 2 * Nat.choose m (k - i) := by
    intro i hi
    have hi' := mem_range.mp hi
    have hs : k + 1 - i = (k - i) + 1 := by omega
    rw [hs, Nat.choose_succ_succ, mul_add]
    simp only [Nat.add_comm]
  rw [sum_congr rfl h, sum_add_distrib]
  ac_rfl

private theorem step (n : ℕ) : a (n + 2) = (n + 1)^2 + a (n + 1) + a n := by
  change (∑ k ∈ range (n + 2), row (n + 2 - 1 - k) k) =
    (n + 1)^2 + (∑ k ∈ range (n + 1), row (n + 1 - 1 - k) k) +
    ∑ k ∈ range n, row (n - 1 - k) k
  rw [sum_range_succ]
  simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
    Nat.sub_self, row_zero]
  have h : (∑ k ∈ range (n + 1), row (n + 1 - k) k) =
      (∑ k ∈ range (n + 1), row (n - k) k) +
      ∑ k ∈ range n, row (n - 1 - k) k := by
    rw [sum_range_succ', sum_range_succ' (f := fun k => row (n - k) k)]
    have hs : ∀ k ∈ range n,
        row (n + 1 - (k + 1)) (k + 1) =
        row (n - (k + 1)) (k + 1) + row (n - 1 - k) k := by
      intro k hk
      have hk' := mem_range.mp hk
      rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, row_pascal,
        show n - (k + 1) = n - 1 - k by omega]
    rw [sum_congr rfl hs, sum_add_distrib]
    simp only [row, sum_range_one, Nat.zero_pow (by decide : 0 < 2), zero_mul, add_zero, zero_add]
  rw [h]
  ac_rfl

private theorem closed (n : ℕ) : a n + (n ^ 2 + 4 * n + 8) = Nat.fib (n + 6) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih₀ ih₁ =>
    rw [step, show n + 2 + 6 = (n + 6) + 2 by omega, Nat.fib_add_two, ← ih₀,
      show n + 6 + 1 = n + 1 + 6 by omega, ← ih₁]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a163250_c2.main := by
  refine ⟨?_, closed⟩
  intro n hn
  have he : n = (n - 2) + 2 := by omega
  calc
    a n = a ((n - 2) + 2) := congrArg a he
    _ = ((n - 2) + 1) ^ 2 + a ((n - 2) + 1) + a (n - 2) := step _
    _ = (n - 1) ^ 2 + a (n - 1) + a (n - 2) := by
      rw [show n - 2 + 1 = n - 1 by omega]
