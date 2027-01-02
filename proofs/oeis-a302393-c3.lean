import OMAStatements.S_oeis_a302393_c3

/-!
Proof for OEIS A302393: generating function and recurrence for the number of even parts in the
partitions of 3n into 3 parts.

Source URL: https://oeis.org/A302393

Reuse: the partition re-indexing (`sum_parts3`, `formula`) and the parity-shift proof of the
order-7 linear recurrence for `n > 7` (`icc_range`, `icc_range'`, `wo`, `we`, `GO`, `GE`, `FO`,
`FE`, `u`, `a_eq`, `GO_shift`, `GE_shift`, `FO_succ`, `FE_succ`, `step`, `GO_twelve`, `GE_twelve`,
`u_four`, `step_int`, `u_four_int`, `recurrence`) are reused from `oeis-a302393-c2`.

New here: we evaluate the initial values `a 0` through `a 7` via `a_eq` (`0, 0, 5, 8, 18, 24, 41,
50`) and combine them with the recurrence for `n > 7` to prove the full cleared-denominator
generating function identity in `PowerSeries ℤ`.
-/

namespace OMA.P_oeis_a302393_c3

open Finset PowerSeries OMA.S_oeis_a302393_c3

theorem sum_parts3 {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ × ℕ → M) :
    ∑ t ∈ parts3 m, g t = ∑ k ∈ Icc 1 (m / 3), ∑ i ∈ Icc k ((m - k) / 2), g (k, i, m - i - k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => ⟨t.1, t.2.1⟩) (fun p _ => (p.1, p.2, m - p.2 - p.1))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    simp only [parts3, mem_filter, mem_product, mem_Icc] at h
    simp only [mem_sigma, mem_Icc]
    omega
  · rintro ⟨k, i⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp only [parts3, mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [parts3, mem_filter, mem_product, mem_Icc] at h
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨k, i⟩ _
    rfl
  · rintro ⟨x, y, z⟩ h
    simp only [parts3, mem_filter, mem_product, mem_Icc] at h
    have : z = m - y - x := by omega
    subst this
    rfl

theorem formula (n : ℕ) :
    a n = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc k ((3 * n - k) / 2),
      ((k + 1) % 2 + (i + 1) % 2 + (3 * n - i - k + 1) % 2) := by
  unfold a
  rw [sum_parts3, show 3 * n / 3 = n by omega]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [evenParts, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  split_ifs <;> omega

theorem icc_range (m : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Icc 1 m, f k = ∑ t ∈ range m, f (t + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem icc_range' (k X : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Icc k X, f i = ∑ j ∈ range (X + 1 - k), f (k + j) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]

/-- Number of odd parts among `x, y, z`. -/
def wo (x y z : ℕ) : ℕ := x % 2 + y % 2 + z % 2

/-- Number of even parts among `x, y, z`. -/
def we (x y z : ℕ) : ℕ := (x + 1) % 2 + (y + 1) % 2 + (z + 1) % 2

def GO (m k : ℕ) : ℕ :=
  ∑ j ∈ range ((m - k) / 2 + 1 - k), wo k (k + j) (m - (k + j) - k)

def GE (m k : ℕ) : ℕ :=
  ∑ j ∈ range ((m - k) / 2 + 1 - k), we k (k + j) (m - (k + j) - k)

def FO (m : ℕ) : ℕ := ∑ t ∈ range (m / 3), GO m (t + 1)

def FE (m : ℕ) : ℕ := ∑ t ∈ range (m / 3), GE m (t + 1)

def u (n : ℕ) : ℕ := GE (3 * n + 6) 1 + GO (3 * n + 3) 1

theorem a_eq (n : ℕ) : a n = FE (3 * n) := by
  rw [formula]
  unfold FE
  rw [show 3 * n / 3 = n by omega, icc_range]
  refine sum_congr rfl fun t _ => ?_
  rw [icc_range']
  rfl

theorem GO_shift (m t : ℕ) : GO (m + 3) (t + 2) = GE m (t + 1) := by
  unfold GO GE
  rw [show (m + 3 - (t + 2)) / 2 + 1 - (t + 2) = (m - (t + 1)) / 2 + 1 - (t + 1) by omega]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  unfold wo we
  omega

theorem GE_shift (m t : ℕ) : GE (m + 3) (t + 2) = GO m (t + 1) := by
  unfold GO GE
  rw [show (m + 3 - (t + 2)) / 2 + 1 - (t + 2) = (m - (t + 1)) / 2 + 1 - (t + 1) by omega]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  unfold wo we
  omega

theorem FO_succ (m : ℕ) : FO (m + 3) = GO (m + 3) 1 + FE m := by
  unfold FO FE
  rw [show (m + 3) / 3 = m / 3 + 1 by omega, sum_range_succ', add_comm]
  congr 1
  exact sum_congr rfl fun t _ => GO_shift m t

theorem FE_succ (m : ℕ) : FE (m + 3) = GE (m + 3) 1 + FO m := by
  unfold FO FE
  rw [show (m + 3) / 3 = m / 3 + 1 by omega, sum_range_succ', add_comm]
  congr 1
  exact sum_congr rfl fun t _ => GE_shift m t

theorem step (n : ℕ) : FE (3 * n + 6) = FE (3 * n) + u n := by
  rw [show 3 * n + 6 = 3 * n + 3 + 3 by omega, FE_succ, FO_succ]
  unfold u
  rw [show 3 * n + 3 + 3 = 3 * n + 6 by omega]
  ring

theorem GO_twelve (m : ℕ) (hm : 1 ≤ m) : GO (m + 12) 1 = GO m 1 + 12 := by
  unfold GO
  rw [show (m + 12 - 1) / 2 + 1 - 1 = (m - 1) / 2 + 1 - 1 + 6 by omega]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ]
  have hs : ∑ x ∈ range ((m - 1) / 2 + 1 - 1), wo 1 (1 + x) (m + 12 - (1 + x) - 1) =
      ∑ x ∈ range ((m - 1) / 2 + 1 - 1), wo 1 (1 + x) (m - (1 + x) - 1) :=
    sum_congr rfl fun x hx => by
      rw [mem_range] at hx
      unfold wo
      omega
  rw [hs]
  unfold wo
  omega

theorem GE_twelve (m : ℕ) (hm : 1 ≤ m) : GE (m + 12) 1 = GE m 1 + 6 := by
  unfold GE
  rw [show (m + 12 - 1) / 2 + 1 - 1 = (m - 1) / 2 + 1 - 1 + 6 by omega]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ]
  have hs : ∑ x ∈ range ((m - 1) / 2 + 1 - 1), we 1 (1 + x) (m + 12 - (1 + x) - 1) =
      ∑ x ∈ range ((m - 1) / 2 + 1 - 1), we 1 (1 + x) (m - (1 + x) - 1) :=
    sum_congr rfl fun x hx => by
      rw [mem_range] at hx
      unfold we
      omega
  rw [hs]
  unfold we
  omega

theorem u_four (n : ℕ) : u (n + 4) = u n + 18 := by
  unfold u
  rw [show 3 * (n + 4) + 6 = 3 * n + 6 + 12 by ring,
    show 3 * (n + 4) + 3 = 3 * n + 3 + 12 by ring,
    GE_twelve _ (by omega), GO_twelve _ (by omega)]
  ring

theorem step_int (n : ℕ) : (FE (3 * n + 6) : ℤ) = (FE (3 * n) : ℤ) + (u n : ℤ) := by
  exact_mod_cast step n

theorem u_four_int (n : ℕ) : (u (n + 4) : ℤ) = (u n : ℤ) + 18 := by
  exact_mod_cast u_four n

theorem recurrence : ∀ n : ℕ, 7 < n →
    (a n : ℤ) = (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ) +
      (a (n - 4) : ℤ) - (a (n - 5) : ℤ) - (a (n - 6) : ℤ) + (a (n - 7) : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a_eq]
  simp
  have r0 := step_int (m + 1)
  have r1 := step_int (m + 2)
  have r4 := step_int (m + 5)
  have r5 := step_int (m + 6)
  have q0 := u_four_int (m + 1)
  have q1 := u_four_int (m + 2)
  ring_nf at *
  linear_combination r0 - r1 - r4 + r5 + q1 - q0

theorem a_0 : a 0 = 0 := by rw [a_eq]; decide
theorem a_1 : a 1 = 0 := by rw [a_eq]; decide
theorem a_2 : a 2 = 5 := by rw [a_eq]; decide
theorem a_3 : a 3 = 8 := by rw [a_eq]; decide
theorem a_4 : a 4 = 18 := by rw [a_eq]; decide
theorem a_5 : a 5 = 24 := by rw [a_eq]; decide
theorem a_6 : a 6 = 41 := by rw [a_eq]; decide
theorem a_7 : a 7 = 50 := by rw [a_eq]; decide

theorem gf :
    PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      X ^ 2 * (5 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4) := by
  let x : PowerSeries ℤ := PowerSeries.X
  have hden : ((1 - x) ^ 3 * (1 + x) ^ 2 * (1 + x ^ 2) : PowerSeries ℤ) =
      1 - x ^ 1 - x ^ 2 + x ^ 3 - x ^ 4 + x ^ 5 + x ^ 6 - x ^ 7 := by
    ring
  have hnum : (x ^ 2 * (5 + 3 * x + 5 * x ^ 2 + 3 * x ^ 3 + 2 * x ^ 4) : PowerSeries ℤ) =
      (5 : ℤ) • x ^ 2 + (3 : ℤ) • x ^ 3 + (5 : ℤ) • x ^ 4 +
        (3 : ℤ) • x ^ 5 + (2 : ℤ) • x ^ 6 := by
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    ring
  change PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - x) ^ 3 * (1 + x) ^ 2 * (1 + x ^ 2)) =
    x ^ 2 * (5 + 3 * x + 5 * x ^ 2 + 3 * x ^ 3 + 2 * x ^ 4)
  rw [hden, hnum]
  ext n
  dsimp [x]
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, map_zsmul, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow]
  by_cases hn : n < 8
  · interval_cases n <;> norm_num [a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7]
  · have hr := recurrence n (by omega)
    simp [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 5 by omega, show n ≠ 6 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega,
      show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega,
      show 7 ≤ n by omega]
    omega

end OMA.P_oeis_a302393_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a302393_c3.main :=
  ⟨OMA.P_oeis_a302393_c3.gf, OMA.P_oeis_a302393_c3.recurrence⟩
