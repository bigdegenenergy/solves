import OMAStatements.S_mo_301711_c3

/-!
For negative exponents, repeated even and odd cancellation gives arbitrary
orders of decay at the origin. Unit coefficients prevent the sums from
tending to zero.

For exponents from zero to one, we place a positive and a negative tent
in each interval between consecutive powers of eight. The tents cancel
when summed over the interval. The peaks exceed the proposed sum bound.
The power-series summation by parts identity comes from mo-301711-c2.

For exponents at least one, the triangle inequality gives the sum bound.
-/

namespace OMA.P_mo_301711_c3

open Finset Filter Topology

noncomputable def series (b : ℕ → ℝ) (q : ℝ) : ℝ := ∑' n, b n * q ^ n

theorem norm_term {q : ℝ} (hq : 0 ≤ q) (x : ℝ) (n : ℕ) :
    ‖x * q ^ n‖ = |x| * q ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq n)]

theorem series_summable {b : ℕ → ℝ} {q C : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hb : ∀ n, |b n| ≤ C) : Summable (fun n => b n * q ^ n) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hq').mul_left C)
    (fun n => by rw [norm_term hq]; exact mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hq n))

theorem series_bound {b : ℕ → ℝ} {q C : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hb : ∀ n, |b n| ≤ C) : |series b q| ≤ C * (1 - q)⁻¹ :=
  tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq hq').mul_left C)
    (fun n => by rw [norm_term hq]; exact mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hq n))

theorem series_pair {b : ℕ → ℝ} {q C : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hb : ∀ n, |b n| ≤ C) :
    series b q = series (fun n => b (2 * n)) (q ^ 2) +
      q * series (fun n => b (2 * n + 1)) (q ^ 2) := by
  have hq2 : q ^ 2 < 1 := by nlinarith [mul_nonneg hq (show 0 ≤ 1 - q by linarith)]
  have e : (fun n => b (2 * n) * q ^ (2 * n)) = fun n => b (2 * n) * (q ^ 2) ^ n := by
    ext n
    rw [pow_mul]
  have o : (fun n => b (2 * n + 1) * q ^ (2 * n + 1)) =
      fun n => q * (b (2 * n + 1) * (q ^ 2) ^ n) := by
    ext n
    rw [pow_succ, pow_mul]
    ring
  have he := series_summable (sq_nonneg q) hq2 (fun n => hb (2 * n))
  have ho := (series_summable (sq_nonneg q) hq2 (fun n => hb (2 * n + 1))).mul_left q
  rw [← e] at he
  rw [← o] at ho
  unfold series
  have hs := tsum_even_add_odd (f := fun n => b n * q ^ n) he ho
  rw [e, o, tsum_mul_left] at hs
  exact hs.symm

noncomputable def asComplex (b : ℕ → ℝ) (n : ℕ) : ℂ := (b (n - 1) : ℂ)

theorem asComplex_unit {b : ℕ → ℝ} (hb : ∀ n, |b n| = 1) (n : ℕ) :
    ‖asComplex b n‖ = 1 := by simp [asComplex, Real.norm_eq_abs, hb]

theorem laplace_series {b : ℕ → ℝ} (y : ℝ) :
    (∑' n : ℕ, asComplex b (n + 1) *
        Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ)))) =
      ((Real.exp (-y) * series b (Real.exp (-y)) : ℝ) : ℂ) := by
  unfold series
  rw [← tsum_mul_left, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  have hq : Real.exp (-y) ^ (n + 1) = Real.exp (-((n + 1 : ℕ) : ℝ) * y) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [show Real.exp (-y) * (b n * Real.exp (-y) ^ n) =
      b n * Real.exp (-y) ^ (n + 1) by rw [pow_succ]; ring, hq]
  simp only [asComplex, Nat.add_sub_cancel, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  congr 2
  push_cast
  ring

theorem sums_series (b : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ Icc 1 m, asComplex b n) = ((∑ n ∈ range m, b n : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ, Complex.ofReal_add]
    simp [asComplex]

/-- The summation by parts identity for power series is from mo-301711-c2. -/
theorem sbp (b B : ℕ → ℝ) (q : ℝ) (h0 : B 0 = b 0) (hs : ∀ n, B (n + 1) = B n + b (n + 1))
    (hb : Summable fun n => b n * q ^ n) (hB : Summable fun n => B n * q ^ n) :
    series b q = (1 - q) * series B q := by
  unfold series
  have hB1 : Summable fun n => B (n + 1) * q ^ (n + 1) := (summable_nat_add_iff 1).2 hB
  have hBq : Summable fun n => q * (B n * q ^ n) := hB.mul_left q
  have e1 : ∀ n, b (n + 1) * q ^ (n + 1) = B (n + 1) * q ^ (n + 1) - q * (B n * q ^ n) := by
    intro n; rw [hs]; ring
  have hL : ∑' n, b n * q ^ n = b 0 * q ^ 0 + ∑' n, b (n + 1) * q ^ (n + 1) := hb.tsum_eq_zero_add
  have hF : ∑' n, B n * q ^ n = B 0 * q ^ 0 + ∑' n, B (n + 1) * q ^ (n + 1) := hB.tsum_eq_zero_add
  have hM : ∑' n, b (n + 1) * q ^ (n + 1) =
      ∑' n, B (n + 1) * q ^ (n + 1) - q * ∑' n, B n * q ^ n := by
    rw [← tsum_mul_left, ← hB1.tsum_sub hBq]; exact tsum_congr e1
  rw [hL, hM]
  linear_combination (-1 : ℝ) * hF - q ^ 0 * h0

end OMA.P_mo_301711_c3

namespace OMA.P_mo_301711_c3

open Finset

def tent (L r : ℕ) : ℕ := min r (2 * L - r)

def wave (L r : ℕ) : ℤ := (tent L r : ℤ) - (tent L (r - 2 * L) : ℤ)

def accum (L r : ℕ) : ℤ := ∑ i ∈ range r, wave L i

theorem tent_zero {L r : ℕ} (h : 2 * L ≤ r) : tent L r = 0 := by
  unfold tent
  omega

theorem tent_le (L r : ℕ) : tent L r ≤ L := by unfold tent; omega

theorem wave_zero {L r : ℕ} (h : 4 * L ≤ r) : wave L r = 0 := by
  rw [wave, tent_zero (by omega : 2 * L ≤ r), tent_zero (by omega : 2 * L ≤ r - 2 * L)]
  simp

theorem wave_bound (L r : ℕ) : |wave L r| ≤ (L : ℤ) := by
  have h1 := tent_le L r
  have h2 := tent_le L (r - 2 * L)
  rw [abs_le, wave]
  omega

theorem wave_step (L r : ℕ) : |wave L (r + 1) - wave L r| ≤ 1 := by
  unfold wave tent
  rw [abs_le]
  by_cases h : r < 2 * L <;> omega

theorem accum_step (L r : ℕ) : accum L (r + 1) = accum L r + wave L r := by
  exact sum_range_succ _ _

theorem accum_zero {L r : ℕ} (hr : 4 * L ≤ r) : accum L r = 0 := by
  unfold accum
  obtain ⟨s, hs⟩ : ∃ s, r = 2 * L + s := ⟨r - 2 * L, by omega⟩
  rw [hs, sum_range_add]
  have hfirst : ∀ i ∈ range (2 * L), wave L i = (tent L i : ℤ) := by
    intro i hi
    rw [mem_range] at hi
    have : i - 2 * L = 0 := by omega
    simp [wave, this, tent]
  have hsecond : ∀ i : ℕ, wave L (2 * L + i) = -(tent L i : ℤ) := by
    intro i
    rw [wave, tent_zero (by omega : 2 * L ≤ 2 * L + i),
      show 2 * L + i - 2 * L = i by omega]
    simp
  rw [sum_congr rfl hfirst]
  simp_rw [hsecond, sum_neg_distrib]
  obtain ⟨t, ht⟩ : ∃ t, s = 2 * L + t := ⟨s - 2 * L, by omega⟩
  rw [ht, sum_range_add]
  have htail : ∑ i ∈ range t, (tent L (2 * L + i) : ℤ) = 0 :=
    sum_eq_zero fun i _ => by rw [tent_zero (by omega : 2 * L ≤ 2 * L + i)]; simp
  rw [htail, add_zero, add_neg_cancel]

theorem accum_bound (L r : ℕ) : |accum L r| ≤ 4 * (L : ℤ) ^ 2 := by
  by_cases hr : 4 * L ≤ r
  · rw [accum_zero hr, abs_zero]; positivity
  · calc
      |accum L r| ≤ ∑ i ∈ range r, |wave L i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range r, (L : ℤ) := sum_le_sum fun i _ => wave_bound L i
      _ = (r : ℤ) * L := by simp
      _ ≤ 4 * (L : ℤ) ^ 2 := by
        have h : (r : ℤ) ≤ 4 * (L : ℤ) := by omega
        nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℤ) ≤ L by positivity)]

def start (j : ℕ) : ℕ := 8 ^ Nat.log 8 j

noncomputable def width (b : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ) ^ b⌋₊

noncomputable def firstSum (b : ℝ) (j : ℕ) : ℤ :=
  wave (width b (start j)) (j - start j)

noncomputable def secondSum (b : ℝ) (j : ℕ) : ℤ :=
  accum (width b (start j)) (j - start j)

theorem start_pos (j : ℕ) : 0 < start j := by unfold start; positivity

theorem start_le {j : ℕ} (hj : j ≠ 0) : start j ≤ j :=
  Nat.pow_log_le_self 8 hj

theorem lt_next_start (j : ℕ) : j < 8 * start j := by
  have h := Nat.lt_pow_succ_log_self (b := 8) (by decide) j
  simpa [start, pow_succ, Nat.mul_comm] using h

theorem start_eq {N j : ℕ} (hN : N ≤ j) (hj : j < 8 * N)
    {k : ℕ} (hk : N = 8 ^ k) : start j = N := by
  subst N
  unfold start
  rw [Nat.log_eq_of_pow_le_of_lt_pow hN (by simpa [pow_succ, Nat.mul_comm] using hj)]

theorem width_le {b : ℝ} (hb : b ≤ 1) {N : ℕ} (hN : 0 < N) : width b N ≤ N := by
  have hreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.rpow_le_rpow_of_exponent_le hreal hb
  rw [Real.rpow_one] at h
  exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) b)).trans h

theorem first_zero (b : ℝ) : firstSum b 0 = 0 := by simp [firstSum, start, wave, tent]

theorem second_zero (b : ℝ) : secondSum b 0 = 0 := by simp [secondSum, start, accum]

theorem first_step {b : ℝ} (hb : b ≤ 1) (j : ℕ) :
    |firstSum b (j + 1) - firstSum b j| ≤ 1 := by
  by_cases hj : j = 0
  · subst j
    simp [firstSum, start, wave, tent]
  have hN := start_le hj
  have hlt := lt_next_start j
  by_cases hs : j + 1 < 8 * start j
  · have he : start (j + 1) = start j := start_eq (hN.trans (Nat.le_succ j)) hs rfl
    unfold firstSum
    rw [he, show j + 1 - start j = j - start j + 1 by omega]
    exact wave_step _ _
  · have he : j + 1 = 8 * start j := by omega
    have hstart : start (j + 1) = j + 1 := by
      apply start_eq le_rfl (by omega)
      rw [he, start, pow_succ, Nat.mul_comm]
    have hL := width_le hb (start_pos j)
    have hpos := start_pos j
    unfold firstSum
    rw [hstart, Nat.sub_self, wave_zero (by omega : 4 * width b (start j) ≤ j - start j)]
    simp [wave, tent]

theorem second_step {b : ℝ} (hb : b ≤ 1) (j : ℕ) :
    secondSum b (j + 1) = secondSum b j + firstSum b j := by
  by_cases hj : j = 0
  · subst j
    simp [firstSum, secondSum, start, wave, tent, accum]
  have hN := start_le hj
  have hlt := lt_next_start j
  by_cases hs : j + 1 < 8 * start j
  · have he : start (j + 1) = start j := start_eq (hN.trans (Nat.le_succ j)) hs rfl
    unfold firstSum secondSum
    rw [he, show j + 1 - start j = j - start j + 1 by omega, accum_step]
  · have he : j + 1 = 8 * start j := by omega
    have hstart : start (j + 1) = j + 1 := by
      apply start_eq le_rfl (by omega)
      rw [he, start, pow_succ, Nat.mul_comm]
    have hL := width_le hb (start_pos j)
    have hpos := start_pos j
    have hgap : 4 * width b (start j) ≤ j - start j := by omega
    unfold firstSum secondSum
    rw [hstart, Nat.sub_self, wave_zero hgap, accum_zero hgap]
    simp [accum]

theorem second_bound {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    |(secondSum b j : ℝ)| ≤ 4 * ((j : ℝ) + 1) ^ (2 * b) := by
  have hN : start j ≤ j + 1 := by
    by_cases h : j = 0
    · subst j; simp [start]
    · exact (start_le h).trans (Nat.le_succ j)
  have h1 : (width b (start j) : ℝ) ≤ ((j : ℝ) + 1) ^ b := by
    apply (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) hb
  have h2 : |(secondSum b j : ℝ)| ≤ 4 * (width b (start j) : ℝ) ^ 2 := by
    exact_mod_cast accum_bound (width b (start j)) (j - start j)
  have hh : 0 ≤ (width b (start j) : ℝ) := by positivity
  have hp : 0 ≤ ((j : ℝ) + 1) ^ b := by positivity
  rw [show 2 * b = b * 2 by ring, Real.rpow_mul (by positivity) b 2, Real.rpow_two]
  nlinarith [mul_le_mul h1 h1 hh hp]

end OMA.P_mo_301711_c3
namespace OMA.P_mo_301711_c3

open Finset Filter Topology

def cancelSeq : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, n => if n % 2 = 0 then cancelSeq k (n / 2) else -cancelSeq k (n / 2)

theorem cancelSeq_unit (k n : ℕ) : |cancelSeq k n| = 1 := by
  induction k generalizing n with
  | zero => simp [cancelSeq]
  | succ k ih =>
    unfold cancelSeq
    split <;> simp [ih]

theorem cancelSeq_even (k n : ℕ) : cancelSeq (k + 1) (2 * n) = cancelSeq k n := by
  rw [cancelSeq]
  rw [show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega, if_pos rfl]

theorem cancelSeq_odd (k n : ℕ) : cancelSeq (k + 1) (2 * n + 1) = -cancelSeq k n := by
  rw [cancelSeq]
  rw [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  simp

theorem cancelSeq_series (k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    series (cancelSeq (k + 1)) q = (1 - q) * series (cancelSeq k) (q ^ 2) := by
  rw [series_pair (C := 1) hq hq' (fun n => (cancelSeq_unit _ n).le)]
  simp_rw [cancelSeq_even, cancelSeq_odd]
  unfold series
  simp_rw [neg_mul, tsum_neg]
  ring

theorem cancelSeq_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y →
    |series (cancelSeq (k + 1)) (Real.exp (-y))| ≤ C * y ^ k := by
  induction k with
  | zero =>
    refine ⟨1, by norm_num, fun y hy => ?_⟩
    set q := Real.exp (-y) with hq
    have h0 : 0 ≤ q := (Real.exp_pos _).le
    have h1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h2 : q ^ 2 < 1 := by nlinarith [mul_nonneg h0 (show 0 ≤ 1 - q by linarith)]
    rw [cancelSeq_series 0 h0 h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - q)]
    calc
      (1 - q) * |series (cancelSeq 0) (q ^ 2)| ≤
          (1 - q) * (1 * (1 - q ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (series_bound (sq_nonneg q) h2 (fun n => (cancelSeq_unit 0 n).le)) (by linarith)
      _ ≤ 1 * y ^ 0 := by
        rw [one_mul, ← div_eq_mul_inv, pow_zero, mul_one, div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg h0 (show 0 ≤ 1 - q by linarith)]
  | succ k ih =>
    obtain ⟨C, hC, hb⟩ := ih
    refine ⟨C * 2 ^ k, by positivity, fun y hy => ?_⟩
    have h0 := (Real.exp_pos (-y)).le
    have h1 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hq : Real.exp (-y) ^ 2 = Real.exp (-(2 * y)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hfac : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
    rw [cancelSeq_series (k + 1) h0 h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-y)), hq]
    calc
      _ ≤ y * (C * (2 * y) ^ k) :=
        mul_le_mul hfac (hb (2 * y) (by positivity)) (abs_nonneg _) hy.le
      _ = C * 2 ^ k * y ^ (k + 1) := by rw [mul_pow, pow_succ]; ring

end OMA.P_mo_301711_c3
namespace OMA.P_mo_301711_c3

open Finset Filter Topology

noncomputable def delta (b : ℝ) (n : ℕ) : ℝ :=
  ((firstSum b (n + 1) - firstSum b n : ℤ) : ℝ)

noncomputable def firstTerm (b : ℝ) (n : ℕ) : ℝ :=
  if delta b n = -1 then -1 else 1

noncomputable def secondTerm (b : ℝ) (n : ℕ) : ℝ :=
  2 * delta b n - firstTerm b n

noncomputable def spikeSeq (b : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then firstTerm b (n / 2) else secondTerm b (n / 2)

theorem delta_bound {b : ℝ} (hb : b ≤ 1) (n : ℕ) : |delta b n| ≤ 1 := by
  unfold delta
  exact_mod_cast first_step hb n

theorem term_unit {b : ℝ} (hb : b ≤ 1) (n : ℕ) :
    |firstTerm b n| = 1 ∧ |secondTerm b n| = 1 := by
  have h := first_step hb n
  rw [abs_le] at h
  have ht : firstSum b (n + 1) - firstSum b n = -1 ∨
      firstSum b (n + 1) - firstSum b n = 0 ∨
      firstSum b (n + 1) - firstSum b n = 1 := by omega
  rcases ht with ht | ht | ht <;> norm_num [firstTerm, secondTerm, delta, ht]

theorem spikeSeq_even (b : ℝ) (n : ℕ) : spikeSeq b (2 * n) = firstTerm b n := by
  unfold spikeSeq
  rw [show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega, if_pos rfl]

theorem spikeSeq_odd (b : ℝ) (n : ℕ) : spikeSeq b (2 * n + 1) = secondTerm b n := by
  unfold spikeSeq
  rw [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  simp

theorem spikeSeq_unit {b : ℝ} (hb : b ≤ 1) (n : ℕ) : |spikeSeq b n| = 1 := by
  unfold spikeSeq
  split
  · exact (term_unit hb _).1
  · exact (term_unit hb _).2

theorem spikeSeq_sums (b : ℝ) (j : ℕ) :
    ∑ n ∈ range (2 * j), spikeSeq b n = 2 * (firstSum b j : ℝ) := by
  induction j with
  | zero => simp [first_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      ih, spikeSeq_even, spikeSeq_odd]
    simp only [secondTerm, delta, Int.cast_sub]
    ring

theorem spikeSeq_series {b q : ℝ} (hb : b ≤ 1) (hq : 0 ≤ q) (hq' : q < 1) :
    series (spikeSeq b) q = (1 - q) * series (firstTerm b) (q ^ 2) +
      (2 * q) * series (delta b) (q ^ 2) := by
  rw [series_pair (C := 1) hq hq' (fun n => (spikeSeq_unit hb n).le)]
  simp_rw [spikeSeq_even, spikeSeq_odd]
  have hq2 : q ^ 2 < 1 := by nlinarith [mul_nonneg hq (show 0 ≤ 1 - q by linarith)]
  have hδ := (series_summable (sq_nonneg q) hq2 (delta_bound hb)).mul_left 2
  have he := series_summable (sq_nonneg q) hq2 (fun n => (term_unit hb n).1.le)
  unfold series
  simp_rw [secondTerm, sub_mul, mul_assoc (2 : ℝ)]
  rw [hδ.tsum_sub he, tsum_mul_left]
  ring

theorem rpow_le_exp {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2) (ht : 0 < t) :
    t ^ p ≤ 3 * Real.exp t := by
  by_cases h : t ≤ 1
  · have h1 := Real.rpow_le_rpow ht.le h hp
    rw [Real.one_rpow] at h1
    linarith [Real.add_one_le_exp t]
  · have h2 := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ t by linarith) hp'
    rw [Real.rpow_two] at h2
    have h3 := Real.quadratic_le_exp_of_nonneg ht.le
    linarith [sq_nonneg t]

theorem geometric_weight {p y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2)
    (hy : 0 < y) (hy' : y ≤ 1) (n : ℕ) :
    ((n : ℝ) + 3) ^ p * (Real.exp (-y) ^ 2) ^ n ≤
      (3 * Real.exp 3 * y ^ (-p)) * Real.exp (-y) ^ n := by
  set t : ℝ := ((n : ℝ) + 3) * y with ht
  have htp : 0 < t := by positivity
  have hfactor : ((n : ℝ) + 3) ^ p = t ^ p * y ^ (-p) := by
    rw [ht, Real.mul_rpow (by positivity) hy.le, mul_assoc, ← Real.rpow_add hy]
    simp
  have hexp : Real.exp t * Real.exp (-y) ^ n ≤ Real.exp 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, ht]
    linarith [show ((n : ℝ) + 3) * y + (n : ℝ) * -y = 3 * y by ring]
  have hpw : (Real.exp (-y) ^ 2) ^ n = Real.exp (-y) ^ n * Real.exp (-y) ^ n := by
    rw [pow_two, mul_pow]
  rw [hfactor, hpw]
  calc
    _ ≤ (3 * Real.exp t * y ^ (-p)) * (Real.exp (-y) ^ n * Real.exp (-y) ^ n) := by
      gcongr
      exact rpow_le_exp hp hp' htp
    _ = (3 * (Real.exp t * Real.exp (-y) ^ n) * y ^ (-p)) * Real.exp (-y) ^ n := by ring
    _ ≤ _ := by gcongr

theorem firstSum_bound (b : ℝ) (hb : b ≤ 1) (n : ℕ) :
    |(firstSum b (n + 1) : ℝ)| ≤ (n : ℝ) + 1 := by
  have h : |(firstSum b (n + 1) : ℝ)| ≤ (width b (start (n + 1)) : ℝ) := by
    exact_mod_cast wave_bound (width b (start (n + 1))) (n + 1 - start (n + 1))
  have hh := (width_le hb (start_pos (n + 1))).trans (start_le (by omega : n + 1 ≠ 0))
  exact h.trans (by exact_mod_cast hh)

theorem delta_series_bound {b y : ℝ} (hb : 1 / 2 ≤ b) (hb' : b ≤ 1) (hy : 0 < y) (hy' : y ≤ 1) :
    |series (delta b) (Real.exp (-y) ^ 2)| ≤ 48 * Real.exp 3 * y ^ (1 - 2 * b) := by
  set q := Real.exp (-y) with hq
  set p := 2 * b with hp
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq2 : q ^ 2 < 1 := by nlinarith [mul_nonneg hq0 (show 0 ≤ 1 - q by linarith)]
  have h1q : 0 < 1 - q := by linarith
  have h2q : 0 < 1 - q ^ 2 := by linarith
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : 1 ≤ p := by dsimp [p]; linarith
  have hp2 : p ≤ 2 := by dsimp [p]; linarith
  let S : ℕ → ℝ := fun n => (firstSum b (n + 1) : ℝ)
  let T : ℕ → ℝ := fun n => (secondSum b (n + 2) : ℝ)
  set C := 12 * Real.exp 3 * y ^ (-p) with hC
  have hTS : ∀ n : ℕ, ‖T n * (q ^ 2) ^ n‖ ≤ C * q ^ n := by
    intro n
    rw [norm_term (sq_nonneg q)]
    have h := second_bound (b := b) (by linarith) (n + 2)
    push_cast at h
    have hh : |T n| ≤ 4 * ((n : ℝ) + 3) ^ p := by
      simpa [T, hp, show ∀ x : ℝ, x + 2 + 1 = x + 3 from fun x => by ring] using h
    calc
      _ ≤ (4 * ((n : ℝ) + 3) ^ p) * (q ^ 2) ^ n :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 4 * (((n : ℝ) + 3) ^ p * (q ^ 2) ^ n) := by ring
      _ ≤ C * q ^ n := by
        have hh' := geometric_weight hp0 hp2 hy hy' n
        dsimp [C, q]
        linarith only [mul_le_mul_of_nonneg_left hh' (show (0 : ℝ) ≤ 4 by norm_num)]
  have hSS : ∀ n : ℕ, ‖S n * (q ^ 2) ^ n‖ ≤ C * q ^ n := by
    intro n
    rw [norm_term (sq_nonneg q)]
    have hh : |S n| ≤ (4 * ((n : ℝ) + 3) ^ p) := by
      have he := Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ (n : ℝ) + 3 by linarith [Nat.cast_nonneg (α := ℝ) n]) hp1
      rw [Real.rpow_one] at he
      dsimp [S]
      linarith [firstSum_bound b hb' n]
    calc
      _ ≤ (4 * ((n : ℝ) + 3) ^ p) * (q ^ 2) ^ n :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 4 * (((n : ℝ) + 3) ^ p * (q ^ 2) ^ n) := by ring
      _ ≤ C * q ^ n := by
        have hh' := geometric_weight hp0 hp2 hy hy' n
        dsimp [C, q]
        linarith only [mul_le_mul_of_nonneg_left hh' (show (0 : ℝ) ≤ 4 by norm_num)]
  have hG := (hasSum_geometric_of_lt_one hq0 hq1).mul_left C
  have hs0 : S 0 = delta b 0 := by simp [S, delta, first_zero]
  have hsS : ∀ n, S (n + 1) = S n + delta b (n + 1) := by
    intro n; simp only [S, delta, Int.cast_sub]; ring
  have ht0 : T 0 = S 0 := by
    dsimp [T, S]
    rw [second_step hb' 1, second_step hb' 0, second_zero, first_zero]
    simp
  have htT : ∀ n, T (n + 1) = T n + S (n + 1) := by
    intro n
    dsimp [T, S]
    exact_mod_cast second_step hb' (n + 2)
  have e1 := sbp (delta b) S (q ^ 2) hs0 hsS
    (series_summable (sq_nonneg q) hq2 (delta_bound hb')) (Summable.of_norm_bounded hG.summable hSS)
  have e2 := sbp S T (q ^ 2) ht0 htT (Summable.of_norm_bounded hG.summable hSS)
    (Summable.of_norm_bounded hG.summable hTS)
  have hT : |series T (q ^ 2)| ≤ C * (1 - q)⁻¹ := tsum_of_norm_bounded hG hTS
  have hfac : 1 - q ≤ y := by linarith [Real.add_one_le_exp (-y)]
  rw [e1, e2, ← mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (1 - q ^ 2) ^ 2 * (C * (1 - q)⁻¹) :=
      mul_le_mul_of_nonneg_left hT (sq_nonneg _)
    _ = C * ((1 - q) * (1 + q) ^ 2) := by field_simp; ring
    _ ≤ C * (y * 4) := by gcongr; nlinarith [mul_nonneg hq0 (show 0 ≤ 1 - q by linarith)]
    _ = 48 * Real.exp 3 * y ^ (1 - 2 * b) := by
      rw [show 1 - 2 * b = -p + 1 by rw [hp]; ring, Real.rpow_add hy, Real.rpow_one, hC]
      ring

end OMA.P_mo_301711_c3
namespace OMA.P_mo_301711_c3

open Finset Filter Topology OMA.S_mo_301711_c3

theorem laplace_bound_of_series {b : ℕ → ℝ} {A C : ℝ}
    (h : ∀ y : ℝ, 0 < y → y < 1 → |series b (Real.exp (-y))| ≤ C * y ^ (-A)) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (laplace (asComplex b))
      (fun y : ℝ => y ^ (-A)) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
  rw [laplace, laplace_series, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hy.1]))).trans
    (h y hy.1 hy.2)

theorem lower_impossible {a : ℕ → ℂ} {A : ℝ} (hA : A < 0)
    (hunit : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) :
    ¬ Asymptotics.IsBigO atTop (sums a) (fun x : ℝ => x ^ A) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  have hz : Tendsto (fun x : ℝ => C * x ^ A) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop (y := -A) (by linarith))
    simpa using ht
  have he : ∀ᶠ x : ℝ in atTop, ‖sums a x‖ < 1 / 3 := by
    filter_upwards [hC, hz.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)),
      eventually_ge_atTop (1 : ℝ)] with x hx hsmall hx1
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)] at hx
    exact hx.trans_lt hsmall
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hN.eventually he)
  have h₀ := hN N le_rfl
  have h₁ := hN (N + 1) (by omega)
  have hdiff : a (N + 1) = sums a ((N + 1 : ℕ) : ℝ) - sums a (N : ℝ) := by
    simp only [sums, Nat.floor_natCast]
    rw [sum_Icc_succ_top (by omega), add_sub_cancel_left]
  have hunit' := hunit (N + 1) (by omega)
  rw [hdiff] at hunit'
  linarith [norm_sub_le (sums a ((N + 1 : ℕ) : ℝ)) (sums a (N : ℝ))]

theorem neg_case {A : ℝ} (hA : A < 0) :
    ∃ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (laplace a) (fun y : ℝ => y ^ (-A)) ∧
      ¬ Asymptotics.IsBigO atTop (sums a) (fun x : ℝ => x ^ A) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (-A)
  obtain ⟨C, hC, hB⟩ := cancelSeq_bound k
  let a := asComplex (cancelSeq (k + 1))
  have hu : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1 := fun n _ => asComplex_unit (cancelSeq_unit _) n
  refine ⟨a, hu, laplace_bound_of_series (C := C) ?_, lower_impossible hA hu⟩
  intro y hy hy'
  apply (hB y hy).trans
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hy hy'.le hk) hC

theorem spike_bound {A : ℝ} (hA : 0 ≤ A) (hA' : A < 1) (y : ℝ)
    (hy : 0 < y) (hy' : y < 1) :
    |series (spikeSeq ((A + 1) / 2)) (Real.exp (-y))| ≤
      (1 + 96 * Real.exp 3) * y ^ (-A) := by
  set b := (A + 1) / 2 with hb
  have hb₁ : 1 / 2 ≤ b := by linarith
  have hb₂ : b ≤ 1 := by linarith
  set q := Real.exp (-y) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq2 : q ^ 2 < 1 := by nlinarith [mul_nonneg hq0 (show 0 ≤ 1 - q by linarith)]
  have he := series_bound (C := 1) (sq_nonneg q) hq2 (fun n => (term_unit hb₂ n).1.le)
  have hd := delta_series_bound hb₁ hb₂ hy hy'.le
  rw [show 1 - 2 * b = -A by linarith] at hd
  have hp : 1 ≤ y ^ (-A) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy'.le (by linarith)
  have hE : (1 - q) * |series (firstTerm b) (q ^ 2)| ≤ 1 := by
    calc
      _ ≤ (1 - q) * (1 * (1 - q ^ 2)⁻¹) := mul_le_mul_of_nonneg_left he (by linarith)
      _ ≤ 1 := by
        rw [one_mul, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg hq0 (show 0 ≤ 1 - q by linarith)]
  have hD : (2 * q) * |series (delta b) (q ^ 2)| ≤ (96 * Real.exp 3) * y ^ (-A) := by
    calc
      _ ≤ 2 * (48 * Real.exp 3 * y ^ (-A)) := by
        exact mul_le_mul (by linarith) hd (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  rw [spikeSeq_series hb₂ hq0 hq1]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - q by linarith),
    abs_of_nonneg (show 0 ≤ 2 * q by positivity)]
  rw [add_mul, one_mul]
  linarith

theorem peak {b : ℝ} (hb : b ≤ 1) (k : ℕ) :
    firstSum b (8 ^ k + width b (8 ^ k)) = (width b (8 ^ k) : ℤ) := by
  set N : ℕ := 8 ^ k with hN
  set L := width b N with hL
  have hNp : 0 < N := by positivity
  have hLN := width_le hb hNp
  have hs := start_eq (j := N + L) (N := N) (by omega) (by omega) hN
  rw [firstSum, hs, show N + L - N = L by omega, ← hL]
  have he : 2 * L - L = L := by omega
  simp [wave, tent, he, show L - 2 * L = 0 by omega]

theorem spike_not_bigO {A : ℝ} (hA : 0 ≤ A) (hA' : A < 1) :
    ¬ Asymptotics.IsBigO atTop (sums (asComplex (spikeSeq ((A + 1) / 2))))
      (fun x : ℝ => x ^ A) := by
  intro h
  set b := (A + 1) / 2 with hb
  have hb₁ : b ≤ 1 := by linarith
  have hb₂ : A < b := by linarith
  obtain ⟨C, hC₀, hC⟩ := h.exists_pos
  let N : ℕ → ℕ := fun k => 8 ^ k
  let L : ℕ → ℕ := fun k => width b (N k)
  let X : ℕ → ℕ := fun k => 2 * (N k + L k)
  have hNp (k) : 0 < N k := by dsimp [N]; positivity
  have hLN (k) : L k ≤ N k := width_le hb₁ (hNp k)
  have hNX (k) : N k ≤ X k := by dsimp [X]; omega
  have hX4 (k) : (X k : ℝ) ≤ 4 * (N k : ℝ) := by
    have hnat : X k ≤ 4 * N k := by dsimp [X]; have := hLN k; omega
    exact_mod_cast hnat
  have hNtop : Tendsto (fun k => (N k : ℝ)) atTop atTop := by
    simpa [N] using tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 8 by norm_num)
  have hXtop : Tendsto (fun k => (X k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k => by exact_mod_cast hNX k) hNtop
  have hLp : ∀ᶠ k in atTop, (N k : ℝ) ^ (b - A) ≤ C * (4 : ℝ) ^ A + 1 := by
    filter_upwards [hXtop.eventually hC.bound] with k hk
    have hNr : (0 : ℝ) < N k := by exact_mod_cast hNp k
    have hN1 : (1 : ℝ) ≤ N k := by exact_mod_cast hNp k
    have hXr : (0 : ℝ) < X k := by exact_mod_cast (hNp k).trans_le (hNX k)
    rw [sums, Nat.floor_natCast, sums_series, show X k = 2 * (N k + L k) by rfl,
      spikeSeq_sums, peak hb₁ k, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hXr _), abs_of_nonneg (by positivity)] at hk
    push_cast at hk
    have hpow : (X k : ℝ) ^ A ≤ (4 : ℝ) ^ A * (N k : ℝ) ^ A := by
      simpa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hNr.le] using
        Real.rpow_le_rpow hXr.le (hX4 k) hA
    have hLk : (N k : ℝ) ^ b < (L k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hOne : 1 ≤ (N k : ℝ) ^ A := Real.one_le_rpow hN1 hA
    have he : (N k : ℝ) ^ b ≤ (C * (4 : ℝ) ^ A + 1) * (N k : ℝ) ^ A := by
      have hx := mul_le_mul_of_nonneg_left hpow hC₀.le
      linarith [show 0 ≤ (L k : ℝ) by positivity]
    have hpd : (N k : ℝ) ^ (b - A) = (N k : ℝ) ^ b / (N k : ℝ) ^ A := by
      rw [sub_eq_add_neg, Real.rpow_add hNr, Real.rpow_neg hNr.le, div_eq_mul_inv]
    rw [hpd, div_le_iff₀ (Real.rpow_pos_of_pos hNr _)]
    exact he
  have hlarge := (tendsto_rpow_atTop (sub_pos.mpr hb₂)).comp hNtop
  have hbig := hlarge.eventually (eventually_ge_atTop (C * (4 : ℝ) ^ A + 2))
  have hf : ∀ᶠ k : ℕ in atTop, False := by
    filter_upwards [hLp, hbig] with k h₁ h₂
    change C * (4 : ℝ) ^ A + 2 ≤ (N k : ℝ) ^ (b - A) at h₂
    linarith
  exact (eventually_atTop.1 hf).elim fun n hn => hn n le_rfl

theorem upper_case {A : ℝ} (hA : 1 ≤ A) (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) :
    Asymptotics.IsBigO atTop (sums a) (fun x : ℝ => x ^ A) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
  calc
    ‖sums a x‖ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖a n‖ := norm_sum_le _ _
    _ = (⌊x⌋₊ : ℝ) := by
      rw [sum_congr rfl (fun n hn => ha n (mem_Icc.1 hn).1)]
      simp [Nat.card_Icc]
    _ ≤ x := Nat.floor_le (by linarith)
    _ ≤ x ^ A := by simpa using Real.rpow_le_rpow_of_exponent_le hx hA

end OMA.P_mo_301711_c3

open OMA.P_mo_301711_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_301711_c3.main := by
  intro A
  constructor
  · intro h
    by_contra! hA
    by_cases hneg : A < 0
    · obtain ⟨a, hu, hl, hs⟩ := neg_case hneg
      exact hs (h a hu hl)
    · have hpos : 0 ≤ A := le_of_not_gt hneg
      have hb : (A + 1) / 2 ≤ 1 := by linarith
      let b := spikeSeq ((A + 1) / 2)
      have hu : ∀ n : ℕ, 1 ≤ n → ‖asComplex b n‖ = 1 :=
        fun n _ => asComplex_unit (spikeSeq_unit hb) n
      exact spike_not_bigO hpos hA
        (h (asComplex b) hu (laplace_bound_of_series (spike_bound hpos hA)))
  · intro hA a hu _
    exact upper_case hA a hu
