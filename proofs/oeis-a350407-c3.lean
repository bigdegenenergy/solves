import OMAStatements.S_oeis_a350407_c3

/-!
Proof of oeis-a350407-c3: Complete characterization of the OEIS A350407 supercongruence
for all positive integers n, r and all odd primes p >= 3.

The Jacobsthal binomial-congruence lemmas (padicValNat_factorial_bound, choose_eq_mul_pred,
jacobsthal_id, coeff_pow_eq_zero_of_out, coeff_one_add_X_pow, jacobsthal_choose,
add_mul_choose_eq_mul_choose, mul_choose_eq_mul_choose_pred, term_nondiv_dvd) and the
p-divisible term reduction are adapted from oeis-a350407-c2.

New parts proved here:
1. Exact equivalence between the power-series definition a(n) = [x^n] 1/(1+x+x^2+x^3+x^4)^n
   and the finite binomial sum aSum(n).
2. Unconditional proof of the supercongruence for p = 5 and all r >= 2, by grouping non-multiples
   of 5 into blocks of 4 and using Lucas congruences mod 5 plus 1^(-2)+2^(-2)+3^(-2)+4^(-2) = 0 (mod 5).
3. Exact iff characterization for p = 5 and r = 1 via Lucas congruences mod 5 and Vandermonde
   summation.
-/

namespace OMA.P_oeis_a350407_c3

open OMA.S_oeis_a350407_c3 Polynomial Finset

/-- Finite binomial sum equal to A350407(n) for all n >= 1. -/
private def aSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ (n - k) * ((n - 1 + k).choose k : ℤ) * (n.choose (5 * k) : ℤ)

/-! Part 1: Equivalence of generating function and finite binomial sum -/

private lemma hg_mul :
    g * (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) = 1 := by
  unfold g
  apply PowerSeries.invOfUnit_mul
  simp

private lemma hg_mul_sub : g * (1 - PowerSeries.X ^ 5) = 1 - PowerSeries.X := by
  have h1 : (1 - PowerSeries.X : PowerSeries ℤ) *
      (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) =
      1 - PowerSeries.X ^ 5 := by ring
  calc g * (1 - PowerSeries.X ^ 5)
      = g * ((1 - PowerSeries.X) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) := by
            rw [h1]
    _ = (1 - PowerSeries.X) *
          (g * (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) := by
            ring
    _ = 1 - PowerSeries.X := by rw [hg_mul, mul_one]

private noncomputable def invOneSubX5 (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if 5 ∣ m then ((n - 1 + m / 5).choose (m / 5) : ℤ) else 0

private lemma invOneSubX5_one : (1 - PowerSeries.X ^ 5) * invOneSubX5 1 = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_comm (PowerSeries.X ^ 5), PowerSeries.coeff_mul_X_pow']
  simp only [invOneSubX5, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.sub_self, zero_add,
    Nat.choose_self, Nat.cast_one]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [if_neg hm0]
    by_cases hm5 : 5 ≤ m
    · rw [if_pos hm5]
      have hdvd : (5 ∣ m) ↔ (5 ∣ m - 5) := by
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      by_cases h5 : 5 ∣ m
      · rw [if_pos h5, if_pos (hdvd.mp h5), sub_self]
      · rw [if_neg h5, if_neg (fun h => h5 (hdvd.mpr h)), sub_self]
    · rw [if_neg hm5]
      have hnd : ¬ 5 ∣ m := by
        rintro ⟨k, hk⟩; omega
      rw [if_neg hnd, sub_self]

private lemma invOneSubX5_step (n : ℕ) (hn : 1 ≤ n) :
    (1 - PowerSeries.X ^ 5) * invOneSubX5 (n + 1) = invOneSubX5 n := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_comm (PowerSeries.X ^ 5), PowerSeries.coeff_mul_X_pow']
  simp only [invOneSubX5, PowerSeries.coeff_mk, Nat.add_sub_cancel]
  by_cases h5 : 5 ∣ m
  · obtain ⟨k, rfl⟩ := h5
    rw [if_pos (dvd_mul_right 5 k), if_pos (dvd_mul_right 5 k)]
    cases k with
    | zero => simp
    | succ k' =>
      have hle : 5 ≤ 5 * (k' + 1) := by omega
      have hsub : 5 * (k' + 1) - 5 = 5 * k' := by omega
      rw [if_pos hle, hsub, if_pos (dvd_mul_right 5 k')]
      have hd1 : 5 * (k' + 1) / 5 = k' + 1 := Nat.mul_div_right (k' + 1) (by omega)
      have hd2 : 5 * k' / 5 = k' := Nat.mul_div_right k' (by omega)
      rw [hd1, hd2]
      have hpas := Nat.choose_succ_succ (n + k') k'
      have heq1 : n + (k' + 1) = n + k' + 1 := by omega
      have heq2 : n - 1 + (k' + 1) = n + k' := by omega
      rw [heq1, heq2, hpas]
      push_cast
      ring
  · rw [if_neg h5, if_neg h5]
    by_cases hm5 : 5 ≤ m
    · rw [if_pos hm5]
      have hnd : ¬ 5 ∣ m - 5 := by
        rintro ⟨k, hk⟩; exact h5 ⟨k + 1, by omega⟩
      rw [if_neg hnd, sub_self]
    · rw [if_neg hm5, sub_self]

private lemma invOneSubX5_mul (n : ℕ) (hn : 1 ≤ n) :
    (1 - PowerSeries.X ^ 5) ^ n * invOneSubX5 n = 1 := by
  induction n, hn using Nat.le_induction with
  | base => simpa using invOneSubX5_one
  | succ k hk ih =>
    rw [pow_succ, mul_assoc, invOneSubX5_step k hk, ih]

private lemma g_pow_eq (n : ℕ) (hn : 1 ≤ n) :
    g ^ n = (1 - PowerSeries.X) ^ n * invOneSubX5 n := by
  calc g ^ n = g ^ n * 1 := (mul_one _).symm
    _ = g ^ n * ((1 - PowerSeries.X ^ 5) ^ n * invOneSubX5 n) := by rw [invOneSubX5_mul n hn]
    _ = (g * (1 - PowerSeries.X ^ 5)) ^ n * invOneSubX5 n := by rw [mul_pow, mul_assoc]
    _ = (1 - PowerSeries.X) ^ n * invOneSubX5 n := by rw [hg_mul_sub]

private lemma coeff_one_sub_X_pow (n u : ℕ) :
    PowerSeries.coeff u ((1 - PowerSeries.X : PowerSeries ℤ) ^ n) =
      (-1 : ℤ) ^ u * (n.choose u : ℤ) := by
  have hpow : (1 - PowerSeries.X : PowerSeries ℤ) ^ n =
      ∑ i ∈ Finset.range (n + 1),
        PowerSeries.C ((-1 : ℤ) ^ i * (n.choose i : ℤ)) * PowerSeries.X ^ i := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [hpow, map_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      PowerSeries.coeff u
        (PowerSeries.C ((-1 : ℤ) ^ i * (n.choose i : ℤ)) * PowerSeries.X ^ i) =
      if i = u then (-1 : ℤ) ^ u * (n.choose u : ℤ) else 0 := by
    intro i _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : i = u
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hu : u ≤ n
  · rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [if_neg (by omega)]

private lemma a_eq_aSum (n : ℕ) (hn : 1 ≤ n) : a n = aSum n := by
  unfold a aSum
  rw [g_pow_eq n hn, PowerSeries.coeff_mul]
  have hanti :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 ((1 - PowerSeries.X : PowerSeries ℤ) ^ n) *
          PowerSeries.coeff p.2 (invOneSubX5 n) =
      ∑ v ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - v) * (n.choose (n - v) : ℤ) *
          (if 5 ∣ v then ((n - 1 + v / 5).choose (v / 5) : ℤ) else 0) := by
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact Finset.mem_range.mpr (by omega)
    · intro p1 hp1 p2 hp2 heq
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp2
      ext <;> omega
    · intro v hv
      have := Finset.mem_range.mp hv
      exact ⟨(n - v, v), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
    · intro p hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp1 : p.1 = n - p.2 := by omega
      rw [hp1, coeff_one_sub_X_pow]
      simp [invOneSubX5, PowerSeries.coeff_mk]
  rw [hanti]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun v => 5 ∣ v)]
  have hzero : ∑ v ∈ (Finset.range (n + 1)).filter (fun v => ¬ 5 ∣ v),
      (-1 : ℤ) ^ (n - v) * (n.choose (n - v) : ℤ) *
        (if 5 ∣ v then ((n - 1 + v / 5).choose (v / 5) : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [if_neg (Finset.mem_filter.mp hv).2, mul_zero]
  rw [hzero, add_zero]
  have hbij : ∑ v ∈ (Finset.range (n + 1)).filter (fun v => 5 ∣ v),
      (-1 : ℤ) ^ (n - v) * (n.choose (n - v) : ℤ) *
        (if 5 ∣ v then ((n - 1 + v / 5).choose (v / 5) : ℤ) else 0) =
      ∑ k ∈ Finset.range (n / 5 + 1),
        (-1 : ℤ) ^ (n - k) * ((n - 1 + k).choose k : ℤ) * (n.choose (5 * k) : ℤ) := by
    refine Finset.sum_bij (fun v _ => v / 5) ?_ ?_ ?_ ?_
    · intro v hv
      have hvlt := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      exact Finset.mem_range.mpr (by omega)
    · intro v1 hv1 v2 hv2 heq
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro k hk
      have hklt := Finset.mem_range.mp hk
      refine ⟨5 * k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_right 5 k⟩,
        Nat.mul_div_right k (by omega)⟩
    · intro v hv
      have hvd := (Finset.mem_filter.mp hv).2
      have hvle : v ≤ n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hv).1; omega
      set k := v / 5
      have hv_eq : v = 5 * k := (Nat.mul_div_cancel' hvd).symm
      rw [if_pos hvd, hv_eq, Nat.choose_symm (by omega : 5 * k ≤ n)]
      have hsign : (-1 : ℤ) ^ (n - 5 * k) = (-1 : ℤ) ^ (n - k) := by
        have hrel : n - k = (n - 5 * k) + 2 * (2 * k) := by omega
        rw [hrel, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
      rw [hsign]
      ring
  rw [hbij]
  refine Finset.sum_subset (Finset.range_mono (by omega : n / 5 + 1 ≤ n + 1)) ?_
  intro k hk hknot
  simp only [Finset.mem_range] at hk hknot
  rw [Nat.choose_eq_zero_of_lt (by omega : n < 5 * k), Nat.cast_zero, mul_zero]

/-! Part 2: Jacobsthal binomial congruence and p-divisible term reduction (from oeis-a350407-c2) -/

private lemma padicValNat_factorial_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ m : ℕ, 1 ≤ m → (p - 1) * padicValNat p m.factorial ≤ m - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hlt : m < p
    · have hnd : ¬ p ∣ m.factorial := by
        rw [hp.dvd_factorial]; omega
      simp [padicValNat.eq_zero_of_not_dvd hnd]
    · have hq_pos : 1 ≤ m / p := Nat.div_pos (by omega) hp.pos
      have hq_lt : m / p < m := Nat.div_lt_self (by omega) (by omega)
      have hstep : padicValNat p m.factorial = m / p + padicValNat p (m / p).factorial := by
        have h1 := padicValNat_factorial (p := p) (n := m) (b := m + 1)
          (Nat.log_lt_of_lt_pow (by omega) (by
            calc m < p ^ m := Nat.lt_pow_self (by omega)
              _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.pos (by omega)))
        have h2 := padicValNat_factorial (p := p) (n := m / p) (b := m)
          (Nat.log_lt_of_lt_pow (by omega) (by
            calc m / p < m := hq_lt
              _ < p ^ m := Nat.lt_pow_self (by omega)))
        rw [h1, h2]
        have hIco : Finset.Ico 1 (m + 1) = insert 1 (Finset.Ico 2 (m + 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), pow_one]
        congr 1
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
        · intro i hi j hj hij; simp only [Finset.mem_Ico] at hi hj; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          congr 2; omega
      have hih := ih (m / p) hq_lt hq_pos
      have hpm : p * (m / p) ≤ m := Nat.mul_div_le m p
      have : (p - 1) * (m / p) + (m / p) = p * (m / p) := by
        rw [← Nat.add_one_mul]; congr 1; omega
      rw [hstep, Nat.mul_add]
      omega

private lemma choose_eq_mul_pred {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    k * m.choose k = m * (m - 1).choose (k - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases k with
    | zero => omega
    | succ k' =>
      simpa [Nat.add_comm, mul_comm] using (Nat.add_one_mul_choose_eq m' k').symm

private lemma jacobsthal_id {A B m j : ℕ}
    (hm2 : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j < m) (hjB : j ≤ B) (hmB : m - j ≤ A - B) :
    m * (m - 1) * (m - 2).choose (j - 1) * (A.choose m * (A - m).choose (B - j)) =
      A * (A - B) * (A - 1).choose (B - 1) * (B - 1).choose (j - 1) *
        (A - B - 1).choose (m - j - 1) := by
  have hmA : m ≤ A := by omega
  have hBA : B ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hA1 : 1 ≤ A := by omega
  have hAB1 : 1 ≤ A - B := by omega
  have hsub1 : m - 2 - (j - 1) = m - j - 1 := by omega
  have hsub2 : A - m - (B - j) = A - B - (m - j) := by omega
  have hsub3 : (A - 1) - (B - 1) = A - B := by omega
  have hsub4 : (B - 1) - (j - 1) = B - j := by omega
  have hsub5 : (A - B - 1) - (m - j - 1) = A - B - (m - j) := by omega
  have hden_pos : 0 < (j - 1).factorial * (m - j - 1).factorial *
      (B - j).factorial * (A - B - (m - j)).factorial *
      (m - 2).factorial * (B - 1).factorial * (A - B - 1).factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hden_pos
  have hf_m : m * (m - 1) * (m - 2).factorial = m.factorial := by
    have h1 : (m - 1) * (m - 2).factorial = (m - 1).factorial := by
      have := Nat.mul_factorial_pred (by omega : m - 1 ≠ 0)
      simpa [show m - 1 - 1 = m - 2 by omega] using this
    rw [mul_assoc, h1]
    exact Nat.mul_factorial_pred (by omega : m ≠ 0)
  have hf_A : A * (A - 1).factorial = A.factorial := Nat.mul_factorial_pred (by omega)
  have hf_AB : (A - B) * (A - B - 1).factorial = (A - B).factorial :=
    Nat.mul_factorial_pred (by omega)
  have h1 : (m - 2).choose (j - 1) * (j - 1).factorial * (m - j - 1).factorial =
      (m - 2).factorial := by
    rw [← hsub1]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : A.choose m * m.factorial * (A - m).factorial = A.factorial :=
    Nat.choose_mul_factorial_mul_factorial hmA
  have h3 : (A - m).choose (B - j) * (B - j).factorial * (A - B - (m - j)).factorial =
      (A - m).factorial := by
    rw [← hsub2]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h4 : (A - 1).choose (B - 1) * (B - 1).factorial * (A - B).factorial =
      (A - 1).factorial := by
    rw [← hsub3]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h5 : (B - 1).choose (j - 1) * (j - 1).factorial * (B - j).factorial =
      (B - 1).factorial := by
    rw [← hsub4]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h6 : (A - B - 1).choose (m - j - 1) * (m - j - 1).factorial * (A - B - (m - j)).factorial =
      (A - B - 1).factorial := by
    rw [← hsub5]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  calc m * (m - 1) * (m - 2).choose (j - 1) * (A.choose m * (A - m).choose (B - j)) *
        ((j - 1).factorial * (m - j - 1).factorial * (B - j).factorial *
          (A - B - (m - j)).factorial * (m - 2).factorial * (B - 1).factorial *
          (A - B - 1).factorial)
      = ((m - 2).choose (j - 1) * (j - 1).factorial * (m - j - 1).factorial) *
        (m * (m - 1) * (m - 2).factorial) *
        (A.choose m * ((A - m).choose (B - j) * (B - j).factorial * (A - B - (m - j)).factorial)) *
        ((B - 1).factorial * (A - B - 1).factorial) := by ring
    _ = (m - 2).factorial * (m.factorial * (A.choose m * (A - m).factorial)) *
        ((B - 1).factorial * (A - B - 1).factorial) := by rw [h1, hf_m, h3]; ring
    _ = (m - 2).factorial * (A.choose m * m.factorial * (A - m).factorial) *
        ((B - 1).factorial * (A - B - 1).factorial) := by ring
    _ = (m - 2).factorial * A.factorial * ((B - 1).factorial * (A - B - 1).factorial) := by rw [h2]
    _ = (m - 2).factorial * (A * (A - 1).factorial) *
        ((B - 1).factorial * (A - B - 1).factorial) := by rw [hf_A]
    _ = (m - 2).factorial * A * ((A - 1).choose (B - 1) * (B - 1).factorial * (A - B).factorial) *
        ((B - 1).factorial * (A - B - 1).factorial) := by rw [h4]; ring
    _ = (m - 2).factorial * A *
        ((A - 1).choose (B - 1) * (B - 1).factorial * ((A - B) * (A - B - 1).factorial)) *
        ((B - 1).factorial * (A - B - 1).factorial) := by rw [hf_AB]
    _ = A * (A - B) * (A - 1).choose (B - 1) * (m - 2).factorial * (B - 1).factorial *
        (A - B - 1).factorial * ((B - 1).factorial * (A - B - 1).factorial) := by ring
    _ = A * (A - B) * (A - 1).choose (B - 1) * (m - 2).factorial * (B - 1).factorial *
        (A - B - 1).factorial *
        (((B - 1).choose (j - 1) * (j - 1).factorial * (B - j).factorial) *
         ((A - B - 1).choose (m - j - 1) * (m - j - 1).factorial *
           (A - B - (m - j)).factorial)) := by rw [h5, h6]
    _ = A * (A - B) * (A - 1).choose (B - 1) * (B - 1).choose (j - 1) *
        (A - B - 1).choose (m - j - 1) *
        ((j - 1).factorial * (m - j - 1).factorial * (B - j).factorial *
          (A - B - (m - j)).factorial * (m - 2).factorial * (B - 1).factorial *
          (A - B - 1).factorial) := by ring

private lemma coeff_pow_eq_zero_of_out {p : ℕ} {F : ℕ[X]}
    (hF : ∀ d : ℕ, F.coeff d ≠ 0 → 1 ≤ d ∧ d ≤ p - 1) :
    ∀ m d : ℕ, (F ^ m).coeff d ≠ 0 → m ≤ d ∧ d ≤ m * (p - 1)
  | 0, d, hd => by
    simp only [pow_zero, coeff_one] at hd
    split_ifs at hd with h
    · subst h; simp
    · exact absurd rfl hd
  | m + 1, d, hd => by
    rw [pow_succ, coeff_mul] at hd
    obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hsum : u + v = d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    have hu : (F ^ m).coeff u ≠ 0 := left_ne_zero_of_mul hne
    have hv : F.coeff v ≠ 0 := right_ne_zero_of_mul hne
    have ⟨h1, h2⟩ := coeff_pow_eq_zero_of_out hF m u hu
    have ⟨h3, h4⟩ := hF v hv
    constructor
    · omega
    · rw [Nat.add_one_mul]; omega

private lemma coeff_one_add_X_pow (p n k : ℕ) (hp : 0 < p) :
    ((1 + X ^ p : ℕ[X]) ^ n).coeff k = if p ∣ k then n.choose (k / p) else 0 := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ((X ^ p) ^ i * 1 ^ (n - i) * (n.choose i : ℕ[X])).coeff k =
      if i * p = k then n.choose i else 0 := by
    intro i _
    rw [one_pow, mul_one, ← pow_mul, mul_comm, ← C_eq_natCast, coeff_C_mul_X_pow]
    simp [mul_comm, eq_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hdvd : p ∣ k
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left q hp]
    by_cases hq : q ≤ n
    · rw [Finset.sum_eq_single q]
      · simp [mul_comm]
      · intro i _ hi; rw [if_neg]; intro h; apply hi
        exact Nat.eq_of_mul_eq_mul_right hp (by linarith)
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [if_neg]; intro h
      have : i = q := Nat.eq_of_mul_eq_mul_right hp (by linarith)
      have := Finset.mem_range.mp hi; omega
  · rw [if_neg hdvd]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro h; exact hdvd ⟨i, by linarith⟩

private lemma jacobsthal_choose {p A B a c : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hB1 : 1 ≤ B) (hBA : B < A)
    (ha : p ^ a ∣ A) (hc : p ^ c ∣ A - B) :
    A.choose B ≤ (A * p).choose (B * p) ∧
      p ^ (2 + a + c) ∣ (A * p).choose (B * p) - A.choose B := by
  have : Fact p.Prime := ⟨hp⟩
  let F : ℕ[X] := ∑ j ∈ Finset.Ico 1 p, C (p.choose j / p) * X ^ j
  have hF_supp : ∀ d : ℕ, F.coeff d ≠ 0 → 1 ≤ d ∧ d ≤ p - 1 := by
    intro d hd
    rw [finsetSum_coeff] at hd
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [coeff_C_mul_X_pow] at hne
    split_ifs at hne with h
    · subst h; simp only [Finset.mem_Ico] at hj; omega
    · exact absurd rfl hne
  have hbin : ((1 + X : ℕ[X]) ^ p) = (1 + X ^ p) + C p * F := by
    rw [add_comm (1 : ℕ[X]) X, add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    have hrw : (1 : ℕ[X]) + (X ^ p + ∑ x ∈ Finset.Ico 1 p, X ^ x * (p.choose x : ℕ[X])) =
        (1 + X ^ p) + ∑ x ∈ Finset.Ico 1 p, X ^ x * (p.choose x : ℕ[X]) := by ring
    rw [hrw]; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    rw [← mul_assoc, ← map_mul,
        Nat.mul_div_cancel' (hp.dvd_choose_self (by omega : j ≠ 0) hj.2), ← C_eq_natCast, mul_comm]
    rfl
  have hpow_eq : ((1 + X : ℕ[X]) ^ (A * p)) =
      ∑ m ∈ Finset.range (A + 1), C (A.choose m) * (C p * F) ^ m * (1 + X ^ p) ^ (A - m) := by
    rw [mul_comm A p, pow_mul, hbin, add_comm (1 + X ^ p) (C p * F), add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (↑(A.choose m) : ℕ[X]) = C (A.choose m) from (C_eq_natCast _).symm]; ring
  have hcoeff := congrArg (fun q : ℕ[X] => q.coeff (B * p)) hpow_eq
  have hlhs : ((1 + X : ℕ[X]) ^ (A * p)).coeff (B * p) = (A * p).choose (B * p) := by
    rw [add_comm, add_pow, finsetSum_coeff]
    rw [Finset.sum_eq_single (B * p)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by nlinarith [hp.pos])) h
  rw [hlhs, finsetSum_coeff] at hcoeff
  have hm0 : (C (A.choose 0) * (C p * F) ^ 0 * (1 + X ^ p) ^ (A - 0)).coeff (B * p) = A.choose B := by
    simp [coeff_one_add_X_pow p A (B * p) hp.pos, Nat.mul_div_cancel _ hp.pos]
  have hm1 : (C (A.choose 1) * (C p * F) ^ 1 * (1 + X ^ p) ^ (A - 1)).coeff (B * p) = 0 := by
    simp only [pow_one, Nat.choose_one_right, mul_assoc, coeff_C_mul]
    rw [coeff_mul]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun uv huv => ?_))
    have hsum : uv.1 + uv.2 = B * p := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    by_cases h1 : F.coeff uv.1 = 0
    · simp [h1]
    · have ⟨hlo, hhi⟩ := hF_supp uv.1 h1
      rw [coeff_one_add_X_pow p (A - 1) uv.2 hp.pos, if_neg]
      simp only [mul_zero]
      rintro ⟨q, hq⟩
      have : p ∣ uv.1 := ⟨B - q, by
        have hqle : q ≤ B := by
          by_contra hgt; push Not at hgt
          have : (B + 1) * p ≤ q * p := Nat.mul_le_mul_right p hgt
          nlinarith
        rw [Nat.mul_sub_left_distrib, ← hq, mul_comm p B]; omega⟩
      have := Nat.le_of_dvd (by omega) this; omega
  have hsplitA : Finset.range (A + 1) = insert 0 (insert 1 (Finset.Icc 2 A)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplitA, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hm0, hm1, zero_add] at hcoeff
  refine ⟨by omega, ?_⟩
  rw [hcoeff, Nat.add_sub_cancel_left]
  refine Finset.dvd_sum fun m hm => ?_
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmA : m ≤ A := (Finset.mem_Icc.mp hm).2
  rw [mul_pow, show C (A.choose m) * (C p ^ m * F ^ m) * (1 + X ^ p) ^ (A - m) =
      C (A.choose m * p ^ m) * (F ^ m * (1 + X ^ p) ^ (A - m)) by rw [map_mul, map_pow]; ring,
      coeff_C_mul, coeff_mul, Finset.mul_sum]
  refine Finset.dvd_sum fun uv huv => ?_
  have hsum : uv.1 + uv.2 = B * p := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  by_cases h1 : (F ^ m).coeff uv.1 = 0
  · simp [h1]
  · rw [coeff_one_add_X_pow p (A - m) uv.2 hp.pos]
    by_cases hd2 : p ∣ uv.2
    · rw [if_pos hd2]
      obtain ⟨i, hi⟩ := hd2
      have hile : i ≤ B := by
        by_contra hgt; push Not at hgt
        have : (B + 1) * p ≤ i * p := Nat.mul_le_mul_right p hgt
        nlinarith
      let j : ℕ := B - i
      have hdu : uv.1 = j * p := by
        dsimp [j]; rw [Nat.mul_sub_right_distrib]; rw [mul_comm p i] at hi; omega
      have hi_eq : i = B - j := by omega
      rw [show uv.2 / p = i by rw [hi, Nat.mul_div_cancel_left i hp.pos], hi_eq]
      have ⟨hlo, hhi⟩ := coeff_pow_eq_zero_of_out hF_supp m uv.1 h1
      rw [hdu] at hlo hhi
      have hj1 : 1 ≤ j := by
        by_contra hj0; push Not at hj0; simp [show j = 0 by omega] at hlo; omega
      have hjm : j < m := by
        by_contra hge; push Not at hge
        have h1 : m * p ≤ j * p := Nat.mul_le_mul_right p hge
        have h2 : m * (p - 1) < m * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      by_cases hjB : j ≤ B
      · by_cases hmB : m - j ≤ A - B
        · let D : ℕ := m * (m - 1) * (m - 2).choose (j - 1)
          have hid := jacobsthal_id (A := A) (B := B) (m := m) (j := j) hm2 hj1 hjm hjB hmB
          have hD_pos : 0 < D := by
            dsimp [D]
            exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
          have hD_dvd_fac : D ∣ m.factorial := by
            dsimp [D]
            have h1 : (m - 2).choose (j - 1) ∣ (m - 2).factorial := by
              exact ⟨(j - 1).factorial * (m - 2 - (j - 1)).factorial,
                by rw [← Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ m - 2)]; ring⟩
            have h2 : m * (m - 1) * (m - 2).factorial = m.factorial := by
              have h' : (m - 1) * (m - 2).factorial = (m - 1).factorial := by
                have := Nat.mul_factorial_pred (by omega : m - 1 ≠ 0)
                simpa [show m - 1 - 1 = m - 2 by omega] using this
              rw [mul_assoc, h']; exact Nat.mul_factorial_pred (by omega)
            rw [← h2]; exact Nat.mul_dvd_mul_left _ h1
          let v : ℕ := padicValNat p D
          have hv_le : v ≤ m - 2 := by
            have hfac_le : (p - 1) * padicValNat p m.factorial ≤ m - 1 :=
              padicValNat_factorial_bound hp hp3 m (by omega)
            have hv_fac : v ≤ padicValNat p m.factorial :=
              padicValNat_dvd_iff_le (Nat.factorial_ne_zero m) |>.mp
                (dvd_trans pow_padicValNat_dvd hD_dvd_fac)
            have h2v : 2 * padicValNat p m.factorial ≤ m - 1 :=
              le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ p - 1)) hfac_le
            omega
          let D' : ℕ := D / p ^ v
          have hD_eq : D = p ^ v * D' := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
          have hD'_ndvd : ¬ p ∣ D' := by
            intro hd
            have : p ^ (v + 1) ∣ D := by
              rw [pow_succ, hD_eq]; exact Nat.mul_dvd_mul_left _ hd
            have := (padicValNat_dvd_iff_le hD_pos.ne').mp this
            omega
          have hcop : Nat.Coprime (p ^ (2 + a + c)) D' :=
            (hp.coprime_iff_not_dvd.mpr hD'_ndvd).pow_left _
          let Q : ℕ := A.choose m * p ^ m * ((F ^ m).coeff uv.1 * (A - m).choose (B - j))
          have hDQ_dvd : p ^ (v + (2 + a + c)) ∣ D * Q := by
            have hDQ_eq : D * Q =
                p ^ m * (A * (A - B) * (A - 1).choose (B - 1) * (B - 1).choose (j - 1) *
                  (A - B - 1).choose (m - j - 1)) * (F ^ m).coeff uv.1 := by
              dsimp [D, Q]
              calc m * (m - 1) * (m - 2).choose (j - 1) *
                    (A.choose m * p ^ m * ((F ^ m).coeff uv.1 * (A - m).choose (B - j)))
                  = p ^ m * (m * (m - 1) * (m - 2).choose (j - 1) *
                      (A.choose m * (A - m).choose (B - j))) * (F ^ m).coeff uv.1 := by ring
                _ = _ := by rw [hid]
            rw [hDQ_eq]
            have hpow_dvd : p ^ (v + (2 + a + c)) ∣ p ^ m * (A * (A - B)) := by
              calc p ^ (v + (2 + a + c))
                  ∣ p ^ (m + a + c) := Nat.pow_dvd_pow p (by omega)
                _ = p ^ m * (p ^ a * p ^ c) := by rw [pow_add, pow_add, mul_assoc]
                _ ∣ p ^ m * (A * (A - B)) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul ha hc)
            calc p ^ (v + (2 + a + c))
                ∣ p ^ m * (A * (A - B)) := hpow_dvd
              _ ∣ p ^ m * (A * (A - B) * (A - 1).choose (B - 1) * (B - 1).choose (j - 1) *
                    (A - B - 1).choose (m - j - 1)) * (F ^ m).coeff uv.1 := by
                    refine dvd_mul_of_dvd_left ?_ _
                    refine Nat.mul_dvd_mul_left _ ?_
                    exact ⟨(A - 1).choose (B - 1) * (B - 1).choose (j - 1) *
                      (A - B - 1).choose (m - j - 1), by ring⟩
          have hcancel : p ^ (2 + a + c) ∣ D' * Q := by
            rw [hD_eq, mul_assoc, pow_add] at hDQ_dvd
            exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp hDQ_dvd
          exact hcop.dvd_of_dvd_mul_left hcancel
        · have : (A - m).choose (B - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [this]
      · omega
    · simp [hd2]

private lemma add_mul_choose_eq_mul_choose (m k : ℕ) (hm : 1 ≤ m) :
    (m + k) * (m - 1 + k).choose k = m * (m + k).choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m - 1 + k)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + k)
  have hpos : 0 < k.factorial * (m - 1).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hf1 : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred (by omega)
  have hf2 : (m + k) * (m - 1 + k).factorial = (m + k).factorial := by
    have := Nat.mul_factorial_pred (by omega : m + k ≠ 0)
    simpa [show m + k - 1 = m - 1 + k by omega] using this
  have hsub1 : m - 1 + k - k = m - 1 := by omega
  have hsub2 : m + k - k = m := by omega
  rw [hsub1] at h1; rw [hsub2] at h2
  calc (m + k) * (m - 1 + k).choose k * (k.factorial * (m - 1).factorial)
      = (m + k) * ((m - 1 + k).choose k * k.factorial * (m - 1).factorial) := by ring
    _ = (m + k) * (m - 1 + k).factorial := by rw [h1]
    _ = (m + k).factorial := hf2
    _ = (m + k).choose k * k.factorial * m.factorial := h2.symm
    _ = (m + k).choose k * k.factorial * (m * (m - 1).factorial) := by rw [hf1]
    _ = m * (m + k).choose k * (k.factorial * (m - 1).factorial) := by ring

private lemma mul_choose_eq_mul_choose_pred (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    k * (m - 1 + k).choose k = m * (m - 1 + k).choose (k - 1) := by
  have h := Nat.choose_succ_right_eq (m - 1 + k) (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  have h2 : m - 1 + k - (k - 1) = m := by omega
  rw [h1, h2] at h
  linarith

private lemma term_nondiv_dvd {N r p j : ℕ}
    (hN1 : 1 ≤ N) (hp : p.Prime) (hp5 : p ≠ 5) (hpr : p ^ r ∣ N * p) (hnd : ¬ p ∣ j) :
    p ^ (2 * r) ∣ (N * p - 1 + j).choose j * (N * p).choose (5 * j) := by
  have hj_pos : 1 ≤ j := by
    by_contra h0; exact hnd (by simp [show j = 0 by omega])
  have hcop_j : Nat.Coprime (p ^ r) j := (hp.coprime_iff_not_dvd.mpr hnd).pow_left r
  have hcop_5 : Nat.Coprime (p ^ r) 5 := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left r
    intro hd
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd)
  have hcop_5j : Nat.Coprime (p ^ r) (5 * j) := hcop_5.mul_right hcop_j
  have hN_pos : 1 ≤ N * p := Nat.mul_pos hN1 hp.pos
  have h1 : p ^ r ∣ (N * p - 1 + j).choose j := by
    have hd : p ^ r ∣ j * (N * p - 1 + j).choose j := by
      rw [mul_choose_eq_mul_choose_pred (N * p) j hN_pos hj_pos]
      exact dvd_mul_of_dvd_left hpr _
    exact hcop_j.dvd_of_dvd_mul_left hd
  have h2 : p ^ r ∣ (N * p).choose (5 * j) := by
    have hd : p ^ r ∣ (5 * j) * (N * p).choose (5 * j) := by
      rw [choose_eq_mul_pred hN_pos (by omega)]
      exact dvd_mul_of_dvd_left hpr _
    exact hcop_5j.dvd_of_dvd_mul_left hd
  rw [two_mul, pow_add]
  exact Nat.mul_dvd_mul h1 h2

/-- For every odd prime p >= 3 (including p = 5), the p-divisible terms of aSum(n*p^r)
cancel aSum(n*p^(r-1)) modulo p^(2*r), leaving only the non-multiples of p. -/
private lemma aSum_sub_modEq_nondiv {n r p : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : p.Prime) (hp3 : 3 ≤ p) :
    aSum (n * p ^ r) - aSum (n * p ^ (r - 1)) ≡
      ∑ j ∈ (Finset.range (n * p ^ (r - 1) * p + 1)).filter (fun j => ¬ p ∣ j),
        (-1 : ℤ) ^ (n * p ^ (r - 1) * p - j) *
          ((n * p ^ (r - 1) * p - 1 + j).choose j : ℤ) *
          ((n * p ^ (r - 1) * p).choose (5 * j) : ℤ)
      [ZMOD (p : ℤ) ^ (2 * r)] := by
  have : Fact p.Prime := ⟨hp⟩
  set N : ℕ := n * p ^ (r - 1)
  have hNp : n * p ^ r = N * p := by
    dsimp [N]; rw [mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]
  have hN1 : 1 ≤ N := Nat.mul_pos hn (Nat.one_le_pow _ _ hp.pos)
  have hp_r1_N : p ^ (r - 1) ∣ N := dvd_mul_left _ n
  rw [hNp]
  unfold aSum
  have hsplit_sum :
      ∑ j ∈ Finset.range (N * p + 1),
        (-1 : ℤ) ^ (N * p - j) * ((N * p - 1 + j).choose j : ℤ) * ((N * p).choose (5 * j) : ℤ) =
      (∑ j ∈ (Finset.range (N * p + 1)).filter (fun j => p ∣ j),
        (-1 : ℤ) ^ (N * p - j) * ((N * p - 1 + j).choose j : ℤ) * ((N * p).choose (5 * j) : ℤ)) +
      (∑ j ∈ (Finset.range (N * p + 1)).filter (fun j => ¬ p ∣ j),
        (-1 : ℤ) ^ (N * p - j) * ((N * p - 1 + j).choose j : ℤ) * ((N * p).choose (5 * j) : ℤ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hdiv_eq : ∑ j ∈ (Finset.range (N * p + 1)).filter (fun j => p ∣ j),
      (-1 : ℤ) ^ (N * p - j) * ((N * p - 1 + j).choose j : ℤ) * ((N * p).choose (5 * j) : ℤ) =
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ (N - k) * ((N * p - 1 + k * p).choose (k * p) : ℤ) *
          ((N * p).choose (5 * k * p) : ℤ) := by
    refine Finset.sum_bij (fun j _ => j / p) ?_ ?_ ?_ ?_
    · intro j hj
      have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_range.mpr (by
        have : j / p ≤ N := Nat.div_le_of_le_mul (by nlinarith)
        omega)
    · intro j1 hj1 j2 hj2 heq
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro k hk
      have hklt := Finset.mem_range.mp hk
      refine ⟨k * p,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith [hp.pos]), dvd_mul_left p k⟩,
        Nat.mul_div_cancel k hp.pos⟩
    · intro j hj
      have hjd := (Finset.mem_filter.mp hj).2
      have hjle : j ≤ N * p := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      set k := j / p
      have hj_eq : j = k * p := (Nat.div_mul_cancel hjd).symm
      have hk_le : k ≤ N := by nlinarith [hp.pos]
      have hsign : (-1 : ℤ) ^ (N * p - k * p) = (-1 : ℤ) ^ (N - k) := by
        rw [← Nat.sub_mul, mul_comm, pow_mul,
            show (-1 : ℤ) ^ p = -1 from Odd.neg_one_pow (hp.odd_of_ne_two (by omega))]
      rw [hj_eq, hsign, show 5 * (k * p) = 5 * k * p by ring]
  have hmain : ∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (N - k) * ((N * p - 1 + k * p).choose (k * p) : ℤ) *
        ((N * p).choose (5 * k * p) : ℤ) ≡
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ (N - k) * ((N - 1 + k).choose k : ℤ) * (N.choose (5 * k) : ℤ)
      [ZMOD (p : ℤ) ^ (2 * r)] := by
    refine Int.ModEq.sum fun k _ => ?_
    rw [mul_assoc ((-1 : ℤ) ^ (N - k)), mul_assoc ((-1 : ℤ) ^ (N - k))]
    refine Int.ModEq.mul_left _ (Int.ModEq.symm ?_)
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      by_cases h5k : N < 5 * k
      · rw [Nat.choose_eq_zero_of_lt (by nlinarith [hp.pos] : N * p < 5 * k * p),
            Nat.choose_eq_zero_of_lt h5k]
        simp
      · push Not at h5k
        set X1 := (N * p).choose (5 * k * p)
        set Y1 := N.choose (5 * k)
        set X2 := (N * p - 1 + k * p).choose (k * p)
        set Y2 := (N - 1 + k).choose k
        rw [Int.modEq_iff_dvd]
        have hdiff : (X2 : ℤ) * (X1 : ℤ) - (Y2 : ℤ) * (Y1 : ℤ) =
            ((X2 : ℤ) - (Y2 : ℤ)) * (Y1 : ℤ) + (X2 : ℤ) * ((X1 : ℤ) - (Y1 : ℤ)) := by ring
        rw [hdiff]
        have hd2 : (p : ℤ) ^ (2 * r) ∣ (X2 : ℤ) - (Y2 : ℤ) := by
          have hjac := jacobsthal_choose hp hp3 hk1 (by omega : k < N + k)
            (a := padicValNat p (N + k)) (c := r - 1) pow_padicValNat_dvd
            (by simpa [Nat.add_sub_cancel] using hp_r1_N)
          set s := padicValNat p (N + k)
          let u := (N + k) / p ^ s
          have hNk_eq : N + k = p ^ s * u := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
          have hu_nd : ¬ p ∣ u := by
            intro hd
            have : p ^ (s + 1) ∣ N + k := by
              rw [pow_succ, hNk_eq]; exact Nat.mul_dvd_mul_left _ hd
            have := (padicValNat_dvd_iff_le (by omega : N + k ≠ 0)).mp this
            omega
          have hX2_rel : (N + k) * X2 = N * ((N + k) * p).choose (k * p) := by
            have := add_mul_choose_eq_mul_choose (N * p) (k * p) (by nlinarith [hp.pos])
            have heq_add : N * p + k * p = (N + k) * p := (Nat.add_mul N k p).symm
            rw [heq_add] at this
            exact Nat.eq_of_mul_eq_mul_right hp.pos
              (show (N + k) * X2 * p = N * ((N + k) * p).choose (k * p) * p by
                calc (N + k) * X2 * p = (N + k) * p * X2 := by ring
                  _ = N * p * ((N + k) * p).choose (k * p) := this
                  _ = N * ((N + k) * p).choose (k * p) * p := by ring)
          have hY2_rel : (N + k) * Y2 = N * (N + k).choose k :=
            add_mul_choose_eq_mul_choose N k hN1
          have hle : Y2 ≤ X2 := by
            have : (N + k) * Y2 ≤ (N + k) * X2 := by
              rw [hY2_rel, hX2_rel]; exact Nat.mul_le_mul_left N hjac.1
            exact Nat.le_of_mul_le_mul_left this (by omega)
          have hnat : p ^ (2 * r) ∣ X2 - Y2 := by
            have hmul : p ^ (s + 2 * r) ∣ (N + k) * (X2 - Y2) := by
              rw [Nat.mul_sub_left_distrib, hX2_rel, hY2_rel, ← Nat.mul_sub_left_distrib]
              calc p ^ (s + 2 * r)
                  = p ^ (r - 1) * p ^ (2 + s + (r - 1)) := by rw [← pow_add]; congr 1; omega
                _ ∣ N * (((N + k) * p).choose (k * p) - (N + k).choose k) :=
                  Nat.mul_dvd_mul hp_r1_N hjac.2
            rw [hNk_eq, mul_assoc, pow_add] at hmul
            have hcancel : p ^ (2 * r) ∣ u * (X2 - Y2) :=
              (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos s)).mp hmul
            exact ((hp.coprime_iff_not_dvd.mpr hu_nd).pow_left _).dvd_of_dvd_mul_left hcancel
          have : (X2 : ℤ) - (Y2 : ℤ) = ((X2 - Y2 : ℕ) : ℤ) := by omega
          rw [this]; exact_mod_cast hnat
        have hd1 : (p : ℤ) ^ (2 * r) ∣ (X2 : ℤ) * ((X1 : ℤ) - (Y1 : ℤ)) := by
          by_cases heq5 : 5 * k = N
          · have h1 : X1 = 1 := by simp [X1, heq5, Nat.choose_self]
            have h2 : Y1 = 1 := by simp [Y1, heq5, Nat.choose_self]
            simp [h1, h2]
          · have h5lt : 5 * k < N := by omega
            set e := padicValNat p k
            by_cases hre : r - 1 ≤ e
            · have hc : p ^ (r - 1) ∣ N - 5 * k := by
                have hk_d : p ^ (r - 1) ∣ k :=
                  dvd_trans (Nat.pow_dvd_pow p hre) pow_padicValNat_dvd
                exact Nat.dvd_sub hp_r1_N (dvd_mul_of_dvd_right hk_d 5)
              have hjac := jacobsthal_choose hp hp3 (by omega : 1 ≤ 5 * k) h5lt hp_r1_N hc
              have hnat : p ^ (2 * r) ∣ X1 - Y1 := by
                rw [show 2 * r = 2 + (r - 1) + (r - 1) by omega]; exact hjac.2
              refine dvd_mul_of_dvd_right ?_ _
              have : (X1 : ℤ) - (Y1 : ℤ) = ((X1 - Y1 : ℕ) : ℤ) := by have := hjac.1; omega
              rw [this]; exact_mod_cast hnat
            · have hc : p ^ e ∣ N - 5 * k := by
                have hN_d : p ^ e ∣ N := dvd_trans (Nat.pow_dvd_pow p (by omega)) hp_r1_N
                exact Nat.dvd_sub hN_d (dvd_mul_of_dvd_right pow_padicValNat_dvd 5)
              have hjac := jacobsthal_choose hp hp3 (by omega : 1 ≤ 5 * k) h5lt hp_r1_N hc
              have hX2_d : p ^ (r - 1 - e) ∣ X2 := by
                let k' := k / p ^ e
                have hk_eq : k = p ^ e * k' := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
                have hk'_nd : ¬ p ∣ k' := by
                  intro hd
                  have : p ^ (e + 1) ∣ k := by
                    rw [pow_succ, hk_eq]; exact Nat.mul_dvd_mul_left _ hd
                  have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp this
                  omega
                have hrel : k * X2 = N * (N * p - 1 + k * p).choose (k * p - 1) := by
                  have h' := mul_choose_eq_mul_choose_pred (N * p) (k * p)
                    (by nlinarith [hp.pos]) (by nlinarith [hp.pos])
                  exact Nat.eq_of_mul_eq_mul_right hp.pos (by
                    calc k * X2 * p = (k * p) * X2 := by ring
                      _ = (N * p) * (N * p - 1 + k * p).choose (k * p - 1) := h'
                      _ = N * (N * p - 1 + k * p).choose (k * p - 1) * p := by ring)
                have hmul : p ^ (r - 1) ∣ k * X2 := by
                  rw [hrel]; exact dvd_mul_of_dvd_left hp_r1_N _
                rw [hk_eq, mul_assoc, show r - 1 = e + (r - 1 - e) by omega, pow_add] at hmul
                have hcancel := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp hmul
                exact ((hp.coprime_iff_not_dvd.mpr hk'_nd).pow_left _).dvd_of_dvd_mul_left hcancel
              have hnat : p ^ (2 * r) ∣ X2 * (X1 - Y1) := by
                rw [show 2 * r = (r - 1 - e) + (2 + (r - 1) + e) by omega, pow_add]
                exact Nat.mul_dvd_mul hX2_d hjac.2
              have : (X1 : ℤ) - (Y1 : ℤ) = ((X1 - Y1 : ℕ) : ℤ) := by have := hjac.1; omega
              rw [this]; exact_mod_cast hnat
        exact dvd_add (dvd_mul_of_dvd_left hd2 _) hd1
  rw [hsplit_sum, hdiv_eq, add_sub_right_comm]
  have hsub := hmain.sub_right
    (∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (N - k) * ((N - 1 + k).choose k : ℤ) * (N.choose (5 * k) : ℤ))
  rw [sub_self] at hsub
  have hadd := hsub.add_right
    (∑ j ∈ (Finset.range (N * p + 1)).filter (fun j => ¬ p ∣ j),
      (-1 : ℤ) ^ (N * p - j) * ((N * p - 1 + j).choose j : ℤ) * ((N * p).choose (5 * j) : ℤ))
  rw [zero_add] at hadd
  exact hadd

/-! Part 3: The prime p = 5 when r >= 2 -/

private lemma lucas_choose_mod5 (A B : ℕ) :
    (A.choose B : ZMod 5) = ((A % 5).choose (B % 5) : ZMod 5) * ((A / 5).choose (B / 5) : ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := A) (k := B)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ 5).mpr h
  simpa [Nat.cast_mul] using hcast

private lemma sum_nondiv5_blocks {L : ℕ} (f : ℕ → ℤ)
    (hzero : ∀ j, 5 * L ≤ j → ¬ 5 ∣ j → f j = 0) {R : ℕ} (hLR : 5 * L ≤ R + 1) :
    ∑ j ∈ (Finset.range (R + 1)).filter (fun j => ¬ 5 ∣ j), f j =
      ∑ q ∈ Finset.range L, ∑ b ∈ Finset.Icc 1 4, f (5 * q + b) := by
  rw [← Finset.sum_product']
  have hsub :
      ∑ j ∈ (Finset.range (R + 1)).filter (fun j => ¬ 5 ∣ j), f j =
      ∑ j ∈ (Finset.range (5 * L)).filter (fun j => ¬ 5 ∣ j), f j := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨by omega, hj.2⟩
    · intro j hj hknot
      simp only [Finset.mem_filter, Finset.mem_range] at hj hknot
      exact hzero j (by omega) hj.2
  rw [hsub]
  refine Finset.sum_bij (fun j _ => (j / 5, j % 5)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hmod : j % 5 ≠ 0 := by intro h; exact hj.2 (Nat.dvd_of_mod_eq_zero h)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩
  · intro j1 _ j2 _ heq
    have h1 : j1 / 5 = j2 / 5 := congrArg Prod.fst heq
    have h2 : j1 % 5 = j2 % 5 := congrArg Prod.snd heq
    omega
  · intro qb hqb
    rcases Finset.mem_product.mp hqb with ⟨hq, hb⟩
    rw [Finset.mem_range] at hq
    rw [Finset.mem_Icc] at hb
    refine ⟨5 * qb.1 + qb.2, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro hd; omega
    · ext <;> dsimp <;> omega
  · intro j _
    congr 1; omega

private lemma nondiv_five_ge_two {n r : ℕ} (hn : 1 ≤ n) (hr2 : 2 ≤ r) :
    ((5 : ℤ) ^ (2 * r)) ∣
      ∑ j ∈ (Finset.range (n * 5 ^ (r - 1) * 5 + 1)).filter (fun j => ¬ 5 ∣ j),
        (-1 : ℤ) ^ (n * 5 ^ (r - 1) * 5 - j) *
          ((n * 5 ^ (r - 1) * 5 - 1 + j).choose j : ℤ) *
          ((n * 5 ^ (r - 1) * 5).choose (5 * j) : ℤ) := by
  set N : ℕ := n * 5 ^ (r - 1)
  set M : ℕ := n * 5 ^ (r - 2)
  have hM1 : 1 ≤ M := Nat.mul_pos hn (Nat.one_le_pow _ _ (by omega))
  have hN_eq : N = 5 * M := by
    dsimp [N, M]
    rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
    ring
  have hN1 : 1 ≤ N := by omega
  have hN5_eq : N * 5 = n * 5 ^ r := by
    dsimp [N]; rw [mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]
  have hN5_pos : 1 ≤ N * 5 := by omega
  rw [sum_nondiv5_blocks (L := M) _ (fun j hj _ => by
    rw [Nat.choose_eq_zero_of_lt (by omega : N * 5 < 5 * j), Nat.cast_zero, mul_zero]) (by omega)]
  refine Finset.dvd_sum fun q hq => ?_
  have hqM : q < M := Finset.mem_range.mp hq
  let U : ℕ → ℤ := fun b =>
    (-1 : ℤ) ^ (N * 5 - (5 * q + b)) *
      (((N * 5 - 1 + (5 * q + b)).choose (5 * q + b) / 5 ^ r : ℕ) : ℤ) *
      (((N * 5).choose (5 * (5 * q + b)) / 5 ^ (r - 1) : ℕ) : ℤ)
  have hTU : ∀ b ∈ Finset.Icc 1 4,
      (-1 : ℤ) ^ (N * 5 - (5 * q + b)) *
        ((N * 5 - 1 + (5 * q + b)).choose (5 * q + b) : ℤ) *
        ((N * 5).choose (5 * (5 * q + b)) : ℤ) =
      (5 : ℤ) ^ (2 * r - 1) * U b := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    set j := 5 * q + b
    have hj_pos : 1 ≤ j := by omega
    have hnd : ¬ 5 ∣ j := by intro hd; omega
    have hcop_r : Nat.Coprime (5 ^ r) j :=
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd).pow_left r
    have hcop_r1 : Nat.Coprime (5 ^ (r - 1)) j :=
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd).pow_left (r - 1)
    have h1 : 5 ^ r ∣ (N * 5 - 1 + j).choose j := by
      have hd : 5 ^ r ∣ j * (N * 5 - 1 + j).choose j := by
        rw [mul_choose_eq_mul_choose_pred (N * 5) j hN5_pos hj_pos, hN5_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_left (5 ^ r) n) _
      exact hcop_r.dvd_of_dvd_mul_left hd
    have h2 : 5 ^ (r - 1) ∣ (N * 5).choose (5 * j) := by
      have hrel : j * (N * 5).choose (5 * j) = N * (N * 5 - 1).choose (5 * j - 1) := by
        have h' := choose_eq_mul_pred hN5_pos (by omega : 1 ≤ 5 * j)
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5) (by linarith)
      have hd : 5 ^ (r - 1) ∣ j * (N * 5).choose (5 * j) := by
        rw [hrel]; exact dvd_mul_of_dvd_left (dvd_mul_left _ n) _
      exact hcop_r1.dvd_of_dvd_mul_left hd
    have h1_eq : ((N * 5 - 1 + j).choose j : ℤ) =
        (5 : ℤ) ^ r * (((N * 5 - 1 + j).choose j / 5 ^ r : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' h1).symm
    have h2_eq : ((N * 5).choose (5 * j) : ℤ) =
        (5 : ℤ) ^ (r - 1) * (((N * 5).choose (5 * j) / 5 ^ (r - 1) : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' h2).symm
    dsimp only [U]
    rw [h1_eq, h2_eq, show (5 : ℤ) ^ (2 * r - 1) = (5 : ℤ) ^ r * (5 : ℤ) ^ (r - 1) by
      rw [← pow_add]; congr 1; omega]
    ring
  rw [Finset.sum_congr rfl hTU, ← Finset.mul_sum]
  rw [show (5 : ℤ) ^ (2 * r) = (5 : ℤ) ^ (2 * r - 1) * 5 by
    rw [← pow_succ]; congr 1; omega]
  refine mul_dvd_mul_left _ ?_
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  let Cq : ZMod 5 :=
    (-1 : ZMod 5) ^ (N * 5 - 5 * q) * (n : ZMod 5) ^ 2 *
      ((N + q).choose q : ZMod 5) * ((M - 1).choose q : ZMod 5)
  have hUb : ∀ b ∈ Finset.Icc (1 : ℕ) 4,
      ((b : ZMod 5) ^ 2) * (U b : ZMod 5) = -Cq := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    set j := 5 * q + b
    have hj_pos : 1 ≤ j := by omega
    have hnd : ¬ 5 ∣ j := by intro hd; omega
    have hcop_r : Nat.Coprime (5 ^ r) j :=
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd).pow_left r
    have hcop_r1 : Nat.Coprime (5 ^ (r - 1)) j :=
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd).pow_left (r - 1)
    have h1 : 5 ^ r ∣ (N * 5 - 1 + j).choose j := by
      have hd : 5 ^ r ∣ j * (N * 5 - 1 + j).choose j := by
        rw [mul_choose_eq_mul_choose_pred (N * 5) j hN5_pos hj_pos, hN5_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_left (5 ^ r) n) _
      exact hcop_r.dvd_of_dvd_mul_left hd
    have h2 : 5 ^ (r - 1) ∣ (N * 5).choose (5 * j) := by
      have hrel : j * (N * 5).choose (5 * j) = N * (N * 5 - 1).choose (5 * j - 1) := by
        have h' := choose_eq_mul_pred hN5_pos (by omega : 1 ≤ 5 * j)
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5) (by linarith)
      have hd : 5 ^ (r - 1) ∣ j * (N * 5).choose (5 * j) := by
        rw [hrel]; exact dvd_mul_of_dvd_left (dvd_mul_left _ n) _
      exact hcop_r1.dvd_of_dvd_mul_left hd
    have hdiv1 : j * ((N * 5 - 1 + j).choose j / 5 ^ r) =
        n * (N * 5 - 1 + j).choose (j - 1) := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < 5) r)
      calc j * ((N * 5 - 1 + j).choose j / 5 ^ r) * 5 ^ r
          = j * (5 ^ r * ((N * 5 - 1 + j).choose j / 5 ^ r)) := by ring
        _ = j * (N * 5 - 1 + j).choose j := by rw [Nat.mul_div_cancel' h1]
        _ = (N * 5) * (N * 5 - 1 + j).choose (j - 1) :=
            mul_choose_eq_mul_choose_pred (N * 5) j hN5_pos hj_pos
        _ = n * (N * 5 - 1 + j).choose (j - 1) * 5 ^ r := by rw [hN5_eq]; ring
    have hdiv2 : j * ((N * 5).choose (5 * j) / 5 ^ (r - 1)) =
        n * (N * 5 - 1).choose (5 * j - 1) := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < 5) (r - 1))
      have hrel : j * (N * 5).choose (5 * j) = N * (N * 5 - 1).choose (5 * j - 1) := by
        have h' := choose_eq_mul_pred hN5_pos (by omega : 1 ≤ 5 * j)
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 5) (by linarith)
      calc j * ((N * 5).choose (5 * j) / 5 ^ (r - 1)) * 5 ^ (r - 1)
          = j * (5 ^ (r - 1) * ((N * 5).choose (5 * j) / 5 ^ (r - 1))) := by ring
        _ = j * (N * 5).choose (5 * j) := by rw [Nat.mul_div_cancel' h2]
        _ = N * (N * 5 - 1).choose (5 * j - 1) := hrel
        _ = n * (N * 5 - 1).choose (5 * j - 1) * 5 ^ (r - 1) := by dsimp [N]; ring
    have hj_mod : (j : ZMod 5) = (b : ZMod 5) := by
      dsimp [j]; push_cast
      have : (5 : ZMod 5) = 0 := by decide
      rw [this]; ring
    have hluc1 : ((N * 5 - 1 + j).choose (j - 1) : ZMod 5) = ((N + q).choose q : ZMod 5) := by
      rw [lucas_choose_mod5]
      have hm1 : (N * 5 - 1 + j) % 5 = b - 1 := by omega
      have hm2 : (j - 1) % 5 = b - 1 := by omega
      have hd1 : (N * 5 - 1 + j) / 5 = N + q := by omega
      have hd2 : (j - 1) / 5 = q := by omega
      rw [hm1, hm2, hd1, hd2, Nat.choose_self, Nat.cast_one, one_mul]
    have hluc2 : ((N * 5 - 1).choose (5 * j - 1) : ZMod 5) =
        ((4).choose (b - 1) : ZMod 5) * ((M - 1).choose q : ZMod 5) := by
      rw [lucas_choose_mod5]
      have hm1 : (N * 5 - 1) % 5 = 4 := by omega
      have hm2 : (5 * j - 1) % 5 = 4 := by omega
      have hd1 : (N * 5 - 1) / 5 = N - 1 := by omega
      have hd2 : (5 * j - 1) / 5 = j - 1 := by omega
      rw [hm1, hm2, hd1, hd2, Nat.choose_self, Nat.cast_one, one_mul, lucas_choose_mod5]
      have hm3 : (N - 1) % 5 = 4 := by omega
      have hm4 : (j - 1) % 5 = b - 1 := by omega
      have hd3 : (N - 1) / 5 = M - 1 := by omega
      have hd4 : (j - 1) / 5 = q := by omega
      rw [hm3, hm4, hd3, hd4]
    have hsign_ch : (-1 : ZMod 5) ^ (N * 5 - j) * ((4).choose (b - 1) : ZMod 5) =
        -((-1 : ZMod 5) ^ (N * 5 - 5 * q)) := by
      have hrel : N * 5 - 5 * q = (N * 5 - j) + b := by omega
      have hb_sign : (-1 : ZMod 5) ^ b * ((4).choose (b - 1) : ZMod 5) = -1 := by
        have hb1 : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
        rcases hb1 with rfl | rfl | rfl | rfl <;> decide
      have hsq : ((-1 : ZMod 5) ^ b) * ((-1 : ZMod 5) ^ b) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ZMod 5) ^ (N * 5 - j) * ((4).choose (b - 1) : ZMod 5)
          = (-1 : ZMod 5) ^ (N * 5 - j) * (((-1 : ZMod 5) ^ b) * ((-1 : ZMod 5) ^ b)) *
              ((4).choose (b - 1) : ZMod 5) := by rw [hsq, mul_one]
        _ = (-1 : ZMod 5) ^ ((N * 5 - j) + b) *
              ((-1 : ZMod 5) ^ b * ((4).choose (b - 1) : ZMod 5)) := by rw [pow_add]; ring
        _ = (-1 : ZMod 5) ^ (N * 5 - 5 * q) * (-1) := by rw [← hrel, hb_sign]
        _ = -((-1 : ZMod 5) ^ (N * 5 - 5 * q)) := by ring
    have hdiv1_z : (j : ZMod 5) * (((N * 5 - 1 + j).choose j / 5 ^ r : ℕ) : ZMod 5) =
        (n : ZMod 5) * ((N * 5 - 1 + j).choose (j - 1) : ZMod 5) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod 5)) hdiv1
    have hdiv2_z : (j : ZMod 5) * (((N * 5).choose (5 * j) / 5 ^ (r - 1) : ℕ) : ZMod 5) =
        (n : ZMod 5) * ((N * 5 - 1).choose (5 * j - 1) : ZMod 5) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod 5)) hdiv2
    dsimp only [U, Cq]
    push_cast
    rw [← hj_mod]
    calc (j : ZMod 5) ^ 2 *
          ((-1 : ZMod 5) ^ (N * 5 - j) *
            (((N * 5 - 1 + j).choose j / 5 ^ r : ℕ) : ZMod 5) *
            (((N * 5).choose (5 * j) / 5 ^ (r - 1) : ℕ) : ZMod 5))
        = (-1 : ZMod 5) ^ (N * 5 - j) *
            ((j : ZMod 5) * (((N * 5 - 1 + j).choose j / 5 ^ r : ℕ) : ZMod 5)) *
            ((j : ZMod 5) * (((N * 5).choose (5 * j) / 5 ^ (r - 1) : ℕ) : ZMod 5)) := by ring
      _ = (-1 : ZMod 5) ^ (N * 5 - j) *
            ((n : ZMod 5) * ((N * 5 - 1 + j).choose (j - 1) : ZMod 5)) *
            ((n : ZMod 5) * ((N * 5 - 1).choose (5 * j - 1) : ZMod 5)) := by rw [hdiv1_z, hdiv2_z]
      _ = ((-1 : ZMod 5) ^ (N * 5 - j) * ((4).choose (b - 1) : ZMod 5)) *
            (n : ZMod 5) ^ 2 * ((N + q).choose q : ZMod 5) * ((M - 1).choose q : ZMod 5) := by
              rw [hluc1, hluc2]; ring
      _ = -((-1 : ZMod 5) ^ (N * 5 - 5 * q) * (n : ZMod 5) ^ 2 *
            ((N + q).choose q : ZMod 5) * ((M - 1).choose q : ZMod 5)) := by
              rw [hsign_ch]; ring
  have hIcc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have h1 := hUb 1 (by decide)
  have h2 := hUb 2 (by decide)
  have h3 := hUb 3 (by decide)
  have h4 := hUb 4 (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4
  have hu1 : (U 1 : ZMod 5) = -Cq := by simpa using h1
  have hu2 : (U 2 : ZMod 5) = -(4 : ZMod 5) * Cq := by
    have h44 : (4 : ZMod 5) * (2 : ZMod 5) ^ 2 = 1 := by decide
    calc (U 2 : ZMod 5) = ((4 : ZMod 5) * (2 : ZMod 5) ^ 2) * (U 2 : ZMod 5) := by rw [h44, one_mul]
      _ = (4 : ZMod 5) * ((2 : ZMod 5) ^ 2 * (U 2 : ZMod 5)) := by ring
      _ = (4 : ZMod 5) * (-Cq) := by rw [h2]
      _ = -(4 : ZMod 5) * Cq := by ring
  have hu3 : (U 3 : ZMod 5) = -(4 : ZMod 5) * Cq := by
    have h49 : (4 : ZMod 5) * (3 : ZMod 5) ^ 2 = 1 := by decide
    calc (U 3 : ZMod 5) = ((4 : ZMod 5) * (3 : ZMod 5) ^ 2) * (U 3 : ZMod 5) := by rw [h49, one_mul]
      _ = (4 : ZMod 5) * ((3 : ZMod 5) ^ 2 * (U 3 : ZMod 5)) := by ring
      _ = (4 : ZMod 5) * (-Cq) := by rw [h3]
      _ = -(4 : ZMod 5) * Cq := by ring
  have hu4 : (U 4 : ZMod 5) = -Cq := by
    have h16 : (4 : ZMod 5) ^ 2 = 1 := by decide
    simpa [h16] using h4
  rw [hu1, hu2, hu3, hu4]
  have hten : (-(1 : ZMod 5) + -(4 : ZMod 5) + -(4 : ZMod 5) + -(1 : ZMod 5)) = 0 := by decide
  calc -Cq + (-(4 : ZMod 5) * Cq + (-(4 : ZMod 5) * Cq + -Cq))
      = (-(1 : ZMod 5) + -(4 : ZMod 5) + -(4 : ZMod 5) + -(1 : ZMod 5)) * Cq := by ring
    _ = 0 := by rw [hten, zero_mul]

/-! Part 4: Vandermonde binomial sum identity -/

private noncomputable def negBinom (A : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun q => (-1 : ℤ) ^ q * ((A + q).choose q : ℤ)

private lemma one_add_X_mul_negBinom (A : ℕ) :
    (1 + PowerSeries.X) * negBinom (A + 1) = negBinom A := by
  ext m
  rw [add_mul, one_mul, map_add, mul_comm PowerSeries.X,
    show PowerSeries.X = (PowerSeries.X : PowerSeries ℤ) ^ 1 from (pow_one _).symm,
    PowerSeries.coeff_mul_X_pow']
  simp only [negBinom, PowerSeries.coeff_mk]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    have hpas := Nat.choose_succ_succ (A + 1 + k) k
    have heq1 : A + 1 + (k + 1) = A + 1 + k + 1 := by omega
    have heq2 : A + (k + 1) = A + 1 + k := by omega
    rw [heq1, heq2, hpas, pow_succ]
    push_cast
    ring

private lemma one_add_X_pow_mul_negBinom (A B : ℕ) :
    (1 + PowerSeries.X) ^ B * negBinom (A + B) = negBinom A := by
  induction B with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, show A + (k + 1) = (A + k) + 1 by omega,
      one_add_X_mul_negBinom, ih]

private lemma coeff_one_add_X_pow_int (n u : ℕ) :
    PowerSeries.coeff u ((1 + PowerSeries.X : PowerSeries ℤ) ^ n) = (n.choose u : ℤ) := by
  have hpow : (1 + PowerSeries.X : PowerSeries ℤ) ^ n =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.C (n.choose i : ℤ) * PowerSeries.X ^ i := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, map_natCast, mul_comm]
  rw [hpow, map_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      PowerSeries.coeff u (PowerSeries.C (n.choose i : ℤ) * PowerSeries.X ^ i) =
      if i = u then (n.choose u : ℤ) else 0 := by
    intro i _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : i = u
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hu : u ≤ n
  · rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [if_neg (by omega)]

private lemma vandermonde_alt_sum {n B : ℕ} (hBn : B ≤ n) :
    ∑ q ∈ Finset.range (B + 1), (-1 : ℤ) ^ q * ((n + q).choose q : ℤ) * (B.choose q : ℤ) =
      (-1 : ℤ) ^ B * (n.choose B : ℤ) := by
  have h := congrArg (PowerSeries.coeff B) (one_add_X_pow_mul_negBinom (n - B) B)
  rw [Nat.sub_add_cancel hBn, PowerSeries.coeff_mul] at h
  simp only [negBinom, PowerSeries.coeff_mk, Nat.sub_add_cancel hBn] at h
  rw [← h]
  refine Finset.sum_bij (fun q _ => (B - q, q)) ?_ ?_ ?_ ?_
  · intro q hq
    have := Finset.mem_range.mp hq
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
  · intro q1 _ q2 _ heq
    exact congrArg Prod.snd heq
  · intro p hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    refine ⟨p.2, Finset.mem_range.mpr (by omega), Prod.ext (by dsimp; omega) rfl⟩
  · intro q hq
    have hqle : q ≤ B := by have := Finset.mem_range.mp hq; omega
    dsimp
    rw [coeff_one_add_X_pow_int, Nat.choose_symm hqle]
    ring

/-! Part 5: Exact characterization for p = 5 and r = 1 -/

private lemma five_dvd_choose_div_of_dvd {n : ℕ} (hn : 1 ≤ n) (hd : 5 ∣ n) :
    5 ∣ n.choose (n / 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨m, rfl⟩ := hd
  have hm1 : 1 ≤ m := by omega
  rw [Nat.mul_div_right m (by omega)]
  clear hn
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := 5 * m) (k := m)
    rw [Nat.mul_mod_right, Nat.mul_div_right m (by omega)] at hluc
    rw [← Nat.modEq_zero_iff_dvd]
    refine hluc.trans ?_
    by_cases h5m : 5 ∣ m
    · have hdiv := ih (m / 5) (Nat.div_lt_self (by omega) (by omega))
        (Nat.div_pos (Nat.le_of_dvd (by omega) h5m) (by omega))
      have hm_eq : m = 5 * (m / 5) := (Nat.mul_div_cancel' h5m).symm
      have hdvd : 5 ∣ m.choose (m / 5) := by
        simpa [← hm_eq] using hdiv
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right hdvd _
    · have hpos : 0 < m % 5 := by omega
      rw [Nat.choose_eq_zero_of_lt hpos, zero_mul]

private lemma lucas_mul5_mod5 (A B : ℕ) :
    ((5 * A).choose (5 * B) : ZMod 5) = (A.choose B : ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (ZMod.natCast_eq_natCast_iff _ _ 5).mpr
    (Choose.choose_mul_mul_modEq_choose_nat (p := 5) (a := A) (b := B))

private lemma zmod5_mul_eq_zero : ∀ x y : ZMod 5, x * y = 0 ↔ x = 0 ∨ y = 0 := by
  decide

private def inv5 : ℕ → ZMod 5
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

private lemma inv5_mul_cancel {b : ℕ} (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    inv5 b * (b : ZMod 5) = 1 := by
  have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private lemma nondiv_five_one_iff {n : ℕ} (hn : 1 ≤ n) :
    ((5 : ℤ) ^ 2) ∣
      (∑ j ∈ (Finset.range (n * 5 + 1)).filter (fun j => ¬ 5 ∣ j),
        (-1 : ℤ) ^ (n * 5 - j) * ((n * 5 - 1 + j).choose j : ℤ) * ((n * 5).choose (5 * j) : ℤ)) ↔
      n % 5 = 4 ∨ 5 ∣ n.choose (n / 5) := by
  set Q := n / 5
  set c := n % 5
  have hnc : n = 5 * Q + c := by omega
  have hc5 : c < 5 := Nat.mod_lt n (by omega)
  have hQn : Q ≤ n := Nat.div_le_self n 5
  have h5n_pos : 1 ≤ n * 5 := by omega
  rw [sum_nondiv5_blocks (L := Q + 1) _ (fun j hj _ => by
    rw [Nat.choose_eq_zero_of_lt (by omega : n * 5 < 5 * j), Nat.cast_zero, mul_zero]) (by omega)]
  let U : ℕ → ℕ → ℤ := fun q b =>
    (-1 : ℤ) ^ (n * 5 - (5 * q + b)) *
      (((n * 5 - 1 + (5 * q + b)).choose (5 * q + b) / 5 : ℕ) : ℤ) *
      ((n * 5).choose (5 * (5 * q + b)) : ℤ)
  have hTU : ∀ q ∈ Finset.range (Q + 1), ∀ b ∈ Finset.Icc 1 4,
      (-1 : ℤ) ^ (n * 5 - (5 * q + b)) *
        ((n * 5 - 1 + (5 * q + b)).choose (5 * q + b) : ℤ) *
        ((n * 5).choose (5 * (5 * q + b)) : ℤ) =
      (5 : ℤ) * U q b := by
    intro q _ b hb
    rw [Finset.mem_Icc] at hb
    set j := 5 * q + b
    have hj_pos : 1 ≤ j := by omega
    have hnd : ¬ 5 ∣ j := by intro hd; omega
    have hcop : Nat.Coprime 5 j := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd
    have h1 : 5 ∣ (n * 5 - 1 + j).choose j := by
      have hd : 5 ∣ j * (n * 5 - 1 + j).choose j := by
        rw [mul_choose_eq_mul_choose_pred (n * 5) j h5n_pos hj_pos]
        exact dvd_mul_of_dvd_left (dvd_mul_left 5 n) _
      exact hcop.dvd_of_dvd_mul_left hd
    have h1_eq : ((n * 5 - 1 + j).choose j : ℤ) =
        5 * (((n * 5 - 1 + j).choose j / 5 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' h1).symm
    dsimp only [U]
    rw [h1_eq]; ring
  have hsum_eq :
      ∑ q ∈ Finset.range (Q + 1), ∑ b ∈ Finset.Icc 1 4,
        (-1 : ℤ) ^ (n * 5 - (5 * q + b)) *
          ((n * 5 - 1 + (5 * q + b)).choose (5 * q + b) : ℤ) *
          ((n * 5).choose (5 * (5 * q + b)) : ℤ) =
      (5 : ℤ) * ∑ q ∈ Finset.range (Q + 1), ∑ b ∈ Finset.Icc 1 4, U q b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => hTU q hq b hb
  rw [hsum_eq, sq]
  rw [mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)]
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  let S : ZMod 5 :=
    ∑ b ∈ Finset.Icc (1 : ℕ) 4, (-1 : ZMod 5) ^ b * inv5 b * (c.choose b : ZMod 5)
  have hU_zmod : ∀ q ∈ Finset.range (Q + 1), ∀ b ∈ Finset.Icc 1 4,
      (U q b : ZMod 5) =
        ((-1 : ZMod 5) ^ n * ((c : ZMod 5) * ((-1 : ZMod 5) ^ b * inv5 b *
          (c.choose b : ZMod 5)))) *
        ((-1 : ZMod 5) ^ q * ((n + q).choose q : ZMod 5) * (Q.choose q : ZMod 5)) := by
    intro q hq b hb
    rw [Finset.mem_range] at hq
    rw [Finset.mem_Icc] at hb
    set j := 5 * q + b
    have hj_pos : 1 ≤ j := by omega
    have hj_le : j ≤ n * 5 := by omega
    have hnd : ¬ 5 ∣ j := by intro hd; omega
    have hcop : Nat.Coprime 5 j := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd
    have h1 : 5 ∣ (n * 5 - 1 + j).choose j := by
      have hd : 5 ∣ j * (n * 5 - 1 + j).choose j := by
        rw [mul_choose_eq_mul_choose_pred (n * 5) j h5n_pos hj_pos]
        exact dvd_mul_of_dvd_left (dvd_mul_left 5 n) _
      exact hcop.dvd_of_dvd_mul_left hd
    have hdiv : j * ((n * 5 - 1 + j).choose j / 5) = n * (n * 5 - 1 + j).choose (j - 1) := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < 5)
      calc j * ((n * 5 - 1 + j).choose j / 5) * 5
          = j * (5 * ((n * 5 - 1 + j).choose j / 5)) := by ring
        _ = j * (n * 5 - 1 + j).choose j := by rw [Nat.mul_div_cancel' h1]
        _ = (n * 5) * (n * 5 - 1 + j).choose (j - 1) :=
            mul_choose_eq_mul_choose_pred (n * 5) j h5n_pos hj_pos
        _ = n * (n * 5 - 1 + j).choose (j - 1) * 5 := by ring
    have hdiv_z : (b : ZMod 5) * (((n * 5 - 1 + j).choose j / 5 : ℕ) : ZMod 5) =
        (c : ZMod 5) * ((n + q).choose q : ZMod 5) := by
      have hj_mod : (j : ZMod 5) = (b : ZMod 5) := by
        dsimp [j]; push_cast
        have : (5 : ZMod 5) = 0 := by decide
        rw [this]; ring
      have hn_mod : (n : ZMod 5) = (c : ZMod 5) := by
        rw [hnc]; push_cast
        have : (5 : ZMod 5) = 0 := by decide
        rw [this]; ring
      have hluc1 : ((n * 5 - 1 + j).choose (j - 1) : ZMod 5) = ((n + q).choose q : ZMod 5) := by
        rw [lucas_choose_mod5]
        have hm1 : (n * 5 - 1 + j) % 5 = b - 1 := by omega
        have hm2 : (j - 1) % 5 = b - 1 := by omega
        have hd1 : (n * 5 - 1 + j) / 5 = n + q := by omega
        have hd2 : (j - 1) / 5 = q := by omega
        rw [hm1, hm2, hd1, hd2, Nat.choose_self, Nat.cast_one, one_mul]
      have hz : (j : ZMod 5) * (((n * 5 - 1 + j).choose j / 5 : ℕ) : ZMod 5) =
          (n : ZMod 5) * ((n * 5 - 1 + j).choose (j - 1) : ZMod 5) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod 5)) hdiv
      rw [hj_mod, hn_mod, hluc1] at hz
      exact hz
    have hq_val : (((n * 5 - 1 + j).choose j / 5 : ℕ) : ZMod 5) =
        inv5 b * (c : ZMod 5) * ((n + q).choose q : ZMod 5) := by
      calc (((n * 5 - 1 + j).choose j / 5 : ℕ) : ZMod 5)
          = inv5 b * ((b : ZMod 5) * (((n * 5 - 1 + j).choose j / 5 : ℕ) : ZMod 5)) := by
              rw [← mul_assoc, inv5_mul_cancel hb.1 hb.2, one_mul]
        _ = inv5 b * ((c : ZMod 5) * ((n + q).choose q : ZMod 5)) := by rw [hdiv_z]
        _ = inv5 b * (c : ZMod 5) * ((n + q).choose q : ZMod 5) := by ring
    have hluc2 : ((n * 5).choose (5 * j) : ZMod 5) =
        (c.choose b : ZMod 5) * (Q.choose q : ZMod 5) := by
      rw [mul_comm n 5, lucas_mul5_mod5, lucas_choose_mod5]
      have hm1 : n % 5 = c := rfl
      have hm2 : j % 5 = b := by omega
      have hd1 : n / 5 = Q := rfl
      have hd2 : j / 5 = q := by omega
      rw [hm1, hm2, hd1, hd2]
    have hsign : (-1 : ZMod 5) ^ (n * 5 - j) =
        (-1 : ZMod 5) ^ n * (-1 : ZMod 5) ^ q * (-1 : ZMod 5) ^ b := by
      have hsq : ((-1 : ZMod 5) ^ j) * ((-1 : ZMod 5) ^ j) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have h5n : (-1 : ZMod 5) ^ (n * 5) = (-1 : ZMod 5) ^ n := by
        rw [mul_comm, pow_mul, show (-1 : ZMod 5) ^ 5 = -1 by decide]
      have h5q : (-1 : ZMod 5) ^ (5 * q) = (-1 : ZMod 5) ^ q := by
        rw [pow_mul, show (-1 : ZMod 5) ^ 5 = -1 by decide]
      calc (-1 : ZMod 5) ^ (n * 5 - j)
          = (-1 : ZMod 5) ^ (n * 5 - j) * (((-1 : ZMod 5) ^ j) * ((-1 : ZMod 5) ^ j)) := by
              rw [hsq, mul_one]
        _ = (-1 : ZMod 5) ^ (n * 5 - j + j) * (-1 : ZMod 5) ^ j := by rw [pow_add]; ring
        _ = (-1 : ZMod 5) ^ (n * 5) * (-1 : ZMod 5) ^ (5 * q + b) := by
              rw [Nat.sub_add_cancel hj_le]
        _ = (-1 : ZMod 5) ^ n * ((-1 : ZMod 5) ^ (5 * q) * (-1 : ZMod 5) ^ b) := by
              rw [h5n, pow_add]
        _ = (-1 : ZMod 5) ^ n * (-1 : ZMod 5) ^ q * (-1 : ZMod 5) ^ b := by rw [h5q]; ring
    dsimp only [U]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [hq_val, hluc2, hsign]
    ring
  have hfactor :
      ∑ q ∈ Finset.range (Q + 1), ((∑ b ∈ Finset.Icc 1 4, U q b : ℤ) : ZMod 5) =
      (-1 : ZMod 5) ^ n * ((c : ZMod 5) * S) *
        (∑ q ∈ Finset.range (Q + 1),
          (-1 : ZMod 5) ^ q * ((n + q).choose q : ZMod 5) * (Q.choose q : ZMod 5)) := by
    have h1 : ∀ q ∈ Finset.range (Q + 1),
        ((∑ b ∈ Finset.Icc 1 4, U q b : ℤ) : ZMod 5) =
        ((-1 : ZMod 5) ^ n * ((c : ZMod 5) * S)) *
          ((-1 : ZMod 5) ^ q * ((n + q).choose q : ZMod 5) * (Q.choose q : ZMod 5)) := by
      intro q hq
      rw [Int.cast_sum, Finset.sum_congr rfl fun b hb => hU_zmod q hq b hb, ← Finset.sum_mul]
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  rw [hfactor]
  have hvand :
      (∑ q ∈ Finset.range (Q + 1),
        (-1 : ZMod 5) ^ q * ((n + q).choose q : ZMod 5) * (Q.choose q : ZMod 5)) =
      (-1 : ZMod 5) ^ Q * (n.choose Q : ZMod 5) := by
    have h := congrArg (Int.cast (R := ZMod 5)) (vandermonde_alt_sum hQn)
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] using h
  rw [hvand]
  have hneg_ne : ∀ k : ℕ, (-1 : ZMod 5) ^ k ≠ 0 := fun k => by
    intro hk
    have hmul : ((-1 : ZMod 5) ^ k) * ((-1 : ZMod 5) ^ k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hk, zero_mul] at hmul
    exact (by decide : (0 : ZMod 5) ≠ 1) hmul
  rw [zmod5_mul_eq_zero, zmod5_mul_eq_zero]
  simp only [hneg_ne, false_or]
  rw [zmod5_mul_eq_zero ((-1 : ZMod 5) ^ Q)]
  simp only [hneg_ne, false_or]
  have hcS_iff : ((c : ZMod 5) * S = 0) ↔ c = 0 ∨ c = 4 := by
    dsimp only [S]
    have hIcc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases hcases with hc0 | hc1 | hc2 | hc3 | hc4
    · rw [hc0]; decide
    · rw [hc1]; decide
    · rw [hc2]; decide
    · rw [hc3]; decide
    · rw [hc4]; decide
  rw [hcS_iff, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ((hc0 | hc4) | hd)
    · right; exact five_dvd_choose_div_of_dvd hn (Nat.dvd_of_mod_eq_zero hc0)
    · left; exact hc4
    · right; exact hd
  · rintro (hc4 | hd)
    · left; right; exact hc4
    · right; exact hd

end OMA.P_oeis_a350407_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a350407_c3.main := by
  intro n r p hn hr hp hp3
  open OMA.S_oeis_a350407_c3 OMA.P_oeis_a350407_c3 in
  have h1 : 1 ≤ n * p ^ r := Nat.mul_pos hn (Nat.one_le_pow _ _ hp.pos)
  have h2 : 1 ≤ n * p ^ (r - 1) := Nat.mul_pos hn (Nat.one_le_pow _ _ hp.pos)
  rw [a_eq_aSum _ h1, a_eq_aSum _ h2]
  have hred := aSum_sub_modEq_nondiv hn hr hp hp3
  have hiff_nondiv :
      (aSum (n * p ^ r) ≡ aSum (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)]) ↔
        ((p : ℤ) ^ (2 * r)) ∣
          ∑ j ∈ (Finset.range (n * p ^ (r - 1) * p + 1)).filter (fun j => ¬ p ∣ j),
            (-1 : ℤ) ^ (n * p ^ (r - 1) * p - j) *
              ((n * p ^ (r - 1) * p - 1 + j).choose j : ℤ) *
              ((n * p ^ (r - 1) * p).choose (5 * j) : ℤ) := by
    rw [← Int.modEq_zero_iff_dvd]
    constructor
    · intro h
      have h0 : aSum (n * p ^ r) - aSum (n * p ^ (r - 1)) ≡ 0 [ZMOD (p : ℤ) ^ (2 * r)] := by
        simpa [sub_self] using h.sub_right (aSum (n * p ^ (r - 1)))
      exact hred.symm.trans h0
    · intro h
      have h0 : aSum (n * p ^ r) - aSum (n * p ^ (r - 1)) ≡ 0 [ZMOD (p : ℤ) ^ (2 * r)] :=
        hred.trans h
      have := h0.add_right (aSum (n * p ^ (r - 1)))
      simpa [sub_add_cancel, zero_add] using this
  rw [hiff_nondiv]
  by_cases hp5 : p = 5
  · subst hp5
    by_cases hr2 : 2 ≤ r
    · simp only [ne_eq, not_true_eq_false, false_or, hr2, true_or, iff_true]
      exact nondiv_five_ge_two hn hr2
    · have hr1 : r = 1 := by omega
      subst hr1
      simp only [ne_eq, not_true_eq_false, false_or, show ¬ (2 ≤ 1) by omega, Nat.sub_self,
        pow_zero, mul_one, mul_one]
      exact nondiv_five_one_iff hn
  · simp only [hp5, ne_eq, not_false_eq_true, true_or, iff_true]
    refine Finset.dvd_sum fun j hj => ?_
    have hnd : ¬ p ∣ j := (Finset.mem_filter.mp hj).2
    have hN1 : 1 ≤ n * p ^ (r - 1) := Nat.mul_pos hn (Nat.one_le_pow _ _ hp.pos)
    have hpr : p ^ r ∣ n * p ^ (r - 1) * p := by
      rw [mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]
      exact dvd_mul_left _ n
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    exact_mod_cast term_nondiv_dvd hN1 hp hp5 hpr hnd
