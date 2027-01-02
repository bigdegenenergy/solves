import OMAStatements.S_oeis_a002120_c2
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order


open scoped BigOperators
open OMA.S_oeis_a002120_c2 Finset PowerSeries

private theorem sum_shift (f : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range n, f (i + 1) = ∑ i ∈ Icc 1 n, f i := by
  refine sum_bij' (fun i _ => i + 1) (fun i _ => i - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
  · intro i hi; simp only [mem_Icc] at hi; exact mem_range.mpr (by omega)
  · intro i hi; omega
  · intro i hi; have := mem_Icc.mp hi; omega
  · intros; rfl

private theorem signed_prime {p : ℕ} (hp : p.Prime) (h : p ≠ 2) :
    (-1 : ℤ) ^ (p + 1) = 1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h
  rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
  norm_num

private theorem recurrence (a : ℕ → ℤ) (ha : IsA002120 a) (n : ℕ) (hn : 1 ≤ n) :
    a n = (-1 : ℤ) ^ (n + 1) * n * primeInd n +
      ∑ q ∈ range n, (-1 : ℤ) ^ (q + 1) * primeInd q * a (n - q) := by
  obtain ⟨h1, h2, hr⟩ := ha
  by_cases h : 2 < n
  · have hs : (∑ q ∈ range n, (-1 : ℤ) ^ (q + 1) * primeInd q * a (n - q)) =
        -a (n - 2) + ∑ q ∈ (range n).filter (fun q => q.Prime ∧ q ≠ 2), a (n - q) := by
      rw [sum_filter]
      calc
        _ = ∑ q ∈ range n,
            ((if q = 2 then -a (n - 2) else 0) +
              (if q.Prime ∧ q ≠ 2 then a (n - q) else 0)) := by
          apply sum_congr rfl
          intro q _
          by_cases hq : q = 2
          · subst q
            norm_num [primeInd, Nat.prime_two]
          · by_cases hp : q.Prime
            · simp [primeInd, hp, hq, signed_prime hp hq]
            · simp [primeInd, hp, hq]
        _ = _ := by rw [sum_add_distrib]; simp [h]
    rw [hs]
    have hh := hr n h
    by_cases hp : n.Prime <;> simp [primeInd, hp] at hh ⊢ <;> linarith
  · interval_cases n <;> norm_num [sum_range_succ, primeInd, h1, h2, Nat.prime_two]

private theorem recurrence_Icc (a : ℕ → ℤ) (ha : IsA002120 a) (n : ℕ) (hn : 1 ≤ n) :
    a n = (-1 : ℤ) ^ (n + 1) * n * primeInd n +
      ∑ k ∈ Icc 1 (n - 1), (-1 : ℤ) ^ (n - k + 1) * primeInd (n - k) * a k := by
  let f : ℕ → ℤ := fun q => (-1) ^ (q + 1) * primeInd q * a (n - q)
  have hf : ∑ q ∈ Icc 1 (n - 1), f q = ∑ q ∈ range n, f q := by
    apply sum_subset
    · intro q hq; have := mem_Icc.mp hq; exact mem_range.mpr (by omega)
    · intro q hq hqn
      have hq' := mem_range.mp hq
      simp only [mem_Icc, not_and_or] at hqn
      have : q = 0 := by omega
      simp [this, f, primeInd, Nat.not_prime_zero]
  calc
    a n = _ + ∑ q ∈ range n, f q := recurrence a ha n hn
    _ = _ := by
      rw [← hf]
      congr 1
      refine sum_bij' (fun q _ => n - q) (fun q _ => n - q) ?_ ?_ ?_ ?_ ?_
      · intro q hq; simp only [mem_Icc] at hq ⊢; omega
      · intro q hq; simp only [mem_Icc] at hq ⊢; omega
      · intro q hq; have := mem_Icc.mp hq; omega
      · intro q hq; have := mem_Icc.mp hq; omega
      · intro q hq; have := mem_Icc.mp hq
        simp only [f, show n - (n - q) = q by omega]

private noncomputable def P : PowerSeries ℚ := mk fun n => (primeInd n : ℚ)

private theorem tuple_coeff (k n : ℕ) : coeff n (P ^ k) = (primeTuples k n : ℚ) := by
  classical
  have hp : (∏ _ ∈ (univ : Finset (Fin k)), P) = P ^ k := by simp
  rw [← hp, coeff_prod]
  simp only [P, coeff_mk]
  unfold primeTuples
  have hc : (((Finset.Nat.antidiagonalTuple k n).filter
          (fun f => ∀ i, (f i).Prime)).card : ℚ) =
        ∑ f ∈ Finset.Nat.antidiagonalTuple k n, if ∀ i, (f i).Prime then 1 else 0 := by
    rw [← sum_filter]
    simp
  rw [hc]
  refine sum_bij' (fun l _ => (l : Fin k → ℕ))
    (fun f _ => Finsupp.equivFunOnFinite.symm f) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    exact Finset.Nat.mem_antidiagonalTuple.mpr (mem_finsuppAntidiag.mp hl).1
  · intro f hf
    exact mem_finsuppAntidiag.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mp hf, subset_univ _⟩
  · intro l hl
    exact Finsupp.equivFunOnFinite.symm_apply_apply l
  · intros
    rfl
  · intro l hl
    split_ifs with h
    · exact prod_eq_one fun i _ => by simp [primeInd, h i]
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [primeInd, hi])

private theorem coeff_X_deriv (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  cases n <;> simp [coeff_succ_X_mul, coeff_derivative, mul_comm]

private theorem oma_sign_mul (n q : ℕ) (h : q ≤ n) :
    (-1 : ℚ) ^ n * (-1) ^ (q + 1) = -((-1 : ℚ) ^ (n - q)) := by
  rw [← pow_add, show n + (q + 1) = (n - q) + 2 * q + 1 by omega, pow_add, pow_add, pow_mul] 
  norm_num

private theorem series_rec (a : ℕ → ℤ) (ha : IsA002120 a) :
    let B : PowerSeries ℚ := mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ n * (a n : ℚ)
    B = -(X * derivative ℚ P) + (-P) * B := by
  dsimp only
  ext n
  rw [map_add, map_neg, neg_mul, map_neg, coeff_X_deriv, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [P, coeff_mk, Nat.sub_self, if_pos, mul_zero, add_zero]
  by_cases hn : n = 0
  · subst n
    simp
  rw [if_neg hn]
  have hr := congrArg (Int.castRingHom ℚ) (recurrence a ha n (by omega))
  simp only [map_add, map_mul, map_pow, map_neg, map_one, map_sum] at hr
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hr
  rw [hr, mul_add, mul_sum]
  rw [show (-1 : ℚ) ^ n * ((-1) ^ (n + 1) * n * (primeInd n : ℚ)) =
      -(n * (primeInd n : ℚ)) by rw [← mul_assoc, ← mul_assoc, oma_sign_mul n n le_rfl]; simp]
  congr 1
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro q hq
  have hq' := mem_range.mp hq
  rw [if_neg (by omega)]
  linear_combination ((primeInd q : ℚ) * (a (n - q) : ℚ)) * oma_sign_mul n q (by omega)

private theorem expand_rec (B T C₀ : PowerSeries ℚ) (h : B = C₀ + T * B) (m : ℕ) :
    B = (∑ i ∈ range m, T ^ i * C₀) + T ^ m * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    linear_combination ih + T ^ m * h

set_option maxRecDepth 1024 in
private theorem closed_formula (a : ℕ → ℤ) (ha : IsA002120 a) (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = n * ∑ k ∈ Icc 1 n, (-1 : ℚ) ^ (n + k) * (primeTuples k n : ℚ) / k := by
  let B : PowerSeries ℚ := mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ n * (a n : ℚ)
  have hB : 1 ≤ B.order := one_le_order_iff_constCoeff_eq_zero.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply]
    dsimp only [B]
    rw [coeff_mk, if_pos rfl])
  have hP : ((-P).constantCoeff) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, map_neg, P, coeff_mk]
    simp [primeInd, Nat.not_prime_zero]
  have hz : coeff n ((-P) ^ n * B) = 0 := by
    apply coeff_of_lt_order
    apply lt_of_lt_of_le _ (le_order_mul _ _)
    exact lt_of_lt_of_le (ENat.natCast_lt_add_one_iff.mpr le_rfl)
      (add_le_add (le_order_pow_of_constantCoeff_eq_zero n hP) hB)
  have h := congrArg (coeff n) (expand_rec B (-P) (-(X * derivative ℚ P)) (series_rec a ha) n)
  simp only [map_add, map_sum, hz, add_zero, B, coeff_mk, if_neg (by omega : n ≠ 0)] at h
  have hterm (i : ℕ) :
      coeff n ((-P) ^ i * -(X * derivative ℚ P)) =
        (n : ℚ) * ((-1 : ℚ) ^ (i + 1) * (primeTuples (i + 1) n : ℚ) / (i + 1)) := by
    have he : C (((i + 1 : ℕ) : ℚ)) * ((-P) ^ i * -(X * derivative ℚ P)) =
        C ((-1 : ℚ) ^ (i + 1)) * (X * derivative ℚ (P ^ (i + 1))) := by
      rw [derivative_pow, Nat.add_sub_cancel, neg_pow P i]
      rw [show (C ((-1 : ℚ) ^ (i + 1)) : PowerSeries ℚ) = (-1) ^ i * (-1) by
        rw [map_pow, map_neg, map_one, pow_succ]]
      simp only [map_natCast]
      ring
    have hc := congrArg (coeff n) he
    simp only [coeff_C_mul, coeff_X_deriv, tuple_coeff, Nat.cast_add, Nat.cast_one] at hc
    rw [← mul_div_assoc]
    apply (eq_div_iff (by positivity : (i : ℚ) + 1 ≠ 0)).mpr
    linear_combination hc
  have hs : (-1 : ℚ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc
    (a n : ℚ) = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * (a n : ℚ)) := by rw [← mul_assoc, hs, one_mul]
    _ = _ := by
      rw [h]
      simp_rw [hterm]
      rw [← mul_sum, ← mul_assoc, mul_comm ((-1 : ℚ) ^ n), mul_assoc, mul_sum, ← sum_shift]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [← mul_div_assoc, ← mul_assoc, ← pow_add, Nat.cast_add, Nat.cast_one]

theorem OMA.solution : type_of% @OMA.S_oeis_a002120_c2.main := by
  intro a ha
  refine ⟨recurrence_Icc a ha, closed_formula a ha, ?_⟩
  have h1 := ha.1
  have h2 := ha.2.1
  have h3 := recurrence a ha 3 (by omega)
  have h4 := recurrence a ha 4 (by omega)
  have h5 := recurrence a ha 5 (by omega)
  have h6 := recurrence a ha 6 (by omega)
  have h7 := recurrence a ha 7 (by omega)
  have h8 := recurrence a ha 8 (by omega)
  have h9 := recurrence a ha 9 (by omega)
  have h10 := recurrence a ha 10 (by omega)
  have h11 := recurrence a ha 11 (by omega)
  have h12 := recurrence a ha 12 (by omega)
  norm_num [sum_range_succ, primeInd, h1, h2] at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  omega
