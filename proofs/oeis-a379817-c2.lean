import OMAStatements.S_oeis_a379817_c2

open OMA.S_oeis_a379817_c2 Finset

namespace OMA

private theorem signed_zero {n j : ℕ} (h : n < j) : signed n j = 0 := by
  induction n generalizing j with
  | zero => simp [signed, Nat.ne_of_gt h]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [signed, ih (by omega : n < j), ih (by omega : n < j+1), mul_zero, sub_zero]

private theorem signed_diag (n : ℕ) : signed n n = 1 := by
  induction n with
  | zero => simp [signed]
  | succ n ih => rw [signed, ih, signed_zero (Nat.lt_succ_self n), mul_zero, sub_zero]

private def M (k : ℕ) (x : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (k+1), signed k j * x j

private def U (k : ℕ) (x : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (k+1), signed (k+1) (j+1) * x j

private theorem M_zero (x : ℕ → ℚ) : M 0 x = x 0 := by simp [M, signed]
private theorem U_zero (x : ℕ → ℚ) : U 0 x = x 0 := by simp [U, signed_diag]

private theorem M_head (k : ℕ) (x : ℕ → ℚ) :
    M (k+1) x = signed (k+1) 0 * x 0 + U k (shift x) := by
  rw [M, sum_range_succ']
  exact add_comm _ _

private theorem U_succ (k : ℕ) (x : ℕ → ℚ) :
    U (k+1) x = M (k+1) x - (k+2 : ℚ) * U k x := by
  unfold U M
  conv_lhs =>
    rw [show (∑ j ∈ range (k+1+1), signed (k+1+1) (j+1) * x j) =
      ∑ j ∈ range (k+1+1), (signed (k+1) j - (↑k+1+1 : ℚ) * signed (k+1) (j+1)) * x j by
        exact sum_congr rfl fun j _ => by rw [signed]; push_cast; rfl]
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [show ∑ j ∈ range (k+1+1), signed (k+1) (j+1) * x j =
      ∑ j ∈ range (k+1), signed (k+1) (j+1) * x j by
    rw [sum_range_succ, signed_zero (by omega : k+1 < k+1+1), zero_mul, add_zero]]
  ring

private theorem M_succ (k : ℕ) (x : ℕ → ℚ) :
    M (k+1) x = M k (shift x) - (k+1 : ℚ) * M k x := by
  rw [M_head]
  unfold U
  conv_lhs =>
    simp only [signed, Nat.cast_add, Nat.cast_one, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  have hs : signed k 0 * x 0 + ∑ j ∈ range (k+1), signed k (j+1) * shift x j = M k x := by
    rw [add_comm]
    change (∑ j ∈ range (k+1), signed k (j+1) * x (j+1)) + signed k 0 * x 0 = _
    rw [← sum_range_succ' (fun j => signed k j * x j), sum_range_succ,
      signed_zero (Nat.lt_succ_self k), zero_mul, add_zero]
    rfl
  change -(↑k + 1) * (signed k 0 * x 0) +
    (M k (shift x) - (↑k + 1) * ∑ j ∈ range (k+1), signed k (j+1) * shift x j) = _
  linear_combination -(↑k + 1) * hs

private theorem U_add (k : ℕ) (x y : ℕ → ℚ) :
    U k (fun j => x j + y j) = U k x + U k y := by
  simp only [U, mul_add, sum_add_distrib]

private theorem odd_add (m : ℕ) (x y : ℕ → ℚ) :
    oddStream (fun j => x j + y j) m = oddStream x m + oddStream y m := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    change x (m+1) + y (m+1) + oddStream (fun j => x j + y j) m +
      oddStream (fun j => shift x j + shift y j) m =
      (x (m+1) + oddStream x m + oddStream (shift x) m) +
      (y (m+1) + oddStream y m + oddStream (shift y) m)
    rw [ih, ih]
    ring

private theorem shift_odd (x : ℕ → ℚ) :
    shift (oddStream x) = fun j => oddStream (fun i => x i + shift x i) j + shift x j := by
  funext j
  rw [odd_add]
  change x (j+1) + oddStream x j + oddStream (shift x) j =
    oddStream x j + oddStream (shift x) j + x (j+1)
  ring

private theorem U_odd (k : ℕ) (x : ℕ → ℚ) :
    U k (oddStream x) = (k+1 : ℚ) * M k x := by
  induction k generalizing x with
  | zero => simp [U_zero, M_zero, oddStream, appendOne]
  | succ k ih =>
    rw [U_succ, M_head, shift_odd, U_add]
    have h : U k (oddStream (fun i => x i + shift x i)) =
        U k (oddStream x) + U k (oddStream (shift x)) := by
      simp only [U, odd_add, mul_add, sum_add_distrib]
    rw [h, ih, ih]
    rw [show oddStream x 0 = x 0 from rfl]
    have hm := M_head k x
    have hs := M_succ k x
    push_cast
    linear_combination -hm - (k+1 : ℚ) * hs

private theorem M_odd_succ (k : ℕ) (x : ℕ → ℚ) :
    M (k+1) (oddStream x) = (k+2 : ℚ) * (M (k+1) x + (k+1 : ℚ) * M k x) := by
  rw [M_head, shift_odd, U_add]
  have h : U k (oddStream (fun i => x i + shift x i)) =
      U k (oddStream x) + U k (oddStream (shift x)) := by
    simp only [U, odd_add, mul_add, sum_add_distrib]
  rw [h, U_odd, U_odd]
  change signed (k+1) 0 * x 0 + _ = _
  rw [show M (k+1) x = signed (k+1) 0 * x 0 + U k (shift x) from M_head k x]
  have hs := M_succ k x
  rw [M_head] at hs
  rw [show M k (shift x) = signed (k+1) 0 * x 0 + U k (shift x) + (k+1 : ℚ) * M k x by linarith]
  ring

private def scale (k : ℕ) : ℚ :=
  (k.factorial : ℚ) * ((k+1).factorial : ℚ)

private theorem scale_ne (k : ℕ) : scale k ≠ 0 := by
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
    (by exact_mod_cast Nat.factorial_ne_zero (k+1))

private theorem scale_succ (k : ℕ) :
    scale (k+1) = (k+1 : ℚ) * (k+2 : ℚ) * scale k := by
  simp only [scale, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private def D (k : ℕ) (x : ℕ → ℚ) : ℚ := M k x / scale k

private theorem D_zero (x : ℕ → ℚ) : D 0 x = x 0 := by
  norm_num [D, M_zero, scale]

private theorem D_shift (k : ℕ) (x : ℕ → ℚ) :
    D k (shift x) = (k+1 : ℚ) * (D k x + (k+2 : ℚ) * D (k+1) x) := by
  have h : M k (shift x) = M (k+1) x + (k+1 : ℚ) * M k x := by
    linarith [M_succ k x]
  change M k (shift x) / scale k = _
  rw [h]
  simp only [D, scale_succ]
  field_simp (disch := first | exact scale_ne _ | positivity)
  <;> ring

private theorem D_odd (k : ℕ) (x : ℕ → ℚ) :
    D (k+1) (oddStream x) = D k x + (k+2 : ℚ) * D (k+1) x := by
  simp only [D, M_odd_succ, scale_succ]
  field_simp (disch := first | exact scale_ne _ | positivity)
  <;> ring

private theorem D_odd_zero (x : ℕ → ℚ) : D 0 (oddStream x) = D 0 x := by
  rw [D_zero, D_zero]
  rfl

private theorem D_const (k : ℕ) : D (k+1) (fun _ => 1) = 0 := by
  unfold D
  suffices M (k+1) (fun _ => 1) = 0 by rw [this, zero_div]
  induction k with
  | zero => simp [M_succ, M_zero, shift]
  | succ k ih =>
    rw [M_succ]
    change M (k+1) (fun _ => 1) - _ * M (k+1) (fun _ => 1) = _
    rw [ih]
    ring

private theorem powers_bit (bit : Bool) (n : ℕ) :
    powers (Nat.bit bit n) = if bit then oddStream (powers n) else shift (powers n) := by
  unfold powers
  rw [Nat.binaryRec_eq bit n (Or.inl rfl)]

private theorem wt_bit (bit : Bool) (n : ℕ) :
    wt (Nat.bit bit n) = if bit then wt n + 1 else wt n := by
  unfold wt
  rw [Nat.binaryRec_eq bit n (Or.inl rfl)]

private theorem c_bit (bit : Bool) (n : ℕ) :
    c (Nat.bit bit n) = if bit then oddRow (wt n) (c n)
      else fun j => (wt n + 1 - (j : ℚ)) * oddRow (wt n) (c n) j := by
  unfold c
  rw [Nat.binaryRec_eq bit n]
  left
  funext j
  rcases j with _ | _ | j <;> norm_num [oddRow, wt]

private theorem powers_mul (k n : ℕ) : b (2^k * n) = powers n k := by
  have h (k n m : ℕ) : powers (2^k * n) m = powers n (m+k) := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [show 2^(k+1) * n = Nat.bit false (2^k*n) by simp [Nat.bit, pow_succ]; ring,
        powers_bit]
      simpa [shift, Nat.add_assoc, Nat.add_comm 1 k] using ih (m+1)
  simpa [b] using h k n 0

private def ones (n : ℕ) : ℕ := 2^n-1

private theorem ones_succ (n : ℕ) : ones (n+1) = Nat.bit true (ones n) := by
  have h : 0 < 2^n := by positivity
  simp [ones, Nat.bit, pow_succ]
  omega

private theorem D_ones (n k : ℕ) :
    D k (powers (ones n)) = (Nat.stirlingSecond (n+1) (k+1) : ℚ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [ones, powers, D_zero, Nat.stirlingSecond_self]
    | succ k =>
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : 0+1 < k+1+1)]
      simpa [ones, powers] using D_const k
  | succ n ih =>
    rw [ones_succ, powers_bit]
    change D k (oddStream (powers (ones n))) = _
    cases k with
    | zero => rw [D_odd_zero, ih, Nat.stirlingSecond_one_right, Nat.stirlingSecond_one_right]
    | succ k =>
      rw [D_odd, ih, ih, Nat.stirlingSecond_succ_succ (n+1) (k+1)]
      push_cast
      ring

private theorem cast_gap {w j : ℕ} (h : j ≤ w) :
    (w : ℚ) + 1 - j = ((w-j : ℕ) : ℚ) + 1 := by rw [Nat.cast_sub h]; ring

private theorem D_bits (n : ℕ) :
    (∀ k, wt n < k → D k (powers n) = 0) ∧
    (∀ j, c n j = if j ≤ wt n then D (wt n-j) (powers n) else 0) := by
  induction n using Nat.binaryRec with
  | zero =>
    constructor
    · intro k hk
      cases k with
      | zero => exact (Nat.not_lt_zero _ hk).elim
      | succ k => exact D_const k
    · intro j
      cases j <;> simp [wt, c, powers, D_zero]
  | bit bit n ih =>
    have ⟨hz, hr⟩ := ih
    cases bit
    · simp only [wt_bit, powers_bit, c_bit, Bool.false_eq_true, if_false]
      constructor
      · intro k hk
        rw [D_shift, hz k hk, hz (k+1) (by omega)]
        ring
      · intro j
        cases j with
        | zero =>
          simp only [Nat.zero_le, if_true, Nat.sub_zero, oddRow, Nat.cast_zero, sub_zero]
          rw [hr 0, if_pos (Nat.zero_le _), Nat.sub_zero, D_shift, hz (wt n+1) (by omega)]
          ring
        | succ j =>
          rw [oddRow, hr (j+1), hr j]
          by_cases h : j+1 ≤ wt n
          · have e : wt n-j = (wt n-(j+1))+1 := by omega
            have hj : j ≤ wt n := by omega
            simp only [if_pos h, if_pos hj]
            rw [cast_gap h, cast_gap hj, e, D_shift]
            push_cast
            ring
          · rw [if_neg h]
            by_cases h' : j ≤ wt n
            · have e : wt n = j := by omega
              simp [e]
            · simp [h', show ¬ j < wt n by omega]
    · simp only [wt_bit, powers_bit, c_bit, Bool.true_eq, if_true]
      constructor
      · intro k hk
        cases k with
        | zero => omega
        | succ k =>
          rw [D_odd, hz k (by omega), hz (k+1) (by omega)]
          ring
      · intro j
        cases j with
        | zero =>
          simp only [Nat.zero_le, if_true, Nat.sub_zero, oddRow]
          rw [hr 0, if_pos (Nat.zero_le _), Nat.sub_zero, D_odd, hz (wt n+1) (by omega)]
          ring
        | succ j =>
          rw [oddRow, hr (j+1), hr j]
          by_cases h : j+1 ≤ wt n
          · have e : wt n+1-(j+1) = (wt n-(j+1))+1 := by omega
            have e' : wt n-j = (wt n-(j+1))+1 := by omega
            rw [if_pos h, if_pos (by omega : j ≤ wt n), if_pos (by omega : j+1 ≤ wt n+1),
              cast_gap (by omega : j ≤ wt n), e, e', D_odd]
            push_cast
            ring
          · rw [if_neg h]
            by_cases h' : j ≤ wt n
            · have e : wt n = j := by omega
              simp [e, D_odd_zero]
            · simp [h', show ¬ j+1 ≤ wt n+1 by omega]

private def coeff (k j : ℕ) : ℚ := -signed (k+1) (j+1)

private def factor (k : ℕ) : ℚ := ((k+1).factorial : ℚ)^2

private theorem factor_ne (k : ℕ) : factor k ≠ 0 := by
  exact pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (k+1))

private theorem f_eq (n k : ℕ) : f coeff n k = factor k * D k (powers n) := by
  have hbit : 2*n+1 = Nat.bit true n := by simp [Nat.bit]
  unfold f
  simp only [powers_mul, hbit, powers_bit, Bool.true_eq, if_true]
  have hu (x : ℕ → ℚ) : x k - ∑ j ∈ range k, x j * coeff k j = U k x := by
    rw [U, sum_range_succ, signed_diag]
    simp only [coeff, mul_neg, sum_neg_distrib, sub_neg_eq_add, one_mul, mul_comm]
    ring
  rw [hu, U_odd]
  have hs : factor k = (k+1 : ℚ) * scale k := by
    rw [factor, scale, Nat.factorial_succ k, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hs, D]
  field_simp [scale_ne]

private theorem f_ones (n k : ℕ) :
    f coeff (ones n) k = factor k * (Nat.stirlingSecond (n+1) (k+1) : ℚ) := by
  rw [f_eq, D_ones]

private theorem f_diag (k : ℕ) : f coeff (ones k) k = factor k := by
  rw [f_ones, Nat.stirlingSecond_self, Nat.cast_one, mul_one]

private theorem f_tri {i k : ℕ} (h : i < k) : f coeff (ones i) k = 0 := by
  rw [f_ones, Nat.stirlingSecond_eq_zero_of_lt (by omega : i+1 < k+1), Nat.cast_zero, mul_zero]

private def V (i j : ℕ) : ℚ := b (2^j * ones (i+1))

private theorem pivot (i k : ℕ) :
    V i k - ∑ j ∈ range k, V i j * coeff k j = f coeff (ones i) k := by
  simp only [V, f, ones_succ, Nat.bit]
  rfl

private theorem row_kernel (k : ℕ) (a : ℕ → ℚ)
    (h : ∀ i < k, ∑ j ∈ range k, V i j * a j = 0) :
    ∀ j < k, a j = 0 := by
  induction k generalizing a with
  | zero => intro j hj; omega
  | succ k ih =>
    let a' j := a j + coeff k j * a k
    have hs (i : ℕ) : (∑ j ∈ range (k+1), V i j * a j) =
        (∑ j ∈ range k, V i j * a' j) + f coeff (ones i) k * a k := by
      rw [sum_range_succ, ← pivot]
      simp only [a', mul_add, sum_add_distrib, sub_mul, ← mul_assoc, ← sum_mul]
      ring
    have hz := ih a' (fun i hi => by
      have hh := h i (by omega)
      rw [hs, f_tri hi, zero_mul, add_zero] at hh
      exact hh)
    have hh := h k (Nat.lt_succ_self k)
    rw [hs, f_diag, sum_eq_zero (fun j hj => by rw [hz j (mem_range.mp hj), mul_zero]), zero_add] at hh
    have hk := (mul_eq_zero.mp hh).resolve_left (factor_ne k)
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · exact hk
    · simpa [a', hk] using hz j hj'

private theorem coeff_row (k : ℕ) : systemRow k (coeff k) := by
  intro i hi
  exact sub_eq_zero.mp ((pivot i k).trans (f_tri hi))

private theorem coeff_unique (k : ℕ) (r : ℕ → ℚ) (h : systemRow k r) :
    ∀ j < k, r j = coeff k j := by
  have hz := row_kernel k (fun j => r j - coeff k j) (fun i hi => by
    have hr : V i k = ∑ j ∈ range k, V i j * r j := h i hi
    have hc : V i k = ∑ j ∈ range k, V i j * coeff k j := coeff_row k i hi
    simp only [mul_sub, sum_sub_distrib, ← hr, ← hc, sub_self])
  exact fun j hj => sub_eq_zero.mp (hz j hj)

private theorem T_eq (n k : ℕ) : T coeff n k = D k (powers n) := by
  change f coeff n k / f coeff (ones k) k = _
  rw [f_eq, f_diag]
  field_simp [factor_ne]

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a379817_c2.main := by
  refine ⟨coeff, fun k => ⟨coeff_row k, fun r => coeff_unique k r, fun _ _ => rfl⟩,
    f_diag, fun n k _ => (T_eq (ones n) k).trans (D_ones n k), ?_⟩
  intro n k h
  rw [T_eq]
  have hh := (D_bits n).2 (wt n-k)
  rw [if_pos (by omega : wt n-k ≤ wt n), show wt n-(wt n-k) = k by omega] at hh
  exact hh.symm
