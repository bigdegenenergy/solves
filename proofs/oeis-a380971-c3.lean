import OMAStatements.S_oeis_a380971_c3

open Polynomial OMA.S_oeis_a380971_c3

namespace OMA.P_oeis_a380971_c3

@[simp] lemma wzero : wt 0 = 0 := by decide
lemma wodd (n : ℕ) : wt (2*n+1) = wt n+1 := by
  unfold wt
  rw [Nat.add_comm, Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl one_ne_zero)]
  simp [Nat.add_comm]
lemma weven (n : ℕ) : wt (2*n) = wt n := by
  cases n with
  | zero => simp
  | succ n => simp [wt, Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < n+1)]
@[simp] lemma Bzero (n : ℕ) : B n 0 = 1 := by rw [B.eq_def]; simp
lemma Bodd (n j : ℕ) (hj : j ≠ 0) : B (2*n+1) j = B n j + B n (j-1) := by
  have hd : (2*n+1)/2 = n := by omega
  have hm : (2*n+1)%2 = 1 := by omega
  rw [B.eq_def]
  simp [hj, hd, hm]
lemma Beven (n j : ℕ) (hn : n ≠ 0) (hj : j ≠ 0) :
    B (2*n) j = ((wt n : ℤ) - j + 1) * (B n j + B n (j-1)) := by
  have hd : (2*n)/2 = n := by omega
  have hm : (2*n)%2 = 0 := by omega
  rw [B.eq_def]
  simp [hj, hn, hd, hm]
lemma Bbound (n j : ℕ) (h : wt n < j) : B n j = 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [B.eq_def]
      simp [show j ≠ 0 by omega]
    · have hd : n/2 < n := by omega
      have hj : j ≠ 0 := by omega
      by_cases he : n % 2 = 0
      · have hr : n = 2*(n/2) := by omega
        conv_lhs => rw [hr, Beven _ _ (by omega) hj]
        have hw : wt n = wt (n/2) := by conv_lhs => rw [hr, weven]
        rw [hw] at h
        by_cases hh : j-1 = wt (n/2)
        · have hh' : j = wt (n/2)+1 := by omega
          rw [hh', Nat.cast_add, Nat.cast_one]
          ring
        · rw [ih _ hd _ h, ih _ hd _ (by omega)]
          ring
      · have hr : n = 2*(n/2)+1 := by omega
        conv_lhs => rw [hr, Bodd _ _ hj]
        have hw : wt n = wt (n/2)+1 := by conv_lhs => rw [hr, wodd]
        rw [hw] at h
        rw [ih _ hd _ (by omega), ih _ hd _ (by omega), add_zero]

noncomputable def D (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (wt n+1), monomial i (B n (wt n-i))

lemma Dc (n i : ℕ) : (D n).coeff i = if i ≤ wt n then B n (wt n-i) else 0 := by
  rw [D, finsetSum_coeff]
  by_cases hi : i ≤ wt n
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro a ha hn
      simp [coeff_monomial, hn]
    · simp [Finset.mem_range, Nat.lt_succ_iff, hi]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro a ha
    have hh := Finset.mem_range.mp ha
    simp [coeff_monomial, show a ≠ i by omega]

lemma Dzero : D 0 = 1 := by simp [D]
lemma Dodd (n : ℕ) : D (2*n+1) = (X+1) * D n := by
  ext i
  cases i with
  | zero =>
    rw [add_mul, coeff_add, coeff_X_mul_zero, one_mul, Dc, Dc, wodd]
    simp [Bodd n (wt n+1) (by omega), Bbound n (wt n+1) (by omega)]
  | succ i =>
    rw [add_mul, coeff_add, coeff_X_mul, one_mul, Dc, Dc, Dc, wodd]
    by_cases h : i < wt n
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), Bodd _ _ (by omega)]
      rw [show wt n+1-(i+1) = wt n-i by omega,
        show wt n-i-1 = wt n-(i+1) by omega, add_comm]
    · by_cases he : i = wt n
      · subst i
        simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

noncomputable def E (p : ℤ[X]) : ℤ[X] := X * derivative p

lemma Ec (p : ℤ[X]) (i : ℕ) : (E p).coeff i = p.coeff i * i := by
  cases i <;> simp [E, coeff_derivative, Nat.cast_succ]

lemma Deven (n : ℕ) (hn : n ≠ 0) :
    D (2*n) = D n + E (D n) + derivative (D n) - monomial (wt n) (wt n : ℤ) := by
  ext i
  rw [coeff_sub, coeff_add, coeff_add, Ec, coeff_derivative, Dc, Dc, Dc, weven,
    coeff_monomial]
  by_cases h : i < wt n
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega),
      Beven _ _ hn (by omega), Nat.cast_sub (by omega)]
    rw [show wt n-i-1 = wt n-(i+1) by omega]
    ring
  · by_cases he : i = wt n
    · subst i
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring

noncomputable def P (n : ℕ) : ℤ[X] := C ((-1 : ℤ)^wt n) * (X * (D n).comp (-X-1))

lemma Pzero : P 0 = X := by simp [P, Dzero]
lemma Podd (n : ℕ) : P (2*n+1) = X * P n := by
  simp only [P, wodd, Dodd, mul_comp, add_comp, X_comp, one_comp, pow_succ, map_mul,
    map_neg, map_one]
  ring
lemma Peven (n : ℕ) (hn : n ≠ 0) :
    P (2*n) = E (P n) - (wt n : ℤ[X]) * X * (X+1)^wt n := by
  rw [P, weven, Deven n hn]
  simp only [P, E, sub_comp, add_comp, mul_comp, X_comp, monomial_comp,
    derivative_mul, derivative_comp, derivative_sub, derivative_neg, derivative_X,
    derivative_one, derivative_C, zero_mul, zero_add, one_mul, sub_zero,
    ← C_eq_natCast, ← mul_pow]
  have hh : (-1 : ℤ[X]) * (-X-1) = X+1 := by ring
  rw [show C ((-1 : ℤ)^wt n) = (-1 : ℤ[X])^wt n by simp]
  have hs : (-1 : ℤ[X])^wt n * (-X-1)^wt n = (X+1)^wt n := by rw [← mul_pow, hh]
  linear_combination -(C (wt n : ℤ) * X) * hs

lemma coeff_mono_sum (p : ℤ[X]) (w : ℕ)
    (hp : ∀ i, i ∉ Finset.Icc 1 w → p.coeff i = 0) :
    p = ∑ i ∈ Finset.Icc 1 w, monomial i (p.coeff i) := by
  ext i
  rw [finsetSum_coeff]
  by_cases hi : i ∈ Finset.Icc 1 w
  · rw [Finset.sum_eq_single i]
    · simp
    · intro a ha hn
      simp [coeff_monomial, hn]
    · simp [hi]
  · rw [hp i hi]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    simp [coeff_monomial, show a ≠ i from fun h => hi (h ▸ ha)]

lemma E_mono (i : ℕ) (a : ℤ) : E (monomial i a) = monomial i (a*i) := by
  ext j
  by_cases h : i = j <;> simp [Ec, coeff_monomial, h]
lemma E_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    E (∑ i ∈ s, f i) = ∑ i ∈ s, E (f i) := by simp [E, derivative_sum, Finset.mul_sum]
lemma E_pow (i : ℕ) : E (X^(i+1) : ℤ[X]) = ((i : ℤ[X])+1) * X^(i+1) := by
  rw [E, derivative_X_pow_succ, map_add, map_one, C_eq_natCast, pow_succ]
  ring

lemma E_sub (p q : ℤ[X]) : E (p-q) = E p-E q := by simp [E, derivative_sub, mul_sub]

lemma Rzero : R 0 = 0 := by rw [R.eq_def]; simp
lemma Rodd (n : ℕ) : R (2*n+1) = X * R n := by
  have hd : (2*n+1)/2 = n := by omega
  have hm : (2*n+1)%2 = 1 := by omega
  rw [R.eq_def]
  simp [hd, hm]
lemma Reven (n : ℕ) (hn : n ≠ 0) : R (2*n) =
    (wt n : ℤ[X]) * X * ((X+1)^wt n-X^wt n) +
      ∑ i ∈ Finset.Icc 1 (wt n), monomial i ((R n).coeff i * i) := by
  have hd : (2*n)/2 = n := by omega
  have hm : (2*n)%2 = 0 := by omega
  rw [R.eq_def]
  simp only [hd, hm, Nat.reduceEqDiff, if_false, mul_eq_zero, OfNat.ofNat_ne_zero,
    hn, or_self, dite_false, ← C_eq_natCast, C_mul_X_pow_eq_monomial, ← C_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_right_comm, ← C_mul,
    mul_comm (i : ℤ)]

lemma Rprop (n : ℕ) : (∀ i, i ∉ Finset.Icc 1 (wt n) → (R n).coeff i = 0) ∧
    P n = X^(wt n+1)-R n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [Rzero, Pzero]
    · have hd : n/2 < n := by omega
      obtain ⟨hs, hp⟩ := ih _ hd
      by_cases he : n%2 = 0
      · have hr : n = 2*(n/2) := by omega
        have hn' : n/2 ≠ 0 := by omega
        generalize hz : n/2 = k at *
        subst n
        rw [weven, Peven k hn', hp, Reven k hn']
        constructor
        · intro i hi
          rw [coeff_add, finsetSum_coeff]
          have hsum : (∑ x ∈ Finset.Icc 1 (wt k),
              (monomial x ((R k).coeff x * x)).coeff i) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            simp [coeff_monomial, show x ≠ i from fun h => hi (h ▸ hx)]
          rw [hsum, add_zero, ← C_eq_natCast, mul_assoc, coeff_C_mul]
          cases i with
          | zero => simp
          | succ i =>
            rw [coeff_X_mul, coeff_sub, coeff_X_add_one_pow, coeff_X_pow]
            have hi' : wt k ≤ i := by simpa using hi
            rcases eq_or_lt_of_le hi' with hh | hh
            · subst i; simp
            · simp [Nat.choose_eq_zero_of_lt hh, Nat.ne_of_gt hh]
        · have hs' : E (R k) = ∑ i ∈ Finset.Icc 1 (wt k),
                monomial i ((R k).coeff i * i) := by
            conv_lhs => rw [coeff_mono_sum (R k) (wt k) hs, E_sum]
            simp only [E_mono]
          rw [E_sub, E_pow, ← hs', pow_succ (X : ℤ[X]) (wt k)]
          ring
      · have hr : n = 2*(n/2)+1 := by omega
        generalize hz : n/2 = k at *
        subst n
        rw [wodd, Podd, hp, Rodd]
        constructor
        · intro i hi
          cases i with
          | zero => simp
          | succ i =>
            rw [coeff_X_mul]
            apply hs
            simp only [Finset.mem_Icc, not_and_or] at hi ⊢
            omega
        · rw [pow_succ (X : ℤ[X]) (wt k+1)]
          ring

def ones (w : ℕ) := 2^w-1

lemma ones_succ (w : ℕ) : ones (w+1) = 2*ones w+1 := by
  have h : 0 < 2^w := by positivity
  unfold ones
  rw [pow_succ]
  omega
lemma ones_prop (w : ℕ) : wt (ones w) = w ∧ P (ones w) = X^(w+1) := by
  induction w with
  | zero => simp [ones, Pzero]
  | succ w ih => simp [ones_succ, wodd, Podd, ih.1, ih.2, pow_succ (X : ℤ[X]) (w+1), mul_comm X]

lemma scaled_w (m n : ℕ) : wt (2^m*n) = wt n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, weven, ih]

lemma scale_diff (m a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hw : wt a = wt b) :
    P (2^m*a) - P (2^m*b) = E^[m] (P a-P b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, mul_assoc, Peven _ (by positivity), Peven _ (by positivity),
      scaled_w, scaled_w, hw, sub_sub_sub_cancel_right, Function.iterate_succ_apply', ← ih]
    simp [E, derivative_sub, mul_sub]

lemma iter_mono (m i : ℕ) (a : ℤ) :
    E^[m] (monomial i a) = monomial i (a * (i : ℤ)^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, E_mono, pow_succ, mul_assoc]

lemma iter_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℤ[X]) :
    E^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, E^[m] (f i) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, E_sum]

lemma Peval (n : ℕ) : (P n).eval (-1) = (-1 : ℤ)^(wt n+1) * b n := by
  simp [P, eval_comp, b, ← coeff_zero_eq_eval_zero, Dc, pow_succ, mul_assoc]

lemma sign_sq (w : ℕ) : (-1 : ℤ)^w * (-1)^w = 1 := by rw [← mul_pow]; simp

lemma corrected (m k : ℕ) :
    b (2^m*(2*k+1)) = b (2^m*ones (wt (2*k+1))) +
      ∑ i ∈ Finset.Icc 1 (wt k), (i+1 : ℤ)^m * T k i * (-1 : ℤ)^(wt k-i) := by
  let a := 2*k+1
  let c := ones (wt a)
  have hc : c ≠ 0 := by dsimp [c, a]; rw [wodd, ones_succ]; omega
  have hw : wt c = wt a := (ones_prop _).1
  have hd : P a - P c = ∑ i ∈ Finset.Icc 1 (wt k), monomial (i+1) (-(R k).coeff i) := by
    change P (2*k+1) - P c = _
    rw [Podd, (Rprop k).2, (ones_prop (wt a)).2]
    change X * (X^(wt k+1)-R k) - X^(wt (2*k+1)+1) = _
    have hpoly : X * (X^(wt k+1)-R k) - X^(wt (2*k+1)+1) = -(X*R k) := by
      rw [wodd, pow_succ (X : ℤ[X]) (wt k+1)]
      ring
    rw [hpoly]
    conv_lhs => rw [coeff_mono_sum (R k) (wt k) (Rprop k).1]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [X_mul_monomial]
    simp [← C_mul_X_pow_eq_monomial]
  have he := congrArg (fun p : ℤ[X] => p.eval (-1)) (scale_diff m a c (by dsimp [a]; omega) hc hw.symm)
  change (P (2^m*a) - P (2^m*c)).eval (-1) = _ at he
  rw [hd, iter_sum, eval_sub, Peval, Peval, scaled_w, scaled_w, hw] at he
  simp only [eval_finsetSum, iter_mono, eval_monomial, Nat.cast_add, Nat.cast_one] at he
  have he' := congrArg (fun z : ℤ => (-1 : ℤ)^(wt a+1)*z) he
  rw [← mul_sub, ← mul_assoc, sign_sq, one_mul, Finset.mul_sum] at he'
  change b (2^m*a) = b (2^m*c) + _
  rw [add_comm]
  apply eq_add_of_sub_eq
  rw [he']
  apply Finset.sum_congr rfl
  intro i hi
  have hh : wt k = wt k-i+i := by have := (Finset.mem_Icc.mp hi).2; omega
  change (-1 : ℤ)^(wt (2*k+1)+1) * _ = _
  rw [wodd, pow_succ (-1 : ℤ) (wt k+1), pow_succ (-1 : ℤ) (wt k),
    pow_succ (-1 : ℤ) i]
  conv_lhs => rw [hh, pow_add]
  unfold T
  linear_combination ((i+1 : ℤ)^m * (R k).coeff i * (-1 : ℤ)^(wt k-i)) * sign_sq i

end OMA.P_oeis_a380971_c3

open OMA.P_oeis_a380971_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a380971_c3.main := by
  refine ⟨?_, corrected⟩
  intro h
  have hz := h 1 0
  have hw : wt 0 = 0 := wzero
  rw [hw] at hz
  have he : Finset.Icc 1 0 = ∅ := by decide
  rw [he, Finset.sum_empty] at hz
  have hw1 : wt 1 = 1 := by decide
  have hz1 : B 0 1 = 0 := by rw [B.eq_def]; simp
  change b 2 = b 0 + 0 at hz
  have h2 : B 2 1 = 2 := by
    change B (2*1) 1 = 2
    rw [Beven _ _ (by decide) (by decide), hw1]
    change (1-1+1) * (B (2*0+1) 1 + B 1 0) = (2 : ℤ)
    rw [Bodd _ _ (by decide), hz1]
    simp
  simpa [b, weven 1, hw1, h2] using hz
