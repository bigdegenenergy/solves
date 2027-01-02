import OMAStatements.S_mo_366629_c3

open Filter MeasureTheory Set Topology intervalIntegral OMA.S_mo_366629_c3

namespace OMA.P_mo_366629_c3

/-!
Complete characterization of expansions of the Riemann-Liouville fractional
integral in terms of integer-order iterated integrals.
-/

private lemma cauchyKernel_eq_sum (x : ℝ → ℝ) (hx : Continuous x) (d : ℕ) (u : ℝ) :
    (∫ s in (0 : ℝ)..u, (u - s) ^ d * x s) =
      ∑ j ∈ Finset.range (d + 1),
        ((d.choose j : ℝ) * u ^ (d - j)) * ∫ s in (0 : ℝ)..u, (-s) ^ j * x s := by
  have hpoint : ∀ s : ℝ, (u - s) ^ d * x s =
      ∑ j ∈ Finset.range (d + 1),
        ((d.choose j : ℝ) * u ^ (d - j)) * ((-s) ^ j * x s) := by
    intro s
    have hpow : (u - s) ^ d = ((-s) + u) ^ d := by ring
    rw [hpow, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro j _
    exact (by fun_prop : Continuous fun s : ℝ =>
      ((d.choose j : ℝ) * u ^ (d - j)) * ((-s) ^ j * x s)).intervalIntegrable 0 u

private lemma choose_mul_sub_eq (d j : ℕ) (hj : j ≤ d) :
    (d + 1).choose j * (d + 1 - j) = (d + 1) * d.choose j := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this
    simp
  | succ d ih =>
    cases j with
    | zero => simp
    | succ j =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hj) with rfl | hlt
      · simp
      · have h1 := ih (j + 1) (by omega)
        have h2 := ih j (by omega)
        have h3 : (d + 1 + 1).choose (j + 1) = (d + 1).choose j + (d + 1).choose (j + 1) :=
          Nat.choose_succ_succ (d + 1) j
        have h4 : (d + 1).choose (j + 1) = d.choose j + d.choose (j + 1) :=
          Nat.choose_succ_succ d j
        have hsub1 : d + 1 + 1 - (j + 1) = d + 1 - j := by omega
        have hsub2 : d + 1 - j = (d + 1 - (j + 1)) + 1 := by omega
        rw [h3, hsub1, add_mul, h2, hsub2, mul_add, h1, mul_one, h4]
        ring

private lemma cauchyKernel_hasDerivAt (x : ℝ → ℝ) (hx : Continuous x) (d : ℕ) (u : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, (t - s) ^ (d + 1) * x s)
      (((d : ℝ) + 1) * ∫ s in (0 : ℝ)..u, (u - s) ^ d * x s) u := by
  have hfun : (fun t => ∫ s in (0 : ℝ)..t, (t - s) ^ (d + 1) * x s) =
      fun t => ∑ j ∈ Finset.range (d + 2),
        (((d + 1).choose j : ℝ) * t ^ (d + 1 - j)) *
          ∫ s in (0 : ℝ)..t, (-s) ^ j * x s := by
    funext t
    exact cauchyKernel_eq_sum x hx (d + 1) t
  rw [hfun]
  have hterm : ∀ j ∈ Finset.range (d + 2),
      HasDerivAt
        (fun t => (((d + 1).choose j : ℝ) * t ^ (d + 1 - j)) *
          ∫ s in (0 : ℝ)..t, (-s) ^ j * x s)
        ((((d + 1).choose j : ℝ) *
            (((d + 1 - j : ℕ) : ℝ) * u ^ (d + 1 - j - 1))) *
            (∫ s in (0 : ℝ)..u, (-s) ^ j * x s) +
          (((d + 1).choose j : ℝ) * u ^ (d + 1 - j)) * ((-u) ^ j * x u)) u := by
    intro j _
    have hg : HasDerivAt (fun t => ((d + 1).choose j : ℝ) * t ^ (d + 1 - j))
        (((d + 1).choose j : ℝ) * (((d + 1 - j : ℕ) : ℝ) * u ^ (d + 1 - j - 1))) u :=
      (hasDerivAt_pow (d + 1 - j) u).const_mul _
    have hc : Continuous (fun s : ℝ => (-s) ^ j * x s) := by fun_prop
    have hh : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, (-s) ^ j * x s)
        ((-u) ^ j * x u) u :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    exact hg.mul hh
  have hsum := HasDerivAt.fun_sum hterm
  have hderiv_eq :
      (∑ j ∈ Finset.range (d + 2),
        ((((d + 1).choose j : ℝ) *
            (((d + 1 - j : ℕ) : ℝ) * u ^ (d + 1 - j - 1))) *
            (∫ s in (0 : ℝ)..u, (-s) ^ j * x s) +
          (((d + 1).choose j : ℝ) * u ^ (d + 1 - j)) * ((-u) ^ j * x u))) =
      ((d : ℝ) + 1) * ∫ s in (0 : ℝ)..u, (u - s) ^ d * x s := by
    rw [Finset.sum_add_distrib]
    have hB : (∑ j ∈ Finset.range (d + 2),
        (((d + 1).choose j : ℝ) * u ^ (d + 1 - j)) * ((-u) ^ j * x u)) = 0 := by
      have h1 : (∑ j ∈ Finset.range (d + 2),
          (((d + 1).choose j : ℝ) * u ^ (d + 1 - j)) * ((-u) ^ j * x u)) =
          (∑ j ∈ Finset.range (d + 2),
            (-u) ^ j * u ^ (d + 1 - j) * ((d + 1).choose j : ℝ)) * x u := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1, ← add_pow (-u) u (d + 1), neg_add_cancel, zero_pow (Nat.succ_ne_zero d), zero_mul]
    rw [hB, add_zero, cauchyKernel_eq_sum x hx d u, Finset.mul_sum, Finset.sum_range_succ]
    have hlast : (((d + 1).choose (d + 1) : ℝ) *
        (((d + 1 - (d + 1) : ℕ) : ℝ) * u ^ (d + 1 - (d + 1) - 1))) *
        (∫ s in (0 : ℝ)..u, (-s) ^ (d + 1) * x s) = 0 := by
      simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : d + 1 - j - 1 = d - j := by omega
    have hch : (((d + 1).choose j : ℝ) * ((d + 1 - j : ℕ) : ℝ)) =
        ((d : ℝ) + 1) * (d.choose j : ℝ) := by
      have hnat := choose_mul_sub_eq d j hjd
      exact_mod_cast hnat
    rw [hsub]
    linear_combination (u ^ (d - j) * ∫ s in (0 : ℝ)..u, (-s) ^ j * x s) * hch
  rw [← hderiv_eq]
  exact hsum

private lemma cauchyKernel_continuous (x : ℝ → ℝ) (hx : Continuous x) (d : ℕ) :
    Continuous (fun t => ∫ s in (0 : ℝ)..t, (t - s) ^ d * x s) := by
  have hfun : (fun t => ∫ s in (0 : ℝ)..t, (t - s) ^ d * x s) =
      fun t => ∑ j ∈ Finset.range (d + 1),
        ((d.choose j : ℝ) * t ^ (d - j)) * ∫ s in (0 : ℝ)..t, (-s) ^ j * x s := by
    funext t
    exact cauchyKernel_eq_sum x hx d t
  rw [hfun]
  refine continuous_finsetSum _ fun j _ => ?_
  refine (by fun_prop : Continuous fun t : ℝ => (d.choose j : ℝ) * t ^ (d - j)).mul ?_
  have hc : Continuous (fun s : ℝ => (-s) ^ j * x s) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt

private lemma iter_succ_eq_cauchy (x : ℝ → ℝ) (hx : Continuous x) (d : ℕ) (t : ℝ) :
    iter x (d + 1) t = (1 / (d.factorial : ℝ)) * ∫ s in (0 : ℝ)..t, (t - s) ^ d * x s := by
  induction d generalizing t with
  | zero =>
    simp [iter]
  | succ d ih =>
    change (∫ u in (0 : ℝ)..t, iter x (d + 1) u) = _
    have heq : (fun u => iter x (d + 1) u) =
        fun u => (1 / (d.factorial : ℝ)) * ∫ s in (0 : ℝ)..u, (u - s) ^ d * x s := by
      funext u
      exact ih u
    rw [heq]
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
        HasDerivAt
          (fun w => (1 / ((d + 1).factorial : ℝ)) * ∫ s in (0 : ℝ)..w, (w - s) ^ (d + 1) * x s)
          ((1 / (d.factorial : ℝ)) * ∫ s in (0 : ℝ)..u, (u - s) ^ d * x s) u := by
      intro u _
      have hd := (cauchyKernel_hasDerivAt x hx d u).const_mul (1 / ((d + 1).factorial : ℝ))
      have hderiv_eq :
          (1 / ((d + 1).factorial : ℝ)) * (((d : ℝ) + 1) * ∫ s in (0 : ℝ)..u, (u - s) ^ d * x s) =
          (1 / (d.factorial : ℝ)) * ∫ s in (0 : ℝ)..u, (u - s) ^ d * x s := by
        have hfac : ((d + 1).factorial : ℝ) = ((d : ℝ) + 1) * (d.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hpos1 : ((d : ℝ) + 1) ≠ 0 := by positivity
        have hpos2 : (d.factorial : ℝ) ≠ 0 := by positivity
        rw [hfac]
        field_simp
      rw [← hderiv_eq]
      exact hd
    have hint : IntervalIntegrable
        (fun u => (1 / (d.factorial : ℝ)) * ∫ s in (0 : ℝ)..u, (u - s) ^ d * x s) volume 0 t :=
      ((cauchyKernel_continuous x hx d).const_mul _).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [intervalIntegral.integral_same] using hftc

private lemma iter_succ_eq_rlIntegral (x : ℝ → ℝ) (hx : Continuous x) (d : ℕ) (t : ℝ) :
    iter x (d + 1) t = rlIntegral ((d + 1 : ℕ) : ℝ) x t := by
  rw [iter_succ_eq_cauchy x hx d t, rlIntegral, Nat.cast_add, Nat.cast_one,
    Real.Gamma_nat_eq_factorial]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]

private lemma iter_const_one (t : ℝ) (k : ℕ) :
    iter (fun _ => (1 : ℝ)) k t = t ^ k / (k.factorial : ℝ) := by
  cases k with
  | zero => simp [iter]
  | succ d =>
    rw [iter_succ_eq_cauchy _ continuous_const d t]
    simp_rw [mul_one]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ d) t, sub_self, sub_zero,
      integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private lemma iter_sub_pow_succ (t : ℝ) (m k : ℕ) :
    iter (fun s => (t - s) ^ (m + 1)) k t =
      (t ^ k / (k.factorial : ℝ)) * t ^ (m + 1) *
        ((k : ℝ) / ((k : ℝ) + ((m + 1 : ℕ) : ℝ))) := by
  cases k with
  | zero =>
    simp [iter, zero_pow (Nat.succ_ne_zero m)]
  | succ d =>
    rw [iter_succ_eq_cauchy _ (by fun_prop) d t]
    have hmul : ∀ s : ℝ, (t - s) ^ d * (t - s) ^ (m + 1) = (t - s) ^ (d + (m + 1)) := by
      intro s
      rw [← pow_add]
    simp_rw [hmul]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (d + (m + 1))) t,
      sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
    have hden : ((d + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hexp : d + (m + 1) + 1 = (d + 1) + (m + 1) := by omega
    rw [hexp, pow_add]
    push_cast
    field_simp
    ring

private lemma rlIntegral_sub_pow (α t : ℝ) (hα : 0 < α) (ht : 0 < t) (m : ℕ) :
    rlIntegral α (fun s => (t - s) ^ m) t =
      t ^ α * t ^ m / (Real.Gamma α * (α + (m : ℝ))) := by
  rw [rlIntegral]
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (α - 1) * u ^ m) t,
    sub_self, sub_zero]
  have hcongr : EqOn (fun u : ℝ => u ^ (α - 1) * u ^ m)
      (fun u : ℝ => u ^ (α + (m : ℝ) - 1)) (uIcc 0 t) := by
    intro u hu
    dsimp only
    rw [uIcc_of_le ht.le] at hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · cases m with
      | zero => simp
      | succ m =>
        have hpos : α + ((m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          linarith
        rw [zero_pow (Nat.succ_ne_zero m), mul_zero, Real.zero_rpow hpos]
    · rw [← Real.rpow_natCast u m, ← Real.rpow_add hu0]
      congr 1
      ring
  rw [intervalIntegral.integral_congr hcongr]
  have hlt : (-1 : ℝ) < α + (m : ℝ) - 1 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  rw [integral_rpow (.inl hlt)]
  have hexp : α + (m : ℝ) - 1 + 1 = α + (m : ℝ) := by ring
  have hne : α + (m : ℝ) ≠ 0 := by positivity
  have hga : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [hexp, Real.zero_rpow hne, sub_zero, Real.rpow_add ht, Real.rpow_natCast]
  field_simp

private lemma prefix_power_sum_identity (b : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    (∑ k ∈ Finset.range (n + 1), b k * s ^ k) =
      (∑ k ∈ Finset.range (n + 1), b k) * s ^ n +
        ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1), b i) * (s ^ k - s ^ (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => b k * s ^ k) (n + 1), ih,
      Finset.sum_range_succ (fun k => b k) (n + 1),
      Finset.sum_range_succ (fun k => (∑ i ∈ Finset.range (k + 1), b i) * (s ^ k - s ^ (k + 1))) n]
    ring

private lemma prefix_power_sum_bound (b : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hS : ∀ n : ℕ, |∑ k ∈ Finset.range n, b k| ≤ M) (n : ℕ) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |∑ k ∈ Finset.range n, b k * s ^ k| ≤ M := by
  cases n with
  | zero => simpa using hM
  | succ n =>
    rw [prefix_power_sum_identity]
    have hpow_nonneg : ∀ k : ℕ, 0 ≤ s ^ k := fun k => pow_nonneg hs0 k
    have hdiff_nonneg : ∀ k : ℕ, 0 ≤ s ^ k - s ^ (k + 1) := fun k => by
      rw [pow_succ]
      nlinarith [hpow_nonneg k]
    calc
      |(∑ k ∈ Finset.range (n + 1), b k) * s ^ n +
          ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1), b i) * (s ^ k - s ^ (k + 1))|
          ≤ |(∑ k ∈ Finset.range (n + 1), b k) * s ^ n| +
            |∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1), b i) * (s ^ k - s ^ (k + 1))| :=
        abs_add_le _ _
      _ ≤ M * s ^ n +
            ∑ k ∈ Finset.range n, M * (s ^ k - s ^ (k + 1)) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_nonneg (hpow_nonneg n)]
          exact mul_le_mul_of_nonneg_right (hS (n + 1)) (hpow_nonneg n)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hdiff_nonneg k)]
          exact mul_le_mul_of_nonneg_right (hS (k + 1)) (hdiff_nonneg k)
      _ = M * (s ^ n + ∑ k ∈ Finset.range n, (s ^ k - s ^ (k + 1))) := by
        rw [← Finset.mul_sum]; ring
      _ = M := by
        rw [Finset.sum_range_sub' (fun k => s ^ k) n]
        ring

private lemma summable_power_of_bdd (b : ℕ → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (hb : ∀ k, |b k| ≤ B) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Summable (fun k : ℕ => b k * s ^ k) := by
  refine Summable.of_norm_bounded (g := fun k => B * s ^ k)
    ((summable_geometric_of_lt_one hs0 hs1).mul_left B) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0 k)]
  exact mul_le_mul_of_nonneg_right (hb k) (pow_nonneg hs0 k)

private lemma continuousOn_power_of_bdd (b : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k, |b k| ≤ B) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (fun s : ℝ => ∑' k : ℕ, b k * s ^ k) (Icc 0 r) := by
  refine continuousOn_tsum (u := fun k => B * r ^ k)
    (fun k => (by fun_prop : Continuous fun s : ℝ => b k * s ^ k).continuousOn)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left B) fun k s hs => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1 k)]
  exact mul_le_mul (hb k) (pow_le_pow_left₀ hs.1 hs.2 k) (pow_nonneg hs.1 k) hB

private lemma eq_zero_of_integral_mul_pow_eq_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1))
    (hmom : ∀ j : ℕ, (∫ s in (0 : ℝ)..1, g s * s ^ j) = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, g s = 0 := by
  have hpoly : ∀ q : Polynomial ℝ, (∫ s in (0 : ℝ)..1, g s * q.eval s) = 0 := by
    intro q
    rw [q.as_sum_range]
    have hpt : ∀ s : ℝ, g s * (∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.monomial j (q.coeff j)).eval s =
        ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * (g s * s ^ j) := by
      intro s
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_monomial]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, hmom j, mul_zero]
    · intro j _
      have hc : ContinuousOn (fun s : ℝ => q.coeff j * (g s * s ^ j)) (Icc 0 1) :=
        continuousOn_const.mul (hg.mul (continuous_pow j).continuousOn)
      rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hc
      exact hc.intervalIntegrable
  have hsq_nonpos : (∫ s in (0 : ℝ)..1, g s ^ 2) ≤ 0 := by
    have hM_exists : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, |g s| ≤ K := by
      obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove
      refine ⟨max K 0, le_max_right _ _, fun s hs => (hK ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
    obtain ⟨K, hK0, hK⟩ := hM_exists
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hδ : 0 < ε / (K + 1) := by positivity
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg (ε / (K + 1)) hδ
    have hint_g2 : IntervalIntegrable (fun s => g s ^ 2) volume 0 1 := by
      have hc : ContinuousOn (fun s => g s ^ 2) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]; exact hg.pow 2
      exact hc.intervalIntegrable
    have hint_gq : IntervalIntegrable (fun s => g s * q.eval s) volume 0 1 := by
      have hc : ContinuousOn (fun s => g s * q.eval s) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]; exact hg.mul q.continuous.continuousOn
      exact hc.intervalIntegrable
    have hrewrite : (∫ s in (0 : ℝ)..1, g s ^ 2) =
        ∫ s in (0 : ℝ)..1, g s * (g s - q.eval s) := by
      have h1 : (∫ s in (0 : ℝ)..1, g s * (g s - q.eval s)) =
          (∫ s in (0 : ℝ)..1, g s ^ 2) - ∫ s in (0 : ℝ)..1, g s * q.eval s := by
        rw [← intervalIntegral.integral_sub hint_g2 hint_gq]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      rw [h1, hpoly q, sub_zero]
    rw [hrewrite]
    have hbound : (∫ s in (0 : ℝ)..1, g s * (g s - q.eval s)) ≤
        ∫ _ in (0 : ℝ)..1, (K + 1) * (ε / (K + 1)) := by
      have hint_diff : IntervalIntegrable (fun s => g s * (g s - q.eval s)) volume 0 1 := by
        have hc : ContinuousOn (fun s => g s * (g s - q.eval s)) (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]; exact hg.mul (hg.sub q.continuous.continuousOn)
        exact hc.intervalIntegrable
      refine intervalIntegral.integral_mono_on zero_le_one hint_diff intervalIntegrable_const
        fun s hs => ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := hs
      have hdiff : |g s - q.eval s| < ε / (K + 1) := by
        rw [abs_sub_comm]
        exact hq s hs'
      calc
        g s * (g s - q.eval s) ≤ |g s * (g s - q.eval s)| := le_abs_self _
        _ = |g s| * |g s - q.eval s| := abs_mul _ _
        _ ≤ (K + 1) * (ε / (K + 1)) :=
          mul_le_mul (by linarith [hK s hs']) hdiff.le (abs_nonneg _) (by positivity)
    calc
      (∫ s in (0 : ℝ)..1, g s * (g s - q.eval s))
          ≤ ∫ _ in (0 : ℝ)..1, (K + 1) * (ε / (K + 1)) := hbound
      _ = (K + 1) * (ε / (K + 1)) := by simp
      _ = ε := by field_simp
  intro s hs
  by_contra hne
  have hpos : 0 < ∫ u in (0 : ℝ)..1, g u ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one (hg.pow 2)
      (fun u _ => sq_nonneg (g u)) ⟨s, hs, sq_pos_of_ne_zero hne⟩
  linarith

private lemma power_series_tail_bound (b : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k, |b k| ≤ B) (j : ℕ) (h0 : ∀ i < j, b i = 0)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    |∑' k : ℕ, b k * s ^ k| ≤ 2 * B * s ^ j := by
  have hs_lt : s < 1 := by linarith
  have hsum := summable_power_of_bdd b B hB hb hs0 hs_lt
  rw [← hsum.sum_add_tsum_nat_add j]
  have hzero : (∑ i ∈ Finset.range j, b i * s ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h0 i (Finset.mem_range.mp hi), zero_mul]
  rw [hzero, zero_add]
  have hshift : (fun k => b (k + j) * s ^ (k + j)) =
      fun k => s ^ j * (b (k + j) * s ^ k) := by
    funext k
    rw [pow_add]
    ring
  rw [hshift, tsum_mul_left, abs_mul, abs_of_nonneg (pow_nonneg hs0 j)]
  have hsum_tail : Summable (fun k : ℕ => b (k + j) * s ^ k) :=
    summable_power_of_bdd (fun k => b (k + j)) B hB (fun k => hb (k + j)) hs0 hs_lt
  have hgeom : Summable (fun k : ℕ => B * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
  have habs_le : |∑' k : ℕ, b (k + j) * s ^ k| ≤ ∑' k : ℕ, B * (1 / 2 : ℝ) ^ k := by
    calc
      |∑' k : ℕ, b (k + j) * s ^ k|
          = ‖∑' k : ℕ, b (k + j) * s ^ k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖b (k + j) * s ^ k‖ := norm_tsum_le_tsum_norm hsum_tail.norm
      _ ≤ ∑' k : ℕ, B * (1 / 2 : ℝ) ^ k := by
        refine hsum_tail.norm.tsum_le_tsum (fun k => ?_) hgeom
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0 k)]
        exact mul_le_mul (hb (k + j)) (pow_le_pow_left₀ hs0 hs1 k) (pow_nonneg hs0 k) hB
  have hgeom_val : (∑' k : ℕ, B * (1 / 2 : ℝ) ^ k) = 2 * B := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [hgeom_val] at habs_le
  calc
    s ^ j * |∑' k : ℕ, b (k + j) * s ^ k| ≤ s ^ j * (2 * B) :=
      mul_le_mul_of_nonneg_left habs_le (pow_nonneg hs0 j)
    _ = 2 * B * s ^ j := by ring

private lemma power_series_peel_coeff (b : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k, |b k| ≤ B) (j : ℕ) (h0 : ∀ i < j, b i = 0)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    |∑' k : ℕ, b k * s ^ k - b j * s ^ j| ≤ 2 * B * s ^ (j + 1) := by
  have hs_lt : s < 1 := by linarith
  have hsum := summable_power_of_bdd b B hB hb hs0 hs_lt
  rw [← hsum.sum_add_tsum_nat_add (j + 1)]
  rw [Finset.sum_range_succ]
  have hzero : (∑ i ∈ Finset.range j, b i * s ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h0 i (Finset.mem_range.mp hi), zero_mul]
  rw [hzero, zero_add, add_sub_cancel_left]
  let b' : ℕ → ℝ := fun k => if k < j + 1 then 0 else b k
  have hb' : ∀ k, |b' k| ≤ B := fun k => by
    dsimp [b']
    split_ifs
    · simpa using hB
    · exact hb k
  have h0' : ∀ i < j + 1, b' i = 0 := fun i hi => by
    dsimp [b']
    exact if_pos hi
  have hsum' := summable_power_of_bdd b' B hB hb' hs0 hs_lt
  have heq : (∑' k : ℕ, b (k + (j + 1)) * s ^ (k + (j + 1))) = ∑' k : ℕ, b' k * s ^ k := by
    rw [← hsum'.sum_add_tsum_nat_add (j + 1)]
    have hz' : (∑ i ∈ Finset.range (j + 1), b' i * s ^ i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [h0' i (Finset.mem_range.mp hi), zero_mul]
    rw [hz', zero_add]
    refine tsum_congr fun k => ?_
    dsimp [b']
    rw [if_neg (by omega)]
  rw [heq]
  exact power_series_tail_bound b' B hB hb' (j + 1) h0' s hs0 hs1

private lemma power_series_eq_zero_iff (d : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ k, |d k| ≤ B) (hval : ∀ s ∈ Ico (0 : ℝ) 1, (∑' k : ℕ, d k * s ^ k) = 0) :
    ∀ k : ℕ, d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h j ih =>
    have hle : |d j| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      let s := min (1 / 2 : ℝ) (ε / (2 * B + 1))
      have hs0 : 0 < s := by dsimp [s]; positivity
      have hs1 : s ≤ 1 / 2 := min_le_left _ _
      have hs_lt : s < 1 := by linarith
      have hpeel := power_series_peel_coeff d B hB hd j ih s hs0.le hs1
      rw [hval s ⟨hs0.le, hs_lt⟩, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (pow_nonneg hs0.le j), pow_succ] at hpeel
      have hdiv : |d j| ≤ 2 * B * s := by
        have hp : 0 < s ^ j := pow_pos hs0 j
        nlinarith
      have hsmall : s * (2 * B + 1) ≤ ε :=
        (le_div_iff₀ (by positivity : 0 < 2 * B + 1)).mp (min_le_right _ _)
      nlinarith
    exact abs_nonpos_iff.mp hle

private lemma power_series_eq_rpow_implies_nat (b : ℕ → ℝ) (B C α : ℝ)
    (hB : 0 ≤ B) (hb : ∀ k, |b k| ≤ B) (hC : 0 < C) (hα : 0 < α)
    (hval : ∀ s ∈ Ico (0 : ℝ) 1, (∑' k : ℕ, b k * s ^ k) = C * s ^ α) :
    ∃ m : ℕ, 0 < m ∧ α = (m : ℝ) ∧ ∀ k : ℕ, b k = if k = m then C else 0 := by
  have hzero_lt : ∀ j : ℕ, (j : ℝ) < α → b j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hjα
      have hprev : ∀ i < j, b i = 0 := fun i hi =>
        ih i hi ((Nat.cast_lt.mpr hi).trans hjα)
      have hdiff_pos : 0 < α - (j : ℝ) := sub_pos.mpr hjα
      have hbound : ∀ s ∈ Ioc (0 : ℝ) (1 / 2),
          |b j| ≤ C * s ^ (α - (j : ℝ)) + 2 * B * s := by
        intro s hs
        have hpeel := power_series_peel_coeff b B hB hb j hprev s hs.1.le hs.2
        have hlt1 : s < 1 := by linarith [hs.2]
        rw [hval s ⟨hs.1.le, hlt1⟩] at hpeel
        have htri : |b j| * s ^ j ≤ C * s ^ α + 2 * B * s ^ (j + 1) := by
          have h1 : |b j * s ^ j| ≤ |C * s ^ α| + |C * s ^ α - b j * s ^ j| := by
            have h2 := abs_add_le (C * s ^ α) (b j * s ^ j - C * s ^ α)
            rw [add_sub_cancel, abs_sub_comm] at h2
            exact h2
          rw [abs_mul, abs_of_nonneg (pow_nonneg hs.1.le j),
            abs_of_pos (mul_pos hC (Real.rpow_pos_of_pos hs.1 α))] at h1
          linarith
        have hp : 0 < s ^ j := pow_pos hs.1 j
        have hrpow : s ^ α = s ^ (α - (j : ℝ)) * s ^ j := by
          rw [← Real.rpow_natCast s j, ← Real.rpow_add hs.1]
          congr 1
          ring
        rw [hrpow, pow_succ] at htri
        nlinarith
      have htend : Tendsto (fun s : ℝ => C * s ^ (α - (j : ℝ)) + 2 * B * s)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => s ^ (α - (j : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Tendsto (fun s : ℝ => s ^ (α - (j : ℝ)))
              (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (α - (j : ℝ)))) :=
            (Real.continuous_rpow_const hdiff_pos.le).continuousAt.tendsto
          rw [Real.zero_rpow hdiff_pos.ne'] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using (h1.const_mul C).add (h2.const_mul (2 * B))
      have hle : |b j| ≤ 0 := by
        refine ge_of_tendsto htend ?_
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
        exact hbound s hs
      exact abs_nonpos_iff.mp hle
  let m := Nat.floor α
  have hm_le : (m : ℝ) ≤ α := Nat.floor_le hα.le
  have hm_lt : α < (m : ℝ) + 1 := Nat.lt_floor_add_one α
  have hm_eq : α = (m : ℝ) := by
    by_contra hne
    have hstrict : (m : ℝ) < α := lt_of_le_of_ne hm_le (Ne.symm hne)
    have hzero_all : ∀ i < m + 1, b i = 0 := fun i hi => by
      have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hi
      exact hzero_lt i (him.trans_lt hstrict)
    have hgap : 0 < ((m + 1 : ℕ) : ℝ) - α := by push_cast; linarith
    have hbound : ∀ s ∈ Ioc (0 : ℝ) (1 / 2),
        C ≤ 2 * B * s ^ (((m + 1 : ℕ) : ℝ) - α) := by
      intro s hs
      have htail := power_series_tail_bound b B hB hb (m + 1) hzero_all s hs.1.le hs.2
      have hlt1 : s < 1 := by linarith [hs.2]
      rw [hval s ⟨hs.1.le, hlt1⟩,
        abs_of_pos (mul_pos hC (Real.rpow_pos_of_pos hs.1 α))] at htail
      have hrpow : s ^ (m + 1) = s ^ (((m + 1 : ℕ) : ℝ) - α) * s ^ α := by
        rw [← Real.rpow_natCast s (m + 1), ← Real.rpow_add hs.1]
        congr 1
        ring
      rw [hrpow] at htail
      have hp : 0 < s ^ α := Real.rpow_pos_of_pos hs.1 α
      nlinarith
    have htend : Tendsto (fun s : ℝ => 2 * B * s ^ (((m + 1 : ℕ) : ℝ) - α))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s ^ (((m + 1 : ℕ) : ℝ) - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun s : ℝ => s ^ (((m + 1 : ℕ) : ℝ) - α))
            (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - α))) :=
          (Real.continuous_rpow_const hgap.le).continuousAt.tendsto
        rw [Real.zero_rpow hgap.ne'] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      simpa using h1.const_mul (2 * B)
    have hCle : C ≤ 0 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      exact hbound s hs
    linarith
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, Nat.cast_zero] at hm_eq
    linarith
  refine ⟨m, hm_pos, hm_eq, ?_⟩
  let d : ℕ → ℝ := fun k => b k - if k = m then C else 0
  have hd_bdd : ∀ k, |d k| ≤ B + C := fun k => by
    dsimp [d]
    split_ifs
    · exact (abs_sub _ _).trans (add_le_add (hb k) (le_of_eq (abs_of_pos hC)))
    · simpa using (hb k).trans (by linarith)
  have hd_val : ∀ s ∈ Ico (0 : ℝ) 1, (∑' k : ℕ, d k * s ^ k) = 0 := by
    intro s hs
    have hsum_b := summable_power_of_bdd b B hB hb hs.1 hs.2
    have hsum_delta : Summable (fun k : ℕ => (if k = m then C else 0) * s ^ k) :=
      summable_of_ne_finset_zero (s := {m}) fun k hk => by
        have hkm : k ≠ m := fun h => hk (by simp [h])
        simp [hkm]
    have htsum_delta : (∑' k : ℕ, (if k = m then C else 0) * s ^ k) = C * s ^ m := by
      rw [tsum_eq_single m]
      · simp
      · intro k hk; simp [hk]
    have hsub : (fun k : ℕ => d k * s ^ k) =
        fun k : ℕ => b k * s ^ k - (if k = m then C else 0) * s ^ k := by
      funext k; dsimp [d]; ring
    rw [hsub, hsum_b.tsum_sub hsum_delta, hval s hs, htsum_delta, hm_eq, Real.rpow_natCast,
      sub_self]
  have hd_zero := power_series_eq_zero_iff d (B + C) (by positivity) hd_bdd hd_val
  intro k
  exact sub_eq_zero.mp (hd_zero k)

private lemma backward_poly {α t : ℝ} (hα : 0 < α) (ht : 0 < t) {c : ℕ → ℝ}
    (H : ∀ p : Polynomial ℝ,
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, c k * iter (fun s => p.eval s) k t)
        atTop (nhds (rlIntegral α (fun s => p.eval s) t))) :
    ∃ m : ℕ, 0 < m ∧ α = (m : ℝ) ∧ ∀ k : ℕ, c k = if k = m then 1 else 0 := by
  let b : ℕ → ℝ := fun k => c k * (t ^ k / (k.factorial : ℝ))
  let C : ℝ := t ^ α / Real.Gamma (α + 1)
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hGamma1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.ne'
  have hC_pos : 0 < C := by
    dsimp [C]
    rw [hGamma1]
    positivity
  have hS_tend : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, b k) atTop (nhds C) := by
    have H0 := H 1
    have heval : (fun s : ℝ => (1 : Polynomial ℝ).eval s) = fun _ => (1 : ℝ) := by
      funext s; simp
    rw [heval] at H0
    have hrl : rlIntegral α (fun _ => (1 : ℝ)) t = C := by
      have h0 := rlIntegral_sub_pow α t hα ht 0
      simp only [pow_zero, Nat.cast_zero, add_zero, mul_one] at h0
      rw [h0]
      dsimp [C]
      rw [hGamma1]
      ring
    rw [hrl] at H0
    refine H0.congr fun n => Finset.sum_congr rfl fun k _ => ?_
    rw [iter_const_one]
  obtain ⟨M0, hM0⟩ := hS_tend.abs.bddAbove_range
  let M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hS_bdd : ∀ n : ℕ, |∑ k ∈ Finset.range n, b k| ≤ M := fun n =>
    (hM0 ⟨n, rfl⟩).trans (le_max_left _ _)
  have hb_bdd : ∀ k : ℕ, |b k| ≤ 2 * M := fun k => by
    have h1 : b k = (∑ i ∈ Finset.range (k + 1), b i) - ∑ i ∈ Finset.range k, b i := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [h1]
    calc
      |(∑ i ∈ Finset.range (k + 1), b i) - ∑ i ∈ Finset.range k, b i|
          ≤ |∑ i ∈ Finset.range (k + 1), b i| + |∑ i ∈ Finset.range k, b i| := abs_sub _ _
      _ ≤ M + M := add_le_add (hS_bdd (k + 1)) (hS_bdd k)
      _ = 2 * M := by ring
  let P : ℝ → ℝ := fun s => ∑' k : ℕ, b k * s ^ k
  have hae_ne_one : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  have hP_bdd : ∀ s ∈ Ico (0 : ℝ) 1, |P s| ≤ M := fun s hs => by
    have hsum := summable_power_of_bdd b (2 * M) (by positivity) hb_bdd hs.1 hs.2
    exact le_of_tendsto hsum.hasSum.tendsto_sum_nat.abs
      (Eventually.of_forall fun n => prefix_power_sum_bound b M hM hS_bdd n s hs.1 hs.2.le)
  have hP_integrable : ∀ k : ℕ, IntervalIntegrable (fun s => P s * s ^ k) volume 0 1 := by
    intro k
    refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const ?_ ?_
    · have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable
          (fun s : ℝ => (∑ i ∈ Finset.range n, b i * s ^ i) * s ^ k)
          (volume.restrict (uIoc 0 1)) := fun n =>
        (by fun_prop : Continuous fun s : ℝ =>
          (∑ i ∈ Finset.range n, b i * s ^ i) * s ^ k).aestronglyMeasurable
      refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_n ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_ne_one]
        with s hs hs_ne
      rw [uIoc_of_le zero_le_one] at hs
      have hsum := summable_power_of_bdd b (2 * M) (by positivity) hb_bdd hs.1.le
        (lt_of_le_of_ne hs.2 hs_ne)
      exact hsum.hasSum.tendsto_sum_nat.mul_const (s ^ k)
    · filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_ne_one]
        with s hs hs_ne
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le k)]
      calc
        |P s| * s ^ k ≤ M * 1 :=
          mul_le_mul (hP_bdd s ⟨hs.1.le, lt_of_le_of_ne hs.2 hs_ne⟩)
            (pow_le_one₀ hs.1.le hs.2) (pow_nonneg hs.1.le k) hM
        _ = M := mul_one M
  have hC_integrable : ∀ k : ℕ, IntervalIntegrable (fun s => (C * s ^ α) * s ^ k) volume 0 1 := by
    intro k
    have hc : Continuous (fun s : ℝ => (C * s ^ α) * s ^ k) :=
      (continuous_const.mul (Real.continuous_rpow_const hα.le)).mul (continuous_pow k)
    exact hc.intervalIntegrable 0 1
  have hmom_P : ∀ j : ℕ, (∫ s in (0 : ℝ)..1, (P s - C * s ^ α) * s ^ j) = 0 := by
    intro j
    let p : Polynomial ℝ := (Polynomial.C t - Polynomial.X) ^ (j + 1)
    have hp_eval : (fun s : ℝ => p.eval s) = fun s => (t - s) ^ (j + 1) := by
      funext s
      simp [p]
    have Hj := H p
    rw [hp_eval, rlIntegral_sub_pow α t hα ht (j + 1)] at Hj
    have Hj_scaled := Hj.const_mul (t ^ (j + 1))⁻¹
    have hlim_rhs : (t ^ (j + 1))⁻¹ *
        (t ^ α * t ^ (j + 1) / (Real.Gamma α * (α + ((j + 1 : ℕ) : ℝ)))) =
        C - ((j : ℝ) + 1) * (C / (α + ((j : ℝ) + 1))) := by
      dsimp [C]
      rw [hGamma1]
      have ht_ne : t ^ (j + 1) ≠ 0 := pow_ne_zero _ ht.ne'
      have hden : α + ((j : ℝ) + 1) ≠ 0 := by positivity
      have hga : Real.Gamma α ≠ 0 := hGamma_pos.ne'
      push_cast
      field_simp
      ring
    rw [hlim_rhs] at Hj_scaled
    have hsum_eq : ∀ n : ℕ,
        (t ^ (j + 1))⁻¹ *
            (∑ k ∈ Finset.range n, c k * iter (fun s => (t - s) ^ (j + 1)) k t) =
          (∑ k ∈ Finset.range n, b k) -
            ((j : ℝ) + 1) * ∫ s in (0 : ℝ)..1, (∑ k ∈ Finset.range n, b k * s ^ k) * s ^ j := by
      intro n
      have hint_sum : (∫ s in (0 : ℝ)..1, (∑ k ∈ Finset.range n, b k * s ^ k) * s ^ j) =
          ∑ k ∈ Finset.range n, b k / ((k : ℝ) + ((j : ℝ) + 1)) := by
        have h1 : (fun s : ℝ => (∑ k ∈ Finset.range n, b k * s ^ k) * s ^ j) =
            fun s : ℝ => ∑ k ∈ Finset.range n, b k * s ^ (k + j) := by
          funext s
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add]; ring
        rw [h1, intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
            zero_pow (Nat.succ_ne_zero _), sub_zero]
          push_cast
          ring
        · intro k _
          exact (by fun_prop : Continuous fun s : ℝ => b k * s ^ (k + j)).intervalIntegrable 0 1
      rw [hint_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iter_sub_pow_succ t j k]
      dsimp [b]
      have ht_ne : t ^ (j + 1) ≠ 0 := pow_ne_zero _ ht.ne'
      have hden : (k : ℝ) + ((j : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hLHS_tend : Tendsto
        (fun n : ℕ => (∑ k ∈ Finset.range n, b k) -
          ((j : ℝ) + 1) * ∫ s in (0 : ℝ)..1, (∑ k ∈ Finset.range n, b k * s ^ k) * s ^ j)
        atTop (nhds (C - ((j : ℝ) + 1) * (C / (α + ((j : ℝ) + 1))))) :=
      Hj_scaled.congr hsum_eq
    have hDCT : Tendsto
        (fun n : ℕ => ∫ s in (0 : ℝ)..1, (∑ k ∈ Finset.range n, b k * s ^ k) * s ^ j)
        atTop (nhds (∫ s in (0 : ℝ)..1, P s * s ^ j)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
        intervalIntegrable_const ?_
      · exact Eventually.of_forall fun n =>
          (by fun_prop : Continuous fun s : ℝ =>
            (∑ k ∈ Finset.range n, b k * s ^ k) * s ^ j).aestronglyMeasurable
      · refine Eventually.of_forall fun n => Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le j)]
        calc
          |∑ k ∈ Finset.range n, b k * s ^ k| * s ^ j
              ≤ M * 1 := mul_le_mul (prefix_power_sum_bound b M hM hS_bdd n s hs.1.le hs.2)
                (pow_le_one₀ hs.1.le hs.2) (pow_nonneg hs.1.le j) hM
          _ = M := mul_one M
      · filter_upwards [hae_ne_one] with s hs_ne hs
        rw [uIoc_of_le zero_le_one] at hs
        have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs_ne
        have hsum := summable_power_of_bdd b (2 * M) (by positivity) hb_bdd hs.1.le hs_lt
        exact hsum.hasSum.tendsto_sum_nat.mul_const (s ^ j)
    have hRHS_tend : Tendsto
        (fun n : ℕ => (∑ k ∈ Finset.range n, b k) -
          ((j : ℝ) + 1) * ∫ s in (0 : ℝ)..1, (∑ k ∈ Finset.range n, b k * s ^ k) * s ^ j)
        atTop (nhds (C - ((j : ℝ) + 1) * ∫ s in (0 : ℝ)..1, P s * s ^ j)) :=
      hS_tend.sub (hDCT.const_mul _)
    have heq_lim := tendsto_nhds_unique hLHS_tend hRHS_tend
    have hP_int : (∫ s in (0 : ℝ)..1, P s * s ^ j) = C / (α + ((j : ℝ) + 1)) := by
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have h1 : ((j : ℝ) + 1) * (∫ s in (0 : ℝ)..1, P s * s ^ j) =
          ((j : ℝ) + 1) * (C / (α + ((j : ℝ) + 1))) := by linarith
      exact mul_left_cancel₀ hj1 h1
    have hC_int : (∫ s in (0 : ℝ)..1, (C * s ^ α) * s ^ j) = C / (α + ((j : ℝ) + 1)) := by
      have hcongr : EqOn (fun s : ℝ => (C * s ^ α) * s ^ j)
          (fun s : ℝ => C * s ^ (α + (j : ℝ))) (uIcc 0 1) := by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · dsimp only
          rw [Real.zero_rpow hα.ne', Real.zero_rpow (by positivity : α + (j : ℝ) ≠ 0)]
          ring
        · dsimp only
          rw [mul_assoc, ← Real.rpow_natCast s j, ← Real.rpow_add hs0]
      have hlt : (-1 : ℝ) < α + (j : ℝ) := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_rpow (.inl hlt)]
      rw [Real.one_rpow, Real.zero_rpow (by positivity : α + (j : ℝ) + 1 ≠ 0), sub_zero]
      ring
    have hsub_eq : (fun s : ℝ => (P s - C * s ^ α) * s ^ j) =
        fun s : ℝ => P s * s ^ j - (C * s ^ α) * s ^ j := by
      funext s; ring
    rw [hsub_eq, intervalIntegral.integral_sub (hP_integrable j) (hC_integrable j), hP_int, hC_int,
      sub_self]
  let g : ℝ → ℝ := fun s => if s < 1 then (1 - s) * (P s - C * s ^ α) else 0
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · have hzero : g 1 = 0 := by simp [g]
      rw [ContinuousWithinAt, hzero]
      have hbound : ∀ u ∈ Icc (0 : ℝ) 1, ‖g u‖ ≤ (1 - u) * (M + C) := by
        intro u hu
        rw [Real.norm_eq_abs]
        dsimp [g]
        split_ifs with hu1
        · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have hCu : |C * u ^ α| ≤ C := by
            rw [abs_of_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hu.1 α))]
            exact mul_le_of_le_one_right hC_pos.le (Real.rpow_le_one hu.1 hu1.le hα.le)
          exact (abs_sub _ _).trans (add_le_add (hP_bdd u ⟨hu.1, hu1⟩) hCu)
        · simp only [abs_zero]
          have : 0 ≤ 1 - u := by linarith [hu.2]
          positivity
      have htend : Tendsto (fun u : ℝ => (1 - u) * (M + C)) (𝓝[Icc 0 1] 1) (𝓝 0) := by
        have hc : Continuous (fun u : ℝ => (1 - u) * (M + C)) := by fun_prop
        have h1 : Tendsto (fun u : ℝ => (1 - u) * (M + C)) (𝓝 (1 : ℝ)) (𝓝 ((1 - 1) * (M + C))) :=
          hc.continuousAt.tendsto
        rw [sub_self, zero_mul] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) htend
    · let r := (s + 1) / 2
      have hr0 : 0 ≤ r := by dsimp [r]; linarith [hs.1]
      have hr1 : r < 1 := by dsimp [r]; linarith
      have hsr : s < r := by dsimp [r]; linarith
      have hP_cont := continuousOn_power_of_bdd b (2 * M) (by positivity) hb_bdd hr0 hr1
      have hF_cont : ContinuousOn (fun u : ℝ => (1 - u) * (P u - C * u ^ α)) (Icc 0 r) :=
        (continuous_const.sub continuous_id).continuousOn.mul
          (hP_cont.sub (continuous_const.mul (Real.continuous_rpow_const hα.le)).continuousOn)
      have hF_at : ContinuousWithinAt (fun u : ℝ => (1 - u) * (P u - C * u ^ α)) (Icc 0 r) s :=
        hF_cont s ⟨hs.1, hsr.le⟩
      have hmem : Icc (0 : ℝ) r ∈ 𝓝[Icc (0 : ℝ) 1] s := by
        refine mem_nhdsWithin.mpr ⟨Iio r, isOpen_Iio, hsr, fun u hu => ⟨hu.2.1, hu.1.le⟩⟩
      have hF_at' : ContinuousWithinAt (fun u : ℝ => (1 - u) * (P u - C * u ^ α)) (Icc 0 1) s :=
        hF_at.mono_of_mem_nhdsWithin hmem
      refine hF_at'.congr_of_eventuallyEq ?_ (by simp [g, hs_lt])
      filter_upwards [hmem] with u hu
      simp [g, lt_of_le_of_lt hu.2 hr1]
  have hg_mom : ∀ j : ℕ, (∫ s in (0 : ℝ)..1, g s * s ^ j) = 0 := by
    intro j
    have hae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 →
        g s * s ^ j = (P s - C * s ^ α) * s ^ j - (P s - C * s ^ α) * s ^ (j + 1) := by
      filter_upwards [hae_ne_one] with s hs_ne hs
      rw [uIoc_of_le zero_le_one] at hs
      have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs_ne
      simp only [g, if_pos hs_lt, pow_succ]
      ring
    rw [intervalIntegral.integral_congr_ae hae]
    have hint_k : ∀ k : ℕ, IntervalIntegrable (fun s => (P s - C * s ^ α) * s ^ k) volume 0 1 := by
      intro k
      have heq : (fun s : ℝ => (P s - C * s ^ α) * s ^ k) =
          fun s : ℝ => P s * s ^ k - (C * s ^ α) * s ^ k := by
        funext s; ring
      rw [heq]
      exact (hP_integrable k).sub (hC_integrable k)
    rw [intervalIntegral.integral_sub (hint_k j) (hint_k (j + 1)), hmom_P j, hmom_P (j + 1),
      sub_self]
  have hg_zero := eq_zero_of_integral_mul_pow_eq_zero hg_cont hg_mom
  have hP_eq : ∀ s ∈ Ico (0 : ℝ) 1, (∑' k : ℕ, b k * s ^ k) = C * s ^ α := by
    intro s hs
    have hgs := hg_zero s ⟨hs.1, hs.2.le⟩
    simp only [g, if_pos hs.2] at hgs
    have h1s : 1 - s ≠ 0 := by linarith [hs.2]
    have hsub : P s - C * s ^ α = 0 := (mul_eq_zero.mp hgs).resolve_left h1s
    exact sub_eq_zero.mp hsub
  obtain ⟨m, hm_pos, hm_eq, hb_eq⟩ :=
    power_series_eq_rpow_implies_nat b (2 * M) C α (by positivity) hb_bdd hC_pos hα hP_eq
  refine ⟨m, hm_pos, hm_eq, fun k => ?_⟩
  have hbk := hb_eq k
  dsimp [b, C] at hbk
  rw [hm_eq, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hbk
  have hpos : (t ^ k / (k.factorial : ℝ)) ≠ 0 := by positivity
  by_cases hkm : k = m
  · subst hkm
    rw [if_pos rfl] at hbk ⊢
    exact mul_right_cancel₀ hpos (by rw [one_mul]; exact hbk)
  · rw [if_neg hkm] at hbk ⊢
    exact (mul_eq_zero.mp hbk).resolve_right hpos

private lemma forward_continuous {α t : ℝ} {c : ℕ → ℝ}
    (hm : ∃ m : ℕ, 0 < m ∧ α = (m : ℝ) ∧ ∀ k : ℕ, c k = if k = m then 1 else 0) :
    ∀ x : ℝ → ℝ, Continuous x →
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, c k * iter x k t)
        atTop (nhds (rlIntegral α x t)) := by
  obtain ⟨m, hm_pos, rfl, hc⟩ := hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  intro x hx
  rw [← iter_succ_eq_rlIntegral x hx d t]
  refine tendsto_atTop_of_eventually_const (i₀ := d + 2) fun n hn => ?_
  have hmem : d + 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (d + 1)]
  · rw [hc (d + 1), if_pos rfl, one_mul]
  · intro k _ hk
    rw [hc k, if_neg hk, zero_mul]
  · intro hnot
    exact absurd hmem hnot

end OMA.P_mo_366629_c3

open OMA.P_mo_366629_c3 OMA.S_mo_366629_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_366629_c3.main := by
  intro α hα t ht c
  refine ⟨⟨fun hcont => backward_poly hα ht fun p => hcont _ p.continuous,
      forward_continuous⟩,
    ⟨backward_poly hα ht, fun hm p => forward_continuous hm _ p.continuous⟩⟩
