import OMAStatements.S_mo_492531_c3

/-!
Proof of sharp asymptotics for prefix sums of coefficients of `(1 + x + ... + x^(p - 1))^a`.

Source: https://mathoverflow.net/questions/492531

This proof establishes `OMA.S_mo_492531_c3.main`, strengthening the logarithmic bounds of
`mo-492531-c2` to sharp asymptotics across all scaling regimes:
1. Exact boundary identities (`b = 0`, `b >= a * (p - 1)`, and `p = 1`) and palindrome symmetry.
2. Strict monotonicity and bijectivity of the tilted mean `tiltedMean p : (0, infty) -> (0, p - 1)`.
3. Elementary Fourier inversion on circles `|z| = x` (for `x < 1` and `x = 1`) without contour
   deformation, combined with a global Gaussian upper bound via Jordan inequality and a uniform
   cubic Taylor bound on the tilted characteristic function.
4. Dominated convergence yields a unified master saddle-point theorem covering both moving and
   fixed saddle points in the lower tail `0 < alpha < (p - 1) / 2`, and by inversion symmetry
   `y = x^(-1)` also the complementary upper tail `(p - 1) / 2 < alpha < p - 1`.
5. Uniform local CLT on the unit circle plus Lipschitz Riemann-sum comparison yields the full
   central limit theorem in the regime `(b a - ((p - 1) / 2) * a) / (sqrt(v_p(1)) * sqrt a) -> u`.
-/

namespace OMA.P_mo_492531_c3

open scoped Topology
open Filter Finset Real MeasureTheory
open OMA.S_mo_492531_c3

noncomputable section

/-- The polynomial `1 + X + ... + X^(p - 1)` over `ℝ`. -/
def Ppoly (p : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range p, (Polynomial.X : Polynomial ℝ) ^ j

/-- Complex version of `basePoly`. -/
def basePolyC (p : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range p, z ^ j

/-- Normalized tilted characteristic function `E[exp(i θ (X - m_p(x)))]`. -/
noncomputable def charFun (p : ℕ) (x θ : ℝ) : ℂ :=
  (basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / (basePoly p x : ℂ)) *
    Complex.exp (-(tiltedMean p x : ℂ) * (θ : ℂ) * Complex.I)

/-- Standard normal density `exp(-y^2 / 2) / √(2 π)`. -/
noncomputable def stdNormalPDF (y : ℝ) : ℝ :=
  Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-! Section 1: Polynomial basics and boundary identities -/

lemma basePoly_pos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) : 0 < basePoly p x := by
  unfold basePoly
  exact sum_pos' (fun j _ => pow_nonneg hx j) ⟨0, mem_range.mpr hp, by simp⟩

lemma one_le_basePoly {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ basePoly p x := by
  unfold basePoly
  have h0 : (0 : ℕ) ∈ range p := mem_range.mpr hp
  have := Finset.single_le_sum (f := fun j => x ^ j) (fun j _ => pow_nonneg hx j) h0
  simpa using this

lemma basePoly_le_p {p : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : basePoly p x ≤ p := by
  unfold basePoly
  calc ∑ j ∈ range p, x ^ j
      ≤ ∑ _j ∈ range p, (1 : ℝ) := sum_le_sum fun j _ => pow_le_one₀ hx0 hx1
    _ = p := by simp

lemma basePoly_one (p : ℕ) : basePoly p 1 = p := by
  simp [basePoly]

lemma basePoly_zero {p : ℕ} (hp : 1 ≤ p) : basePoly p 0 = 1 := by
  unfold basePoly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; exact zero_pow hj
  · intro h; exact absurd (mem_range.mpr hp) h

lemma partialSum_zero {p : ℕ} (hp : 1 ≤ p) (a : ℕ) : partialSum a p 0 = 1 := by
  unfold partialSum
  simp only [zero_add, range_one, sum_singleton]
  have h0 : ((∑ j ∈ range p, (Polynomial.X : Polynomial ℝ) ^ j) ^ a).coeff 0 =
      ((∑ j ∈ range p, (Polynomial.X : Polynomial ℝ) ^ j).coeff 0) ^ a := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.coeff_zero_eq_eval_zero]
  rw [h0]
  have h1 : (∑ j ∈ range p, (Polynomial.X : Polynomial ℝ) ^ j).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    simpa [basePoly] using basePoly_zero hp
  rw [h1, one_pow]

lemma natDegree_Ppoly_le {p : ℕ} (hp : 1 ≤ p) : (Ppoly p).natDegree ≤ p - 1 := by
  unfold Ppoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  rw [Polynomial.natDegree_X_pow]
  have := mem_range.mp hj
  omega

lemma natDegree_Ppoly_pow_le {p : ℕ} (hp : 1 ≤ p) (a : ℕ) :
    (Ppoly p ^ a).natDegree ≤ a * (p - 1) := by
  calc (Ppoly p ^ a).natDegree
      ≤ a * (Ppoly p).natDegree := Polynomial.natDegree_pow_le
    _ ≤ a * (p - 1) := Nat.mul_le_mul_left a (natDegree_Ppoly_le hp)

lemma eval_Ppoly_pow (p a : ℕ) (x : ℝ) : (Ppoly p ^ a).eval x = basePoly p x ^ a := by
  simp [Ppoly, basePoly, Polynomial.eval_pow, Polynomial.eval_finsetSum]

lemma partialSum_eq_pow_of_ge {p : ℕ} (hp : 1 ≤ p) {a b : ℕ} (hb : a * (p - 1) ≤ b) :
    partialSum a p b = (p : ℝ) ^ a := by
  change ∑ i ∈ range (b + 1), (Ppoly p ^ a).coeff i = (p : ℝ) ^ a
  have hdeg : (Ppoly p ^ a).natDegree < b + 1 :=
    Nat.lt_succ_of_le ((natDegree_Ppoly_pow_le hp a).trans hb)
  have heval := Polynomial.eval_eq_sum_range' hdeg (1 : ℝ)
  simp only [one_pow, mul_one] at heval
  rw [← heval, eval_Ppoly_pow, basePoly_one]

lemma coeff_Ppoly_pow_nonneg (p a i : ℕ) : 0 ≤ (Ppoly p ^ a).coeff i := by
  induction a generalizing i with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> positivity
  | succ a ih =>
    rw [pow_succ, Ppoly, Finset.mul_sum, Polynomial.finsetSum_coeff]
    apply sum_nonneg
    intro j _
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ih _
    · exact le_rfl

lemma partialSum_mono (p a : ℕ) {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    partialSum a p b₁ ≤ partialSum a p b₂ := by
  unfold partialSum
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
  intro i _ _
  exact coeff_Ppoly_pow_nonneg p a i

lemma partialSum_le_pow {p : ℕ} (hp : 1 ≤ p) (a b : ℕ) :
    partialSum a p b ≤ (p : ℝ) ^ a := by
  calc partialSum a p b
      ≤ partialSum a p (max b (a * (p - 1))) := partialSum_mono p a (le_max_left _ _)
    _ = (p : ℝ) ^ a := partialSum_eq_pow_of_ge hp (le_max_right _ _)

/-! Section 2: Tilted mean, variance, inversion symmetry, and saddle-point bijection -/

lemma tiltedMean_nonneg {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tiltedMean p x := by
  unfold tiltedMean
  exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hx j))
    (basePoly_pos hp hx).le

lemma tiltedMean_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    tiltedMean p x ≤ (p : ℝ) - 1 := by
  unfold tiltedMean
  rw [div_le_iff₀ (basePoly_pos hp hx)]
  unfold basePoly
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : j < p := mem_range.mp hj
  have hle : (j : ℝ) ≤ (p : ℝ) - 1 := by
    have : j + 1 ≤ p := hj'
    exact_mod_cast (by omega : (j : ℤ) ≤ (p : ℤ) - 1)
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg hx j)

lemma tiltedMean_one {p : ℕ} (hp : 1 ≤ p) : tiltedMean p 1 = ((p : ℝ) - 1) / 2 := by
  unfold tiltedMean
  rw [basePoly_one]
  simp only [one_pow, mul_one]
  have hsum : ∑ j ∈ range p, (j : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
    have h := Finset.sum_range_id p
    have h2 : 2 * (∑ j ∈ range p, j) = p * (p - 1) := by
      rw [h]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
    have h2' : ((2 * ∑ j ∈ range p, j : ℕ) : ℝ) = ((p * (p - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub hp] at h2'
    linarith
  rw [hsum]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  field_simp

lemma tiltedMean_zero {p : ℕ} (hp : 1 ≤ p) : tiltedMean p 0 = 0 := by
  unfold tiltedMean
  rw [basePoly_zero hp, div_one]
  apply sum_eq_zero
  intro j _
  cases j with
  | zero => simp
  | succ j => simp

lemma tiltedVar_ge {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x) :
    x / ((1 + x) * basePoly p x) ≤ tiltedVar p x := by
  unfold tiltedVar
  have hp1 : 1 ≤ p := by omega
  have hP : 0 < basePoly p x := basePoly_pos hp1 hx.le
  rw [← div_div, div_le_div_iff_of_pos_right hP]
  have h01 : ({0, 1} : Finset ℕ) ⊆ range p := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rw [mem_range]
    omega
  have hsub : ∑ j ∈ ({0, 1} : Finset ℕ), ((j : ℝ) - tiltedMean p x) ^ 2 * x ^ j ≤
      ∑ j ∈ range p, ((j : ℝ) - tiltedMean p x) ^ 2 * x ^ j :=
    sum_le_sum_of_subset_of_nonneg h01 (fun j _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg hx.le j))
  rw [sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hsub
  simp only [Nat.cast_zero, zero_sub, neg_sq, pow_zero, mul_one, Nat.cast_one, pow_one] at hsub
  have halg : x / (1 + x) ≤ tiltedMean p x ^ 2 + (1 - tiltedMean p x) ^ 2 * x := by
    rw [div_le_iff₀ (by positivity : 0 < 1 + x)]
    nlinarith [sq_nonneg (tiltedMean p x * (1 + x) - x)]
  exact halg.trans hsub

lemma tiltedVar_pos {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x) : 0 < tiltedVar p x := by
  have hp1 : 1 ≤ p := by omega
  have hP : 0 < basePoly p x := basePoly_pos hp1 hx.le
  exact lt_of_lt_of_le (by positivity) (tiltedVar_ge hp hx)

lemma tiltedVar_eq_second_moment_sub_sq {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    tiltedVar p x = (∑ j ∈ range p, (j : ℝ) ^ 2 * x ^ j) / basePoly p x - tiltedMean p x ^ 2 := by
  have hP : basePoly p x ≠ 0 := (basePoly_pos hp hx).ne'
  unfold tiltedVar
  have hexp : ∑ j ∈ range p, ((j : ℝ) - tiltedMean p x) ^ 2 * x ^ j =
      (∑ j ∈ range p, (j : ℝ) ^ 2 * x ^ j) -
        2 * tiltedMean p x * (∑ j ∈ range p, (j : ℝ) * x ^ j) +
        tiltedMean p x ^ 2 * basePoly p x := by
    unfold basePoly
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [hexp]
  have hm : ∑ j ∈ range p, (j : ℝ) * x ^ j = tiltedMean p x * basePoly p x := by
    unfold tiltedMean
    field_simp
  rw [hm]
  field_simp
  ring

lemma hasDerivAt_basePoly (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (basePoly p) ((∑ j ∈ range p, (j : ℝ) * x ^ j) / x) x := by
  have h1 : HasDerivAt (fun y => ∑ j ∈ range p, y ^ j)
      (∑ j ∈ range p, (j : ℝ) * x ^ (j - 1)) x :=
    HasDerivAt.fun_sum fun j _ => hasDerivAt_pow j x
  have heq : (∑ j ∈ range p, (j : ℝ) * x ^ (j - 1)) = (∑ j ∈ range p, (j : ℝ) * x ^ j) / x := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hx]
  rw [heq] at h1
  exact h1

lemma hasDerivAt_weightedSum (p : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => ∑ j ∈ range p, (j : ℝ) * y ^ j)
      ((∑ j ∈ range p, (j : ℝ) ^ 2 * x ^ j) / x) x := by
  have h1 : HasDerivAt (fun y => ∑ j ∈ range p, (j : ℝ) * y ^ j)
      (∑ j ∈ range p, (j : ℝ) * ((j : ℝ) * x ^ (j - 1))) x :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j x).const_mul (j : ℝ)
  have heq : (∑ j ∈ range p, (j : ℝ) * ((j : ℝ) * x ^ (j - 1))) =
      (∑ j ∈ range p, (j : ℝ) ^ 2 * x ^ j) / x := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hx]
  rw [heq] at h1
  exact h1

lemma hasDerivAt_tiltedMean {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tiltedMean p) (tiltedVar p x / x) x := by
  have hP : basePoly p x ≠ 0 := (basePoly_pos hp hx.le).ne'
  have h1 := (hasDerivAt_weightedSum p hx.ne').div (hasDerivAt_basePoly p hx.ne') hP
  have heq : (((∑ j ∈ range p, (j : ℝ) ^ 2 * x ^ j) / x * basePoly p x -
      (∑ j ∈ range p, (j : ℝ) * x ^ j) * ((∑ j ∈ range p, (j : ℝ) * x ^ j) / x)) /
      basePoly p x ^ 2) = tiltedVar p x / x := by
    rw [tiltedVar_eq_second_moment_sub_sq hp hx.le]
    unfold tiltedMean
    have hx' : x ≠ 0 := hx.ne'
    field_simp [hP, hx']
  rw [heq] at h1
  exact h1

lemma tiltedMean_strictMonoOn {p : ℕ} (hp : 2 ≤ p) :
    StrictMonoOn (tiltedMean p) (Set.Ioi 0) := by
  have hp1 : 1 ≤ p := by omega
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_tiltedMean hp1 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_tiltedMean hp1 hx).deriv]
    exact div_pos (tiltedVar_pos hp hx) hx

lemma continuousOn_tiltedMean {p : ℕ} (hp : 1 ≤ p) :
    ContinuousOn (tiltedMean p) (Set.Ici 0) := by
  unfold tiltedMean basePoly
  apply ContinuousOn.div
  · exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)).continuousOn
  · exact (continuous_finsetSum _ fun j _ => continuous_pow j).continuousOn
  · intro x hx; exact (basePoly_pos hp hx).ne'

lemma continuousOn_tiltedVar {p : ℕ} (hp : 1 ≤ p) :
    ContinuousOn (tiltedVar p) (Set.Ici 0) := by
  unfold tiltedVar
  apply ContinuousOn.div
  · apply continuousOn_finsetSum
    intro j _
    exact ((continuousOn_const.sub (continuousOn_tiltedMean hp)).pow 2).mul
      (continuous_pow j).continuousOn
  · exact (continuous_finsetSum _ fun j _ => continuous_pow j).continuousOn
  · intro x hx; exact (basePoly_pos hp hx).ne'

lemma basePoly_inv {p : ℕ} (_hp : 1 ≤ p) {x : ℝ} (hx : x ≠ 0) :
    basePoly p x⁻¹ = x ^ (-(p - 1 : ℤ)) * basePoly p x := by
  unfold basePoly
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' : j < p := mem_range.mp hj
  rw [inv_pow, ← zpow_natCast x (p - 1 - j), ← zpow_neg, ← zpow_natCast x j, ← zpow_add₀ hx]
  congr 1
  omega

lemma tiltedMean_inv {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    tiltedMean p x⁻¹ = ((p : ℝ) - 1) - tiltedMean p x := by
  unfold tiltedMean
  rw [basePoly_inv hp hx.ne']
  have hnum : ∑ j ∈ range p, (j : ℝ) * (x⁻¹) ^ j =
      x ^ (-(p - 1 : ℤ)) * (((p : ℝ) - 1) * basePoly p x - ∑ j ∈ range p, (j : ℝ) * x ^ j) := by
    rw [← Finset.sum_range_reflect]
    unfold basePoly
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j < p := mem_range.mp hj
    have hcast : ((p - 1 - j : ℕ) : ℝ) = ((p : ℝ) - 1) - (j : ℝ) := by
      have : j ≤ p - 1 := by omega
      rw [Nat.cast_sub this, Nat.cast_sub hp, Nat.cast_one]
    rw [hcast, inv_pow, ← zpow_natCast x (p - 1 - j), ← zpow_neg]
    have hexp : x ^ (-((p - 1 - j : ℕ) : ℤ)) = x ^ (-(p - 1 : ℤ)) * x ^ j := by
      rw [← zpow_natCast x j, ← zpow_add₀ hx.ne']
      congr 1
      omega
    rw [hexp]
    ring
  rw [hnum]
  have hz : x ^ (-(p - 1 : ℤ)) ≠ 0 := zpow_ne_zero _ hx.ne'
  have hP : basePoly p x ≠ 0 := (basePoly_pos hp hx.le).ne'
  field_simp

lemma tiltedVar_inv {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    tiltedVar p x⁻¹ = tiltedVar p x := by
  unfold tiltedVar
  rw [basePoly_inv hp hx.ne', tiltedMean_inv hp hx]
  have hnum : ∑ j ∈ range p, ((j : ℝ) - (((p : ℝ) - 1) - tiltedMean p x)) ^ 2 * (x⁻¹) ^ j =
      x ^ (-(p - 1 : ℤ)) * ∑ j ∈ range p, ((j : ℝ) - tiltedMean p x) ^ 2 * x ^ j := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j < p := mem_range.mp hj
    have hcast : ((p - 1 - j : ℕ) : ℝ) = ((p : ℝ) - 1) - (j : ℝ) := by
      have : j ≤ p - 1 := by omega
      rw [Nat.cast_sub this, Nat.cast_sub hp, Nat.cast_one]
    rw [hcast, inv_pow, ← zpow_natCast x (p - 1 - j), ← zpow_neg]
    have hexp : x ^ (-((p - 1 - j : ℕ) : ℤ)) = x ^ (-(p - 1 : ℤ)) * x ^ j := by
      rw [← zpow_natCast x j, ← zpow_add₀ hx.ne']
      congr 1
      omega
    rw [hexp]
    ring
  rw [hnum]
  have hz : x ^ (-(p - 1 : ℤ)) ≠ 0 := zpow_ne_zero _ hx.ne'
  have hP : basePoly p x ≠ 0 := (basePoly_pos hp hx.le).ne'
  field_simp

lemma tendsto_tiltedMean_atTop {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (tiltedMean p) atTop (𝓝 ((p : ℝ) - 1)) := by
  have h0 : Tendsto (fun x : ℝ => ((p : ℝ) - 1) - tiltedMean p x⁻¹) atTop (𝓝 (((p : ℝ) - 1) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hcont : Tendsto (tiltedMean p) (𝓝[≥] 0) (𝓝 0) := by
      simpa [tiltedMean_zero hp] using
        (continuousOn_tiltedMean hp 0 (Set.mem_Ici.mpr le_rfl)).tendsto
    have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[≥] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_inv_atTop_zero, eventually_atTop.mpr ⟨1, fun x hx =>
        Set.mem_Ici.mpr (inv_nonneg.mpr (zero_le_one.trans hx))⟩⟩
    exact hcont.comp hinv
  rw [sub_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [tiltedMean_inv hp hx]
  ring

lemma saddle_existsUnique {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα0 : 0 < α) (hα1 : α < (p : ℝ) - 1) :
    ∃! x : ℝ, 0 < x ∧ tiltedMean p x = α := by
  have hp1 : 1 ≤ p := by omega
  have hlim : Tendsto (tiltedMean p) atTop (𝓝 ((p : ℝ) - 1)) := tendsto_tiltedMean_atTop hp1
  obtain ⟨M', hM'pos, hM'α⟩ : ∃ M' : ℝ, 0 < M' ∧ α < tiltedMean p M' := by
    have h1 := (hlim.eventually (eventually_gt_nhds hα1)).and (eventually_gt_atTop (0 : ℝ))
    obtain ⟨M', h1, h2⟩ := h1.exists
    exact ⟨M', h2, h1⟩
  have hivt := intermediate_value_Icc hM'pos.le
    ((continuousOn_tiltedMean hp1).mono (fun x hx => hx.1))
  have hmem : α ∈ Set.Icc (tiltedMean p 0) (tiltedMean p M') := by
    rw [tiltedMean_zero hp1]
    exact ⟨hα0.le, hM'α.le⟩
  obtain ⟨x, ⟨hx0, _⟩, hxα⟩ := hivt hmem
  have hxpos : 0 < x := by
    rcases hx0.eq_or_lt with rfl | hlt
    · rw [tiltedMean_zero hp1] at hxα; linarith
    · exact hlt
  refine ⟨x, ⟨hxpos, hxα⟩, ?_⟩
  intro y ⟨hypos, hyα⟩
  exact (tiltedMean_strictMonoOn hp).injOn hypos hxpos (hyα.trans hxα.symm)

lemma saddle_lt_one_of_lt {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x)
    (h : tiltedMean p x < ((p : ℝ) - 1) / 2) : x < 1 := by
  have hp1 : 1 ≤ p := by omega
  rw [← tiltedMean_one hp1] at h
  by_contra hge
  push Not at hge
  rcases hge.eq_or_lt with rfl | hlt
  · exact lt_irrefl _ h
  · exact not_lt.mpr
      ((tiltedMean_strictMonoOn hp) (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hx) hlt).le h

lemma saddle_gt_one_of_gt {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x)
    (h : ((p : ℝ) - 1) / 2 < tiltedMean p x) : 1 < x := by
  have hp1 : 1 ≤ p := by omega
  rw [← tiltedMean_one hp1] at h
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact lt_irrefl _ h
  · exact not_lt.mpr
      ((tiltedMean_strictMonoOn hp) (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr zero_lt_one) hlt).le h

lemma tendsto_saddle_of_tendsto_tiltedMean {p : ℕ} (hp : 2 ≤ p) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {x : ℕ → ℝ} (hxpos : ∀ᶠ a in atTop, 0 < x a)
    (hlim : Tendsto (fun a => tiltedMean p (x a)) atTop (𝓝 (tiltedMean p x₀))) :
    Tendsto x atTop (𝓝 x₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min (ε / 2) (x₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hx₀)
  have hlo : 0 < x₀ - δ := by
    have : δ ≤ x₀ / 2 := min_le_right _ _
    linarith
  have hhi : 0 < x₀ + δ := by linarith
  have hmlo : tiltedMean p (x₀ - δ) < tiltedMean p x₀ :=
    tiltedMean_strictMonoOn hp (Set.mem_Ioi.mpr hlo) (Set.mem_Ioi.mpr hx₀) (by linarith)
  have hmhi : tiltedMean p x₀ < tiltedMean p (x₀ + δ) :=
    tiltedMean_strictMonoOn hp (Set.mem_Ioi.mpr hx₀) (Set.mem_Ioi.mpr hhi) (by linarith)
  have hev := (hlim.eventually (Ioo_mem_nhds hmlo hmhi)).and hxpos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun a ha => ?_⟩
  obtain ⟨⟨h1, h2⟩, hxa⟩ := hN a ha
  have hx1 : x₀ - δ < x a := by
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at h1; exact lt_irrefl _ h1
    · exact not_lt.mpr
        ((tiltedMean_strictMonoOn hp) (Set.mem_Ioi.mpr hxa) (Set.mem_Ioi.mpr hlo) hlt).le h1
  have hx2 : x a < x₀ + δ := by
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with heq | hlt
    · rw [← heq] at h2; exact lt_irrefl _ h2
    · exact not_lt.mpr
        ((tiltedMean_strictMonoOn hp) (Set.mem_Ioi.mpr hhi) (Set.mem_Ioi.mpr hxa) hlt).le h2
  rw [Real.dist_eq, abs_lt]
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  constructor <;> linarith

/-! Section 3: Complex Fourier inversion and palindrome symmetry -/

lemma hasDerivAt_ofReal_mul_const (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) * c) c t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h

lemma hasDerivAt_const_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using h

lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)) / ((k : ℂ) * Complex.I))
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => ((k : ℂ) * Complex.I) * (t : ℂ))
          ((k : ℂ) * Complex.I) θ := hasDerivAt_const_mul_ofReal ((k : ℂ) * Complex.I) θ
      have h2 := (h1.cexp).div_const ((k : ℂ) * Complex.I)
      have heq : Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) * ((k : ℂ) * Complex.I) /
          ((k : ℂ) * Complex.I) = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_div_cancel_right₀ _ hc]; congr 1; ring
      rwa [heq] at h2
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (((k : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      push_cast
      ring
    rw [hper, sub_self]

lemma basePolyC_pow_eq_sum (p a M : ℕ) (hM : a * p ≤ M) (z : ℂ) :
    basePolyC p z ^ a = ∑ i ∈ range (M + 1), (((Ppoly p ^ a).coeff i : ℝ) : ℂ) * z ^ i := by
  let q : Polynomial ℂ := (Ppoly p ^ a).map (algebraMap ℝ ℂ)
  have hdeg : q.natDegree < M + 1 := by
    apply Nat.lt_succ_of_le
    calc q.natDegree
        ≤ (Ppoly p ^ a).natDegree := Polynomial.natDegree_map_le
      _ ≤ a * (Ppoly p).natDegree := Polynomial.natDegree_pow_le
      _ ≤ a * p := by
          apply Nat.mul_le_mul_left
          unfold Ppoly
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro j hj
          rw [Polynomial.natDegree_X_pow]
          exact (mem_range.mp hj).le
      _ ≤ M := hM
  have heval := Polynomial.eval_eq_sum_range' hdeg z
  have hq : q.eval z = basePolyC p z ^ a := by
    simp [q, Ppoly, basePolyC, Polynomial.eval_map, Polynomial.eval₂_pow,
      Polynomial.eval₂_finsetSum]
  rw [hq] at heval
  rw [heval]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [Polynomial.coeff_map]
  rfl

lemma coeff_eq_integral (a p k : ℕ) {x : ℝ} (hx : 0 < x) :
    (((Ppoly p ^ a).coeff k : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
            ((x : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
  let M := max (a * p) k
  have hM1 : a * p ≤ M := le_max_left _ _
  have hM2 : k ∈ range (M + 1) := mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  have hrew : ∀ θ : ℝ,
      basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
        ((x : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) =
      ∑ i ∈ range (M + 1),
        ((((Ppoly p ^ a).coeff i : ℝ) : ℂ) * (x : ℂ) ^ i * ((x : ℂ) ^ k)⁻¹) *
          Complex.exp (((i : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [basePolyC_pow_eq_sum p a M hM1, Finset.sum_mul, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((i : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp (((i : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (((Ppoly p ^ a).coeff i : ℝ) : ℂ) * ((x : ℂ) ^ i * Complex.exp ((i : ℂ) * ((θ : ℂ) * Complex.I))) *
          ((x : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)
        = ((((Ppoly p ^ a).coeff i : ℝ) : ℂ) * (x : ℂ) ^ i * ((x : ℂ) ^ k)⁻¹) *
          (Complex.exp ((i : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hrew]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    rw [Finset.sum_eq_single k]
    · simp only [sub_self, ↓reduceIte]
      have hxk : (x : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hx.ne')
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      field_simp
    · intro i _ hik
      have hne : (i : ℤ) - (k : ℤ) ≠ 0 := by omega
      rw [if_neg hne, mul_zero]
    · intro hk; exact absurd hM2 hk
  · intro i _
    exact (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _

lemma integral_pos_pow_eq_zero (a p m : ℕ) {x : ℝ} (_hx : 0 < x) :
    ∫ θ in (-Real.pi)..Real.pi,
      ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1) *
        basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a = 0 := by
  have hrew : ∀ θ : ℝ,
      ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1) *
        basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a =
      ∑ i ∈ range (a * p + 1),
        ((((Ppoly p ^ a).coeff i : ℝ) : ℂ) * (x : ℂ) ^ (i + m + 1)) *
          Complex.exp (((i + m + 1 : ℕ) : ℤ) * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [basePolyC_pow_eq_sum p a (a * p) le_rfl, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have h1 : Complex.exp (((m + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp ((i : ℂ) * ((θ : ℂ) * Complex.I)) =
        Complex.exp (((i + m + 1 : ℕ) : ℤ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (x : ℂ) ^ (m + 1) * Complex.exp (((m + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
          ((((Ppoly p ^ a).coeff i : ℝ) : ℂ) *
            ((x : ℂ) ^ i * Complex.exp ((i : ℂ) * ((θ : ℂ) * Complex.I))))
        = ((((Ppoly p ^ a).coeff i : ℝ) : ℂ) * ((x : ℂ) ^ i * (x : ℂ) ^ (m + 1))) *
          (Complex.exp (((m + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp ((i : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [← pow_add, h1]; ring_nf
  simp_rw [hrew]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_eq_zero
    intro i _
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    have hne : ((i + m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [if_neg hne, mul_zero]
  · intro i _
    exact (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _

lemma integral_tail_eq_zero (a p : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∫ θ in (-Real.pi)..Real.pi,
      ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
          (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
  have hnorm_z : ∀ θ : ℝ, ‖(x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = x := by
    intro θ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hden : ∀ θ : ℝ, 1 - x ≤ ‖1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    intro θ
    have := norm_sub_norm_le (1 : ℂ) ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    rw [norm_one, hnorm_z] at this
    exact this
  have hden_ne : ∀ θ : ℝ, 1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    intro θ h
    have := hden θ
    rw [h, norm_zero] at this
    linarith
  have hPbound : ∀ θ : ℝ, ‖basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ p := by
    intro θ
    unfold basePolyC
    calc ‖∑ j ∈ range p, ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j‖
        ≤ ∑ j ∈ range p, ‖((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ range p, x ^ j := by
          apply sum_congr rfl; intro j _; rw [norm_pow, hnorm_z]
      _ ≤ p := basePoly_le_p hx.le hx1.le
  have hcont_z : Continuous (fun θ : ℝ => (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hcont_P : Continuous (fun θ : ℝ => basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a) :=
    (continuous_finsetSum _ fun j _ => hcont_z.pow j).pow a
  have hbound : ∀ N : ℕ,
      ‖∫ θ in (-Real.pi)..Real.pi,
        ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
            (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        (x ^ (N + 1) * (p : ℝ) ^ a / (1 - x)) * (2 * Real.pi) := by
    intro N
    have hsplit : ∀ θ : ℝ,
        ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
            (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (∑ m ∈ range N,
          ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1) *
            basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a) +
        ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (N + 1) *
          basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
            (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      intro θ
      set z := (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz1 : 1 - z ≠ 0 := hden_ne θ
      have hgeom : (∑ m ∈ range N, z ^ m) * (1 - z) = 1 - z ^ N := by
        simpa [mul_comm] using mul_neg_geom_sum z N
      have hsum : ∑ m ∈ range N, z ^ (m + 1) * basePolyC p z ^ a =
          z * (∑ m ∈ range N, z ^ m) * basePolyC p z ^ a := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply sum_congr rfl
        intro m _
        rw [pow_succ']
      rw [hsum]
      field_simp [hz1]
      linear_combination -z * basePolyC p z ^ a * hgeom
    simp_rw [hsplit]
    have hint1 : IntervalIntegrable (fun θ : ℝ => ∑ m ∈ range N,
        ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1) *
          basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a)
        volume (-Real.pi) Real.pi :=
      (continuous_finsetSum _ fun m _ => (hcont_z.pow (m + 1)).mul hcont_P).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ : ℝ =>
        ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (N + 1) *
          basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
            (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        volume (-Real.pi) Real.pi :=
      (((hcont_z.pow (N + 1)).mul hcont_P).div (continuous_const.sub hcont_z) hden_ne).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_finsetSum]
    · have hzero : ∑ m ∈ range N, ∫ θ in (-Real.pi)..Real.pi,
          ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1) *
            basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a = 0 :=
        sum_eq_zero fun m _ => integral_pos_pow_eq_zero a p m hx
      rw [hzero, zero_add]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := x ^ (N + 1) * (p : ℝ) ^ a / (1 - x))
        (a := -Real.pi) (b := Real.pi) (f := fun θ : ℝ =>
          ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (N + 1) *
            basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
              (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (by
          intro θ _
          rw [norm_div, norm_mul, norm_pow, norm_pow, hnorm_z]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hPbound θ) a) (by positivity))
            (by linarith) (hden θ))
      have hpi : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      rwa [hpi] at hle
    · intro m _
      exact ((hcont_z.pow (m + 1)).mul hcont_P).intervalIntegrable _ _
  have hlim : Tendsto (fun N : ℕ => (x ^ (N + 1) * (p : ℝ) ^ a / (1 - x)) * (2 * Real.pi)) atTop (𝓝 0) := by
    have hxN : Tendsto (fun N : ℕ => x ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hx1).comp (tendsto_add_atTop_nat 1)
    simpa using ((hxN.mul_const ((p : ℝ) ^ a)).div_const (1 - x)).mul_const (2 * Real.pi)
  have hle0 : ‖∫ θ in (-Real.pi)..Real.pi,
      ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
          (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hbound)
  exact norm_le_zero_iff.mp hle0

lemma partialSum_eq_integral (a p b : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (partialSum a p b : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
            (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((x : ℂ) ^ b)⁻¹ * Complex.exp (-(b : ℂ) * (θ : ℂ) * Complex.I) := by
  have hnorm_z : ∀ θ : ℝ, ‖(x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = x := by
    intro θ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hden_ne : ∀ θ : ℝ, 1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    intro θ h
    have := norm_sub_norm_le (1 : ℂ) ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    rw [norm_one, hnorm_z, h, norm_zero] at this
    linarith
  have hcont_z : Continuous (fun θ : ℝ => (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hcont_P : Continuous (fun θ : ℝ => basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a) :=
    (continuous_finsetSum _ fun j _ => hcont_z.pow j).pow a
  have hsplit : ∀ θ : ℝ,
      basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
        (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((x : ℂ) ^ b)⁻¹ * Complex.exp (-(b : ℂ) * (θ : ℂ) * Complex.I) =
      (∑ i ∈ range (b + 1),
        basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
          ((x : ℂ) ^ i)⁻¹ * Complex.exp (-(i : ℂ) * (θ : ℂ) * Complex.I)) +
      ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
          (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro θ
    set z := (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (Complex.exp_ne_zero _)
    have hz1 : 1 - z ≠ 0 := hden_ne θ
    have hinv : ∀ k : ℕ, ((x : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) = (z ^ k)⁻¹ := by
      intro k
      rw [show z ^ k = (x : ℂ) ^ k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) by
        rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring]
      rw [mul_inv, ← Complex.exp_neg]
      congr 2; ring
    rw [mul_assoc, hinv b]
    have hsum : ∑ i ∈ range (b + 1),
        basePolyC p z ^ a * ((x : ℂ) ^ i)⁻¹ * Complex.exp (-(i : ℂ) * (θ : ℂ) * Complex.I) =
        basePolyC p z ^ a * (z ^ b)⁻¹ * ∑ m ∈ range (b + 1), z ^ m := by
      rw [← Finset.sum_range_reflect (fun i => basePolyC p z ^ a * ((x : ℂ) ^ i)⁻¹ *
        Complex.exp (-(i : ℂ) * (θ : ℂ) * Complex.I)) (b + 1), Finset.mul_sum]
      apply sum_congr rfl
      intro m hm
      have hm' : m ≤ b := Nat.le_of_lt_succ (mem_range.mp hm)
      simp only [Nat.add_sub_cancel]
      rw [mul_assoc, hinv (b - m)]
      have hpow : z ^ b = z ^ (b - m) * z ^ m := by rw [← pow_add, Nat.sub_add_cancel hm']
      rw [hpow, mul_inv]
      have hzm : z ^ m ≠ 0 := pow_ne_zero m hz_ne
      field_simp [hzm]
    rw [hsum]
    have hgeom : (∑ m ∈ range (b + 1), z ^ m) * (1 - z) = 1 - z ^ (b + 1) := by
      simpa [mul_comm] using mul_neg_geom_sum z (b + 1)
    have hzb : z ^ b ≠ 0 := pow_ne_zero b hz_ne
    field_simp [hz1, hzb]
    rw [pow_succ] at hgeom
    linear_combination -basePolyC p z ^ a * hgeom
  simp_rw [hsplit]
  have hint1 : IntervalIntegrable (fun θ : ℝ => ∑ i ∈ range (b + 1),
      basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
        ((x : ℂ) ^ i)⁻¹ * Complex.exp (-(i : ℂ) * (θ : ℂ) * Complex.I))
      volume (-Real.pi) Real.pi := by
    refine (continuous_finsetSum _ fun i _ => ?_).intervalIntegrable _ _
    exact (hcont_P.mul continuous_const).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hint2 : IntervalIntegrable (fun θ : ℝ =>
      ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
          (1 - (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      volume (-Real.pi) Real.pi :=
    ((hcont_z.mul hcont_P).div (continuous_const.sub hcont_z) hden_ne).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, integral_tail_eq_zero a p hx hx1, add_zero]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    unfold partialSum
    push_cast
    apply sum_congr rfl
    intro i _
    exact coeff_eq_integral a p i hx
  · intro i _
    exact ((hcont_P.mul continuous_const).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _

lemma coeff_symm {p : ℕ} (hp : 1 ≤ p) (a i : ℕ) (hi : i ≤ a * (p - 1)) :
    (Ppoly p ^ a).coeff (a * (p - 1) - i) = (Ppoly p ^ a).coeff i := by
  have hcast : (((Ppoly p ^ a).coeff (a * (p - 1) - i) : ℝ) : ℂ) =
      (((Ppoly p ^ a).coeff i : ℝ) : ℂ) := by
    rw [coeff_eq_integral a p (a * (p - 1) - i) zero_lt_one, coeff_eq_integral a p i zero_lt_one]
    congr 1
    simp only [Complex.ofReal_one, one_mul, one_pow, inv_one, mul_one]
    have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (f := fun θ : ℝ => basePolyC p (Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
        Complex.exp (-(i : ℂ) * (θ : ℂ) * Complex.I))
    simp only [neg_neg] at hneg
    rw [← hneg]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    have hP : basePolyC p (Complex.exp ((-θ : ℝ) * Complex.I)) =
        Complex.exp (-((p - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          basePolyC p (Complex.exp ((θ : ℂ) * Complex.I)) := by
      unfold basePolyC
      rw [Finset.mul_sum, ← Finset.sum_range_reflect]
      apply sum_congr rfl
      intro j hj
      have hj' : j < p := mem_range.mp hj
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hsub : ((p - 1 - j : ℕ) : ℂ) = ((p - 1 : ℕ) : ℂ) - (j : ℂ) := by
        have : j ≤ p - 1 := by omega
        exact_mod_cast Nat.cast_sub (R := ℝ) this
      rw [hsub]
      push_cast
      ring
    rw [hP, mul_pow, ← Complex.exp_nat_mul]
    rw [show Complex.exp ((a : ℂ) * (-((p - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
        basePolyC p (Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
        Complex.exp (-(i : ℂ) * ((-θ : ℝ) : ℂ) * Complex.I) =
      basePolyC p (Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
        (Complex.exp ((a : ℂ) * (-((p - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp (-(i : ℂ) * ((-θ : ℝ) : ℂ) * Complex.I)) by ring]
    rw [← Complex.exp_add]
    congr 2
    have hsub : ((a * (p - 1) - i : ℕ) : ℂ) = (a : ℂ) * ((p - 1 : ℕ) : ℂ) - (i : ℂ) := by
      exact_mod_cast Nat.cast_sub (R := ℝ) hi
    rw [hsub]
    push_cast
    ring
  exact Complex.ofReal_injective hcast

lemma partialSum_compl {p : ℕ} (hp : 1 ≤ p) {a b : ℕ} (hb : b < a * (p - 1)) :
    (p : ℝ) ^ a - partialSum a p b = partialSum a p (a * (p - 1) - b - 1) := by
  have htot := partialSum_eq_pow_of_ge hp (a := a) (b := a * (p - 1)) le_rfl
  rw [← htot]
  unfold partialSum
  have hsub : range (b + 1) ⊆ range (a * (p - 1) + 1) := range_mono (by omega)
  rw [← Finset.sum_sdiff hsub]
  simp only [add_sub_cancel_right]
  have hsdiff : range (a * (p - 1) + 1) \ range (b + 1) = Finset.Ico (b + 1) (a * (p - 1) + 1) := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsdiff]
  refine Finset.sum_bij (fun i _ => a * (p - 1) - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨a * (p - 1) - j, ?_, by omega⟩
    rw [Finset.mem_Ico]; omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    exact (coeff_symm hp a i (by omega)).symm

lemma partialSum_mid_err {p : ℕ} (hp : 1 ≤ p) (a : ℕ) :
    |partialSum a p (a * (p - 1) / 2) - (p : ℝ) ^ a / 2| ≤
      (Ppoly p ^ a).coeff (a * (p - 1) / 2) := by
  set N := a * (p - 1)
  set m := N / 2
  by_cases hN : N = 0
  · have hS : partialSum a p 0 = (p : ℝ) ^ a := partialSum_eq_pow_of_ge hp (by omega)
    have hS0 : partialSum a p 0 = 1 := partialSum_zero hp a
    have hm : m = 0 := by simp [m, hN]
    rw [hm, hS0, ← hS, hS0]
    have hc : (Ppoly p ^ a).coeff 0 = 1 := by
      simpa [partialSum, Ppoly] using hS0
    rw [hc]
    norm_num
  · have hm_lt : m < N := by omega
    have hcompl := partialSum_compl hp hm_lt
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : m = k := by omega
      have hsub : N - m - 1 = m - 1 := by omega
      rw [hsub] at hcompl
      have hdiff : partialSum a p m - partialSum a p (m - 1) = (Ppoly p ^ a).coeff m := by
        unfold partialSum
        have hmpos : 1 ≤ m := by omega
        rw [show m + 1 = (m - 1 + 1) + 1 by omega, sum_range_succ]
        have : m - 1 + 1 = m := by omega
        rw [this]
        change (∑ x ∈ range m, (Ppoly p ^ a).coeff x) + (Ppoly p ^ a).coeff m -
          (∑ x ∈ range m, (Ppoly p ^ a).coeff x) = (Ppoly p ^ a).coeff m
        ring
      have heq : partialSum a p m - (p : ℝ) ^ a / 2 = (Ppoly p ^ a).coeff m / 2 := by linarith
      rw [heq, abs_of_nonneg (div_nonneg (coeff_Ppoly_pow_nonneg p a m) zero_le_two)]
      linarith [coeff_Ppoly_pow_nonneg p a m]
    · have hm : m = k := by omega
      have hsub : N - m - 1 = m := by omega
      rw [hsub] at hcompl
      have heq : partialSum a p m - (p : ℝ) ^ a / 2 = 0 := by linarith
      rw [heq, abs_zero]
      exact coeff_Ppoly_pow_nonneg p a m

/-! Section 4: Global Gaussian bound and quadratic Taylor expansion of `charFun` -/

lemma norm_charFun_le {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖charFun p x θ‖ ≤ Real.exp (-(x / (Real.pi ^ 2 * (p : ℝ))) * θ ^ 2) := by
  have hp1 : 1 ≤ p := by omega
  have hP : 0 < basePoly p x := basePoly_pos hp1 hx.le
  have hnorm_eq : ‖charFun p x θ‖ =
      ‖basePolyC p ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ / basePoly p x := by
    unfold charFun
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hP.le]
    have hexp : ‖Complex.exp (-(tiltedMean p x : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(tiltedMean p x : ℂ) * (θ : ℂ) * Complex.I =
        ((-(tiltedMean p x * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp, mul_one]
  rw [hnorm_eq]
  have h01 : ({0, 1} : Finset ℕ) ⊆ range p := by
    intro j hj; simp only [mem_insert, mem_singleton] at hj; rw [mem_range]; omega
  set z := (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnz : ‖z‖ = x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsplit : basePolyC p z = (1 + z) + ∑ j ∈ range p \ {0, 1}, z ^ j := by
    unfold basePolyC
    rw [← Finset.sum_sdiff h01, sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp [add_comm]
  have htri : ‖basePolyC p z‖ ≤ ‖1 + z‖ + (basePoly p x - (1 + x)) := by
    rw [hsplit]
    calc ‖(1 + z) + ∑ j ∈ range p \ {0, 1}, z ^ j‖
        ≤ ‖1 + z‖ + ‖∑ j ∈ range p \ {0, 1}, z ^ j‖ := norm_add_le _ _
      _ ≤ ‖1 + z‖ + ∑ j ∈ range p \ {0, 1}, ‖z ^ j‖ :=
          add_le_add_right (norm_sum_le _ _) _
      _ = ‖1 + z‖ + ∑ j ∈ range p \ {0, 1}, x ^ j := by
          congr 1; apply sum_congr rfl; intro j _; rw [norm_pow, hnz]
      _ = ‖1 + z‖ + (basePoly p x - (1 + x)) := by
          congr 1
          have hPsplit : basePoly p x = (1 + x) + ∑ j ∈ range p \ {0, 1}, x ^ j := by
            unfold basePoly
            rw [← Finset.sum_sdiff h01, sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
            simp [add_comm]
          linarith
  have h1z_sq : ‖1 + z‖ ^ 2 = (1 + x) ^ 2 - 4 * x * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.add_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have h1z : ‖1 + z‖ ≤ (1 + x) - 2 * x / (1 + x) * Real.sin (θ / 2) ^ 2 := by
    have hsin1 : Real.sin (θ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hrhs_nn : 0 ≤ (1 + x) - 2 * x / (1 + x) * Real.sin (θ / 2) ^ 2 := by
      have : 2 * x / (1 + x) * Real.sin (θ / 2) ^ 2 ≤ 2 * x / (1 + x) :=
        mul_le_of_le_one_right (by positivity) hsin1
      have h2x : 2 * x / (1 + x) ≤ 1 + x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (1 - x)]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (1 + z)), ← Real.sqrt_sq hrhs_nn]
    apply Real.sqrt_le_sqrt
    rw [h1z_sq]
    have h1x : (1 + x : ℝ) ≠ 0 := by positivity
    have hdiff : ((1 + x) - 2 * x / (1 + x) * Real.sin (θ / 2) ^ 2) ^ 2 -
        ((1 + x) ^ 2 - 4 * x * Real.sin (θ / 2) ^ 2) =
        (2 * x / (1 + x) * Real.sin (θ / 2) ^ 2) ^ 2 := by
      field_simp [h1x]; ring
    nlinarith [sq_nonneg (2 * x / (1 + x) * Real.sin (θ / 2) ^ 2)]
  have hdiv : ‖basePolyC p z‖ / basePoly p x ≤
      1 - (2 * x / ((1 + x) * basePoly p x)) * Real.sin (θ / 2) ^ 2 := by
    rw [div_le_iff₀ hP]
    have h1 : ‖basePolyC p z‖ ≤ basePoly p x - 2 * x / (1 + x) * Real.sin (θ / 2) ^ 2 := by
      linarith
    have h2 : (1 - 2 * x / ((1 + x) * basePoly p x) * Real.sin (θ / 2) ^ 2) * basePoly p x =
        basePoly p x - 2 * x / (1 + x) * Real.sin (θ / 2) ^ 2 := by
      have hPne : basePoly p x ≠ 0 := hP.ne'
      have h1x : (1 + x : ℝ) ≠ 0 := by positivity
      field_simp [hPne, h1x]
    linarith
  have hjordan : (|θ| / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have h1 : 2 / Real.pi * (|θ| / 2) ≤ Real.sin (|θ| / 2) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have h2 : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
      have heq : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
      rw [heq] at h1
      rcases le_or_gt 0 θ with hge | hlt
      · rw [abs_of_nonneg hge] at h1 ⊢
        exact h1.trans (le_abs_self _)
      · rw [abs_of_neg hlt] at h1 ⊢
        have : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by
          rw [neg_div, Real.sin_neg]
        rw [this] at h1
        exact h1.trans (neg_le_abs _)
    have hsq : (|θ| / Real.pi) ^ 2 ≤ |Real.sin (θ / 2)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    simpa only [sq_abs] using hsq
  have hcoef : x / (Real.pi ^ 2 * (p : ℝ)) * θ ^ 2 ≤
      2 * x / ((1 + x) * basePoly p x) * Real.sin (θ / 2) ^ 2 := by
    have hP_le : basePoly p x ≤ p := basePoly_le_p hx.le hx1
    have h1x_le : 1 + x ≤ 2 := by linarith
    have hc1 : x / (p : ℝ) ≤ 2 * x / ((1 + x) * basePoly p x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 + x) * basePoly p x ≤ 2 * (p : ℝ) :=
        mul_le_mul h1x_le hP_le hP.le zero_le_two
      nlinarith
    have hth : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      simpa [div_pow, sq_abs] using hjordan
    calc x / (Real.pi ^ 2 * (p : ℝ)) * θ ^ 2
        = (x / (p : ℝ)) * (θ ^ 2 / Real.pi ^ 2) := by ring
      _ ≤ (2 * x / ((1 + x) * basePoly p x)) * Real.sin (θ / 2) ^ 2 :=
          mul_le_mul hc1 hth (by positivity) (by positivity)
  calc ‖basePolyC p z‖ / basePoly p x
      ≤ 1 - 2 * x / ((1 + x) * basePoly p x) * Real.sin (θ / 2) ^ 2 := hdiv
    _ ≤ 1 - x / (Real.pi ^ 2 * (p : ℝ)) * θ ^ 2 := by linarith
    _ = -(x / (Real.pi ^ 2 * (p : ℝ)) * θ ^ 2) + 1 := by ring
    _ ≤ Real.exp (-(x / (Real.pi ^ 2 * (p : ℝ)) * θ ^ 2)) := Real.add_one_le_exp _
    _ = Real.exp (-(x / (Real.pi ^ 2 * (p : ℝ))) * θ ^ 2) := by congr 1; ring

lemma norm_cexp_I_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    intro t _
    exact (hasDerivAt_ofReal_mul_const Complex.I t).cexp
  have hint : IntervalIntegrable (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) * Complex.I)
      volume 0 u :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      continuous_const).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := u)
    (f := fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) * Complex.I) (by
      intro s _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
  simpa using hle

lemma norm_cexp_I_sub_lin_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1 - (u : ℂ) * Complex.I‖ ≤ u ^ 2 / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I)
        ((Complex.exp ((t : ℂ) * Complex.I) - 1) * Complex.I) t := by
    intro t _
    have h1 := (hasDerivAt_ofReal_mul_const Complex.I t).cexp
    have h2 := hasDerivAt_ofReal_mul_const Complex.I t
    have h3 := (h1.sub_const (1 : ℂ)).sub h2
    have heq : Complex.exp ((t : ℂ) * Complex.I) * Complex.I - Complex.I =
        (Complex.exp ((t : ℂ) * Complex.I) - 1) * Complex.I := by ring
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun s : ℝ => (Complex.exp ((s : ℂ) * Complex.I) - 1) * Complex.I)
      volume 0 u :=
    (((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).mul continuous_const).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, sub_zero] at hftc
  rw [← hftc]
  have hnorm : ∀ s : ℝ, ‖(Complex.exp ((s : ℂ) * Complex.I) - 1) * Complex.I‖ ≤ |s| := by
    intro s
    rw [norm_mul, Complex.norm_I, mul_one]
    exact norm_cexp_I_sub_one_le s
  rcases le_or_gt 0 u with hu | hu
  · calc ‖∫ s in (0 : ℝ)..u, (Complex.exp ((s : ℂ) * Complex.I) - 1) * Complex.I‖
        ≤ ∫ s in (0 : ℝ)..u, ‖(Complex.exp ((s : ℂ) * Complex.I) - 1) * Complex.I‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu
      _ ≤ ∫ s in (0 : ℝ)..u, s := by
          apply intervalIntegral.integral_mono_on hu hint.norm (continuous_id.intervalIntegrable _ _)
          intro s hs
          exact (hnorm s).trans (by rw [abs_of_nonneg hs.1]; exact le_rfl)
      _ = u ^ 2 / 2 := by simp [integral_id]
  · rw [intervalIntegral.integral_symm, norm_neg]
    calc ‖∫ s in u..(0 : ℝ), (Complex.exp ((s : ℂ) * Complex.I) - 1) * Complex.I‖
        ≤ ∫ s in u..(0 : ℝ), ‖(Complex.exp ((s : ℂ) * Complex.I) - 1) * Complex.I‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu.le
      _ ≤ ∫ s in u..(0 : ℝ), (-s) := by
          apply intervalIntegral.integral_mono_on hu.le hint.symm.norm
            (continuous_neg.intervalIntegrable _ _)
          intro s hs
          exact (hnorm s).trans (by rw [abs_of_nonpos hs.2])
      _ = u ^ 2 / 2 := by
          rw [intervalIntegral.integral_neg, integral_id]; ring

lemma norm_cexp_I_sub_quad_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)‖ ≤ |u| ^ 3 / 6 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - (1 + (s : ℂ) * Complex.I - (s : ℂ) ^ 2 / 2))
        ((Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I) * Complex.I) t := by
    intro t _
    have h1 := (hasDerivAt_ofReal_mul_const Complex.I t).cexp
    have h2 := hasDerivAt_ofReal_mul_const Complex.I t
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 / 2) (t : ℂ) t := by
      have ha : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
        simpa only [mul_one] using hasDerivAt_ofReal_mul_const 1 t
      have hb := (ha.pow 2).div_const (2 : ℂ)
      have heq : ((2 : ℕ) : ℂ) * (t : ℂ) ^ (2 - 1) * 1 / 2 = (t : ℂ) := by norm_num
      rwa [heq] at hb
    have h4 := h1.sub ((h2.const_add (1 : ℂ)).sub h3)
    have heq : Complex.exp ((t : ℂ) * Complex.I) * Complex.I - (Complex.I - (t : ℂ)) =
        (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I) * Complex.I := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (t : ℂ) * hI
    rwa [heq] at h4
  have hint : IntervalIntegrable
      (fun s : ℝ => (Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I) * Complex.I)
      volume 0 u :=
    ((((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).sub (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero, sub_self] at hftc
  rw [← hftc]
  have hnorm : ∀ s : ℝ,
      ‖(Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I) * Complex.I‖ ≤ s ^ 2 / 2 := by
    intro s
    rw [norm_mul, Complex.norm_I, mul_one]
    exact norm_cexp_I_sub_lin_le s
  rcases le_or_gt 0 u with hu | hu
  · calc ‖∫ s in (0 : ℝ)..u,
          (Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I) * Complex.I‖
        ≤ ∫ s in (0 : ℝ)..u,
          ‖(Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I) * Complex.I‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu
      _ ≤ ∫ s in (0 : ℝ)..u, s ^ 2 / 2 := by
          apply intervalIntegral.integral_mono_on hu hint.norm
            (((continuous_pow 2).div_const 2).intervalIntegrable _ _)
          intro s _; exact hnorm s
      _ = |u| ^ 3 / 6 := by
          rw [intervalIntegral.integral_div, integral_pow, abs_of_nonneg hu]
          norm_num; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    calc ‖∫ s in u..(0 : ℝ),
          (Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I) * Complex.I‖
        ≤ ∫ s in u..(0 : ℝ),
          ‖(Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I) * Complex.I‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu.le
      _ ≤ ∫ s in u..(0 : ℝ), s ^ 2 / 2 := by
          apply intervalIntegral.integral_mono_on hu.le hint.symm.norm
            (((continuous_pow 2).div_const 2).intervalIntegrable _ _)
          intro s _; exact hnorm s
      _ = |u| ^ 3 / 6 := by
          rw [intervalIntegral.integral_div, integral_pow, abs_of_neg hu]
          norm_num; ring

lemma norm_charFun_sub_quad_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    ‖charFun p x θ - (1 - (tiltedVar p x : ℂ) * (θ : ℂ) ^ 2 / 2)‖ ≤
      ((p : ℝ) ^ 3 / 6) * |θ| ^ 3 := by
  have hP : 0 < basePoly p x := basePoly_pos hp hx.le
  set m := tiltedMean p x
  have hsum_q : ∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) = 1 := by
    rw [← Finset.sum_div]
    have : (∑ j ∈ range p, (x : ℂ) ^ j) = (basePoly p x : ℂ) := by unfold basePoly; push_cast; rfl
    rw [this, div_self (Complex.ofReal_ne_zero.mpr hP.ne')]
  have hsum_m : ∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) * ((j : ℂ) - m) = 0 := by
    have h1 : ∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) * ((j : ℂ) - m) =
        ((∑ j ∈ range p, (j : ℝ) * x ^ j) / basePoly p x - m : ℝ) := by
      have hsplit : ∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) * ((j : ℂ) - m) =
          (∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) * (j : ℂ)) -
          (∑ j ∈ range p, (x ^ j / basePoly p x : ℂ)) * (m : ℂ) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply sum_congr rfl; intro j _; ring
      rw [hsplit, hsum_q, one_mul]
      push_cast
      rw [Finset.sum_div]
      congr 1; apply sum_congr rfl; intro j _; ring
    rw [h1]
    simp [m, tiltedMean]
  have hsum_v : ∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) * ((j : ℂ) - m) ^ 2 = (tiltedVar p x : ℂ) := by
    unfold tiltedVar
    push_cast
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    ring
  have hchar : charFun p x θ =
      ∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) *
        Complex.exp ((((j : ℝ) - m) * θ : ℝ) * Complex.I) := by
    unfold charFun basePolyC
    rw [Finset.sum_div, Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((((j : ℝ) - m) * θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (x : ℂ) ^ j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) / (basePoly p x : ℂ) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)
        = (x ^ j / basePoly p x : ℂ) *
          (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hexp]
  have hquad : (1 : ℂ) - (tiltedVar p x : ℂ) * (θ : ℂ) ^ 2 / 2 =
      ∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) *
        (1 + ((((j : ℝ) - m) * θ : ℝ) : ℂ) * Complex.I -
          ((((j : ℝ) - m) * θ : ℝ) : ℂ) ^ 2 / 2) := by
    have hlin : (1 : ℂ) - (tiltedVar p x : ℂ) * (θ : ℂ) ^ 2 / 2 =
        (∑ j ∈ range p, (x ^ j / basePoly p x : ℂ)) +
          ((∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) * ((j : ℂ) - m)) * ((θ : ℂ) * Complex.I)) -
          ((∑ j ∈ range p, (x ^ j / basePoly p x : ℂ) * ((j : ℂ) - m) ^ 2) * ((θ : ℂ) ^ 2 / 2)) := by
      rw [hsum_q, hsum_m, hsum_v]; ring
    rw [hlin, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hchar, hquad, ← Finset.sum_sub_distrib]
  calc ‖∑ j ∈ range p,
        ((x ^ j / basePoly p x : ℂ) * Complex.exp ((((j : ℝ) - m) * θ : ℝ) * Complex.I) -
          (x ^ j / basePoly p x : ℂ) * (1 + ((((j : ℝ) - m) * θ : ℝ) : ℂ) * Complex.I -
            ((((j : ℝ) - m) * θ : ℝ) : ℂ) ^ 2 / 2))‖
      ≤ ∑ j ∈ range p,
        ‖(x ^ j / basePoly p x : ℂ) *
          (Complex.exp ((((j : ℝ) - m) * θ : ℝ) * Complex.I) -
            (1 + ((((j : ℝ) - m) * θ : ℝ) : ℂ) * Complex.I -
              ((((j : ℝ) - m) * θ : ℝ) : ℂ) ^ 2 / 2))‖ := by
        convert norm_sum_le _ _ using 2
        ring
    _ ≤ ∑ j ∈ range p, (x ^ j / basePoly p x) * (((p : ℝ) ^ 3 / 6) * |θ| ^ 3) := by
        apply sum_le_sum
        intro j hj
        have hqnn : 0 ≤ x ^ j / basePoly p x := div_nonneg (pow_nonneg hx.le j) hP.le
        rw [norm_mul, show (x ^ j / basePoly p x : ℂ) = ((x ^ j / basePoly p x : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hqnn]
        apply mul_le_mul_of_nonneg_left _ hqnn
        refine (norm_cexp_I_sub_quad_le (((j : ℝ) - m) * θ)).trans ?_
        rw [abs_mul, mul_pow, mul_div_right_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hjm : |(j : ℝ) - m| ≤ p := by
          have hj1 : (j : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_range.mp hj).le
          have hm0 : 0 ≤ m := tiltedMean_nonneg hp hx.le
          have hm1 : m ≤ (p : ℝ) := (tiltedMean_le hp hx.le).trans (by linarith)
          rw [abs_le]
          constructor <;> linarith
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hjm 3) (by norm_num)
    _ = ((p : ℝ) ^ 3 / 6) * |θ| ^ 3 := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have : ∑ j ∈ range p, x ^ j = basePoly p x := rfl
        rw [this, div_self hP.ne', one_mul]

lemma tendsto_one_add_div_pow_exp_seq {z : ℕ → ℂ} {L : ℂ} (hz : Tendsto z atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 + z n / (n : ℂ)) ^ n) atTop (𝓝 (Complex.exp L)) := by
  have hzdiv : Tendsto (fun n : ℕ => z n / (n : ℂ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => ((n : ℂ)⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).comp
            tendsto_natCast_atTop_atTop
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using h1
    simpa [div_eq_mul_inv] using hz.mul hnat
  have hlog : Tendsto (fun n : ℕ => (n : ℂ) * Complex.log (1 + z n / (n : ℂ))) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at hzdiv ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hz (ε / 2) (half_pos hε)
    have hB : ∃ B : ℝ, 0 < B ∧ ∀ n, M ≤ n → ‖z n‖ ≤ B := by
      refine ⟨‖L‖ + ε / 2 + 1, by positivity, fun n hn => ?_⟩
      have h1 := hM n hn
      rw [dist_eq_norm] at h1
      have := norm_sub_norm_le (z n) L
      linarith
    obtain ⟨B, hBpos, hB⟩ := hB
    obtain ⟨N1, hN1⟩ := hzdiv (1 / 2) (by norm_num)
    obtain ⟨N2, hN2⟩ := exists_nat_gt (2 * B ^ 2 / ε)
    refine ⟨max (max M N1) (max N2 1), fun n hn => ?_⟩
    have hnM : M ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn1 : N1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hn2 : N2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn0 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    set w := z n / (n : ℂ)
    have hw_half : ‖w‖ < 1 / 2 := by simpa [w, dist_eq_norm] using hN1 n hn1
    have hw1 : ‖w‖ < 1 := by linarith
    have hlog_err := Complex.norm_log_one_add_sub_self_le hw1
    have h1w : (1 - ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have hzn_le : ‖z n‖ ≤ B := hB n hnM
    have hwnorm : ‖w‖ = ‖z n‖ / (n : ℝ) := by
      simp [w]
    have hdiff1 : ‖(n : ℂ) * Complex.log (1 + w) - z n‖ < ε / 2 := by
      have heq : (n : ℂ) * Complex.log (1 + w) - z n = (n : ℂ) * (Complex.log (1 + w) - w) := by
        have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [w]; field_simp [hnc]
      rw [heq, norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖Complex.log (1 + w) - w‖
          ≤ (n : ℝ) * (‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2) := mul_le_mul_of_nonneg_left hlog_err hnpos.le
        _ ≤ (n : ℝ) * (‖w‖ ^ 2 * 2 / 2) := by
            apply mul_le_mul_of_nonneg_left _ hnpos.le
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1w (sq_nonneg _)) zero_le_two
        _ = ‖z n‖ ^ 2 / (n : ℝ) := by rw [hwnorm]; field_simp
        _ ≤ B ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (z n)]) hzn_le) hnpos.le
        _ < ε / 2 := by
            rw [div_lt_iff₀ hnpos]
            have hN2n : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            have : 2 * B ^ 2 / ε < (n : ℝ) := lt_of_lt_of_le hN2 hN2n
            rw [div_lt_iff₀ hε] at this
            linarith
    have hdiff2 : ‖z n - L‖ < ε / 2 := by simpa [dist_eq_norm] using hM n hnM
    rw [dist_eq_norm]
    calc ‖(n : ℂ) * Complex.log (1 + w) - L‖
        = ‖((n : ℂ) * Complex.log (1 + w) - z n) + (z n - L)‖ := by congr 1; ring
      _ ≤ ‖(n : ℂ) * Complex.log (1 + w) - z n‖ + ‖z n - L‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff1 hdiff2
      _ = ε := add_halves ε
  have hexp := (Complex.continuous_exp.tendsto L).comp hlog
  refine hexp.congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, ‖z n / (n : ℂ)‖ < 1 / 2 := by
    have hball := hzdiv.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hball] with n hn
    simpa [Metric.mem_ball, dist_eq_norm] using hn
  filter_upwards [hev] with n hn
  have hne : 1 + z n / (n : ℂ) ≠ 0 := by
    intro h0
    have : z n / (n : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [this, norm_neg, norm_one] at hn
    norm_num at hn
  change Complex.exp ((n : ℂ) * Complex.log (1 + z n / (n : ℂ))) = (1 + z n / (n : ℂ)) ^ n
  rw [Complex.exp_nat_mul, Complex.exp_log hne]

lemma tendsto_charFun_pow {p : ℕ} (hp : 1 ≤ p) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 x₀)) (t : ℝ) :
    Tendsto (fun a : ℕ => charFun p (x a) (t / Real.sqrt a) ^ a) atTop
      (𝓝 (Complex.exp (-((tiltedVar p x₀ : ℂ) * (t : ℂ) ^ 2 / 2)))) := by
  let z : ℕ → ℂ := fun a => (a : ℂ) * (charFun p (x a) (t / Real.sqrt a) - 1)
  have hz : Tendsto z atTop (𝓝 (-((tiltedVar p x₀ : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    have hv : Tendsto (fun a : ℕ => -((tiltedVar p (x a) : ℂ) * (t : ℂ) ^ 2 / 2)) atTop
        (𝓝 (-((tiltedVar p x₀ : ℂ) * (t : ℂ) ^ 2 / 2))) := by
      have hvc : ContinuousAt (tiltedVar p) x₀ :=
        (continuousOn_tiltedVar hp).continuousAt (Ici_mem_nhds hx₀)
      have hv_real : Tendsto (fun a : ℕ => tiltedVar p (x a)) atTop (𝓝 (tiltedVar p x₀)) :=
        hvc.tendsto.comp hx
      exact (((Complex.continuous_ofReal.tendsto _).comp hv_real).mul_const _ |>.div_const _).neg
    have herr : Tendsto (fun a : ℕ => z a - (-((tiltedVar p (x a) : ℂ) * (t : ℂ) ^ 2 / 2)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun a : ℕ => ((p : ℝ) ^ 3 / 6) * |t| ^ 3 / Real.sqrt (a : ℝ))
          atTop (𝓝 0) := by
        have hsq : Tendsto (fun a : ℕ => Real.sqrt (a : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hsq
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [hx.eventually (Ioi_mem_nhds hx₀), eventually_ge_atTop 1] with a hxa ha1
      have hapos : (0 : ℝ) < (a : ℝ) := by positivity
      have hsqpos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr hapos
      have heq : z a - (-((tiltedVar p (x a) : ℂ) * (t : ℂ) ^ 2 / 2)) =
          (a : ℂ) * (charFun p (x a) (t / Real.sqrt a) -
            (1 - (tiltedVar p (x a) : ℂ) * ((t / Real.sqrt a : ℝ) : ℂ) ^ 2 / 2)) := by
        simp only [z]
        have hsq2 : ((Real.sqrt (a : ℝ) : ℂ) ^ 2) = (a : ℂ) := by
          exact_mod_cast Real.sq_sqrt hapos.le
        push_cast
        have hsqne : (Real.sqrt (a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqpos.ne'
        field_simp [hsqne]
        rw [hsq2]; ring
      rw [heq, norm_mul, Complex.norm_natCast]
      calc (a : ℝ) * ‖charFun p (x a) (t / Real.sqrt a) -
            (1 - (tiltedVar p (x a) : ℂ) * ((t / Real.sqrt a : ℝ) : ℂ) ^ 2 / 2)‖
          ≤ (a : ℝ) * (((p : ℝ) ^ 3 / 6) * |t / Real.sqrt (a : ℝ)| ^ 3) :=
            mul_le_mul_of_nonneg_left (norm_charFun_sub_quad_le hp hxa _) hapos.le
        _ = ((p : ℝ) ^ 3 / 6) * |t| ^ 3 / Real.sqrt (a : ℝ) := by
            rw [abs_div, abs_of_pos hsqpos, div_pow]
            have hsq3 : Real.sqrt (a : ℝ) ^ 3 = (a : ℝ) * Real.sqrt (a : ℝ) := by
              rw [pow_succ', Real.sq_sqrt hapos.le, mul_comm]
            rw [hsq3]
            field_simp [hapos.ne', hsqpos.ne']
    have hsum := herr.add hv
    simpa [sub_add_cancel] using hsum
  refine (tendsto_one_add_div_pow_exp_seq hz).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with a ha1
  have hane : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [z]
  congr 1
  field_simp [hane]
  ring

/-! Section 5: Master lower-tail theorem and upper-tail corollaries -/

lemma master_lower_tail {p : ℕ} (hp : 2 ≤ p) {x₀ : ℝ} (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 x₀))
    {b : ℕ → ℕ}
    (hb : Tendsto (fun a : ℕ => ((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun a : ℕ =>
      partialSum a p (b a) /
        (basePoly p (x a) ^ a /
          (x a ^ b a * (1 - x a) * Real.sqrt (2 * Real.pi * tiltedVar p (x a) * (a : ℝ)))))
      atTop (𝓝 1) := by
  have hp1 : 1 ≤ p := by omega
  let c : ℝ := x₀ / (2 * Real.pi ^ 2 * (p : ℝ))
  have hc : 0 < c := by positivity
  let bound : ℝ → ℝ := fun t => (2 / (1 - x₀)) * Real.exp (-c * t ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq hc).const_mul (2 / (1 - x₀))
  let F : ℕ → ℝ → ℂ := fun a t =>
    Set.indicator (Set.Ioc (-Real.pi * Real.sqrt a) (Real.pi * Real.sqrt a))
      (fun t => charFun p (x a) (t / Real.sqrt a) ^ a *
        Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) : ℝ) *
          (t : ℂ) * Complex.I) /
        (1 - (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I))) t
  let f : ℝ → ℂ := fun t =>
    Complex.exp (-((tiltedVar p x₀ : ℂ) * (t : ℂ) ^ 2 / 2)) / (1 - (x₀ : ℂ))
  have hx_box : ∀ᶠ a in atTop, x₀ / 2 < x a ∧ x a < (x₀ + 1) / 2 :=
    hx.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hF_meas : ∀ᶠ a in atTop, AEStronglyMeasurable (F a) volume := by
    filter_upwards [hx_box, eventually_ge_atTop 1] with a ⟨hlo, hhi⟩ ha1
    have hden_ne : ∀ t : ℝ, 1 - (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I) ≠ 0 := by
      intro t h0
      have h1 := norm_sub_norm_le (1 : ℂ) ((x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I))
      rw [h0, norm_zero, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      linarith
    have hcont_t : Continuous (fun t : ℝ => (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).mul continuous_const))
    have hcont_cf : Continuous (fun t : ℝ => charFun p (x a) (t / Real.sqrt a)) := by
      unfold charFun basePolyC
      exact ((continuous_finsetSum _ fun j _ => hcont_t.pow j).div_const _).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _))).mul
            continuous_const))
    have hcont_in : Continuous (fun t : ℝ =>
        charFun p (x a) (t / Real.sqrt a) ^ a *
          Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) : ℝ) *
            (t : ℂ) * Complex.I) /
          (1 - (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I))) :=
      ((hcont_cf.pow a).mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).div
        (continuous_const.sub hcont_t) hden_ne
    exact hcont_in.aestronglyMeasurable.indicator measurableSet_Ioc
  have hF_bound : ∀ᶠ a in atTop, ∀ᵐ t ∂volume, ‖F a t‖ ≤ bound t := by
    filter_upwards [hx_box, eventually_ge_atTop 1] with a ⟨hlo, hhi⟩ ha1
    refine ae_of_all _ fun t => ?_
    simp only [F]
    by_cases ht : t ∈ Set.Ioc (-Real.pi * Real.sqrt a) (Real.pi * Real.sqrt a)
    · rw [Set.indicator_of_mem ht]
      have hapos : (0 : ℝ) < (a : ℝ) := by positivity
      have hsqpos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr hapos
      have hθ : |t / Real.sqrt (a : ℝ)| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hsqpos, div_le_iff₀ hsqpos, abs_le]
        exact ⟨by linarith [ht.1], ht.2⟩
      have hcf := norm_charFun_le hp (by linarith : 0 < x a) (by linarith : x a ≤ 1) hθ
      have hcf_pow : ‖charFun p (x a) (t / Real.sqrt a) ^ a‖ ≤ Real.exp (-c * t ^ 2) := by
        rw [norm_pow]
        calc ‖charFun p (x a) (t / Real.sqrt a)‖ ^ a
            ≤ Real.exp (-(x a / (Real.pi ^ 2 * (p : ℝ))) * (t / Real.sqrt (a : ℝ)) ^ 2) ^ a :=
              pow_le_pow_left₀ (norm_nonneg _) hcf a
          _ = Real.exp (-(x a / (Real.pi ^ 2 * (p : ℝ))) * t ^ 2) := by
              rw [← Real.exp_nat_mul]
              congr 1
              rw [div_pow, Real.sq_sqrt hapos.le]
              field_simp [hapos.ne']
          _ ≤ Real.exp (-c * t ^ 2) := by
              apply Real.exp_le_exp.mpr
              have hcle : c ≤ x a / (Real.pi ^ 2 * (p : ℝ)) := by
                simp only [c]
                have : x₀ / 2 ≤ x a := hlo.le
                have hden : 0 < Real.pi ^ 2 * (p : ℝ) := by positivity
                rw [show x₀ / (2 * Real.pi ^ 2 * (p : ℝ)) = (x₀ / 2) / (Real.pi ^ 2 * (p : ℝ)) by ring]
                exact div_le_div_of_nonneg_right this hden.le
              nlinarith [sq_nonneg t]
      have hphase : ‖Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) : ℝ) *
          (t : ℂ) * Complex.I)‖ = 1 := by
        rw [show -(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) : ℝ) *
            (t : ℂ) * Complex.I =
            ((-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) * t) : ℝ) : ℂ) *
              Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hden : (1 - x₀) / 2 ≤ ‖1 - (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I)‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ)
          ((x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I))
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        linarith
      rw [norm_div, norm_mul, hphase, mul_one]
      have h1x : 1 - x₀ ≠ 0 := by linarith
      calc ‖charFun p (x a) (t / Real.sqrt a) ^ a‖ /
            ‖1 - (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I)‖
          ≤ Real.exp (-c * t ^ 2) / ((1 - x₀) / 2) :=
            div_le_div₀ (Real.exp_nonneg _) hcf_pow (by linarith) hden
        _ = bound t := by simp only [bound]; field_simp [h1x]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hF_lim : ∀ᵐ t ∂volume, Tendsto (fun a => F a t) atTop (𝓝 (f t)) := by
    refine ae_of_all _ fun t => ?_
    have hmem : ∀ᶠ a : ℕ in atTop, t ∈ Set.Ioc (-Real.pi * Real.sqrt a) (Real.pi * Real.sqrt a) := by
      have hpi : Tendsto (fun a : ℕ => Real.pi * Real.sqrt a) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop Real.pi_pos
      filter_upwards [hpi.eventually (eventually_gt_atTop |t|)] with a ha
      rw [Set.mem_Ioc]
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have h1 := tendsto_charFun_pow hp1 hx₀0 hx t
    have h2 : Tendsto (fun a : ℕ => Complex.exp
        (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) : ℝ) *
          (t : ℂ) * Complex.I)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun a : ℕ =>
          (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) : ℝ) : ℂ) *
            (t : ℂ) * Complex.I) atTop (𝓝 0) := by
        have h0' := (((Complex.continuous_ofReal.tendsto 0).comp hb).neg.mul_const (t : ℂ)).mul_const Complex.I
        simpa only [Function.comp_def, Complex.ofReal_zero, neg_zero, zero_mul] using h0'
      simpa only [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp h0
    have h3 : Tendsto (fun a : ℕ =>
        1 - (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I))
        atTop (𝓝 (1 - (x₀ : ℂ))) := by
      have ht0 : Tendsto (fun a : ℕ => t / Real.sqrt (a : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hti : Tendsto (fun a : ℕ => ((t / Real.sqrt (a : ℝ) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
        have := ((Complex.continuous_ofReal.tendsto 0).comp ht0).mul_const Complex.I
        simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using this
      have hexp1 : Tendsto (fun a : ℕ => Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I))
          atTop (𝓝 1) := by
        simpa only [Function.comp_def, Complex.exp_zero] using (Complex.continuous_exp.tendsto 0).comp hti
      have hxc : Tendsto (fun a : ℕ => (x a : ℂ)) atTop (𝓝 (x₀ : ℂ)) :=
        (Complex.continuous_ofReal.tendsto x₀).comp hx
      simpa only [mul_one] using tendsto_const_nhds.sub (hxc.mul hexp1)
    have hden0 : (1 : ℂ) - (x₀ : ℂ) ≠ 0 := by
      intro h0
      have : (1 - x₀ : ℝ) = 0 := by
        have := congrArg Complex.re h0
        simpa using this
      linarith
    have hlim_in : Tendsto (fun a : ℕ =>
        charFun p (x a) (t / Real.sqrt a) ^ a *
          Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) : ℝ) *
            (t : ℂ) * Complex.I) /
          (1 - (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I)))
        atTop (𝓝 (f t)) := by
      have hdiv : Tendsto (fun a : ℕ =>
          (charFun p (x a) (t / Real.sqrt a) ^ a *
            Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) : ℝ) *
              (t : ℂ) * Complex.I)) /
          (1 - (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I)))
          atTop (𝓝 ((Complex.exp (-((tiltedVar p x₀ : ℂ) * (t : ℂ) ^ 2 / 2)) * 1) / (1 - (x₀ : ℂ)))) :=
        (h1.mul h2).div h3 hden0
      simpa only [f, mul_one] using hdiv
    refine hlim_in.congr' ?_
    filter_upwards [hmem] with a ha
    simp only [F, Set.indicator_of_mem ha]
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    hF_meas hF_bound hbound_int hF_lim
  have hint_f : ∫ t : ℝ, f t =
      (Real.sqrt (2 * Real.pi / tiltedVar p x₀) : ℂ) / (1 - (x₀ : ℂ)) := by
    change ∫ t : ℝ, Complex.exp (-((tiltedVar p x₀ : ℂ) * (t : ℂ) ^ 2 / 2)) / (1 - (x₀ : ℂ)) = _
    rw [integral_div]
    congr 1
    have hrew : ∀ t : ℝ,
        Complex.exp (-((tiltedVar p x₀ : ℂ) * (t : ℂ) ^ 2 / 2)) =
          ((Real.exp (-(tiltedVar p x₀ / 2) * t ^ 2) : ℝ) : ℂ) := by
      intro t
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    simp_rw [hrew]
    have hcomp := Complex.ofRealCLM.integral_comp_comm
      (integrable_exp_neg_mul_sq (b := tiltedVar p x₀ / 2) (div_pos (tiltedVar_pos hp hx₀0) two_pos))
    simpa only [Complex.ofRealCLM_apply, integral_gaussian, show Real.pi / (tiltedVar p x₀ / 2) =
      2 * Real.pi / tiltedVar p x₀ by ring] using hcomp
  rw [hint_f] at hdct
  have hrel : ∀ᶠ a : ℕ in atTop,
      (partialSum a p (b a) / (basePoly p (x a) ^ a / (x a ^ b a * Real.sqrt (a : ℝ))) : ℝ) =
        ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F a t).re := by
    filter_upwards [hx_box, eventually_ge_atTop 1] with a ⟨hlo, hhi⟩ ha1
    have hxa0 : 0 < x a := by linarith
    have hxa1 : x a < 1 := by linarith
    have hPa : 0 < basePoly p (x a) := basePoly_pos hp1 hxa0.le
    have hapos : (0 : ℝ) < (a : ℝ) := by positivity
    have hsqpos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr hapos
    have hPS := partialSum_eq_integral a p (b a) hxa0 hxa1
    set J : ℂ := ∫ θ in (-Real.pi)..Real.pi,
      charFun p (x a) θ ^ a *
        Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) : ℝ) * (θ : ℂ) * Complex.I) /
          (1 - (x a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hcov : ∫ t : ℝ, F a t = (Real.sqrt (a : ℝ) : ℂ) * J := by
      have h1 : ∫ t : ℝ, F a t =
          ∫ t in (-Real.pi * Real.sqrt a)..(Real.pi * Real.sqrt a),
            charFun p (x a) (t / Real.sqrt a) ^ a *
              Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ) : ℝ) *
                (t : ℂ) * Complex.I) /
              (1 - (x a : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I)) := by
        simp only [F]
        rw [MeasureTheory.integral_indicator measurableSet_Ioc]
        rw [intervalIntegral.integral_of_le (by linarith [mul_pos Real.pi_pos hsqpos])]
      rw [h1]
      have h2 := intervalIntegral.integral_comp_div
        (a := -Real.pi * Real.sqrt a) (b := Real.pi * Real.sqrt a) (c := Real.sqrt a) hsqpos.ne'
        (f := fun θ : ℝ =>
          charFun p (x a) θ ^ a *
            Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) : ℝ) * (θ : ℂ) * Complex.I) /
              (1 - (x a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      simp only [mul_div_cancel_right₀ _ hsqpos.ne', Complex.real_smul] at h2
      rw [← h2]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      congr 3
      push_cast; ring
    have hfactor : ∀ θ : ℝ,
        basePolyC p ((x a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
          (1 - (x a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((x a : ℂ) ^ b a)⁻¹ * Complex.exp (-(b a : ℂ) * (θ : ℂ) * Complex.I) =
        ((basePoly p (x a) : ℂ) ^ a * ((x a : ℂ) ^ b a)⁻¹) *
          (charFun p (x a) θ ^ a *
            Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) : ℝ) * (θ : ℂ) * Complex.I) /
              (1 - (x a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      intro θ
      unfold charFun
      rw [mul_pow, div_pow, ← Complex.exp_nat_mul]
      have hexp : Complex.exp ((a : ℂ) * (-(tiltedMean p (x a) : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) : ℝ) * (θ : ℂ) * Complex.I) =
          Complex.exp (-(b a : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hPa_ne : (basePoly p (x a) : ℂ) ^ a ≠ 0 := pow_ne_zero a (Complex.ofReal_ne_zero.mpr hPa.ne')
      calc basePolyC p ((x a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
            (1 - (x a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((x a : ℂ) ^ b a)⁻¹ * Complex.exp (-(b a : ℂ) * (θ : ℂ) * Complex.I)
          = basePolyC p ((x a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ a /
            (1 - (x a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((x a : ℂ) ^ b a)⁻¹ *
              (Complex.exp ((a : ℂ) * (-(tiltedMean p (x a) : ℂ) * (θ : ℂ) * Complex.I)) *
                Complex.exp (-(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) : ℝ) * (θ : ℂ) * Complex.I)) := by
            rw [hexp]
        _ = _ := by field_simp [hPa_ne]
    simp_rw [hfactor] at hPS
    rw [intervalIntegral.integral_const_mul] at hPS
    have hPS' : (partialSum a p (b a) : ℂ) =
        (1 / (2 * Real.pi : ℂ)) * (((basePoly p (x a) : ℂ) ^ a * ((x a : ℂ) ^ b a)⁻¹) * J) := hPS
    have hPS2 : ((partialSum a p (b a) / (basePoly p (x a) ^ a / (x a ^ b a * Real.sqrt (a : ℝ))) : ℝ) : ℂ) =
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F a t := by
      rw [hcov]
      simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
      rw [hPS']
      have hPa_ne : (basePoly p (x a) : ℂ) ^ a ≠ 0 := pow_ne_zero a (Complex.ofReal_ne_zero.mpr hPa.ne')
      have hxb_ne : (x a : ℂ) ^ b a ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hxa0.ne')
      have hsq_ne : (Real.sqrt (a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqpos.ne'
      field_simp [hPa_ne, hxb_ne, hsq_ne]
    have hre := congrArg Complex.re hPS2
    simpa only [Complex.ofReal_re] using hre
  have hre_lim : Tendsto (fun a : ℕ =>
      partialSum a p (b a) / (basePoly p (x a) ^ a / (x a ^ b a * Real.sqrt (a : ℝ))))
      atTop (𝓝 (1 / ((1 - x₀) * Real.sqrt (2 * Real.pi * tiltedVar p x₀)))) := by
    have h1 := (Complex.continuous_re.tendsto _).comp (hdct.const_mul (1 / (2 * Real.pi : ℂ)))
    have hval : ((1 / (2 * Real.pi : ℂ)) *
        ((Real.sqrt (2 * Real.pi / tiltedVar p x₀) : ℂ) / (1 - (x₀ : ℂ)))).re =
        1 / ((1 - x₀) * Real.sqrt (2 * Real.pi * tiltedVar p x₀)) := by
      have hv0 : 0 < tiltedVar p x₀ := tiltedVar_pos hp hx₀0
      have hreal : (1 / (2 * Real.pi : ℂ)) *
          ((Real.sqrt (2 * Real.pi / tiltedVar p x₀) : ℂ) / (1 - (x₀ : ℂ))) =
          ((Real.sqrt (2 * Real.pi / tiltedVar p x₀) / (2 * Real.pi * (1 - x₀)) : ℝ) : ℂ) := by
        have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
        have h1x_ne : (1 : ℂ) - (x₀ : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        push_cast
        field_simp [h2pi_ne, h1x_ne]
      rw [hreal, Complex.ofReal_re]
      rw [Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      have h2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      have hsq1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq2 : Real.sqrt (tiltedVar p x₀) ≠ 0 := (Real.sqrt_pos.mpr hv0).ne'
      have h1x : 1 - x₀ ≠ 0 := by linarith
      field_simp [hsq1, hsq2, h1x]
      linarith [h2pi]
    rw [hval] at h1
    exact h1.congr' (hrel.mono fun a ha => ha.symm)
  have hpref : Tendsto (fun a : ℕ => (1 - x a) * Real.sqrt (2 * Real.pi * tiltedVar p (x a)))
      atTop (𝓝 ((1 - x₀) * Real.sqrt (2 * Real.pi * tiltedVar p x₀))) := by
    have hvc : ContinuousAt (tiltedVar p) x₀ :=
      (continuousOn_tiltedVar hp1).continuousAt (Ici_mem_nhds hx₀0)
    exact (tendsto_const_nhds.sub hx).mul
      ((Real.continuous_sqrt.tendsto _).comp ((hvc.tendsto.comp hx).const_mul (2 * Real.pi)))
  have hprod := hre_lim.mul hpref
  have h1 : 1 / ((1 - x₀) * Real.sqrt (2 * Real.pi * tiltedVar p x₀)) *
      ((1 - x₀) * Real.sqrt (2 * Real.pi * tiltedVar p x₀)) = 1 := by
    have hpos : 0 < (1 - x₀) * Real.sqrt (2 * Real.pi * tiltedVar p x₀) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos (by positivity) (tiltedVar_pos hp hx₀0)))
    exact one_div_mul_cancel hpos.ne'
  rw [h1] at hprod
  refine hprod.congr' ?_
  filter_upwards [hx_box, eventually_ge_atTop 1] with a ⟨hlo, hhi⟩ ha1
  have hxa0 : 0 < x a := by linarith
  have hPa : 0 < basePoly p (x a) := basePoly_pos hp1 hxa0.le
  have hvpos : 0 < tiltedVar p (x a) := tiltedVar_pos hp hxa0
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * tiltedVar p (x a))]
  have h1x : 1 - x a ≠ 0 := by linarith
  have hxb : x a ^ b a ≠ 0 := pow_ne_zero _ hxa0.ne'
  have hsqa : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
  have hsqv : Real.sqrt (2 * Real.pi * tiltedVar p (x a)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hPan : basePoly p (x a) ^ a ≠ 0 := pow_ne_zero a hPa.ne'
  field_simp [h1x, hxb, hsqa, hsqv, hPan]

lemma upper_tail_ratio_one {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα : ((p : ℝ) - 1) / 2 < α)
    {b : ℕ → ℕ} (hb : Tendsto (fun a : ℕ => (b a : ℝ) / (a : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun a : ℕ => partialSum a p (b a) / (p : ℝ) ^ a) atTop (𝓝 1) := by
  have hp1 : 1 ≤ p := by omega
  let c : ℝ := (min α ((p : ℝ) - 1) + ((p : ℝ) - 1) / 2) / 2
  have hc1 : ((p : ℝ) - 1) / 2 < c := by
    simp only [c]
    have : ((p : ℝ) - 1) / 2 < min α ((p : ℝ) - 1) := lt_min hα (by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith)
    linarith
  have hc2 : c < α := by
    simp only [c]
    have : min α ((p : ℝ) - 1) ≤ α := min_le_left _ _
    linarith
  have hc3 : c < (p : ℝ) - 1 := by
    simp only [c]
    have : min α ((p : ℝ) - 1) ≤ (p : ℝ) - 1 := min_le_right _ _
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  let β : ℝ := ((p : ℝ) - 1) - c
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < ((p : ℝ) - 1) / 2 := by linarith
  obtain ⟨y, ⟨hy0, hym⟩, _⟩ := saddle_existsUnique hp hβ0 (by linarith)
  have hy1 : y < 1 := saddle_lt_one_of_lt hp hy0 (by linarith)
  have hrate_lt : Real.log (basePoly p y) - β * Real.log y < Real.log (p : ℝ) := by
    let g : ℝ → ℝ := fun t => Real.log (basePoly p t) - β * Real.log t
    have hderiv : ∀ t ∈ Set.Icc y 1, HasDerivAt g ((tiltedMean p t - β) / t) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hy0 ht.1
      have hP0 : basePoly p t ≠ 0 := (basePoly_pos hp1 ht0.le).ne'
      have h1 := (hasDerivAt_basePoly p ht0.ne').log hP0
      have h2 := (Real.hasDerivAt_log ht0.ne').const_mul β
      have hsub := h1.sub h2
      have heq : (∑ j ∈ range p, (j : ℝ) * t ^ j) / t / basePoly p t - β * t⁻¹ =
          (tiltedMean p t - β) / t := by
        unfold tiltedMean
        field_simp [hP0, ht0.ne']
      rwa [heq] at hsub
    have hstrict : StrictMonoOn g (Set.Icc y 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc y 1)
      · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
        have ht0 : 0 < t := lt_trans hy0 ht.1
        have hmt : β < tiltedMean p t := by
          rw [← hym]
          exact tiltedMean_strictMonoOn hp (Set.mem_Ioi.mpr hy0) (Set.mem_Ioi.mpr ht0) ht.1
        exact div_pos (by linarith) ht0
    have hlt := hstrict (Set.left_mem_Icc.mpr hy1.le) (Set.right_mem_Icc.mpr hy1.le) hy1
    simpa [g, basePoly_one, Real.log_one] using hlt
  let ρ : ℝ := basePoly p y / ((p : ℝ) * y ^ β)
  have hP0 : 0 < basePoly p y := basePoly_pos hp1 hy0.le
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hyb : 0 < y ^ β := Real.rpow_pos_of_pos hy0 β
  have hρpos : 0 < ρ := div_pos hP0 (mul_pos hp0 hyb)
  have hρ1 : ρ < 1 := by
    rw [← Real.log_lt_log_iff hρpos zero_lt_one, Real.log_one]
    rw [show ρ = basePoly p y / ((p : ℝ) * y ^ β) from rfl,
      Real.log_div hP0.ne' (mul_pos hp0 hyb).ne', Real.log_mul hp0.ne' hyb.ne',
      Real.log_rpow hy0]
    linarith
  have hzero : Tendsto (fun a : ℕ => 1 - partialSum a p (b a) / (p : ℝ) ^ a) atTop (𝓝 0) := by
    have hdom : Tendsto (fun a : ℕ => y⁻¹ * ρ ^ a) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρpos.le hρ1).const_mul (y⁻¹)
    refine squeeze_zero' ?_ ?_ hdom
    · exact Eventually.of_forall fun a => by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact partialSum_le_pow hp1 a (b a)
    · filter_upwards [hb.eventually (eventually_gt_nhds hc2), eventually_ge_atTop 1] with a hba ha1
      have hapos : (0 : ℝ) < (a : ℝ) := by positivity
      have hba' : c * (a : ℝ) < (b a : ℝ) := (lt_div_iff₀ hapos).mp hba
      by_cases hbig : a * (p - 1) ≤ b a
      · rw [partialSum_eq_pow_of_ge hp1 hbig, div_self (by positivity), sub_self]
        positivity
      · push Not at hbig
        rw [show 1 - partialSum a p (b a) / (p : ℝ) ^ a =
          ((p : ℝ) ^ a - partialSum a p (b a)) / (p : ℝ) ^ a by
          field_simp [show (p : ℝ) ^ a ≠ 0 by positivity]]
        rw [partialSum_compl hp1 hbig]
        set k := a * (p - 1) - b a - 1
        have hchernoff : partialSum a p k * y ^ k ≤ basePoly p y ^ a := by
          have heval : basePoly p y ^ a =
              ∑ i ∈ range (max (a * (p - 1)) k + 1), (Ppoly p ^ a).coeff i * y ^ i := by
            rw [← eval_Ppoly_pow]
            exact Polynomial.eval_eq_sum_range'
              (Nat.lt_succ_of_le ((natDegree_Ppoly_pow_le hp1 a).trans (le_max_left _ _))) y
          rw [heval, partialSum, Finset.sum_mul]
          calc ∑ i ∈ range (k + 1), (Ppoly p ^ a).coeff i * y ^ k
              ≤ ∑ i ∈ range (k + 1), (Ppoly p ^ a).coeff i * y ^ i := by
                apply sum_le_sum
                intro i hi
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hy0.le hy1.le (Nat.le_of_lt_succ (mem_range.mp hi)))
                  (coeff_Ppoly_pow_nonneg p a i)
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg
                (range_mono (Nat.succ_le_succ (le_max_right _ _)))
                (fun i _ _ => mul_nonneg (coeff_Ppoly_pow_nonneg p a i) (pow_nonneg hy0.le i))
        have hk_le : (k : ℝ) ≤ β * (a : ℝ) := by
          have h1 : (k : ℝ) ≤ (a : ℝ) * ((p : ℝ) - 1) - (b a : ℝ) := by
            have hk_nat : k + b a ≤ a * (p - 1) := by omega
            have hcast : ((a * (p - 1) : ℕ) : ℝ) = (a : ℝ) * ((p : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
            have : (k : ℝ) + (b a : ℝ) ≤ ((a * (p - 1) : ℕ) : ℝ) := by exact_mod_cast hk_nat
            linarith
          simp only [β]
          linarith
        have hyk : y ^ (β * (a : ℝ)) ≤ y ^ k := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1.le hk_le
        have hps : partialSum a p k ≤ basePoly p y ^ a / y ^ (β * (a : ℝ)) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hy0 _)]
          exact (mul_le_mul_of_nonneg_left hyk (by
            unfold partialSum; exact sum_nonneg fun i _ => coeff_Ppoly_pow_nonneg p a i)).trans
              hchernoff
        have hdiv : partialSum a p k / (p : ℝ) ^ a ≤ ρ ^ a := by
          calc partialSum a p k / (p : ℝ) ^ a
              ≤ (basePoly p y ^ a / y ^ (β * (a : ℝ))) / (p : ℝ) ^ a :=
                div_le_div_of_nonneg_right hps (by positivity)
            _ = ρ ^ a := by
                simp only [ρ]
                rw [div_pow, mul_pow, ← Real.rpow_natCast (y ^ β), ← Real.rpow_mul hy0.le]
                ring
        have h1y : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1.le
        calc partialSum a p k / (p : ℝ) ^ a
            ≤ ρ ^ a := hdiv
          _ ≤ y⁻¹ * ρ ^ a := le_mul_of_one_le_left (pow_nonneg hρpos.le a) h1y
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  simpa only [sub_zero, sub_sub_cancel] using h1

/-! Section 6: Central (CLT) regime via uniform local CLT -/

lemma gaussian_fourier (σ y : ℝ) (hσ : 0 < σ) :
    ∫ t : ℝ, Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 - ((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I) =
      ((Real.sqrt (2 * Real.pi) / σ * Real.exp (-(y ^ 2) / 2) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((σ ^ 2 / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hG := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (y / σ)
  have hrew : ∀ t : ℝ,
      Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 - ((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I) =
      Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * ((t : ℂ) + ((y / σ : ℝ) : ℂ) * Complex.I) ^ 2) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    have hσne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    field_simp [hσne]
    ring_nf
    simp [Complex.I_sq]
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul, hG]
  have hpos : 0 < 2 * Real.pi / σ ^ 2 := by positivity
  have hcpow : ((Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi) / σ : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ) = ((2 * Real.pi / σ ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hpos.le]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
  rw [hcpow, show -((y ^ 2 / 2 : ℝ) : ℂ) = ((-(y ^ 2) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  push_cast
  ring

lemma stdNormalPDF_lipschitz (x y : ℝ) : |stdNormalPDF x - stdNormalPDF y| ≤ |x - y| := by
  have hderiv : ∀ t : ℝ, HasDerivAt stdNormalPDF (-t * stdNormalPDF t) t := by
    intro t
    unfold stdNormalPDF
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
      have ha := ((hasDerivAt_pow 2 t).neg).div_const 2
      have heq : -(((2 : ℕ) : ℝ) * t ^ (2 - 1)) / 2 = -t := by norm_num; ring
      rwa [heq] at ha
    have h2 := h1.exp.div_const (Real.sqrt (2 * Real.pi))
    have heq : Real.exp (-(t ^ 2) / 2) * (-t) / Real.sqrt (2 * Real.pi) =
        -t * (Real.exp (-(t ^ 2) / 2) / Real.sqrt (2 * Real.pi)) := by ring
    rwa [heq] at h2
  have hnorm : ∀ t : ℝ, ‖-t * stdNormalPDF t‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    unfold stdNormalPDF
    rw [abs_of_pos (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))]
    have h1 : |t| ≤ Real.exp (t ^ 2 / 2) := by
      have hexp : t ^ 2 / 2 + 1 ≤ Real.exp (t ^ 2 / 2) := Real.add_one_le_exp _
      have hsq : |t| ≤ t ^ 2 / 2 + 1 := by
        nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      linarith
    have h2 : |t| * Real.exp (-(t ^ 2) / 2) ≤ 1 := by
      rw [neg_div, Real.exp_neg]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by rw [mul_inv_cancel₀ (Real.exp_pos _).ne'])
    have h3 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]
      linarith [Real.pi_gt_three]
    rw [← mul_div_assoc]
    exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (h2.trans h3)
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := stdNormalPDF) (f' := fun t => -t * stdNormalPDF t) (s := Set.univ) (C := 1)
    (fun t _ => (hderiv t).hasDerivWithinAt) (fun t _ => hnorm t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs, abs_sub_comm] using hlip

lemma central_limit_regime {p : ℕ} (hp : 2 ≤ p) (u : ℝ) (b : ℕ → ℕ)
    (hb : Tendsto (fun a : ℕ =>
      ((b a : ℝ) - ((p : ℝ) - 1) / 2 * (a : ℝ)) /
        (Real.sqrt (tiltedVar p 1) * Real.sqrt (a : ℝ))) atTop (𝓝 u)) :
    Tendsto (fun a : ℕ => partialSum a p (b a) / (p : ℝ) ^ a) atTop
      (𝓝 (1 / 2 + ∫ y in (0 : ℝ)..u, stdNormalPDF y)) := by
  have hp1 : 1 ≤ p := by omega
  set μ : ℝ := ((p : ℝ) - 1) / 2
  set σ : ℝ := Real.sqrt (tiltedVar p 1)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (tiltedVar_pos hp zero_lt_one)
  have hσsq : σ ^ 2 = tiltedVar p 1 := Real.sq_sqrt (tiltedVar_pos hp zero_lt_one).le
  let G : ℕ → ℝ → ℂ := fun a t =>
    Set.indicator (Set.Ioc (-Real.pi * Real.sqrt a) (Real.pi * Real.sqrt a))
      (fun t => charFun p 1 (t / Real.sqrt a) ^ a) t
  let g : ℝ → ℂ := fun t => Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)
  let ε : ℕ → ℝ := fun a => (σ / (2 * Real.pi)) * ∫ t : ℝ, ‖G a t - g t‖
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    let c : ℝ := 1 / (Real.pi ^ 2 * (p : ℝ))
    have hc : 0 < c := by positivity
    let bound : ℝ → ℝ := fun t => Real.exp (-c * t ^ 2) + Real.exp (-(σ ^ 2 / 2) * t ^ 2)
    have hbound_int : Integrable bound volume :=
      (integrable_exp_neg_mul_sq hc).add (integrable_exp_neg_mul_sq (by positivity))
    have hG_meas : ∀ᶠ a : ℕ in atTop, AEStronglyMeasurable (fun t => ‖G a t - g t‖) volume := by
      filter_upwards [eventually_ge_atTop 1] with a _
      have hcont_t : Continuous (fun t : ℝ => (1 : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).mul continuous_const))
      have hcont_cf : Continuous (fun t : ℝ => charFun p 1 (t / Real.sqrt a) ^ a) := by
        unfold charFun basePolyC
        exact (((continuous_finsetSum _ fun j _ => hcont_t.pow j).div_const _).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _))).mul
              continuous_const))).pow a
      have hg_cont : Continuous g :=
        Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal).pow 2))
      exact ((hcont_cf.aestronglyMeasurable.indicator measurableSet_Ioc).sub
        hg_cont.aestronglyMeasurable).norm
    have hG_bound : ∀ᶠ a : ℕ in atTop, ∀ᵐ t ∂volume, ‖‖G a t - g t‖‖ ≤ bound t := by
      filter_upwards [eventually_ge_atTop 1] with a ha1
      refine ae_of_all _ fun t => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖G a t - g t‖ ≤ ‖G a t‖ + ‖g t‖ := norm_sub_le _ _
        _ ≤ bound t := by
            apply add_le_add
            · simp only [G]
              by_cases ht : t ∈ Set.Ioc (-Real.pi * Real.sqrt a) (Real.pi * Real.sqrt a)
              · rw [Set.indicator_of_mem ht]
                have hapos : (0 : ℝ) < (a : ℝ) := by positivity
                have hsqpos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr hapos
                have hθ : |t / Real.sqrt (a : ℝ)| ≤ Real.pi := by
                  rw [abs_div, abs_of_pos hsqpos, div_le_iff₀ hsqpos, abs_le]
                  exact ⟨by linarith [ht.1], ht.2⟩
                have hcf := norm_charFun_le hp zero_lt_one le_rfl hθ
                rw [norm_pow]
                calc ‖charFun p 1 (t / Real.sqrt a)‖ ^ a
                    ≤ Real.exp (-(1 / (Real.pi ^ 2 * (p : ℝ))) * (t / Real.sqrt (a : ℝ)) ^ 2) ^ a :=
                      pow_le_pow_left₀ (norm_nonneg _) hcf a
                  _ = Real.exp (-c * t ^ 2) := by
                      rw [← Real.exp_nat_mul]; congr 1
                      rw [div_pow, Real.sq_sqrt hapos.le]; simp only [c]; field_simp [hapos.ne']
              · rw [Set.indicator_of_notMem ht, norm_zero]; exact Real.exp_nonneg _
            · simp only [g]
              rw [show -((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 = ((-(σ ^ 2 / 2) * t ^ 2 : ℝ) : ℂ) by
                push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hG_lim : ∀ᵐ t ∂volume, Tendsto (fun a => ‖G a t - g t‖) atTop (𝓝 0) := by
      refine ae_of_all _ fun t => ?_
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      have h1 := tendsto_charFun_pow hp1 zero_lt_one (tendsto_const_nhds (x := (1 : ℝ))) t
      have hmem : ∀ᶠ a : ℕ in atTop, t ∈ Set.Ioc (-Real.pi * Real.sqrt a) (Real.pi * Real.sqrt a) := by
        have hpi : Tendsto (fun a : ℕ => Real.pi * Real.sqrt a) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop Real.pi_pos
        filter_upwards [hpi.eventually (eventually_gt_atTop |t|)] with a ha
        rw [Set.mem_Ioc]
        exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      have hGt : Tendsto (fun a => G a t) atTop (𝓝 (g t)) := by
        have hg_eq : g t = Complex.exp (-((tiltedVar p 1 : ℂ) * (t : ℂ) ^ 2 / 2)) := by
          simp only [g, hσsq]; congr 1; push_cast; ring
        rw [hg_eq]
        refine h1.congr' ?_
        filter_upwards [hmem] with a ha; simp only [G, Set.indicator_of_mem ha]
      simpa only [sub_self] using hGt.sub (tendsto_const_nhds (x := g t))
    have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      hG_meas hG_bound hbound_int hG_lim
    simpa [ε] using hdct.const_mul (σ / (2 * Real.pi))
  have hlocal : ∀ a : ℕ, 1 ≤ a → ∀ i : ℕ,
      |σ * Real.sqrt (a : ℝ) * ((Ppoly p ^ a).coeff i / (p : ℝ) ^ a) -
        stdNormalPDF (((i : ℝ) - μ * (a : ℝ)) / (σ * Real.sqrt (a : ℝ)))| ≤ ε a := by
    intro a ha1 i
    have hapos : (0 : ℝ) < (a : ℝ) := by positivity
    have hsqpos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr hapos
    set y : ℝ := ((i : ℝ) - μ * (a : ℝ)) / (σ * Real.sqrt (a : ℝ))
    have hcoeff_int : ((σ * Real.sqrt (a : ℝ) * ((Ppoly p ^ a).coeff i / (p : ℝ) ^ a) : ℝ) : ℂ) =
        ((σ / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, G a t * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
      have hc1 := coeff_eq_integral a p i zero_lt_one
      simp only [Complex.ofReal_one, one_mul, one_pow, inv_one, mul_one] at hc1
      set J : ℂ := ∫ θ in (-Real.pi)..Real.pi,
        charFun p 1 θ ^ a *
          Complex.exp (-((y * σ * Real.sqrt (a : ℝ) : ℝ) : ℂ) * (θ : ℂ) * Complex.I)
      have hfactor : ∀ θ : ℝ,
          basePolyC p (Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
            Complex.exp (-(i : ℂ) * (θ : ℂ) * Complex.I) =
          ((p : ℂ) ^ a) * (charFun p 1 θ ^ a *
            Complex.exp (-((y * σ * Real.sqrt (a : ℝ) : ℝ) : ℂ) * (θ : ℂ) * Complex.I)) := by
        intro θ
        unfold charFun
        rw [basePoly_one, tiltedMean_one hp1, mul_pow, div_pow, ← Complex.exp_nat_mul]
        have hexp : Complex.exp ((a : ℂ) * (-((μ : ℂ)) * (θ : ℂ) * Complex.I)) *
            Complex.exp (-((y * σ * Real.sqrt (a : ℝ) : ℝ) : ℂ) * (θ : ℂ) * Complex.I) =
            Complex.exp (-(i : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1
          have hy : y * σ * Real.sqrt (a : ℝ) = (i : ℝ) - μ * (a : ℝ) := by
            simp only [y]; field_simp [hσ.ne', hsqpos.ne']
          rw [hy]; push_cast; ring
        have hpa : ((p : ℂ) ^ a) ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (by omega))
        simp only [Complex.ofReal_one, one_mul]
        calc basePolyC p (Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
              Complex.exp (-(i : ℂ) * (θ : ℂ) * Complex.I)
            = basePolyC p (Complex.exp ((θ : ℂ) * Complex.I)) ^ a *
              (Complex.exp ((a : ℂ) * (-((μ : ℂ)) * (θ : ℂ) * Complex.I)) *
                Complex.exp (-((y * σ * Real.sqrt (a : ℝ) : ℝ) : ℂ) * (θ : ℂ) * Complex.I)) := by
              rw [hexp]
          _ = _ := by field_simp [hpa]; simp only [μ]; push_cast; ring
      simp_rw [hfactor] at hc1
      rw [intervalIntegral.integral_const_mul] at hc1
      have hc1' : (((Ppoly p ^ a).coeff i : ℝ) : ℂ) = (1 / (2 * Real.pi : ℂ)) * ((p : ℂ) ^ a * J) := hc1
      have hcov : ∫ t : ℝ, G a t * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I) =
          (Real.sqrt (a : ℝ) : ℂ) * J := by
        have h1 : (fun t : ℝ => G a t * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)) =
            Set.indicator (Set.Ioc (-Real.pi * Real.sqrt a) (Real.pi * Real.sqrt a))
              (fun t : ℝ => charFun p 1 (t / Real.sqrt a) ^ a *
                Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)) := by
          funext t; simp [G, Set.indicator_mul_left]
        rw [h1, MeasureTheory.integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [mul_pos Real.pi_pos hsqpos])]
        have h2 := intervalIntegral.integral_comp_div
          (a := -Real.pi * Real.sqrt a) (b := Real.pi * Real.sqrt a) (c := Real.sqrt a) hsqpos.ne'
          (f := fun θ : ℝ => charFun p 1 θ ^ a *
            Complex.exp (-((y * σ * Real.sqrt (a : ℝ) : ℝ) : ℂ) * (θ : ℂ) * Complex.I))
        simp only [mul_div_cancel_right₀ _ hsqpos.ne', Complex.real_smul] at h2
        rw [← h2]
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only
        congr 2
        push_cast; field_simp [hsqpos.ne']
      rw [hcov]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.ofReal_ofNat]
      rw [hc1']
      have hpa : ((p : ℂ) ^ a) ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (by omega))
      field_simp [hpa]
    have hpdf_int : (stdNormalPDF y : ℂ) =
        ((σ / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, g t * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
      have hrew : ∀ t : ℝ, g t * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I) =
          Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 - ((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
        intro t; simp only [g, ← Complex.exp_add]; congr 1; ring
      simp_rw [hrew, gaussian_fourier σ y hσ]
      unfold stdNormalPDF
      push_cast
      have h2pi : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = (2 * Real.pi : ℂ) := by
        exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
      have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      field_simp [hsq, hσc]
      rw [h2pi]
    have hG_int : Integrable (fun t : ℝ => G a t * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)) volume := by
      have hcont_t : Continuous (fun t : ℝ => (1 : ℂ) * Complex.exp ((t / Real.sqrt (a : ℝ) : ℝ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).mul continuous_const))
      have hcont_in : Continuous (fun t : ℝ => charFun p 1 (t / Real.sqrt a) ^ a *
          Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)) := by
        unfold charFun basePolyC
        exact ((((continuous_finsetSum _ fun j _ => hcont_t.pow j).div_const _).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const _))).mul
              continuous_const))).pow a).mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      have heq : (fun t : ℝ => G a t * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)) =
          Set.indicator (Set.Ioc (-Real.pi * Real.sqrt a) (Real.pi * Real.sqrt a))
            (fun t : ℝ => charFun p 1 (t / Real.sqrt a) ^ a *
              Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)) := by
        funext t; simp [G, Set.indicator_mul_left]
      rw [heq]
      exact (hcont_in.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
    have hg_int : Integrable (fun t : ℝ => g t * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)) volume := by
      refine (integrable_exp_neg_mul_sq (b := σ ^ 2 / 2) (by positivity)).mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))).mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const))).aestronglyMeasurable
      · refine ae_of_all _ fun t => ?_
        rw [norm_mul]
        have hph : ‖Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
          rw [show -((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I = ((-(y * σ * t) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hph, mul_one]
        simp only [g, show -((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 = ((-(σ ^ 2 / 2) * t ^ 2 : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact le_rfl
    have hdiff_c : ((σ * Real.sqrt (a : ℝ) * ((Ppoly p ^ a).coeff i / (p : ℝ) ^ a) -
        stdNormalPDF y : ℝ) : ℂ) =
        ((σ / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, (G a t - g t) * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sub, hcoeff_int, hpdf_int, ← mul_sub, ← MeasureTheory.integral_sub hG_int hg_int]
      simp_rw [sub_mul]
    have hnorm := congrArg norm hdiff_c
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hnorm
    rw [hnorm]
    simp only [ε]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ‖∫ t : ℝ, (G a t - g t) * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖
        ≤ ∫ t : ℝ, ‖(G a t - g t) * Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, ‖G a t - g t‖ := by
          congr 1; funext t
          rw [norm_mul]
          have hph : ‖Complex.exp (-((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
            rw [show -((y * σ : ℝ) : ℂ) * (t : ℂ) * Complex.I = ((-(y * σ * t) : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hph, mul_one]
  let m : ℕ → ℕ := fun a => a * (p - 1) / 2
  have hmid : Tendsto (fun a : ℕ => partialSum a p (m a) / (p : ℝ) ^ a) atTop (𝓝 (1 / 2)) := by
    rw [Metric.tendsto_atTop]
    have hlim0 : Tendsto (fun a : ℕ => (stdNormalPDF 0 + ε a) / (σ * Real.sqrt (a : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds.add hε_lim).div_atTop
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ)
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 δ hδ
    refine ⟨max N 1, fun a ha => ?_⟩
    have haN : N ≤ a := le_trans (le_max_left _ _) ha
    have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
    have hsqpos : 0 < σ * Real.sqrt (a : ℝ) := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
    have hpa_pos : 0 < (p : ℝ) ^ a := by positivity
    rw [Real.dist_eq]
    have h1 := partialSum_mid_err hp1 a
    have h2 : |partialSum a p (m a) / (p : ℝ) ^ a - 1 / 2| ≤
        (Ppoly p ^ a).coeff (m a) / (p : ℝ) ^ a := by
      have : partialSum a p (m a) / (p : ℝ) ^ a - 1 / 2 =
          (partialSum a p (m a) - (p : ℝ) ^ a / 2) / (p : ℝ) ^ a := by field_simp [hpa_pos.ne']
      rw [this, abs_div, abs_of_pos hpa_pos]
      exact div_le_div_of_nonneg_right h1 hpa_pos.le
    have h3 := hlocal a ha1 (m a)
    have hpdf_le : stdNormalPDF (((m a : ℝ) - μ * (a : ℝ)) / (σ * Real.sqrt (a : ℝ))) ≤ stdNormalPDF 0 := by
      unfold stdNormalPDF
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      rw [Real.exp_le_exp]; nlinarith [sq_nonneg (((m a : ℝ) - μ * (a : ℝ)) / (σ * Real.sqrt (a : ℝ)))]
    have h4 : (Ppoly p ^ a).coeff (m a) / (p : ℝ) ^ a ≤
        (stdNormalPDF 0 + ε a) / (σ * Real.sqrt (a : ℝ)) := by
      rw [le_div_iff₀' hsqpos]
      linarith [(abs_le.mp h3).2]
    have h5 : (stdNormalPDF 0 + ε a) / (σ * Real.sqrt (a : ℝ)) < δ := by
      have hN' := hN a haN
      rw [Real.dist_eq, sub_zero] at hN'
      exact lt_of_le_of_lt (le_abs_self _) hN'
    exact lt_of_le_of_lt (h2.trans h4) h5
  have hrm : Tendsto (fun a : ℕ =>
      (partialSum a p (b a) - partialSum a p (m a)) / (p : ℝ) ^ a)
      atTop (𝓝 (∫ y in (0 : ℝ)..u, stdNormalPDF y)) := by
    let ypt : ℕ → ℕ → ℝ := fun a k => ((k : ℝ) - μ * (a : ℝ)) / (σ * Real.sqrt (a : ℝ))
    have hym_lim : Tendsto (fun a : ℕ => ypt a (m a)) atTop (𝓝 0) := by
      have hzero : Tendsto (fun a : ℕ => (1 : ℝ) / (σ * Real.sqrt (a : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
      filter_upwards [eventually_ge_atTop 1] with a ha1
      have hsqpos : 0 < σ * Real.sqrt (a : ℝ) := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
      rw [Real.norm_eq_abs]
      simp only [ypt]
      rw [abs_div, abs_of_pos hsqpos]
      apply div_le_div_of_nonneg_right _ hsqpos.le
      have h2m : 2 * m a ≤ a * (p - 1) ∧ a * (p - 1) ≤ 2 * m a + 1 := by simp only [m]; omega
      have hcast : ((a * (p - 1) : ℕ) : ℝ) = (a : ℝ) * ((p : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
      have h1 : 2 * (m a : ℝ) ≤ (a : ℝ) * ((p : ℝ) - 1) := by
        rw [← hcast]; exact_mod_cast h2m.1
      have h2 : (a : ℝ) * ((p : ℝ) - 1) ≤ 2 * (m a : ℝ) + 1 := by
        rw [← hcast]; exact_mod_cast h2m.2
      rw [abs_le]
      constructor <;> simp only [μ] <;> linarith
    have hint_lim : Tendsto (fun a : ℕ => ∫ y in (ypt a (m a))..(ypt a (b a)), stdNormalPDF y)
        atTop (𝓝 (∫ y in (0 : ℝ)..u, stdNormalPDF y)) := by
      have hcont_pdf : Continuous stdNormalPDF :=
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).div_const _
      have hcont_F : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..x, stdNormalPDF y) :=
        intervalIntegral.continuous_primitive (fun a b => hcont_pdf.intervalIntegrable a b) 0
      have hsplit : ∀ a : ℕ, ∫ y in (ypt a (m a))..(ypt a (b a)), stdNormalPDF y =
          (∫ y in (0 : ℝ)..(ypt a (b a)), stdNormalPDF y) -
          (∫ y in (0 : ℝ)..(ypt a (m a)), stdNormalPDF y) := by
        intro a
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_pdf.intervalIntegrable 0 (ypt a (m a)))
          (hcont_pdf.intervalIntegrable (ypt a (m a)) (ypt a (b a)))]
        ring
      simp_rw [hsplit]
      have h1 := (hcont_F.tendsto u).comp hb
      have h2 := (hcont_F.tendsto 0).comp hym_lim
      simpa using h1.sub h2
    have hstep_bound : ∀ a : ℕ, 1 ≤ a → ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
        |(∑ i ∈ Finset.Ico k₁ k₂, (Ppoly p ^ a).coeff (i + 1)) / (p : ℝ) ^ a -
          ∫ y in (ypt a k₁)..(ypt a k₂), stdNormalPDF y| ≤
        ((k₂ - k₁ : ℕ) : ℝ) / (σ * Real.sqrt (a : ℝ)) *
          (ε a + 1 / (σ * Real.sqrt (a : ℝ))) := by
      intro a ha1 k₁ k₂ hk
      have hsqpos : 0 < σ * Real.sqrt (a : ℝ) := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
      set h := 1 / (σ * Real.sqrt (a : ℝ))
      have hhpos : 0 < h := by positivity
      have hcont_pdf : Continuous stdNormalPDF :=
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).div_const _
      have htel : ∫ y in (ypt a k₁)..(ypt a k₂), stdNormalPDF y =
          ∑ i ∈ Finset.Ico k₁ k₂, ∫ y in (ypt a i)..(ypt a (i + 1)), stdNormalPDF y :=
        (intervalIntegral.sum_integral_adjacent_intervals_Ico hk
          fun i _ => hcont_pdf.intervalIntegrable _ _).symm
      rw [htel, Finset.sum_div, ← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.Ico k₁ k₂,
            ((Ppoly p ^ a).coeff (i + 1) / (p : ℝ) ^ a -
              ∫ y in (ypt a i)..(ypt a (i + 1)), stdNormalPDF y)|
          ≤ ∑ i ∈ Finset.Ico k₁ k₂,
            |(Ppoly p ^ a).coeff (i + 1) / (p : ℝ) ^ a -
              ∫ y in (ypt a i)..(ypt a (i + 1)), stdNormalPDF y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Ico k₁ k₂, (h * ε a + h ^ 2) := by
            apply sum_le_sum
            intro i _
            have hstep : ypt a (i + 1) - ypt a i = h := by
              simp only [ypt, h]; push_cast; field_simp [hsqpos.ne']; ring
            have hle_y : ypt a i ≤ ypt a (i + 1) := by linarith
            have h1 : |(Ppoly p ^ a).coeff (i + 1) / (p : ℝ) ^ a - h * stdNormalPDF (ypt a (i + 1))| ≤
                h * ε a := by
              have hloc := hlocal a ha1 (i + 1)
              have heq : (Ppoly p ^ a).coeff (i + 1) / (p : ℝ) ^ a - h * stdNormalPDF (ypt a (i + 1)) =
                  h * (σ * Real.sqrt (a : ℝ) * ((Ppoly p ^ a).coeff (i + 1) / (p : ℝ) ^ a) -
                    stdNormalPDF (ypt a (i + 1))) := by
                simp only [h]; field_simp [hsqpos.ne']
              rw [heq, abs_mul, abs_of_pos hhpos]
              exact mul_le_mul_of_nonneg_left hloc hhpos.le
            have h2 : |h * stdNormalPDF (ypt a (i + 1)) -
                ∫ y in (ypt a i)..(ypt a (i + 1)), stdNormalPDF y| ≤ h ^ 2 := by
              have hconst : h * stdNormalPDF (ypt a (i + 1)) =
                  ∫ _y in (ypt a i)..(ypt a (i + 1)), stdNormalPDF (ypt a (i + 1)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, hstep]
              rw [hconst, ← intervalIntegral.integral_sub
                (continuous_const.intervalIntegrable _ _) (hcont_pdf.intervalIntegrable _ _)]
              have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := h)
                (a := ypt a i) (b := ypt a (i + 1))
                (f := fun y => stdNormalPDF (ypt a (i + 1)) - stdNormalPDF y) (by
                  intro y hy
                  rw [Set.uIoc_of_le hle_y] at hy
                  rw [Real.norm_eq_abs]
                  exact (stdNormalPDF_lipschitz _ _).trans (by
                    rw [abs_of_nonneg (by linarith [hy.2])]; linarith [hy.1]))
              rw [Real.norm_eq_abs, hstep, abs_of_pos hhpos] at hnorm_le
              simpa only [sq] using hnorm_le
            calc |(Ppoly p ^ a).coeff (i + 1) / (p : ℝ) ^ a -
                  ∫ y in (ypt a i)..(ypt a (i + 1)), stdNormalPDF y|
                = |((Ppoly p ^ a).coeff (i + 1) / (p : ℝ) ^ a - h * stdNormalPDF (ypt a (i + 1))) +
                  (h * stdNormalPDF (ypt a (i + 1)) -
                    ∫ y in (ypt a i)..(ypt a (i + 1)), stdNormalPDF y)| := by congr 1; ring
              _ ≤ |(Ppoly p ^ a).coeff (i + 1) / (p : ℝ) ^ a - h * stdNormalPDF (ypt a (i + 1))| +
                  |h * stdNormalPDF (ypt a (i + 1)) -
                    ∫ y in (ypt a i)..(ypt a (i + 1)), stdNormalPDF y| := abs_add_le _ _
              _ ≤ h * ε a + h ^ 2 := add_le_add h1 h2
        _ = ((k₂ - k₁ : ℕ) : ℝ) / (σ * Real.sqrt (a : ℝ)) *
            (ε a + 1 / (σ * Real.sqrt (a : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            simp only [h]; ring
    have hdiff_zero : Tendsto (fun a : ℕ =>
        (partialSum a p (b a) - partialSum a p (m a)) / (p : ℝ) ^ a -
          ∫ y in (ypt a (m a))..(ypt a (b a)), stdNormalPDF y) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun a : ℕ =>
          |ypt a (b a) - ypt a (m a)| * (ε a + 1 / (σ * Real.sqrt (a : ℝ)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun a : ℕ => |ypt a (b a) - ypt a (m a)|) atTop (𝓝 |u - 0|) :=
          (continuous_abs.tendsto _).comp (hb.sub hym_lim)
        have h2 : Tendsto (fun a : ℕ => ε a + 1 / (σ * Real.sqrt (a : ℝ))) atTop (𝓝 0) := by
          have := hε_lim.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hσ))
          simpa only [Function.comp_def, add_zero] using this
        simpa only [mul_zero] using h1.mul h2
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
      filter_upwards [eventually_ge_atTop 1] with a ha1
      have hsqpos : 0 < σ * Real.sqrt (a : ℝ) := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
      rw [Real.norm_eq_abs]
      rcases le_total (m a) (b a) with hmb | hbm
      · have hsum_diff : partialSum a p (b a) - partialSum a p (m a) =
            ∑ i ∈ Finset.Ico (m a) (b a), (Ppoly p ^ a).coeff (i + 1) := by
          unfold partialSum
          have hsub : range (m a + 1) ⊆ range (b a + 1) := range_mono (Nat.succ_le_succ hmb)
          rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
          have hsdiff : range (b a + 1) \ range (m a + 1) = Finset.Ico (m a + 1) (b a + 1) := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hsdiff]
          exact Finset.sum_bij (fun k _ => k - 1)
            (fun k hk => by rw [Finset.mem_Ico] at hk ⊢; omega)
            (fun k₁ hk₁ k₂ hk₂ heq => by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
            (fun i hi => ⟨i + 1, by rw [Finset.mem_Ico] at hi ⊢; omega, by omega⟩)
            (fun k hk => by rw [Finset.mem_Ico] at hk; congr 1; omega)
        rw [hsum_diff]
        have hlen : (((b a - m a : ℕ) : ℝ) / (σ * Real.sqrt (a : ℝ))) = |ypt a (b a) - ypt a (m a)| := by
          rw [Nat.cast_sub hmb]
          have heq : ((b a : ℝ) - (m a : ℝ)) / (σ * Real.sqrt (a : ℝ)) = ypt a (b a) - ypt a (m a) := by
            simp only [ypt]; ring
          rw [heq, abs_of_nonneg]
          rw [← heq]
          exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hmb)) hsqpos.le
        rw [← hlen]
        exact hstep_bound a ha1 (m a) (b a) hmb
      · have hsum_diff : partialSum a p (m a) - partialSum a p (b a) =
            ∑ i ∈ Finset.Ico (b a) (m a), (Ppoly p ^ a).coeff (i + 1) := by
          unfold partialSum
          have hsub : range (b a + 1) ⊆ range (m a + 1) := range_mono (Nat.succ_le_succ hbm)
          rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
          have hsdiff : range (m a + 1) \ range (b a + 1) = Finset.Ico (b a + 1) (m a + 1) := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hsdiff]
          exact Finset.sum_bij (fun k _ => k - 1)
            (fun k hk => by rw [Finset.mem_Ico] at hk ⊢; omega)
            (fun k₁ hk₁ k₂ hk₂ heq => by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
            (fun i hi => ⟨i + 1, by rw [Finset.mem_Ico] at hi ⊢; omega, by omega⟩)
            (fun k hk => by rw [Finset.mem_Ico] at hk; congr 1; omega)
        rw [intervalIntegral.integral_symm (a := ypt a (b a)) (b := ypt a (m a))]
        rw [show (partialSum a p (b a) - partialSum a p (m a)) / (p : ℝ) ^ a -
            -∫ y in (ypt a (b a))..(ypt a (m a)), stdNormalPDF y =
            -((partialSum a p (m a) - partialSum a p (b a)) / (p : ℝ) ^ a -
              ∫ y in (ypt a (b a))..(ypt a (m a)), stdNormalPDF y) by ring, abs_neg, hsum_diff]
        have hlen : (((m a - b a : ℕ) : ℝ) / (σ * Real.sqrt (a : ℝ))) = |ypt a (b a) - ypt a (m a)| := by
          rw [Nat.cast_sub hbm]
          have heq : ((m a : ℝ) - (b a : ℝ)) / (σ * Real.sqrt (a : ℝ)) = -(ypt a (b a) - ypt a (m a)) := by
            simp only [ypt]; ring
          rw [heq, abs_sub_comm, abs_of_nonneg]
          · ring
          · rw [show ypt a (m a) - ypt a (b a) = ((m a : ℝ) - (b a : ℝ)) / (σ * Real.sqrt (a : ℝ)) by
              simp only [ypt]; ring]
            exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hbm)) hsqpos.le
        rw [← hlen]
        exact hstep_bound a ha1 (b a) (m a) hbm
    simpa [sub_add_cancel] using hdiff_zero.add hint_lim
  have hfinal := hmid.add hrm
  refine hfinal.congr fun a => ?_
  ring

/-! Section 7: Assembly of all parts -/

theorem main_proof :
    (∀ p : ℕ, 1 ≤ p →
      (∀ a : ℕ, partialSum a p 0 = 1) ∧
      (∀ a b : ℕ, a * (p - 1) ≤ b → partialSum a p b = (p : ℝ) ^ a)) ∧
    (∀ p : ℕ, 2 ≤ p →
      (∀ α : ℝ, 0 < α → α < (p : ℝ) - 1 →
        ∃! x : ℝ, 0 < x ∧ tiltedMean p x = α) ∧
      (∀ α : ℝ, 0 < α → α < ((p : ℝ) - 1) / 2 →
        (∀ b : ℕ → ℕ, Tendsto (fun a : ℕ => (b a : ℝ) / (a : ℝ)) atTop (𝓝 α) →
          ∀ x : ℕ → ℝ, (∀ᶠ a in atTop, 0 < x a ∧ tiltedMean p (x a) = (b a : ℝ) / (a : ℝ)) →
            Tendsto (fun a : ℕ =>
              partialSum a p (b a) /
                (basePoly p (x a) ^ a /
                  (x a ^ b a * (1 - x a) * Real.sqrt (2 * Real.pi * tiltedVar p (x a) * (a : ℝ)))))
              atTop (𝓝 1)) ∧
        (∀ x : ℝ, 0 < x → tiltedMean p x = α →
          ∀ b : ℕ → ℕ,
            Tendsto (fun a : ℕ => ((b a : ℝ) - α * (a : ℝ)) / Real.sqrt (a : ℝ)) atTop (𝓝 0) →
            Tendsto (fun a : ℕ =>
              partialSum a p (b a) /
                (basePoly p x ^ a /
                  (x ^ b a * (1 - x) * Real.sqrt (2 * Real.pi * tiltedVar p x * (a : ℝ)))))
              atTop (𝓝 1))) ∧
      (∀ u : ℝ, ∀ b : ℕ → ℕ,
        Tendsto (fun a : ℕ =>
          ((b a : ℝ) - ((p : ℝ) - 1) / 2 * (a : ℝ)) /
            (Real.sqrt (tiltedVar p 1) * Real.sqrt (a : ℝ))) atTop (𝓝 u) →
        Tendsto (fun a : ℕ => partialSum a p (b a) / (p : ℝ) ^ a) atTop
          (𝓝 (1 / 2 + ∫ y in (0 : ℝ)..u, Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)))) ∧
      (∀ α : ℝ, ((p : ℝ) - 1) / 2 < α →
        (∀ b : ℕ → ℕ, Tendsto (fun a : ℕ => (b a : ℝ) / (a : ℝ)) atTop (𝓝 α) →
          Tendsto (fun a : ℕ => partialSum a p (b a) / (p : ℝ) ^ a) atTop (𝓝 1)) ∧
        (α < (p : ℝ) - 1 →
          (∀ b : ℕ → ℕ, Tendsto (fun a : ℕ => (b a : ℝ) / (a : ℝ)) atTop (𝓝 α) →
            ∀ x : ℕ → ℝ, (∀ᶠ a in atTop, 0 < x a ∧ tiltedMean p (x a) = (b a : ℝ) / (a : ℝ)) →
              Tendsto (fun a : ℕ =>
                ((p : ℝ) ^ a - partialSum a p (b a)) /
                  (basePoly p (x a) ^ a /
                    (x a ^ b a * (x a - 1) * Real.sqrt (2 * Real.pi * tiltedVar p (x a) * (a : ℝ)))))
                atTop (𝓝 1)) ∧
          (∀ x : ℝ, 0 < x → tiltedMean p x = α →
            ∀ b : ℕ → ℕ,
              Tendsto (fun a : ℕ => ((b a : ℝ) - α * (a : ℝ)) / Real.sqrt (a : ℝ)) atTop (𝓝 0) →
              Tendsto (fun a : ℕ =>
                ((p : ℝ) ^ a - partialSum a p (b a)) /
                  (basePoly p x ^ a /
                    (x ^ b a * (x - 1) * Real.sqrt (2 * Real.pi * tiltedVar p x * (a : ℝ)))))
                atTop (𝓝 1))))) := by
  refine ⟨fun p hp => ⟨partialSum_zero hp, fun a b hb => partialSum_eq_pow_of_ge hp hb⟩, ?_⟩
  intro p hp
  have hp1 : 1 ≤ p := by omega
  refine ⟨fun α hα0 hα1 => saddle_existsUnique hp hα0 hα1, ?_, ?_, ?_⟩
  · intro α hα0 hα1
    have hα_lt : α < (p : ℝ) - 1 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    obtain ⟨x₀, ⟨hx₀0, hx₀m⟩, _⟩ := saddle_existsUnique hp hα0 hα_lt
    have hx₀1 : x₀ < 1 := saddle_lt_one_of_lt hp hx₀0 (by linarith)
    refine ⟨?_, ?_⟩
    · intro b hb x hx
      have hxlim : Tendsto x atTop (𝓝 x₀) := by
        refine tendsto_saddle_of_tendsto_tiltedMean hp hx₀0 (hx.mono fun a h => h.1) ?_
        rw [hx₀m]
        exact hb.congr' (hx.mono fun a h => h.2.symm)
      have hb0 : Tendsto (fun a : ℕ => ((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ))
          atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx, eventually_ge_atTop 1] with a ⟨_, hxm⟩ ha1
        have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hxm, div_mul_cancel₀ _ ha0, sub_self, zero_div]
      exact master_lower_tail hp hx₀0 hx₀1 hxlim hb0
    · intro x hx0 hxm b hb
      have hx1 : x < 1 := saddle_lt_one_of_lt hp hx0 (by linarith)
      rw [← hxm] at hb
      exact master_lower_tail hp hx0 hx1 tendsto_const_nhds hb
  · intro u b hb
    exact central_limit_regime hp u b hb
  · intro α hα
    refine ⟨fun b hb => upper_tail_ratio_one hp hα hb, ?_⟩
    intro hα_lt
    obtain ⟨x₀, ⟨hx₀0, hx₀m⟩, _⟩ := saddle_existsUnique hp (by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith) hα_lt
    have hx₀1 : 1 < x₀ := saddle_gt_one_of_gt hp hx₀0 (by linarith)
    have hupper_from_master :
        ∀ (x : ℕ → ℝ) (b : ℕ → ℕ),
          Tendsto x atTop (𝓝 x₀) →
          Tendsto (fun a : ℕ => (b a : ℝ) / (a : ℝ)) atTop (𝓝 α) →
          Tendsto (fun a : ℕ => ((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ))
            atTop (𝓝 0) →
          Tendsto (fun a : ℕ =>
            ((p : ℝ) ^ a - partialSum a p (b a)) /
              (basePoly p (x a) ^ a /
                (x a ^ b a * (x a - 1) * Real.sqrt (2 * Real.pi * tiltedVar p (x a) * (a : ℝ)))))
            atTop (𝓝 1) := by
      intro x b hxlim hb_ratio hb_dev
      let y : ℕ → ℝ := fun a => (x a)⁻¹
      let b' : ℕ → ℕ := fun a => a * (p - 1) - b a - 1
      have hy0 : 0 < x₀⁻¹ := inv_pos.mpr hx₀0
      have hy1 : x₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx₀1
      have hylim : Tendsto y atTop (𝓝 x₀⁻¹) := hxlim.inv₀ hx₀0.ne'
      have hlt_deg : ∀ᶠ a : ℕ in atTop, b a < a * (p - 1) := by
        filter_upwards [hb_ratio.eventually (eventually_lt_nhds hα_lt), eventually_ge_atTop 1] with a hba ha1
        have hapos : (0 : ℝ) < (a : ℝ) := by positivity
        have h1 : (b a : ℝ) < ((p : ℝ) - 1) * (a : ℝ) := (div_lt_iff₀ hapos).mp hba
        have hcast : ((a * (p - 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * (a : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]; ring
        rw [← hcast] at h1
        exact_mod_cast h1
      have hb'_dev : Tendsto (fun a : ℕ =>
          ((b' a : ℝ) - tiltedMean p (y a) * (a : ℝ)) / Real.sqrt (a : ℝ)) atTop (𝓝 0) := by
        have hzero : Tendsto (fun a : ℕ =>
            -(((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ)) -
              (1 : ℝ) / Real.sqrt (a : ℝ)) atTop (𝓝 0) := by
          have := hb_dev.neg.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
          simpa only [Function.comp_def, neg_zero, sub_zero] using this
        refine hzero.congr' ?_
        filter_upwards [hlt_deg, hxlim.eventually (Ioi_mem_nhds hx₀0)] with a hba hxa
        simp only [b', y]
        rw [tiltedMean_inv hp1 hxa]
        have hcast : ((a * (p - 1) - b a - 1 : ℕ) : ℝ) =
            (a : ℝ) * ((p : ℝ) - 1) - (b a : ℝ) - 1 := by
          have h1 : b a + 1 ≤ a * (p - 1) := hba
          rw [Nat.cast_sub (by omega), Nat.cast_sub hba.le, Nat.cast_mul,
            Nat.cast_sub hp1, Nat.cast_one]
        rw [hcast]
        ring
      have hmas := master_lower_tail hp hy0 hy1 hylim hb'_dev
      refine hmas.congr' ?_
      filter_upwards [hlt_deg, hxlim.eventually (Ioi_mem_nhds hx₀0),
        hxlim.eventually (Ioi_mem_nhds hx₀1)] with a hba hxa0 hxa1
      rw [partialSum_compl hp1 hba]
      simp only [y, b']
      rw [tiltedVar_inv hp1 hxa0, basePoly_inv hp1 hxa0.ne']
      congr 1
      have hxa_ne : x a ≠ 0 := hxa0.ne'
      have hxa1_ne : x a - 1 ≠ 0 := by linarith
      have hpow_z : (x a ^ (-(p - 1 : ℤ))) ^ a = (x a ^ (a * (p - 1)))⁻¹ := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_neg]
        congr 1
        have hp1z : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [Nat.cast_mul, hp1z]; ring
      have hpow_b : (x a)⁻¹ ^ (a * (p - 1) - b a - 1) =
          (x a ^ (a * (p - 1)))⁻¹ * x a ^ (b a + 1) := by
        rw [inv_pow]
        have hsub : (a * (p - 1) - b a - 1) + (b a + 1) = a * (p - 1) := by omega
        have : x a ^ (a * (p - 1)) = x a ^ (a * (p - 1) - b a - 1) * x a ^ (b a + 1) := by
          rw [← pow_add, hsub]
        rw [this, mul_inv]
        have hne1 : x a ^ (a * (p - 1) - b a - 1) ≠ 0 := pow_ne_zero _ hxa_ne
        have hne2 : x a ^ (b a + 1) ≠ 0 := pow_ne_zero _ hxa_ne
        field_simp [hne1, hne2]
      rw [mul_pow, hpow_z, hpow_b, pow_succ]
      have hne_ap : x a ^ (a * (p - 1)) ≠ 0 := pow_ne_zero _ hxa_ne
      have hne_b : x a ^ b a ≠ 0 := pow_ne_zero _ hxa_ne
      field_simp [hne_ap, hne_b, hxa_ne, hxa1_ne]
    refine ⟨?_, ?_⟩
    · intro b hb x hx
      have hxlim : Tendsto x atTop (𝓝 x₀) := by
        refine tendsto_saddle_of_tendsto_tiltedMean hp hx₀0 (hx.mono fun a h => h.1) ?_
        rw [hx₀m]
        exact hb.congr' (hx.mono fun a h => h.2.symm)
      have hb_dev : Tendsto (fun a : ℕ => ((b a : ℝ) - tiltedMean p (x a) * (a : ℝ)) / Real.sqrt (a : ℝ))
          atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx, eventually_ge_atTop 1] with a ⟨_, hxm⟩ ha1
        have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hxm, div_mul_cancel₀ _ ha0, sub_self, zero_div]
      exact hupper_from_master x b hxlim hb hb_dev
    · intro x hx0 hxm b hb_dev
      have hxeq : x = x₀ := (tiltedMean_strictMonoOn hp).injOn hx0 hx₀0 (hxm.trans hx₀m.symm)
      subst hxeq
      have hb_ratio : Tendsto (fun a : ℕ => (b a : ℝ) / (a : ℝ)) atTop (𝓝 α) := by
        have h1 : Tendsto (fun a : ℕ =>
            (((b a : ℝ) - α * (a : ℝ)) / Real.sqrt (a : ℝ)) / Real.sqrt (a : ℝ)) atTop (𝓝 0) :=
          hb_dev.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        have h2 := h1.add (tendsto_const_nhds (x := α))
        rw [zero_add] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with a ha1
        have hapos : (0 : ℝ) < (a : ℝ) := by positivity
        rw [div_div, Real.mul_self_sqrt hapos.le]
        field_simp [hapos.ne']
        ring
      rw [← hxm] at hb_dev
      exact hupper_from_master (fun _ => x) b tendsto_const_nhds hb_ratio hb_dev

end

end OMA.P_mo_492531_c3

theorem OMA.solution : type_of% @OMA.S_mo_492531_c3.main :=
  OMA.P_mo_492531_c3.main_proof
