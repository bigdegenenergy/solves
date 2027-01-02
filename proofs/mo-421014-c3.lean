import OMAStatements.S_mo_421014_c3

/-!
Proof of `OMA.S_mo_421014_c3.main`.

The proof of `bernNonzero` and the odd-index Eisenstein-series Fourier expansion (`part1`) is
adapted from `mo-421014-c2`. The remaining parts establish:
- uniqueness of `σ_k(0) = ζ(-k) / 2` from weight-`(k+1)` modularity (`k ≥ 3` odd) and weight-`2`
  quasimodularity (`k = 1`),
- the general Cauchy-product convolution rule, modularity uniqueness of convolution generating
  functions for all odd `a, b ≥ 3`, and exact uniqueness for the Ramanujan convolution identities
  of weights `8` and `10` via `ModularForm.dimension_level_one`,
- a unified real-analytic 1-step trapezoidal rule characterization of the `t → 0⁺` asymptotic
  constant term of `∑_{n ≥ 1} σ_k(n) e^{-nt}` for all `k : ℕ` (including `k = 0` and positive
  even `k`).
-/

namespace OMA.P_mo_421014_c3

open Complex UpperHalfPlane EisensteinSeries ModularForm Filter Topology MeasureTheory
open scoped Real ArithmeticFunction.sigma MatrixGroups ModularForm
open OMA.S_mo_421014_c3

lemma sigma_le_pow (k n : ℕ) : σ k n ≤ n ^ (k + 1) := by
  rcases n with _ | n
  · simp
  · rw [ArithmeticFunction.sigma_apply]
    calc ∑ d ∈ (n + 1).divisors, d ^ k
        ≤ ∑ _d ∈ (n + 1).divisors, (n + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.succ_pos n) (Nat.dvd_of_mem_divisors hd)) k
      _ = (n + 1).divisors.card * (n + 1) ^ k := by simp
      _ ≤ (n + 1) * (n + 1) ^ k := by
          apply Nat.mul_le_mul_right
          calc (n + 1).divisors.card
              ≤ (Finset.Icc 1 (n + 1)).card := by
                apply Finset.card_le_card
                intro d hd
                rw [Finset.mem_Icc]
                exact ⟨Nat.pos_of_mem_divisors hd,
                  Nat.le_of_dvd (Nat.succ_pos n) (Nat.dvd_of_mem_divisors hd)⟩
            _ = n + 1 := by simp
      _ = (n + 1) ^ (k + 1) := by rw [pow_succ']

lemma norm_extSigma_le (k : ℕ) (c : ℂ) (n : ℕ) :
    ‖extSigma k c n‖ ≤ max ‖c‖ 1 * ((n : ℝ) ^ (k + 1) + 1) := by
  rcases n with _ | n
  · simp [extSigma]
  · simp only [extSigma, Complex.norm_natCast]
    have h1 : (σ k (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by
      exact_mod_cast sigma_le_pow k (n + 1)
    have h2 : (1 : ℝ) ≤ max ‖c‖ 1 := le_max_right ‖c‖ 1
    have h3 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by positivity
    nlinarith

lemma summable_norm_extSigma_mul_pow (k : ℕ) (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖extSigma k c n * q ^ n‖) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (k + 1) * ‖q‖ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (k + 1) (by simpa using hq)
  have h2 : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_norm_lt_one (by simpa using hq)
  have h3 : Summable (fun n : ℕ => max ‖c‖ 1 * (((n : ℝ) ^ (k + 1) + 1) * ‖q‖ ^ n)) := by
    refine (h1.add h2).mul_left (max ‖c‖ 1) |>.congr (fun n => by ring)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h3
  rw [norm_mul, norm_pow]
  calc ‖extSigma k c n‖ * ‖q‖ ^ n
      ≤ max ‖c‖ 1 * ((n : ℝ) ^ (k + 1) + 1) * ‖q‖ ^ n := by
        gcongr; exact norm_extSigma_le k c n
    _ = max ‖c‖ 1 * (((n : ℝ) ^ (k + 1) + 1) * ‖q‖ ^ n) := by ring

lemma norm_exp_two_pi_I_lt_one (z : ℍ) : ‖exp (2 * π * Complex.I * z)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * π * Complex.I * (z : ℂ)).re = -(2 * π * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, z.im_pos])

lemma sigmaSeries_eq_add_pnat (k : ℕ) (c : ℂ) (z : ℍ) :
    sigmaSeries k c z =
      c + ∑' n : ℕ+, (σ k n : ℂ) * exp (2 * π * Complex.I * z) ^ (n : ℕ) := by
  unfold sigmaSeries
  have hsum : Summable (fun n : ℕ => extSigma k c n * exp (2 * π * Complex.I * z) ^ n) :=
    (summable_norm_extSigma_mul_pow k c (norm_exp_two_pi_I_lt_one z)).of_norm
  rw [hsum.tsum_eq_zero_add]
  simp only [extSigma, pow_zero, mul_one]
  congr 1
  exact Equiv.tsum_eq Equiv.pnatEquivNat.symm
    (fun n : ℕ+ => (σ k n : ℂ) * exp (2 * π * Complex.I * z) ^ (n : ℕ))

lemma sigmaSeries_sub (k : ℕ) (c c' : ℂ) (z : ℍ) :
    sigmaSeries k c z - sigmaSeries k c' z = c - c' := by
  rw [sigmaSeries_eq_add_pnat, sigmaSeries_eq_add_pnat]
  ring

-- Reused from mo-421014-c2
lemma bernNonzero (k : ℕ) (hk : Odd k) :
    (bernoulli (k + 1) : ℂ) ≠ 0 := by
  obtain ⟨m, rfl⟩ := hk
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
  have hz : riemannZeta (2 * ((m + 1 : ℕ) : ℂ)) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith [Nat.cast_nonneg (α := ℝ) m])
  intro he
  rw [riemannZeta_two_mul_nat (Nat.succ_ne_zero m), he, mul_zero, zero_div] at hz
  exact hz rfl

lemma zeta_neg_odd_div_two_ne_zero (k : ℕ) (hk : Odd k) :
    riemannZeta (-(k : ℂ)) / 2 ≠ 0 := by
  rw [riemannZeta_neg_nat_eq_bernoulli, hk.neg_one_pow]
  have hb := bernNonzero k hk
  have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  intro h
  have : -(bernoulli (k + 1) : ℂ) = 0 := by
    have h1 : (-1 : ℂ) * (bernoulli (k + 1) : ℂ) / ((k : ℂ) + 1) = 0 := by
      linear_combination 2 * h
    rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · linear_combination h1
    · exact absurd h1 hn
  exact hb (neg_eq_zero.mp this)

lemma part1 (k : ℕ) (hk : Odd k) (z : ℍ) :
    sigmaSeries k (riemannZeta (-(k : ℂ)) / 2) z =
      riemannZeta (-(k : ℂ)) / 2 * (if h : 3 ≤ k + 1 then E h z else E2 z) := by
  rw [sigmaSeries_eq_add_pnat]
  symm
  rw [riemannZeta_neg_nat_eq_bernoulli, hk.neg_one_pow]
  split
  next h =>
    have hev : Even (k + 1) := hk.add_one
    rw [q_expansion_bernoulli h hev z]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, zpow_natCast]
    have hb := bernNonzero k hk
    have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
    ring
  next h =>
    have h1 : k = 1 := by obtain ⟨m, hm⟩ := hk; omega
    subst k
    rw [E2_eq_tsum_cexp]
    norm_num [bernoulli_two]
    ring

lemma slash_S_apply (f : ℍ → ℂ) (k : ℤ) (z : ℍ) :
    (f ∣[k] ModularGroup.S) z = f (ModularGroup.S • z) * (z : ℂ) ^ (-k) := by
  rw [ModularForm.SL_slash_apply]
  have h10 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 1 := by
    change (ModularGroup.S.1.map (Int.castRingHom ℝ)) 1 0 = 1
    simp [ModularGroup.S]
  have h11 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S : Matrix (Fin 2) (Fin 2) ℝ) 1 1) = 0 := by
    change (ModularGroup.S.1.map (Int.castRingHom ℝ)) 1 1 = 0
    simp [ModularGroup.S]
  simp [UpperHalfPlane.denom, h10, h11]

lemma part2 (k : ℕ) (hk : Odd k) (h3 : 3 ≤ k + 1) (c : ℂ) :
    (∀ g : SL(2, ℤ), ∀ z : ℍ, (sigmaSeries k c ∣[(k + 1 : ℤ)] g) z = sigmaSeries k c z) ↔
      c = riemannZeta (-(k : ℂ)) / 2 := by
  constructor
  · intro hmod
    set c0 := riemannZeta (-(k : ℂ)) / 2
    have h0 : ∀ g : SL(2, ℤ), ∀ z : ℍ,
        (sigmaSeries k c0 ∣[(k + 1 : ℤ)] g) z = sigmaSeries k c0 z := by
      intro g z
      have hfun : sigmaSeries k c0 = c0 • ((E h3 : ModularForm 𝒮ℒ (k + 1)) : ℍ → ℂ) := by
        ext w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [part1 k hk w, dif_pos h3]
      rw [hfun, ModularForm.SL_smul_slash]
      have hE := SlashInvariantForm.slash_action_eqn (E h3)
        (Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g, rfl⟩
      exact congrArg (fun fn => c0 * fn z) hE
    set z0 : ℍ := ⟨2 * Complex.I, by simp⟩
    have hS := hmod ModularGroup.S z0
    have hS0 := h0 ModularGroup.S z0
    rw [slash_S_apply] at hS hS0
    have hdiff : (c - c0) * (z0 : ℂ) ^ (-(k + 1 : ℤ)) = c - c0 := by
      have h1 := congrArg₂ (· - ·) hS hS0
      rw [← sub_mul, sigmaSeries_sub, sigmaSeries_sub] at h1
      exact h1
    have hpow : (z0 : ℂ) ^ (-(k + 1 : ℤ)) ≠ 1 := by
      intro heq
      have hnorm := congrArg norm heq
      rw [norm_zpow, norm_one] at hnorm
      have hz0norm : ‖(z0 : ℂ)‖ = 2 := by simp [z0]
      rw [hz0norm, zpow_neg, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast] at hnorm
      have : (2 : ℝ) ^ (k + 1) = 1 := by
        rw [inv_eq_one] at hnorm
        exact hnorm
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (k + 1) := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      linarith
    have : (c - c0) * ((z0 : ℂ) ^ (-(k + 1 : ℤ)) - 1) = 0 := by linear_combination hdiff
    rcases mul_eq_zero.mp this with hcc | hcontra
    · exact sub_eq_zero.mp hcc
    · exact absurd (sub_eq_zero.mp hcontra) hpow
  · rintro rfl g z
    have hfun : sigmaSeries k (riemannZeta (-(k : ℂ)) / 2) =
        (riemannZeta (-(k : ℂ)) / 2) • ((E h3 : ModularForm 𝒮ℒ (k + 1)) : ℍ → ℂ) := by
      ext w
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [part1 k hk w, dif_pos h3]
    rw [hfun, ModularForm.SL_smul_slash]
    have hE := SlashInvariantForm.slash_action_eqn (E h3)
      (Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g, rfl⟩
    exact congrArg (fun fn => (riemannZeta (-(k : ℂ)) / 2) * fn z) hE

lemma part3_aux (z : ℍ) :
    sigmaSeries 1 (riemannZeta (-1) / 2) (ModularGroup.S • z) =
      (z : ℂ) ^ 2 * sigmaSeries 1 (riemannZeta (-1) / 2) z +
        (-(riemannZeta (-1) / 2) * (1 / (2 * riemannZeta 2)) * (2 * π * Complex.I)) * (z : ℂ) := by
  have h1 : ∀ w : ℍ, sigmaSeries 1 (riemannZeta (-1) / 2) w = (riemannZeta (-1) / 2) * E2 w := by
    intro w
    have := part1 1 (by decide) w
    simp at this
    exact this
  rw [h1, h1]
  have hE2 := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) z
  rw [slash_S_apply] at hE2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2_S] at hE2
  have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hE2' : E2 (ModularGroup.S • z) =
      (z : ℂ) ^ 2 * E2 z - (1 / (2 * riemannZeta 2)) * (2 * π * Complex.I) * (z : ℂ) := by
    have hm := congrArg (· * (z : ℂ) ^ 2) hE2
    rw [mul_assoc, show (z : ℂ) ^ (-(2 : ℤ)) * (z : ℂ) ^ 2 = 1 by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
          inv_mul_cancel₀ (pow_ne_zero 2 hz)], mul_one] at hm
    rw [hm]
    field_simp [hz]
  rw [hE2']
  ring

lemma part3 (c : ℂ) :
    (∃ A : ℂ, ∀ z : ℍ,
      sigmaSeries 1 c (ModularGroup.S • z) =
        (z : ℂ) ^ 2 * sigmaSeries 1 c z + A * (z : ℂ)) ↔
      c = riemannZeta (-1) / 2 := by
  constructor
  · rintro ⟨A, hA⟩
    set c0 := riemannZeta (-1) / 2
    set A0 := -(riemannZeta (-1) / 2) * (1 / (2 * riemannZeta 2)) * (2 * π * Complex.I)
    have hdiff : ∀ z : ℍ, c - c0 = (z : ℂ) ^ 2 * (c - c0) + (A - A0) * (z : ℂ) := by
      intro z
      have h1 := hA z
      have h2 := part3_aux z
      have h3 := congrArg₂ (· - ·) h1 h2
      rw [sigmaSeries_sub] at h3
      have h4 := sigmaSeries_sub 1 c c0 z
      linear_combination h3 + (z : ℂ) ^ 2 * h4
    have hi := hdiff ⟨Complex.I, by simp⟩
    have h2i := hdiff ⟨2 * Complex.I, by simp⟩
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h2I2 : (2 * Complex.I) ^ 2 = -4 := by linear_combination 4 * hI2
    change c - c0 = Complex.I ^ 2 * (c - c0) + (A - A0) * Complex.I at hi
    change c - c0 = (2 * Complex.I) ^ 2 * (c - c0) + (A - A0) * (2 * Complex.I) at h2i
    rw [hI2] at hi
    rw [h2I2] at h2i
    have : c - c0 = 0 := by linear_combination h2i - 2 * hi
    exact sub_eq_zero.mp this
  · rintro rfl
    exact ⟨_, part3_aux⟩

lemma part4 (a b : ℕ) (c_a c_b : ℂ) (z : ℍ) :
    sigmaSeries a c_a z * sigmaSeries b c_b z =
      ∑' n : ℕ, sigmaConv a b c_a c_b n * exp (2 * π * Complex.I * z) ^ n := by
  unfold sigmaSeries sigmaConv
  have hq := norm_exp_two_pi_I_lt_one z
  have ha := summable_norm_extSigma_mul_pow a c_a hq
  have hb := summable_norm_extSigma_mul_pow b c_b hq
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hb]
  congr 1; ext n
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  have hmn : m + (n - m) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)
  calc extSigma a c_a m * exp (2 * π * Complex.I * z) ^ m *
        (extSigma b c_b (n - m) * exp (2 * π * Complex.I * z) ^ (n - m))
      = extSigma a c_a m * extSigma b c_b (n - m) *
        (exp (2 * π * Complex.I * z) ^ m * exp (2 * π * Complex.I * z) ^ (n - m)) := by ring
    _ = extSigma a c_a m * extSigma b c_b (n - m) * exp (2 * π * Complex.I * z) ^ n := by
        rw [← pow_add, hmn]

lemma sigmaSeries_tail_bound (k : ℕ) (c : ℂ) :
    ∃ C : ℝ, ∀ (y : ℝ) (hy : 1 ≤ y),
      ‖sigmaSeries k c ⟨Complex.I * y, by simp; linarith⟩ - c‖ ≤ C * Real.exp (-2 * π * y) := by
  set r0 : ℝ := Real.exp (-2 * π)
  have hr0_pos : 0 < r0 := Real.exp_pos _
  have hr0_lt : r0 < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hsum : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (k + 1) * r0 ^ m) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (k + 1)
      (by rwa [Real.norm_of_nonneg hr0_pos.le])
    have h3 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (k + 1) * r0 ^ (m + 1)) :=
      h1.comp_injective Nat.succ_injective
    exact (h3.mul_right r0⁻¹).congr (fun m => by
      field_simp [hr0_pos.ne']; rw [pow_succ'])
  refine ⟨∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (k + 1) * r0 ^ m, fun y hy => ?_⟩
  set z : ℍ := ⟨Complex.I * y, by simp; linarith⟩
  rw [sigmaSeries_eq_add_pnat, add_sub_cancel_left]
  set q : ℂ := exp (2 * π * Complex.I * z)
  have hqn : ‖q‖ = Real.exp (-2 * π * y) := by
    rw [Complex.norm_exp]
    have : (2 * π * Complex.I * (z : ℂ)).re = -2 * π * y := by
      simp [z, Complex.mul_re, Complex.mul_im]
    rw [this]
  have hsum_q : Summable (fun n : ℕ+ => ‖(σ k n : ℂ) * q ^ (n : ℕ)‖) := by
    have h := summable_norm_extSigma_mul_pow k c (norm_exp_two_pi_I_lt_one z)
    have h' := h.comp_injective PNat.coe_injective
    refine h'.congr (fun n => ?_)
    have hn : (n : ℕ) = (n : ℕ) - 1 + 1 := (Nat.sub_add_cancel n.pos).symm
    change ‖extSigma k c (n : ℕ) * q ^ (n : ℕ)‖ = ‖(σ k (n : ℕ) : ℂ) * q ^ (n : ℕ)‖
    conv_lhs => rw [hn]
    simp [extSigma, ← hn]
  have htsum_le := norm_tsum_le_tsum_norm hsum_q
  calc ‖∑' n : ℕ+, (σ k n : ℂ) * q ^ (n : ℕ)‖
      ≤ ∑' n : ℕ+, ‖(σ k n : ℂ) * q ^ (n : ℕ)‖ := htsum_le
    _ = ∑' m : ℕ, ‖(σ k (m + 1) : ℂ) * q ^ (m + 1)‖ := by
        symm
        exact Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun n : ℕ+ => ‖(σ k n : ℂ) * q ^ (n : ℕ)‖)
    _ ≤ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (k + 1) * r0 ^ m * Real.exp (-2 * π * y) := by
        apply Summable.tsum_le_tsum _
          (hsum_q.comp_injective Equiv.pnatEquivNat.symm.injective) (hsum.mul_right _)
        intro m
        simp only [Function.comp_apply, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe]
        rw [norm_mul, norm_pow, Complex.norm_natCast, pow_succ, hqn]
        have hs : (σ k (m + 1) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (k + 1) := by
          exact_mod_cast sigma_le_pow k (m + 1)
        have hp : Real.exp (-2 * π * y) ^ m ≤ r0 ^ m := by
          gcongr
          exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        have h1 : (σ k (m + 1) : ℝ) * Real.exp (-2 * π * y) ^ m ≤
            ((m + 1 : ℕ) : ℝ) ^ (k + 1) * r0 ^ m :=
          mul_le_mul hs hp (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * π * y)).le
        rw [← mul_assoc]
        exact h2
    _ = (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (k + 1) * r0 ^ m) * Real.exp (-2 * π * y) := by
        rw [tsum_mul_right]

lemma tendsto_pow_mul_exp_neg (d : ℕ) :
    Tendsto (fun y : ℝ => y ^ d * Real.exp (-2 * π * y)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ d * Real.exp (-x)) atTop (nhds 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  have h2 : Tendsto (fun y : ℝ => 2 * π * y) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
  have h3 := (h1.comp h2).const_mul ((2 * π) ^ d)⁻¹
  simp only [mul_zero] at h3
  refine h3.congr (fun y => ?_)
  simp only [Function.comp_apply, mul_pow]
  have hpi : (2 * π) ^ d ≠ 0 := pow_ne_zero d (by positivity)
  field_simp [hpi]

lemma part5 (a b : ℕ) (ha : Odd a) (hb : Odd b) (ha3 : 3 ≤ a + 1) (hb3 : 3 ≤ b + 1)
    (c_a c_b : ℂ) :
    (∀ g : SL(2, ℤ), ∀ z : ℍ,
      ((fun w : ℍ => ∑' n : ℕ, sigmaConv a b c_a c_b n * exp (2 * π * Complex.I * w) ^ n)
        ∣[((a + b + 2 : ℕ) : ℤ)] g) z =
        ∑' n : ℕ, sigmaConv a b c_a c_b n * exp (2 * π * Complex.I * z) ^ n) ↔
      c_a = riemannZeta (-(a : ℂ)) / 2 ∧ c_b = riemannZeta (-(b : ℂ)) / 2 := by
  have hconv : (fun w : ℍ => ∑' n : ℕ, sigmaConv a b c_a c_b n * exp (2 * π * Complex.I * w) ^ n) =
      sigmaSeries a c_a * sigmaSeries b c_b := by
    ext w; exact (part4 a b c_a c_b w).symm
  rw [hconv]
  set ca0 := riemannZeta (-(a : ℂ)) / 2
  set cb0 := riemannZeta (-(b : ℂ)) / 2
  have hmod_a : ∀ g : SL(2, ℤ), ∀ z : ℍ,
      (sigmaSeries a ca0 ∣[(a + 1 : ℤ)] g) z = sigmaSeries a ca0 z :=
    (part2 a ha ha3 ca0).mpr rfl
  have hmod_b : ∀ g : SL(2, ℤ), ∀ z : ℍ,
      (sigmaSeries b cb0 ∣[(b + 1 : ℤ)] g) z = sigmaSeries b cb0 z :=
    (part2 b hb hb3 cb0).mpr rfl
  constructor
  · intro hmod
    set da := c_a - ca0
    set db := c_b - cb0
    have heq : ∀ z : ℍ,
        db * (z : ℂ) ^ (a + 1) * sigmaSeries a ca0 z +
        da * (z : ℂ) ^ (b + 1) * sigmaSeries b cb0 z + da * db =
        (z : ℂ) ^ (a + b + 2) *
          (db * sigmaSeries a ca0 z + da * sigmaSeries b cb0 z + da * db) := by
      intro z
      have hS := hmod ModularGroup.S z
      have hSa := hmod_a ModularGroup.S z
      have hSb := hmod_b ModularGroup.S z
      rw [slash_S_apply] at hS hSa hSb
      have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
      have hS' : (sigmaSeries a c_a * sigmaSeries b c_b) (ModularGroup.S • z) =
          (z : ℂ) ^ (a + b + 2) * (sigmaSeries a c_a * sigmaSeries b c_b) z := by
        have hm := congrArg (· * (z : ℂ) ^ (a + b + 2)) hS
        rw [mul_assoc, show (z : ℂ) ^ (-((a + b + 2 : ℕ) : ℤ)) * (z : ℂ) ^ (a + b + 2) = 1 by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hz)], mul_one] at hm
        rw [hm, ← part4]; simp only [Pi.mul_apply]; ring
      have hSa' : sigmaSeries a ca0 (ModularGroup.S • z) =
          (z : ℂ) ^ (a + 1) * sigmaSeries a ca0 z := by
        have hm := congrArg (· * (z : ℂ) ^ (a + 1)) hSa
        rw [mul_assoc, show (z : ℂ) ^ (-(a + 1 : ℤ)) * (z : ℂ) ^ (a + 1) = 1 by
          rw [zpow_neg, show (a + 1 : ℤ) = ((a + 1 : ℕ) : ℤ) by push_cast; rfl,
              zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hz)], mul_one] at hm
        rw [hm]; ring
      have hSb' : sigmaSeries b cb0 (ModularGroup.S • z) =
          (z : ℂ) ^ (b + 1) * sigmaSeries b cb0 z := by
        have hm := congrArg (· * (z : ℂ) ^ (b + 1)) hSb
        rw [mul_assoc, show (z : ℂ) ^ (-(b + 1 : ℤ)) * (z : ℂ) ^ (b + 1) = 1 by
          rw [zpow_neg, show (b + 1 : ℤ) = ((b + 1 : ℕ) : ℤ) by push_cast; rfl,
              zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hz)], mul_one] at hm
        rw [hm]; ring
      simp only [Pi.mul_apply] at hS'
      have hca : ∀ w : ℍ, sigmaSeries a c_a w = sigmaSeries a ca0 w + da := fun w => by
        have := sigmaSeries_sub a c_a ca0 w; linear_combination this
      have hcb : ∀ w : ℍ, sigmaSeries b c_b w = sigmaSeries b cb0 w + db := fun w => by
        have := sigmaSeries_sub b c_b cb0 w; linear_combination this
      rw [hca, hcb, hca, hcb, hSa', hSb'] at hS'
      have hpow : (z : ℂ) ^ (a + b + 2) = (z : ℂ) ^ (a + 1) * (z : ℂ) ^ (b + 1) := by
        rw [← pow_add]; congr 1; omega
      linear_combination hS' - sigmaSeries a ca0 z * sigmaSeries b cb0 z * hpow
    obtain ⟨Ca, hCa⟩ := sigmaSeries_tail_bound a ca0
    obtain ⟨Cb, hCb⟩ := sigmaSeries_tail_bound b cb0
    have htail_a : ∀ d : ℕ, Tendsto
        (fun y : ℝ => if hy : 1 ≤ y then
          (Complex.I * y) ^ d * (sigmaSeries a ca0 ⟨Complex.I * y, by simp; linarith⟩ - ca0)
          else 0) atTop (nhds 0) := by
      intro d
      apply squeeze_zero_norm'
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
        rw [dif_pos hy, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        calc y ^ d * ‖sigmaSeries a ca0 ⟨Complex.I * y, _⟩ - ca0‖
            ≤ y ^ d * (Ca * Real.exp (-2 * π * y)) := by gcongr; exact hCa y hy
          _ = Ca * (y ^ d * Real.exp (-2 * π * y)) := by ring
      · simpa using (tendsto_pow_mul_exp_neg d).const_mul Ca
    have htail_b : ∀ d : ℕ, Tendsto
        (fun y : ℝ => if hy : 1 ≤ y then
          (Complex.I * y) ^ d * (sigmaSeries b cb0 ⟨Complex.I * y, by simp; linarith⟩ - cb0)
          else 0) atTop (nhds 0) := by
      intro d
      apply squeeze_zero_norm'
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
        rw [dif_pos hy, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        calc y ^ d * ‖sigmaSeries b cb0 ⟨Complex.I * y, _⟩ - cb0‖
            ≤ y ^ d * (Cb * Real.exp (-2 * π * y)) := by gcongr; exact hCb y hy
          _ = Cb * (y ^ d * Real.exp (-2 * π * y)) := by ring
      · simpa using (tendsto_pow_mul_exp_neg d).const_mul Cb
    have hlim_inv : ∀ d : ℕ, 1 ≤ d →
        Tendsto (fun y : ℝ => ((Complex.I * y) ^ d)⁻¹) atTop (nhds 0) := by
      intro d hd
      apply squeeze_zero_norm' (a := fun y : ℝ => y⁻¹)
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
        rw [norm_inv, norm_pow, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have : y ≤ y ^ d := by
          calc y = y ^ 1 := (pow_one y).symm
            _ ≤ y ^ d := pow_le_pow_right₀ hy hd
        exact inv_anti₀ (by linarith) this
      · exact tendsto_inv_atTop_zero
    have hstep1 : db * ca0 + da * cb0 + da * db = 0 := by
      have hFa0 : Tendsto (fun y : ℝ => if hy : 1 ≤ y then
          sigmaSeries a ca0 ⟨Complex.I * y, by simp; linarith⟩ else ca0) atTop (nhds ca0) := by
        have h := (htail_a 0).add_const ca0
        simp only [zero_add, pow_zero, one_mul] at h
        refine h.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
        simp [hy]
      have hFb0 : Tendsto (fun y : ℝ => if hy : 1 ≤ y then
          sigmaSeries b cb0 ⟨Complex.I * y, by simp; linarith⟩ else cb0) atTop (nhds cb0) := by
        have h := (htail_b 0).add_const cb0
        simp only [zero_add, pow_zero, one_mul] at h
        refine h.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
        simp [hy]
      have hRHS : Tendsto (fun y : ℝ => if hy : 1 ≤ y then
          db * sigmaSeries a ca0 ⟨Complex.I * y, by simp; linarith⟩ +
          da * sigmaSeries b cb0 ⟨Complex.I * y, by simp; linarith⟩ + da * db
          else 0) atTop (nhds (db * ca0 + da * cb0 + da * db)) := by
        have h := ((hFa0.const_mul db).add (hFb0.const_mul da)).add_const (da * db)
        refine h.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
        simp [hy]
      have hLHS : Tendsto (fun y : ℝ => if hy : 1 ≤ y then
          db * sigmaSeries a ca0 ⟨Complex.I * y, by simp; linarith⟩ +
          da * sigmaSeries b cb0 ⟨Complex.I * y, by simp; linarith⟩ + da * db
          else 0) atTop (nhds 0) := by
        have h1 := ((hlim_inv (b + 1) (by omega)).mul hFa0).const_mul db
        have h2 := ((hlim_inv (a + 1) (by omega)).mul hFb0).const_mul da
        have h3 := (hlim_inv (a + b + 2) (by omega)).const_mul (da * db)
        have hsum := (h1.add h2).add h3
        simp only [zero_mul, mul_zero, add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
        simp only [hy, dite_true]
        have hz : (Complex.I * (y : ℂ)) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (by linarith : y ≠ 0))
        have he := heq ⟨Complex.I * y, by simp; linarith⟩
        have hp1 : (Complex.I * (y : ℂ)) ^ (a + b + 2) =
            (Complex.I * (y : ℂ)) ^ (a + 1) * (Complex.I * (y : ℂ)) ^ (b + 1) := by
          rw [← pow_add]; congr 1; omega
        have hza : (Complex.I * (y : ℂ)) ^ (a + 1) ≠ 0 := pow_ne_zero _ hz
        have hzb : (Complex.I * (y : ℂ)) ^ (b + 1) ≠ 0 := pow_ne_zero _ hz
        have hzab : (Complex.I * (y : ℂ)) ^ (a + b + 2) ≠ 0 := pow_ne_zero _ hz
        apply mul_left_cancel₀ hzab
        rw [← he]
        field_simp [hza, hzb, hzab]
        rw [hp1]; ring
      exact tendsto_nhds_unique hRHS hLHS
    have hpoly : Tendsto (fun y : ℝ =>
        db * ca0 * (Complex.I * (y : ℂ)) ^ (a + 1) +
        da * cb0 * (Complex.I * (y : ℂ)) ^ (b + 1) + da * db) atTop (nhds 0) := by
      have hr1 := (htail_a (a + b + 2)).const_mul db
      have hr2 := (htail_b (a + b + 2)).const_mul da
      have hl1 := (htail_a (a + 1)).const_mul db
      have hl2 := (htail_b (b + 1)).const_mul da
      have hcomb := (hr1.add hr2).sub (hl1.add hl2)
      simp only [mul_zero, add_zero, sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
      simp only [hy, dite_true]
      have he := heq ⟨Complex.I * y, by simp; linarith⟩
      linear_combination -he - (Complex.I * (y : ℂ)) ^ (a + b + 2) * hstep1
    have hca0 : ca0 ≠ 0 := zeta_neg_odd_div_two_ne_zero a ha
    have hcb0 : cb0 ≠ 0 := zeta_neg_odd_div_two_ne_zero b hb
    have hboth : da = 0 ∧ db = 0 := by
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hda : da * cb0 = 0 := by
          have h1 := hpoly.mul (hlim_inv (b + 1) (by omega))
          simp only [zero_mul] at h1
          have h2 : Tendsto (fun y : ℝ =>
              db * ca0 * ((Complex.I * (y : ℂ)) ^ (b - a))⁻¹ +
              da * cb0 + da * db * ((Complex.I * (y : ℂ)) ^ (b + 1))⁻¹)
              atTop (nhds (da * cb0)) := by
            simpa using (((hlim_inv (b - a) (by omega)).const_mul (db * ca0)).add_const (da * cb0)).add
              ((hlim_inv (b + 1) (by omega)).const_mul (da * db))
          have h2' : Tendsto (fun y : ℝ =>
              (db * ca0 * (Complex.I * (y : ℂ)) ^ (a + 1) +
               da * cb0 * (Complex.I * (y : ℂ)) ^ (b + 1) + da * db) *
               ((Complex.I * (y : ℂ)) ^ (b + 1))⁻¹) atTop (nhds (da * cb0)) := by
            refine h2.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
            have hz : (Complex.I * (y : ℂ)) ≠ 0 :=
              mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (by linarith : y ≠ 0))
            have hpow : (Complex.I * (y : ℂ)) ^ (b + 1) =
                (Complex.I * (y : ℂ)) ^ (a + 1) * (Complex.I * (y : ℂ)) ^ (b - a) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            field_simp [pow_ne_zero _ hz]
          exact tendsto_nhds_unique h2' h1
        have hda0 : da = 0 := (mul_eq_zero.mp hda).resolve_right hcb0
        rw [hda0] at hstep1
        simp only [zero_mul, add_zero] at hstep1
        exact ⟨hda0, (mul_eq_zero.mp hstep1).resolve_right hca0⟩
      · have hsum0 : (db + da) * ca0 = 0 := by
          have h1 := hpoly.mul (hlim_inv (a + 1) (by omega))
          simp only [zero_mul] at h1
          have h2 : Tendsto (fun y : ℝ =>
              (db + da) * ca0 + da * db * ((Complex.I * (y : ℂ)) ^ (a + 1))⁻¹)
              atTop (nhds ((db + da) * ca0)) := by
            simpa using tendsto_const_nhds.add ((hlim_inv (a + 1) (by omega)).const_mul (da * db))
          have h2' : Tendsto (fun y : ℝ =>
              (db * ca0 * (Complex.I * (y : ℂ)) ^ (a + 1) +
               da * ca0 * (Complex.I * (y : ℂ)) ^ (a + 1) + da * db) *
               ((Complex.I * (y : ℂ)) ^ (a + 1))⁻¹) atTop (nhds ((db + da) * ca0)) := by
            refine h2.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
            have hz : (Complex.I * (y : ℂ)) ≠ 0 :=
              mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (by linarith : y ≠ 0))
            field_simp [pow_ne_zero _ hz]
          exact tendsto_nhds_unique h2' h1
        have hda_db : db + da = 0 := (mul_eq_zero.mp hsum0).resolve_right hca0
        have hprod : da * db = 0 := by linear_combination hstep1 - ca0 * hda_db
        rcases mul_eq_zero.mp hprod with hda0 | hdb0
        · exact ⟨hda0, by linear_combination hda_db - hda0⟩
        · exact ⟨by linear_combination hda_db - hdb0, hdb0⟩
      · have hdb : db * ca0 = 0 := by
          have h1 := hpoly.mul (hlim_inv (a + 1) (by omega))
          simp only [zero_mul] at h1
          have h2 : Tendsto (fun y : ℝ =>
              db * ca0 + da * cb0 * ((Complex.I * (y : ℂ)) ^ (a - b))⁻¹ +
              da * db * ((Complex.I * (y : ℂ)) ^ (a + 1))⁻¹)
              atTop (nhds (db * ca0)) := by
            simpa using (tendsto_const_nhds.add ((hlim_inv (a - b) (by omega)).const_mul (da * cb0))).add
              ((hlim_inv (a + 1) (by omega)).const_mul (da * db))
          have h2' : Tendsto (fun y : ℝ =>
              (db * ca0 * (Complex.I * (y : ℂ)) ^ (a + 1) +
               da * cb0 * (Complex.I * (y : ℂ)) ^ (b + 1) + da * db) *
               ((Complex.I * (y : ℂ)) ^ (a + 1))⁻¹) atTop (nhds (db * ca0)) := by
            refine h2.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
            have hz : (Complex.I * (y : ℂ)) ≠ 0 :=
              mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (by linarith : y ≠ 0))
            have hpow : (Complex.I * (y : ℂ)) ^ (a + 1) =
                (Complex.I * (y : ℂ)) ^ (b + 1) * (Complex.I * (y : ℂ)) ^ (a - b) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            field_simp [pow_ne_zero _ hz]
          exact tendsto_nhds_unique h2' h1
        have hdb0 : db = 0 := (mul_eq_zero.mp hdb).resolve_right hca0
        rw [hdb0] at hstep1
        simp only [zero_mul, mul_zero, zero_add, add_zero] at hstep1
        exact ⟨(mul_eq_zero.mp hstep1).resolve_right hcb0, hdb0⟩
    exact ⟨sub_eq_zero.mp hboth.1, sub_eq_zero.mp hboth.2⟩
  · rintro ⟨rfl, rfl⟩ g z
    rw [show ((a + b + 2 : ℕ) : ℤ) = (a + 1 : ℤ) + (b + 1 : ℤ) by push_cast; ring]
    rw [ModularForm.mul_slash_SL2]
    simp only [Pi.mul_apply, hmod_a g z, hmod_b g z]
    exact part4 a b ca0 cb0 z

lemma bernoulli_3 : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by omega)

lemma bernoulli_4 : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_3] at h
  norm_num [Nat.choose] at h
  linarith

lemma bernoulli_6 : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_3,
    bernoulli_4, h5] at h
  norm_num [Nat.choose] at h
  linarith

lemma bernoulli_8 : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_3,
    bernoulli_4, h5, bernoulli_6, h7] at h
  norm_num [Nat.choose] at h
  linarith

lemma bernoulli_10 : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_3,
    bernoulli_4, h5, bernoulli_6, h7, bernoulli_8, h9] at h
  norm_num [Nat.choose] at h
  linarith

lemma zeta_neg_3_div_2 : riemannZeta (-3) / 2 = 1 / 240 := by
  have := riemannZeta_neg_nat_eq_bernoulli 3
  norm_num [bernoulli_4] at this ⊢
  rw [this]; norm_num

lemma zeta_neg_5_div_2 : riemannZeta (-5) / 2 = -1 / 504 := by
  have := riemannZeta_neg_nat_eq_bernoulli 5
  norm_num [bernoulli_6] at this ⊢
  rw [this]; norm_num

lemma zeta_neg_7_div_2 : riemannZeta (-7) / 2 = 1 / 480 := by
  have := riemannZeta_neg_nat_eq_bernoulli 7
  norm_num [bernoulli_8] at this ⊢
  rw [this]; norm_num

lemma zeta_neg_9_div_2 : riemannZeta (-9) / 2 = -1 / 264 := by
  have := riemannZeta_neg_nat_eq_bernoulli 9
  norm_num [bernoulli_10] at this ⊢
  rw [this]; norm_num

lemma rank_one_eq_of_coeff_zero {k : ℕ} (hk : 3 ≤ k) (hkev : Even k)
    (hrank : Module.rank ℂ (ModularForm 𝒮ℒ k) = 1)
    (f : ModularForm 𝒮ℒ k) (hf0 : (qExpansion 1 f).coeff 0 = 1) :
    f = E hk := by
  have hne : (E hk : ModularForm 𝒮ℒ k) ≠ 0 := EisensteinSeries.E_ne_zero hk hkev
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ k) = 1 := by
    rw [Module.finrank, hrank]; simp
  have hspan : Submodule.span ℂ ({(E hk : ModularForm 𝒮ℒ k)} : Set (ModularForm 𝒮ℒ k)) = ⊤ := by
    have : FiniteDimensional ℂ (ModularForm 𝒮ℒ k) :=
      Module.finite_of_rank_eq_nat (by rw [hrank]; rfl)
    apply Submodule.eq_top_of_finrank_eq
    rw [hfin, finrank_span_singleton hne]
  have hmem : f ∈ Submodule.span ℂ ({(E hk : ModularForm 𝒮ℒ k)} : Set (ModularForm 𝒮ℒ k)) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨μ, rfl⟩ := hmem
  have hc0 : (qExpansion 1 (μ • (E hk : ModularForm 𝒮ℒ k))).coeff 0 = μ := by
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        map_smul, smul_eq_mul, EisensteinSeries.E_qExpansion_coeff_zero hk hkev, mul_one]
  change (qExpansion 1 (μ • ⇑(E hk))).coeff 0 = 1 at hf0
  rw [hc0] at hf0
  rw [hf0, one_smul]

lemma E_mul_E_eq {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (haev : Even a) (hbev : Even b)
    (hrank : Module.rank ℂ (ModularForm 𝒮ℒ (a + b)) = 1) :
    qExpansion 1 (E ha) * qExpansion 1 (E hb) = qExpansion 1 (E (by omega : 3 ≤ a + b)) := by
  let prod : ModularForm 𝒮ℒ (a + b) :=
    ModularForm.mcast rfl ((E ha).mul (E hb))
  have hqprod : qExpansion 1 prod = qExpansion 1 (E ha) * qExpansion 1 (E hb) := by
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
  have hc0 : (qExpansion 1 prod).coeff 0 = 1 := by
    rw [hqprod, PowerSeries.coeff_mul]
    simp [EisensteinSeries.E_qExpansion_coeff_zero ha haev,
          EisensteinSeries.E_qExpansion_coeff_zero hb hbev]
  have heq : prod = E (by omega : 3 ≤ a + b) :=
    rank_one_eq_of_coeff_zero (by omega) (haev.add hbev) hrank prod hc0
  rw [← hqprod, heq]

lemma part6 (c3 c7 lam : ℂ) :
    (∀ n : ℕ, sigmaConv 3 3 c3 c3 n = lam * extSigma 7 c7 n) ↔
      c3 = riemannZeta (-3) / 2 ∧ c7 = riemannZeta (-7) / 2 ∧ lam = 1 / 120 := by
  rw [zeta_neg_3_div_2, zeta_neg_7_div_2]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [sigmaConv, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      extSigma, Nat.sub_zero, Nat.sub_self] at h0 h1 h2
    have s3_1 : σ 3 1 = 1 := by decide
    have s3_2 : σ 3 2 = 9 := by decide
    have s7_1 : σ 7 1 = 1 := by decide
    have s7_2 : σ 7 2 = 129 := by decide
    simp only [show 2 - 1 = 1 from rfl, s3_1, s3_2, s7_1, s7_2] at h0 h1 h2
    push_cast at h0 h1 h2
    have hlam : lam = 1 / 120 := by linear_combination (9 * h1 - h2) / 120
    have hc3 : c3 = 1 / 240 := by linear_combination (h1 + hlam) / 2
    have hc7 : c7 = 1 / 480 := by
      have : (1 / 240 : ℂ) ^ 2 = (1 / 120 : ℂ) * c7 := by
        rw [← hc3, ← hlam]; linear_combination h0
      linear_combination -120 * this
    exact ⟨hc3, hc7, hlam⟩
  · rintro ⟨rfl, rfl, rfl⟩ n
    have hrank : Module.rank ℂ (ModularForm 𝒮ℒ (4 + 4)) = 1 := by
      change Module.rank ℂ (ModularForm 𝒮ℒ (8 : ℕ)) = 1
      rw [ModularForm.dimension_level_one 8 (by decide)]
      norm_num [Nat.ModEq]
    have hq := E_mul_E_eq (a := 4) (b := 4) (by omega) (by omega) (by decide) (by decide) hrank
    have hcoeff := congrArg (PowerSeries.coeff n) hq
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    have hE4 : ∀ m : ℕ, (qExpansion 1 (E (by omega : 3 ≤ 4))).coeff m =
        240 * extSigma 3 (1 / 240) m := by
      intro m
      rw [EisensteinSeries.E_qExpansion_coeff (by omega) (by decide) m]
      rcases m with _ | m
      · simp [extSigma]
      · simp only [Nat.succ_ne_zero, ite_false, extSigma, bernoulli_4]
        norm_num
    have hE8 : ∀ m : ℕ, (qExpansion 1 (E (by omega : 3 ≤ 4 + 4))).coeff m =
        480 * extSigma 7 (1 / 480) m := by
      intro m
      rw [EisensteinSeries.E_qExpansion_coeff (by omega) (by decide) m]
      rcases m with _ | m
      · simp [extSigma]
      · simp only [Nat.succ_ne_zero, ite_false, extSigma]
        rw [show (4 + 4 : ℕ) = 8 from rfl, bernoulli_8]
        norm_num
    simp only [hE4, hE8] at hcoeff
    unfold sigmaConv
    have hfactor : (∑ m ∈ Finset.range (n + 1),
        (240 * extSigma 3 (1 / 240) m) * (240 * extSigma 3 (1 / 240) (n - m))) =
        57600 * ∑ m ∈ Finset.range (n + 1),
          extSigma 3 (1 / 240) m * extSigma 3 (1 / 240) (n - m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; ring
    rw [hfactor] at hcoeff
    linear_combination hcoeff / 57600

lemma part7 (c3 c5 c9 lam : ℂ) :
    (∀ n : ℕ, sigmaConv 3 5 c3 c5 n = lam * extSigma 9 c9 n) ↔
      c3 = riemannZeta (-3) / 2 ∧ c5 = riemannZeta (-5) / 2 ∧
      c9 = riemannZeta (-9) / 2 ∧ lam = 11 / 5040 := by
  rw [zeta_neg_3_div_2, zeta_neg_5_div_2, zeta_neg_9_div_2]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [sigmaConv, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      extSigma, Nat.sub_zero, Nat.sub_self] at h0 h1 h2 h3
    have s3_1 : σ 3 1 = 1 := by decide
    have s3_2 : σ 3 2 = 9 := by decide
    have s3_3 : σ 3 3 = 28 := by decide
    have s5_1 : σ 5 1 = 1 := by decide
    have s5_2 : σ 5 2 = 33 := by decide
    have s5_3 : σ 5 3 = 244 := by decide
    have s9_1 : σ 9 1 = 1 := by decide
    have s9_2 : σ 9 2 = 513 := by decide
    have s9_3 : σ 9 3 = 19684 := by decide
    simp only [show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl,
      s3_1, s3_2, s3_3, s5_1, s5_2, s5_3, s9_1, s9_2, s9_3] at h0 h1 h2 h3
    push_cast at h0 h1 h2 h3
    have hc3 : c3 = 1 / 240 := by
      linear_combination (-323 / 720 : ℂ) * h1 + (13 / 240 : ℂ) * h2 + (-1 / 720 : ℂ) * h3
    have hc5 : c5 = -1 / 504 := by
      linear_combination (2185 / 1512 : ℂ) * h1 + (-3 / 56 : ℂ) * h2 + (1 / 756 : ℂ) * h3
    have hlam : lam = 11 / 5040 := by
      linear_combination -h1 + hc3 + hc5
    have hc9 : c9 = -1 / 264 := by
      have : (1 / 240 : ℂ) * (-1 / 504 : ℂ) = (11 / 5040 : ℂ) * c9 := by
        rw [← hc3, ← hc5, ← hlam]; linear_combination h0
      linear_combination -(5040 / 11 : ℂ) * this
    exact ⟨hc3, hc5, hc9, hlam⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ n
    have hrank : Module.rank ℂ (ModularForm 𝒮ℒ (4 + 6)) = 1 := by
      change Module.rank ℂ (ModularForm 𝒮ℒ (10 : ℕ)) = 1
      rw [ModularForm.dimension_level_one 10 (by decide)]
      norm_num [Nat.ModEq]
    have hq := E_mul_E_eq (a := 4) (b := 6) (by omega) (by omega) (by decide) (by decide) hrank
    have hcoeff := congrArg (PowerSeries.coeff n) hq
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
    have hE4 : ∀ m : ℕ, (qExpansion 1 (E (by omega : 3 ≤ 4))).coeff m =
        240 * extSigma 3 (1 / 240) m := by
      intro m
      rw [EisensteinSeries.E_qExpansion_coeff (by omega) (by decide) m]
      rcases m with _ | m
      · simp [extSigma]
      · simp only [Nat.succ_ne_zero, ite_false, extSigma, bernoulli_4]; norm_num
    have hE6 : ∀ m : ℕ, (qExpansion 1 (E (by omega : 3 ≤ 6))).coeff m =
        -504 * extSigma 5 (-1 / 504) m := by
      intro m
      rw [EisensteinSeries.E_qExpansion_coeff (by omega) (by decide) m]
      rcases m with _ | m
      · simp [extSigma]; norm_num
      · simp only [Nat.succ_ne_zero, ite_false, extSigma, bernoulli_6]; norm_num
    have hE10 : ∀ m : ℕ, (qExpansion 1 (E (by omega : 3 ≤ 4 + 6))).coeff m =
        -264 * extSigma 9 (-1 / 264) m := by
      intro m
      rw [EisensteinSeries.E_qExpansion_coeff (by omega) (by decide) m]
      rcases m with _ | m
      · simp [extSigma]; norm_num
      · simp only [Nat.succ_ne_zero, ite_false, extSigma]
        rw [show (4 + 6 : ℕ) = 10 from rfl, bernoulli_10]; norm_num
    simp only [hE4, hE6, hE10] at hcoeff
    unfold sigmaConv
    have hfactor : (∑ m ∈ Finset.range (n + 1),
        (240 * extSigma 3 (1 / 240) m) * (-504 * extSigma 5 (-1 / 504) (n - m))) =
        -120960 * ∑ m ∈ Finset.range (n + 1),
          extSigma 3 (1 / 240) m * extSigma 5 (-1 / 504) (n - m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; ring
    rw [hfactor] at hcoeff
    linear_combination -hcoeff / 120960

lemma part10 :
    riemannZeta 0 / 2 = -1 / 4 ∧
      ∀ m : ℕ, riemannZeta (-((2 * (m + 1) : ℕ) : ℂ)) / 2 = 0 := by
  refine ⟨by rw [riemannZeta_zero]; norm_num, fun m => ?_⟩
  have h := riemannZeta_neg_two_mul_nat_add_one m
  convert congrArg (· / 2) h using 2
  · push_cast; ring
  · norm_num


lemma sum_trapezoid_terms (φ : ℝ → ℝ) (t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range N, t / 2 * (φ ((m : ℝ) * t) + φ (((m + 1 : ℕ) : ℝ) * t)) =
      t * (φ 0 / 2 + (∑ m ∈ Finset.range (N - 1), φ (((m + 1 : ℕ) : ℝ) * t)) +
        φ ((N : ℝ) * t) / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  clear hN
  simp only [Nat.succ_sub_one]
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma trapezoidal_subinterval
    (φ φ' φ'' : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (h1 : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (h2 : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hcont2 : ContinuousOn φ'' (Set.Icc a b)) :
    |(∫ u in a..b, φ u) - (b - a) / 2 * (φ a + φ b)| ≤
      (b - a) ^ 2 / 8 * ∫ u in a..b, |φ'' u| := by
  let G : ℝ → ℝ := fun u =>
    (u - (a + b) / 2) * φ u - ((u - a) * (u - b) / 2) * φ' u
  have hG : ∀ u ∈ Set.uIcc a b,
      HasDerivAt G (φ u - ((u - a) * (u - b) / 2) * φ'' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hd1 : HasDerivAt (fun x => x - (a + b) / 2) 1 u := (hasDerivAt_id u).sub_const _
    have hd2 : HasDerivAt (fun x => (x - a) * (x - b) / 2) (u - (a + b) / 2) u := by
      have hprod := ((hasDerivAt_id u).sub_const a).mul ((hasDerivAt_id u).sub_const b)
      have hdiv := hprod.div_const 2
      have hval : (1 * (u - b) + (u - a) * 1) / 2 = u - (a + b) / 2 := by ring
      simpa only [id_eq, Pi.mul_apply, hval] using hdiv
    have hA := hd1.mul (h1 u hu)
    have hB := hd2.mul (h2 u hu)
    have hsub := hA.sub hB
    have hval : 1 * φ u + (u - (a + b) / 2) * φ' u -
        ((u - (a + b) / 2) * φ' u + (u - a) * (u - b) / 2 * φ'' u) =
        φ u - ((u - a) * (u - b) / 2) * φ'' u := by ring
    rwa [hval] at hsub
  have hcont_phi : ContinuousOn φ (Set.Icc a b) := fun x hx =>
    (h1 x hx).continuousAt.continuousWithinAt
  have hcont_ker : ContinuousOn (fun u => ((u - a) * (u - b) / 2) * φ'' u) (Set.Icc a b) :=
    (((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).div_const 2).continuousOn.mul hcont2
  have hint_phi : IntervalIntegrable φ volume a b :=
    hcont_phi.intervalIntegrable_of_Icc hab
  have hint_ker : IntervalIntegrable (fun u => ((u - a) * (u - b) / 2) * φ'' u) volume a b :=
    hcont_ker.intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hint_phi.sub hint_ker)
  rw [intervalIntegral.integral_sub hint_phi hint_ker] at hFTC
  have hGbGa : G b - G a = (b - a) / 2 * (φ a + φ b) := by
    simp only [G]; ring
  have heq : (∫ u in a..b, φ u) - (b - a) / 2 * (φ a + φ b) =
      ∫ u in a..b, ((u - a) * (u - b) / 2) * φ'' u := by
    linear_combination hFTC + hGbGa
  rw [heq]
  have hint_abs : IntervalIntegrable (fun u => (b - a) ^ 2 / 8 * |φ'' u|) volume a b :=
    (hcont2.abs.intervalIntegrable_of_Icc hab).const_mul _
  have hbd : ∀ᵐ u ∂volume, u ∈ Set.Ioc a b →
      ‖((u - a) * (u - b) / 2) * φ'' u‖ ≤ (b - a) ^ 2 / 8 * |φ'' u| := by
    refine Filter.Eventually.of_forall fun u hu => ?_
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h1u : 0 ≤ u - a := by linarith [hu.1]
    have h2u : 0 ≤ b - u := by linarith [hu.2]
    have hle : |(u - a) * (u - b) / 2| = (u - a) * (b - u) / 2 := by
      rw [show (u - a) * (u - b) / 2 = -((u - a) * (b - u) / 2) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
    rw [hle]
    nlinarith [sq_nonneg ((u - a) - (b - u))]
  calc |∫ u in a..b, ((u - a) * (u - b) / 2) * φ'' u|
      = ‖∫ u in a..b, ((u - a) * (u - b) / 2) * φ'' u‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u in a..b, (b - a) ^ 2 / 8 * |φ'' u| :=
        intervalIntegral.norm_integral_le_of_norm_le hab hbd hint_abs
    _ = (b - a) ^ 2 / 8 * ∫ u in a..b, |φ'' u| := intervalIntegral.integral_const_mul _ _

lemma trapezoidal_tsum_tendsto
    (φ φ' φ'' : ℝ → ℝ)
    (hderiv1 : ∀ x ≥ 0, HasDerivAt φ (φ' x) x)
    (hderiv2 : ∀ x ≥ 0, HasDerivAt φ' (φ'' x) x)
    (hcont2 : ContinuousOn φ'' (Set.Ici 0))
    (hφ0 : Tendsto φ atTop (nhds 0))
    (hint0 : IntegrableOn φ (Set.Ioi 0))
    (hint2 : IntegrableOn φ'' (Set.Ioi 0))
    (hsum : ∀ t : ℝ, 0 < t → Summable (fun m : ℕ+ => φ ((m : ℝ) * t))) :
    Tendsto
      (fun t : ℝ => (∑' m : ℕ+, φ ((m : ℝ) * t)) - (∫ u in Set.Ioi 0, φ u) / t + φ 0 / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set M : ℝ := (∫ u in Set.Ioi 0, |φ'' u|) / 8
  have hbound : ∀ t : ℝ, 0 < t →
      |(∑' m : ℕ+, φ ((m : ℝ) * t)) - (∫ u in Set.Ioi 0, φ u) / t + φ 0 / 2| ≤ M * t := by
    intro t ht
    have hdiv_abs : ∀ X Y : ℝ, |X / t - Y| = |X - t * Y| / t := fun X Y => by
      rw [show X / t - Y = (X - t * Y) / t by field_simp [ht.ne'], abs_div, abs_of_pos ht]
    have hN : ∀ N : ℕ, 1 ≤ N →
        |(∫ u in (0 : ℝ)..(N : ℝ) * t, φ u) / t -
          (φ 0 / 2 + (∑ m ∈ Finset.range (N - 1), φ (((m + 1 : ℕ) : ℝ) * t)) +
            φ ((N : ℝ) * t) / 2)| ≤ M * t := by
      intro N hN1
      have hpiece : ∀ m : ℕ,
          |(∫ u in (m : ℝ) * t..((m + 1 : ℕ) : ℝ) * t, φ u) -
            t / 2 * (φ ((m : ℝ) * t) + φ (((m + 1 : ℕ) : ℝ) * t))| ≤
            t ^ 2 / 8 * ∫ u in (m : ℝ) * t..((m + 1 : ℕ) : ℝ) * t, |φ'' u| := by
        intro m
        have hab : (m : ℝ) * t ≤ ((m + 1 : ℕ) : ℝ) * t := by push_cast; nlinarith
        have hdiff : ((m + 1 : ℕ) : ℝ) * t - (m : ℝ) * t = t := by push_cast; ring
        have h := trapezoidal_subinterval φ φ' φ'' ((m : ℝ) * t) (((m + 1 : ℕ) : ℝ) * t) hab
          (fun x hx => hderiv1 x (by linarith [hx.1, mul_nonneg (Nat.cast_nonneg m) ht.le]))
          (fun x hx => hderiv2 x (by linarith [hx.1, mul_nonneg (Nat.cast_nonneg m) ht.le]))
          (hcont2.mono fun x hx => by
            simp only [Set.mem_Ici]
            linarith [hx.1, mul_nonneg (Nat.cast_nonneg m) ht.le])
        rwa [hdiff] at h
      have hint_phi_step : ∀ m : ℕ,
          IntervalIntegrable φ volume ((m : ℝ) * t) (((m + 1 : ℕ) : ℝ) * t) := fun m => by
        have hab : (m : ℝ) * t ≤ ((m + 1 : ℕ) : ℝ) * t := by push_cast; nlinarith
        exact (ContinuousOn.intervalIntegrable_of_Icc hab fun x hx =>
          (hderiv1 x (by linarith [hx.1, mul_nonneg (Nat.cast_nonneg m) ht.le])).continuousAt.continuousWithinAt)
      have hint_abs_step : ∀ m : ℕ,
          IntervalIntegrable (fun u => |φ'' u|) volume ((m : ℝ) * t) (((m + 1 : ℕ) : ℝ) * t) := fun m => by
        have hab : (m : ℝ) * t ≤ ((m + 1 : ℕ) : ℝ) * t := by push_cast; nlinarith
        exact ((hcont2.mono fun x hx => by
          simp only [Set.mem_Ici]
          linarith [hx.1, mul_nonneg (Nat.cast_nonneg m) ht.le]).abs.intervalIntegrable_of_Icc hab)
      have htel_phi : ∑ m ∈ Finset.range N, ∫ u in (m : ℝ) * t..((m + 1 : ℕ) : ℝ) * t, φ u =
          ∫ u in (0 : ℝ)..(N : ℝ) * t, φ u := by
        simpa using intervalIntegral.sum_integral_adjacent_intervals (f := φ)
          (a := fun m => (m : ℝ) * t) (fun m _ => hint_phi_step m)
      have htel_abs : ∑ m ∈ Finset.range N, ∫ u in (m : ℝ) * t..((m + 1 : ℕ) : ℝ) * t, |φ'' u| =
          ∫ u in (0 : ℝ)..(N : ℝ) * t, |φ'' u| := by
        simpa using intervalIntegral.sum_integral_adjacent_intervals (f := fun u => |φ'' u|)
          (a := fun m => (m : ℝ) * t) (fun m _ => hint_abs_step m)
      have htrap_sum := sum_trapezoid_terms φ t N hN1
      have hsum_le :
          |(∫ u in (0 : ℝ)..(N : ℝ) * t, φ u) -
            t * (φ 0 / 2 + (∑ m ∈ Finset.range (N - 1), φ (((m + 1 : ℕ) : ℝ) * t)) +
              φ ((N : ℝ) * t) / 2)| ≤
          t ^ 2 / 8 * ∫ u in (0 : ℝ)..(N : ℝ) * t, |φ'' u| := by
        rw [← htel_phi, ← htrap_sum, ← Finset.sum_sub_distrib]
        calc |∑ m ∈ Finset.range N, ((∫ u in (m : ℝ) * t..((m + 1 : ℕ) : ℝ) * t, φ u) -
                t / 2 * (φ ((m : ℝ) * t) + φ (((m + 1 : ℕ) : ℝ) * t)))|
            ≤ ∑ m ∈ Finset.range N, |(∫ u in (m : ℝ) * t..((m + 1 : ℕ) : ℝ) * t, φ u) -
                t / 2 * (φ ((m : ℝ) * t) + φ (((m + 1 : ℕ) : ℝ) * t))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.range N, (t ^ 2 / 8 * ∫ u in (m : ℝ) * t..((m + 1 : ℕ) : ℝ) * t, |φ'' u|) :=
              Finset.sum_le_sum fun m _ => hpiece m
          _ = t ^ 2 / 8 * ∫ u in (0 : ℝ)..(N : ℝ) * t, |φ'' u| := by
              rw [← Finset.mul_sum, htel_abs]
      have hint_le : ∫ u in (0 : ℝ)..(N : ℝ) * t, |φ'' u| ≤ ∫ u in Set.Ioi 0, |φ'' u| := by
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact MeasureTheory.setIntegral_mono_set hint2.norm
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (Filter.Eventually.of_forall fun u hu => hu.1)
      rw [hdiv_abs]
      calc _ ≤ (t ^ 2 / 8 * ∫ u in (0 : ℝ)..(N : ℝ) * t, |φ'' u|) / t :=
            div_le_div_of_nonneg_right hsum_le ht.le
        _ ≤ (t ^ 2 / 8 * ∫ u in Set.Ioi 0, |φ'' u|) / t := by gcongr
        _ = M * t := by simp only [M]; field_simp [ht.ne']
    have hNt : Tendsto (fun N : ℕ => (N : ℝ) * t) atTop atTop :=
      Tendsto.atTop_mul_const ht tendsto_natCast_atTop_atTop
    have hlim_int : Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..(N : ℝ) * t, φ u) atTop
        (nhds (∫ u in Set.Ioi 0, φ u)) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint0 hNt
    have hlim_end : Tendsto (fun N : ℕ => φ ((N : ℝ) * t) / 2) atTop (nhds 0) := by
      simpa using (hφ0.comp hNt).div_const 2
    have hlim_sum : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N - 1), φ (((m + 1 : ℕ) : ℝ) * t))
        atTop (nhds (∑' m : ℕ+, φ ((m : ℝ) * t))) := by
      have hs : Summable (fun m : ℕ => φ (((m + 1 : ℕ) : ℝ) * t)) :=
        ((hsum t ht).comp_injective Equiv.pnatEquivNat.symm.injective).congr
          (fun m => by simp [Equiv.pnatEquivNat_symm_apply])
      have hts : (∑' m : ℕ, φ (((m + 1 : ℕ) : ℝ) * t)) = ∑' m : ℕ+, φ ((m : ℝ) * t) := by
        have h1 := Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun m : ℕ+ => φ ((m : ℝ) * t))
        simpa only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe] using h1
      rw [← hts]
      exact hs.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
    have hlim_all : Tendsto (fun N : ℕ =>
        |(∫ u in (0 : ℝ)..(N : ℝ) * t, φ u) / t -
          (φ 0 / 2 + (∑ m ∈ Finset.range (N - 1), φ (((m + 1 : ℕ) : ℝ) * t)) +
            φ ((N : ℝ) * t) / 2)|)
        atTop (nhds |(∫ u in Set.Ioi 0, φ u) / t - (φ 0 / 2 + (∑' m : ℕ+, φ ((m : ℝ) * t)) + 0)|) :=
      ((hlim_int.div_const t).sub ((tendsto_const_nhds.add hlim_sum).add hlim_end)).abs
    have hle := le_of_tendsto hlim_all (Filter.eventually_ge_atTop 1 |>.mono fun N hN1 => hN N hN1)
    rw [add_zero] at hle
    rwa [show (∑' m : ℕ+, φ ((m : ℝ) * t)) - (∫ u in Set.Ioi 0, φ u) / t + φ 0 / 2 =
      -((∫ u in Set.Ioi 0, φ u) / t - (φ 0 / 2 + ∑' m : ℕ+, φ ((m : ℝ) * t))) by ring, abs_neg]
  apply squeeze_zero_norm'
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [Real.norm_eq_abs] using hbound t ht
  · have : Tendsto (fun t : ℝ => M * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (M * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using this

-- ============================================================
-- 2. Entire power series helper + den, num0, h0, r, N, f
-- ============================================================

lemma hasFPowerSeriesOnBall_entire (a : ℕ → ℝ)
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => |a n| * R ^ n)) :
    HasFPowerSeriesOnBall (fun x : ℝ => ∑' n : ℕ, a n * x ^ n)
      (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤ := by
  refine ⟨?_, WithTop.top_pos, ?_⟩
  · rw [top_le_iff]
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm
      (FormalMultilinearSeries.ofScalars ℝ a) fun r => ?_
    refine (hsum r r.coe_nonneg).congr fun n => ?_
    have hnorm : ‖FormalMultilinearSeries.ofScalars ℝ a n‖ = |a n| := by
      simp [Real.norm_eq_abs, FormalMultilinearSeries.ofScalars_norm]
    rw [hnorm]
  · intro y _
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have h := (hsum |y| (abs_nonneg y)).congr fun n => by
      rw [← abs_pow, ← abs_mul, ← Real.norm_eq_abs]
    exact h.of_norm.hasSum

lemma contDiff_entire (a : ℕ → ℝ)
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun n : ℕ => |a n| * R ^ n)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ∑' n : ℕ, a n * x ^ n) := by
  have hp := hasFPowerSeriesOnBall_entire a hsum
  have han : AnalyticOnNhd ℝ (fun x : ℝ => ∑' n : ℕ, a n * x ^ n) Set.univ := by
    simpa [Metric.eball_top] using hp.analyticOnNhd
  exact (contDiffOn_univ.mp (han.contDiffOn uniqueDiffOn_univ)).of_le le_top

lemma summable_inv_fac_shift (j : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun n : ℕ => (((n + j).factorial : ℝ)⁻¹) * R ^ n) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial R)
  rw [div_eq_mul_inv, mul_comm (R ^ n)]
  gcongr
  exact Nat.le_add_right n j

noncomputable def den (x : ℝ) : ℝ := ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ * x ^ n

lemma contDiff_den : ContDiff ℝ (⊤ : ℕ∞) den :=
  contDiff_entire (fun n => ((n + 1).factorial : ℝ)⁻¹) fun R hR => by
    refine (summable_inv_fac_shift 1 hR).congr fun n => ?_
    rw [abs_of_nonneg (by positivity)]

lemma mul_den_eq_exp_sub_one (x : ℝ) : x * den x = Real.exp x - 1 := by
  unfold den
  rw [← tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  have hsum : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial x
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
  congr 1; ext n
  rw [pow_succ']; ring

lemma den_zero : den 0 = 1 := by
  unfold den
  have hsum : Summable (fun n : ℕ => ((n + 1).factorial : ℝ)⁻¹ * (0 : ℝ) ^ n) :=
    summable_inv_fac_shift 1 le_rfl
  rw [hsum.tsum_eq_zero_add]
  simp

lemma den_pos (x : ℝ) : 0 < den x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : Real.exp x - 1 < 0 := by linarith [Real.exp_lt_one_iff.mpr hx]
    have h2 := mul_den_eq_exp_sub_one x
    nlinarith
  · rw [den_zero]; norm_num
  · have h1 : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx]
    have h2 := mul_den_eq_exp_sub_one x
    nlinarith

lemma den_ne_zero (x : ℝ) : den x ≠ 0 := (den_pos x).ne'

lemma deriv_den_zero : deriv den 0 = 1 / 2 := by
  have heq : (fun x : ℝ => x * den x) = (fun x : ℝ => Real.exp x - 1) :=
    funext mul_den_eq_exp_sub_one
  have h1 := congrArg (fun g => iteratedDeriv 2 g 0) heq
  have hL : iteratedDeriv 2 (fun x : ℝ => x * den x) 0 = 2 * deriv den 0 := by
    have hm := iteratedDeriv_mul (n := 2) (x := (0 : ℝ))
      (f := fun x : ℝ => x) (g := den)
      contDiff_id.contDiffAt
      (contDiff_den.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.choose] at hm
    have hd1 : deriv (fun x : ℝ => x) 0 = 1 := by simp
    have hd2 : iteratedDeriv 2 (fun x : ℝ => x) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun x : ℝ => x) = fun _ => 1 by ext; simp]
      simp
    rw [hd1, hd2] at hm
    simpa [Pi.mul_def] using hm
  have hR : iteratedDeriv 2 (fun x : ℝ => Real.exp x - 1) 0 = 1 := by
    have hd1 : deriv (fun x : ℝ => Real.exp x - 1) = Real.exp := by
      ext x; exact ((Real.hasDerivAt_exp x).sub_const 1).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, Real.deriv_exp, Real.exp_zero]
  rw [hL, hR] at h1
  linarith

-- ============================================================
-- 3. Double sum identities for σ_k(n) e^{-nt}
-- ============================================================

lemma summable_pnat_prod_sigma (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ+ × ℕ+ => (p.1 : ℝ) ^ k * Real.exp (-((p.1 : ℝ) * (p.2 : ℝ)) * t)) := by
  rw [summable_prod_of_nonneg (fun _ => by positivity)]
  have h1 : ∀ d : ℕ+,
      Summable (fun m : ℕ+ => (d : ℝ) ^ k * Real.exp (-((d : ℝ) * (m : ℝ)) * t)) := by
    intro d
    have hr : Real.exp (-(d : ℝ) * t) < 1 :=
      Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < d := Nat.cast_pos.mpr d.pos; nlinarith)
    have hg : Summable (fun m : ℕ => (Real.exp (-(d : ℝ) * t)) ^ m) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hr
    have hg' := (hg.comp_injective PNat.coe_injective).mul_left ((d : ℝ) ^ k)
    refine hg'.congr fun m => ?_
    simp only [Function.comp_apply, ← Real.exp_nat_mul]
    congr 2; ring
  refine ⟨h1, ?_⟩
  have heq : ∀ d : ℕ+,
      (∑' m : ℕ+, (d : ℝ) ^ k * Real.exp (-((d : ℝ) * (m : ℝ)) * t)) =
      (d : ℝ) ^ k * Real.exp (-(d : ℝ) * t) / (1 - Real.exp (-(d : ℝ) * t)) := by
    intro d
    have hr : Real.exp (-(d : ℝ) * t) < 1 :=
      Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < d := Nat.cast_pos.mpr d.pos; nlinarith)
    rw [tsum_mul_left]
    have hsub : (∑' m : ℕ, Real.exp (-(d : ℝ) * t) ^ (m + 1)) =
        Real.exp (-(d : ℝ) * t) / (1 - Real.exp (-(d : ℝ) * t)) := by
      simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr,
        div_eq_mul_inv]
    have hgeom' : (∑' m : ℕ+, Real.exp (-((d : ℝ) * (m : ℝ)) * t)) =
        Real.exp (-(d : ℝ) * t) / (1 - Real.exp (-(d : ℝ) * t)) := by
      rw [← hsub]
      symm
      have hts := Equiv.tsum_eq Equiv.pnatEquivNat.symm
        (fun m : ℕ+ => Real.exp (-((d : ℝ) * (m : ℝ)) * t))
      rw [← hts]
      congr 1; ext m
      simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hgeom', mul_div_assoc]
  simp only [heq]
  have hden_pos : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hdom : Summable (fun d : ℕ+ => (d : ℝ) ^ k * Real.exp (-(d : ℝ) * t) / (1 - Real.exp (-t))) := by
    have hnorm_lt : ‖Real.exp (-t)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have h0 := summable_pow_mul_geometric_of_norm_lt_one k hnorm_lt
    have h0' := (h0.comp_injective PNat.coe_injective).div_const (1 - Real.exp (-t))
    refine h0'.congr fun d => ?_
    simp only [Function.comp_apply, ← Real.exp_nat_mul]
    congr 2; ring
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hdom
  · have : Real.exp (-(d : ℝ) * t) < 1 :=
      Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < d := Nat.cast_pos.mpr d.pos; nlinarith)
    have : 0 < 1 - Real.exp (-(d : ℝ) * t) := sub_pos.mpr this
    positivity
  · apply div_le_div_of_nonneg_left (by positivity) hden_pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
    have : Real.exp (-(d : ℝ) * t) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith

lemma tsum_sigma_exp_eq_tsum_prod (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ+, (σ k n : ℝ) * Real.exp (-(n : ℝ) * t)) =
      ∑' p : ℕ+ × ℕ+, (p.1 : ℝ) ^ k * Real.exp (-((p.1 : ℝ) * (p.2 : ℝ)) * t) := by
  let e : (Σ n : ℕ+, {d : ℕ // d ∈ (n : ℕ).divisors}) ≃ ℕ+ × ℕ+ :=
    { toFun := fun ⟨n, ⟨d, hd⟩⟩ =>
        (⟨d, Nat.pos_of_mem_divisors hd⟩,
         ⟨(n : ℕ) / d, Nat.div_pos (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hd))
           (Nat.pos_of_mem_divisors hd)⟩)
      invFun := fun ⟨d, m⟩ =>
        ⟨d * m, ⟨d, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (d * m).ne_zero⟩⟩⟩
      left_inv := fun ⟨n, ⟨d, hd⟩⟩ => by
        have hval : d * ((n : ℕ) / d) = (n : ℕ) :=
          Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have hmul : (⟨d, Nat.pos_of_mem_divisors hd⟩ : ℕ+) *
            ⟨(n : ℕ) / d, Nat.div_pos (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hd))
              (Nat.pos_of_mem_divisors hd)⟩ = n := PNat.eq hval
        refine Sigma.ext hmul ?_
        apply (Subtype.heq_iff_coe_eq (fun _ => by
          show _ ∈ (d * ((n : ℕ) / d)).divisors ↔ _ ∈ (n : ℕ).divisors
          rw [hval])).mpr
        rfl
      right_inv := fun ⟨d, m⟩ => by
        apply Prod.ext
        · exact PNat.eq rfl
        · apply PNat.eq; exact Nat.mul_div_cancel_left (m : ℕ) d.pos }
  have hsum := summable_pnat_prod_sigma k ht
  rw [← Equiv.tsum_eq e]
  have hsum_sig : Summable (fun x : Σ n : ℕ+, {d : ℕ // d ∈ (n : ℕ).divisors} =>
      ((e x).1 : ℝ) ^ k * Real.exp (-(((e x).1 : ℝ) * ((e x).2 : ℝ)) * t)) :=
    hsum.comp_injective e.injective
  rw [hsum_sig.tsum_sigma' (fun n => hasSum_fintype _ |>.summable)]
  congr 1; ext n
  rw [tsum_fintype]
  have hdiv : (∑ d : {d : ℕ // d ∈ (n : ℕ).divisors},
      ((e ⟨n, d⟩).1 : ℝ) ^ k * Real.exp (-(((e ⟨n, d⟩).1 : ℝ) * ((e ⟨n, d⟩).2 : ℝ)) * t)) =
      ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ k * Real.exp (-(n : ℝ) * t) := by
    rw [← Finset.sum_attach (n : ℕ).divisors]
    apply Finset.sum_congr rfl
    intro d _
    simp only [e, Equiv.coe_fn_mk, PNat.mk_coe]
    have hmul : (d : ℕ) * ((n : ℕ) / (d : ℕ)) = (n : ℕ) :=
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.prop)
    have hmulR : ((d : ℕ) : ℝ) * (((n : ℕ) / (d : ℕ) : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hmul
    rw [hmulR]
  rw [hdiv, ← Finset.sum_mul, ArithmeticFunction.sigma_apply]
  push_cast; rfl

lemma tsum_sigma_zero_eq_lambert {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ+, (σ 0 n : ℝ) * Real.exp (-(n : ℝ) * t)) =
      ∑' d : ℕ+, 1 / (Real.exp ((d : ℝ) * t) - 1) := by
  rw [tsum_sigma_exp_eq_tsum_prod 0 ht, (summable_pnat_prod_sigma 0 ht).tsum_prod]
  congr 1; ext d
  simp only [pow_zero, one_mul]
  have hr : Real.exp (-(d : ℝ) * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < d := Nat.cast_pos.mpr d.pos; nlinarith)
  have hsub : (∑' m : ℕ, Real.exp (-(d : ℝ) * t) ^ (m + 1)) =
      Real.exp (-(d : ℝ) * t) / (1 - Real.exp (-(d : ℝ) * t)) := by
    simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr,
      div_eq_mul_inv]
  have heq : (∑' m : ℕ+, Real.exp (-((d : ℝ) * (m : ℝ)) * t)) =
      Real.exp (-(d : ℝ) * t) / (1 - Real.exp (-(d : ℝ) * t)) := by
    rw [← hsub]
    symm
    have hts := Equiv.tsum_eq Equiv.pnatEquivNat.symm
      (fun m : ℕ+ => Real.exp (-((d : ℝ) * (m : ℝ)) * t))
    rw [← hts]
    congr 1; ext m
    simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, ← Real.exp_nat_mul]
    congr 1; ring
  rw [heq]
  have hexp_pos : 0 < Real.exp ((d : ℝ) * t) := Real.exp_pos _
  have hgt1 : 1 < Real.exp ((d : ℝ) * t) :=
    Real.one_lt_exp_iff.mpr (by have : (0 : ℝ) < d := Nat.cast_pos.mpr d.pos; nlinarith)
  rw [show -(d : ℝ) * t = -((d : ℝ) * t) by ring, Real.exp_neg]
  field_simp [hexp_pos.ne', (sub_pos.mpr hgt1).ne']

lemma tsum_sigma_eq_tsum_m_d (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ+, (σ k n : ℝ) * Real.exp (-(n : ℝ) * t)) =
      ∑' m : ℕ+, ∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ) * ((m : ℝ) * t)) := by
  rw [tsum_sigma_exp_eq_tsum_prod k ht]
  have hsum := summable_pnat_prod_sigma k ht
  have hswap := (hsum.comp_injective (Equiv.prodComm ℕ+ ℕ+).injective).tsum_prod
  rw [← Equiv.tsum_eq (Equiv.prodComm ℕ+ ℕ+)]
  change ∑' p : ℕ+ × ℕ+, ((fun p : ℕ+ × ℕ+ => (p.1 : ℝ) ^ k * Real.exp (-((p.1 : ℝ) * (p.2 : ℝ)) * t)) ∘
    ⇑(Equiv.prodComm ℕ+ ℕ+)) p = _
  rw [hswap]
  congr 1; ext m; congr 1; ext d
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  congr 2; ring

-- ============================================================
-- 4. Case k = 0 (C8)
-- ============================================================

noncomputable def num0 (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n * (((n + 2).factorial : ℝ)⁻¹)) * x ^ n

lemma contDiff_num0 : ContDiff ℝ (⊤ : ℕ∞) num0 :=
  contDiff_entire (fun n => (-1 : ℝ) ^ n * ((n + 2).factorial : ℝ)⁻¹) fun R hR => by
    refine (summable_inv_fac_shift 2 hR).congr fun n => ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]

lemma sq_mul_num0 (x : ℝ) : x ^ 2 * num0 x = Real.exp (-x) - 1 + x := by
  unfold num0
  rw [← tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  have hsum : Summable (fun n : ℕ => (-x) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (-x)
  rw [hsum.tsum_eq_zero_add]
  have hsum1 : Summable (fun n : ℕ => (-x) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    hsum.comp_injective Nat.succ_injective
  rw [hsum1.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.zero_add, pow_one,
    Nat.factorial_one]
  have hring : 1 + (-x + ∑' n : ℕ, (-x) ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ)) - 1 + x =
      ∑' n : ℕ, (-x) ^ (n + 2) / ((n + 2).factorial : ℝ) := by ring
  rw [hring]
  congr 1; ext n
  rw [show (-x) ^ (n + 2) = (-1 : ℝ) ^ n * x ^ (n + 2) by
    rw [show -x = (-1 : ℝ) * x by ring, mul_pow, pow_add]; norm_num]
  rw [pow_add]; ring

lemma num0_zero : num0 0 = 1 / 2 := by
  unfold num0
  have hsum : Summable (fun n : ℕ => ((-1 : ℝ) ^ n * ((n + 2).factorial : ℝ)⁻¹) * (0 : ℝ) ^ n) := by
    refine (summable_inv_fac_shift 2 le_rfl).of_norm_bounded_eventually (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), abs_pow, abs_zero]
  rw [hsum.tsum_eq_zero_add]
  simp [Nat.factorial]

noncomputable def h0 (x : ℝ) : ℝ := num0 x / den x

lemma contDiff_h0 : ContDiff ℝ (⊤ : ℕ∞) h0 :=
  contDiff_num0.div contDiff_den den_ne_zero

lemma h0_zero : h0 0 = 1 / 2 := by
  rw [h0, num0_zero, den_zero, div_one]

lemma h0_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    h0 x = 1 / (Real.exp x - 1) - Real.exp (-x) / x := by
  have h1 := sq_mul_num0 x
  have h2 := mul_den_eq_exp_sub_one x
  have hexp : Real.exp x - 1 ≠ 0 := by
    intro h
    have : Real.exp x = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hx (Real.exp_injective this)
  have hnum : num0 x = (Real.exp (-x) - 1 + x) / x ^ 2 := by
    field_simp [hx]; linarith
  have hden : den x = (Real.exp x - 1) / x := by
    field_simp [hx]; linarith
  rw [h0, hnum, hden, Real.exp_neg]
  field_simp [hx, hexp, (Real.exp_pos x).ne']
  ring

lemma h0_bound_ge_one {x : ℝ} (hx : 1 ≤ x) : |h0 x| ≤ 3 * Real.exp (-x) := by
  have hxpos : 0 < x := by linarith
  rw [h0_eq_of_ne_zero hxpos.ne']
  have hexp2 : 2 ≤ Real.exp x := by
    calc (2 : ℝ) ≤ 1 + x := by linarith
      _ ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsub : Real.exp x / 2 ≤ Real.exp x - 1 := by linarith
  have hpos : 0 < Real.exp x - 1 := by linarith
  have h1 : |1 / (Real.exp x - 1)| ≤ 2 * Real.exp (-x) := by
    rw [abs_of_pos (one_div_pos.mpr hpos), Real.exp_neg]
    rw [div_le_iff₀ hpos]
    have : 2 * (Real.exp x)⁻¹ * (Real.exp x - 1) ≥ 2 * (Real.exp x)⁻¹ * (Real.exp x / 2) := by gcongr
    have hcancel : 2 * (Real.exp x)⁻¹ * (Real.exp x / 2) = 1 := by
      field_simp [(Real.exp_pos x).ne']
    linarith
  have h2 : |Real.exp (-x) / x| ≤ Real.exp (-x) := by
    rw [abs_of_pos (by positivity)]
    exact div_le_self (Real.exp_pos _).le hx
  calc |1 / (Real.exp x - 1) - Real.exp (-x) / x|
      ≤ |1 / (Real.exp x - 1)| + |Real.exp (-x) / x| := abs_sub _ _
    _ ≤ 2 * Real.exp (-x) + Real.exp (-x) := add_le_add h1 h2
    _ = 3 * Real.exp (-x) := by ring

lemma deriv_deriv_h0_eq {x : ℝ} (hx : 0 < x) :
    deriv (deriv h0) x =
      Real.exp x * (Real.exp x + 1) / (Real.exp x - 1) ^ 3 -
      Real.exp (-x) * (1 / x + 2 / x ^ 2 + 2 / x ^ 3) := by
  let g : ℝ → ℝ := fun u => 1 / (Real.exp u - 1) - Real.exp (-u) / u
  let g' : ℝ → ℝ := fun u =>
    -Real.exp u / (Real.exp u - 1) ^ 2 + Real.exp (-u) * (1 / u + 1 / u ^ 2)
  let g'' : ℝ → ℝ := fun u =>
    Real.exp u * (Real.exp u + 1) / (Real.exp u - 1) ^ 3 -
    Real.exp (-u) * (1 / u + 2 / u ^ 2 + 2 / u ^ 3)
  have hg1 : ∀ u : ℝ, 0 < u → HasDerivAt g (g' u) u := fun u hu => by
    have he : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
    have d1 : HasDerivAt (fun y => 1 / (Real.exp y - 1)) (-Real.exp u / (Real.exp u - 1) ^ 2) u := by
      have h := ((Real.hasDerivAt_exp u).sub_const 1).inv he
      have h1 : HasDerivAt (fun y => (Real.exp y - 1)⁻¹) (-Real.exp u / (Real.exp u - 1) ^ 2) u := h
      simpa only [one_div] using h1
    have de : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-u)) u := by
      have h := (hasDerivAt_neg u).exp
      rwa [mul_neg, mul_one] at h
    have d2 : HasDerivAt (fun y => Real.exp (-y) / y) (-Real.exp (-u) * (1 / u + 1 / u ^ 2)) u := by
      have h : HasDerivAt (fun y => Real.exp (-y) / y)
          ((-Real.exp (-u) * u - Real.exp (-u) * 1) / u ^ 2) u :=
        de.div (hasDerivAt_id u) hu.ne'
      have hval : (-Real.exp (-u) * u - Real.exp (-u) * 1) / u ^ 2 =
          -Real.exp (-u) * (1 / u + 1 / u ^ 2) := by field_simp [hu.ne']; ring
      rwa [hval] at h
    have hsub : HasDerivAt g (-Real.exp u / (Real.exp u - 1) ^ 2 - -Real.exp (-u) * (1 / u + 1 / u ^ 2)) u :=
      d1.sub d2
    have hval : -Real.exp u / (Real.exp u - 1) ^ 2 - -Real.exp (-u) * (1 / u + 1 / u ^ 2) = g' u := by
      simp only [g']; ring
    rwa [hval] at hsub
  have hg2 : ∀ u : ℝ, 0 < u → HasDerivAt g' (g'' u) u := fun u hu => by
    have he : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
    have d1 : HasDerivAt (fun y => -Real.exp y / (Real.exp y - 1) ^ 2)
        (Real.exp u * (Real.exp u + 1) / (Real.exp u - 1) ^ 3) u := by
      have dnum : HasDerivAt (fun y => -Real.exp y) (-Real.exp u) u := (Real.hasDerivAt_exp u).neg
      have dden : HasDerivAt (fun y => (Real.exp y - 1) ^ 2) (2 * (Real.exp u - 1) * Real.exp u) u := by
        have h : HasDerivAt (fun y => (Real.exp y - 1) ^ 2)
            (((2 : ℕ) : ℝ) * (Real.exp u - 1) ^ (2 - 1) * Real.exp u) u :=
          ((Real.hasDerivAt_exp u).sub_const 1).pow 2
        have hval : (((2 : ℕ) : ℝ) * (Real.exp u - 1) ^ (2 - 1) * Real.exp u) =
            2 * (Real.exp u - 1) * Real.exp u := by norm_num
        rwa [hval] at h
      have h : HasDerivAt (fun y => -Real.exp y / (Real.exp y - 1) ^ 2)
          ((-Real.exp u * (Real.exp u - 1) ^ 2 - -Real.exp u * (2 * (Real.exp u - 1) * Real.exp u)) /
            ((Real.exp u - 1) ^ 2) ^ 2) u :=
        dnum.div dden (pow_ne_zero 2 he)
      have hval : (-Real.exp u * (Real.exp u - 1) ^ 2 - -Real.exp u * (2 * (Real.exp u - 1) * Real.exp u)) /
          ((Real.exp u - 1) ^ 2) ^ 2 = Real.exp u * (Real.exp u + 1) / (Real.exp u - 1) ^ 3 := by
        field_simp [he]; ring
      rwa [hval] at h
    have de : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-u)) u := by
      have h := (hasDerivAt_neg u).exp
      rwa [mul_neg, mul_one] at h
    have dr1 : HasDerivAt (fun y => 1 / y) (-1 / u ^ 2) u := by
      have h : HasDerivAt (fun y : ℝ => y⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu.ne'
      have hval : -(u ^ 2)⁻¹ = -1 / u ^ 2 := by rw [neg_div, one_div]
      rw [hval] at h
      simpa only [one_div] using h
    have dr2 : HasDerivAt (fun y => 1 / y ^ 2) (-2 / u ^ 3) u := by
      have h : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹)
          (-(((2 : ℕ) : ℝ) * u ^ (2 - 1) * 1) / (u ^ 2) ^ 2) u :=
        ((hasDerivAt_id u).pow 2).inv (pow_ne_zero 2 hu.ne')
      have hval : -(((2 : ℕ) : ℝ) * u ^ (2 - 1) * 1) / (u ^ 2) ^ 2 = -2 / u ^ 3 := by
        norm_num; field_simp [hu.ne']
      rw [hval] at h
      simpa only [one_div] using h
    have d2 : HasDerivAt (fun y => Real.exp (-y) * (1 / y + 1 / y ^ 2))
        (-Real.exp (-u) * (1 / u + 2 / u ^ 2 + 2 / u ^ 3)) u := by
      have h : HasDerivAt (fun y => Real.exp (-y) * (1 / y + 1 / y ^ 2))
          (-Real.exp (-u) * (1 / u + 1 / u ^ 2) + Real.exp (-u) * (-1 / u ^ 2 + -2 / u ^ 3)) u :=
        de.mul (dr1.add dr2)
      have hval : -Real.exp (-u) * (1 / u + 1 / u ^ 2) + Real.exp (-u) * (-1 / u ^ 2 + -2 / u ^ 3) =
          -Real.exp (-u) * (1 / u + 2 / u ^ 2 + 2 / u ^ 3) := by ring
      rwa [hval] at h
    have hadd : HasDerivAt g'
        (Real.exp u * (Real.exp u + 1) / (Real.exp u - 1) ^ 3 +
          -Real.exp (-u) * (1 / u + 2 / u ^ 2 + 2 / u ^ 3)) u :=
      d1.add d2
    have hval : Real.exp u * (Real.exp u + 1) / (Real.exp u - 1) ^ 3 +
        -Real.exp (-u) * (1 / u + 2 / u ^ 2 + 2 / u ^ 3) = g'' u := by
      simp only [g'']; ring
    rwa [hval] at hadd
  have hev : h0 =ᶠ[nhds x] g := by
    filter_upwards [eventually_gt_nhds hx] with u hu
    exact h0_eq_of_ne_zero hu.ne'
  have hd_ev : deriv h0 =ᶠ[nhds x] g' := by
    filter_upwards [eventually_gt_nhds hx] with u hu
    have hev_u : h0 =ᶠ[nhds u] g := by
      filter_upwards [eventually_gt_nhds hu] with y hy
      exact h0_eq_of_ne_zero hy.ne'
    rw [hev_u.deriv_eq, (hg1 u hu).deriv]
  rw [hd_ev.deriv_eq, (hg2 x hx).deriv]

lemma deriv_deriv_h0_bound_ge_one {x : ℝ} (hx : 1 ≤ x) :
    |deriv (deriv h0) x| ≤ 21 * Real.exp (-x) := by
  have hxpos : 0 < x := by linarith
  rw [deriv_deriv_h0_eq hxpos]
  have hexp2 : 2 ≤ Real.exp x := by
    calc (2 : ℝ) ≤ 1 + x := by linarith
      _ ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsub : Real.exp x / 2 ≤ Real.exp x - 1 := by linarith
  have hsub_pos : 0 < Real.exp x - 1 := by linarith
  have h1 : |Real.exp x * (Real.exp x + 1) / (Real.exp x - 1) ^ 3| ≤ 16 * Real.exp (-x) := by
    rw [abs_of_pos (by positivity), Real.exp_neg]
    rw [div_le_iff₀ (pow_pos hsub_pos 3)]
    have hpow : (Real.exp x / 2) ^ 3 ≤ (Real.exp x - 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsub 3
    have hnum : Real.exp x * (Real.exp x + 1) ≤ 2 * (Real.exp x) ^ 2 := by nlinarith
    have hrhs : 16 * (Real.exp x)⁻¹ * (Real.exp x / 2) ^ 3 = 2 * (Real.exp x) ^ 2 := by
      field_simp [(Real.exp_pos x).ne']; ring
    calc Real.exp x * (Real.exp x + 1) ≤ 2 * (Real.exp x) ^ 2 := hnum
      _ = 16 * (Real.exp x)⁻¹ * (Real.exp x / 2) ^ 3 := hrhs.symm
      _ ≤ 16 * (Real.exp x)⁻¹ * (Real.exp x - 1) ^ 3 := by gcongr
  have h2 : |Real.exp (-x) * (1 / x + 2 / x ^ 2 + 2 / x ^ 3)| ≤ 5 * Real.exp (-x) := by
    rw [abs_of_pos (by positivity)]
    have hx1 : 1 / x ≤ 1 := div_le_one_of_le₀ hx hxpos.le
    have hx2 : 2 / x ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (pow_pos hxpos 2)]; nlinarith
    have hx3 : 2 / x ^ 3 ≤ 2 := by
      rw [div_le_iff₀ (pow_pos hxpos 3)]; nlinarith [pow_nonneg hxpos.le 2]
    nlinarith [Real.exp_pos (-x)]
  calc _ ≤ |Real.exp x * (Real.exp x + 1) / (Real.exp x - 1) ^ 3| +
        |Real.exp (-x) * (1 / x + 2 / x ^ 2 + 2 / x ^ 3)| := abs_sub _ _
    _ ≤ 16 * Real.exp (-x) + 5 * Real.exp (-x) := add_le_add h1 h2
    _ = 21 * Real.exp (-x) := by ring

lemma integrableOn_Ioi_of_cont_exp (g : ℝ → ℝ) (C : ℝ)
    (hcont : ContinuousOn g (Set.Icc 0 1))
    (hcont_Ioi : ContinuousOn g (Set.Ioi 1))
    (hbd : ∀ x : ℝ, 1 ≤ x → |g x| ≤ C * Real.exp (-x)) :
    IntegrableOn g (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx); exact hx; linarith
  rw [hunion]
  apply IntegrableOn.union
  · exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hexp : IntegrableOn (fun x : ℝ => C * Real.exp (-x)) (Set.Ioi 1) := by
      have h1 : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Set.Ioi 1) :=
        integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
      have h2 : IntegrableOn (fun x : ℝ => C * Real.exp (-1 * x)) (Set.Ioi 1) := h1.const_mul C
      exact h2.congr_fun (fun x _ => by simp) measurableSet_Ioi
    refine hexp.mono' (hcont_Ioi.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact hbd x (le_of_lt hx)

lemma intervalIntegral_tendsto_Ioi_zero_inv {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 0)) :
    Tendsto (fun ε : ℝ => ∫ x in ε..ε⁻¹, g x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x in Set.Ioi 0, g x)) := by
  have h1 : IntegrableOn g (Set.Ioc 0 1) := hg.mono_set Set.Ioc_subset_Ioi_self
  have h2 : IntegrableOn g (Set.Ioi 1) := hg.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hlim2 : Tendsto (fun ε : ℝ => ∫ x in (1 : ℝ)..ε⁻¹, g x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x in Set.Ioi 1, g x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 1) h2 tendsto_inv_nhdsGT_zero
  have hlim1 : Tendsto (fun ε : ℝ => ∫ x in ε..1, g x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x in Set.Ioc 0 1, g x)) := by
    have hdom : Tendsto (fun ε : ℝ => ∫ x in Set.Ioc 0 1, (Set.Ioc ε 1).indicator g x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in Set.Ioc 0 1, g x)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖) ?_ ?_ h1.norm ?_
      · refine Filter.Eventually.of_forall fun ε =>
          h1.aestronglyMeasurable.indicator measurableSet_Ioc
      · refine Filter.Eventually.of_forall fun ε => Filter.Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ Set.Ioc ε 1
        · simp [hx]
        · simp [hx]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε
        have hmem : x ∈ Set.Ioc ε 1 := ⟨hε.2, hx.2⟩
        simp [hmem]
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [intervalIntegral.integral_of_le hε.2.le]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; ext x
    by_cases hx1 : x ∈ Set.Ioc 0 1
    · rw [Set.indicator_of_mem hx1]
    · have hx2 : x ∉ Set.Ioc ε 1 := fun h => hx1 ⟨lt_trans hε.1 h.1, h.2⟩
      rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2]
  have hunion : (∫ x in Set.Ioc (0 : ℝ) 1, g x) + (∫ x in Set.Ioi 1, g x) =
      ∫ x in Set.Ioi 0, g x := by
    have hset : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
      ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro (⟨h, _⟩ | h); exact h; linarith
      · intro h; by_cases hx : x ≤ 1; exact Or.inl ⟨h, hx⟩; exact Or.inr (lt_of_not_ge hx)
    rw [← MeasureTheory.setIntegral_union (by
      rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩; exact not_lt_of_ge h1.2 h2)
      measurableSet_Ioi h1 h2, hset]
  rw [← hunion]
  refine (hlim1.add hlim2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have h1le : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
  have hi1 : IntervalIntegrable g volume ε 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le]
    exact h1.mono_set fun x hx => ⟨lt_trans hε.1 hx.1, hx.2⟩
  have hi2 : IntervalIntegrable g volume 1 ε⁻¹ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1le]
    exact h2.mono_set fun x hx => hx.1
  exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

lemma integral_frullani_exp (N : ℕ) (hN : 1 ≤ N) :
    ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-x) - Real.exp (-(N : ℝ) * x)) / x = Real.log N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  let g : ℝ → ℝ := fun x => (Real.exp (-x) - Real.exp (-(N : ℝ) * x)) / x
  have hcont : ContinuousOn g (Set.Ioi 0) :=
    ((Real.continuous_exp.comp continuous_neg).sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.div
      continuousOn_id (fun x hx => ne_of_gt hx)
  have hint_g : IntegrableOn g (Set.Ioi 0) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hx, _⟩ | hx); exact hx; linarith
    rw [hunion]
    apply IntegrableOn.union
    · have hbd1 : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖g x‖ ≤ (N : ℝ) + 1 := by
        intro x hx
        rw [Real.norm_eq_abs]
        have hxpos : 0 < x := hx.1
        have h1 : |Real.exp (-x) - 1| ≤ x := by
          have : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
          have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          rw [abs_le]; constructor <;> linarith
        have h2 : |Real.exp (-(N : ℝ) * x) - 1| ≤ (N : ℝ) * x := by
          have : 1 - (N : ℝ) * x ≤ Real.exp (-(N : ℝ) * x) := by
            linarith [Real.add_one_le_exp (-(N : ℝ) * x)]
          have : Real.exp (-(N : ℝ) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          rw [abs_le]; constructor <;> linarith
        have h3 : |Real.exp (-x) - Real.exp (-(N : ℝ) * x)| ≤ ((N : ℝ) + 1) * x := by
          have : Real.exp (-x) - Real.exp (-(N : ℝ) * x) =
              (Real.exp (-x) - 1) - (Real.exp (-(N : ℝ) * x) - 1) := by ring
          rw [this]
          calc _ ≤ |Real.exp (-x) - 1| + |Real.exp (-(N : ℝ) * x) - 1| := abs_sub _ _
            _ ≤ x + (N : ℝ) * x := add_le_add h1 h2
            _ = ((N : ℝ) + 1) * x := by ring
        rw [abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
        exact h3
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (N : ℝ) + 1)).mono'
        (hcont.mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hbd1 x hx
    · have hexp : IntegrableOn (fun x : ℝ => 2 * Real.exp (-x)) (Set.Ioi 1) := by
        have h1 : IntegrableOn (fun x : ℝ => 2 * Real.exp (-1 * x)) (Set.Ioi 1) :=
          (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).const_mul 2
        exact h1.congr_fun (fun x _ => by simp) measurableSet_Ioi
      refine hexp.mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : (1 : ℝ) < x := hx
      have hxpos : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpos]
      have hle : Real.exp (-(N : ℝ) * x) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith)
      have hnum : |Real.exp (-x) - Real.exp (-(N : ℝ) * x)| ≤ 2 * Real.exp (-x) := by
        rw [abs_of_nonneg (by linarith)]; linarith [Real.exp_pos (-(N : ℝ) * x)]
      exact (div_le_self (abs_nonneg _) hx1.le).trans hnum
  have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∫ x in ε..ε⁻¹, g x) =
      (∫ x in ε..(N : ℝ) * ε, Real.exp (-x) / x) -
      (∫ x in ε⁻¹..(N : ℝ) * ε⁻¹, Real.exp (-x) / x) := by
    intro ε hε hε1
    have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
    have hle : ε ≤ ε⁻¹ := by
      have : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1.le
      linarith
    have hint1 : IntervalIntegrable (fun x => Real.exp (-x) / x) volume ε ε⁻¹ :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
        fun x hx => ne_of_gt (by linarith [hx.1] : (0 : ℝ) < x)).intervalIntegrable_of_Icc hle
    have hint2 : IntervalIntegrable (fun x => Real.exp (-(N : ℝ) * x) / x) volume ε ε⁻¹ :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
        continuousOn_id fun x hx => ne_of_gt (by linarith [hx.1] : (0 : ℝ) < x)).intervalIntegrable_of_Icc hle
    have hsplit : (∫ x in ε..ε⁻¹, g x) =
        (∫ x in ε..ε⁻¹, Real.exp (-x) / x) - (∫ x in ε..ε⁻¹, Real.exp (-(N : ℝ) * x) / x) := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      apply intervalIntegral.integral_congr
      intro x _; simp only [g]; ring
    have hcomp : (∫ x in ε..ε⁻¹, Real.exp (-(N : ℝ) * x) / x) =
        ∫ u in (N : ℝ) * ε..(N : ℝ) * ε⁻¹, Real.exp (-u) / u := by
      have hc := intervalIntegral.integral_comp_mul_left (f := fun u => Real.exp (-u) / u)
        (a := ε) (b := ε⁻¹) hNpos.ne'
      have hsimp : (∫ x in ε..ε⁻¹, Real.exp (-((N : ℝ) * x)) / ((N : ℝ) * x)) =
          (N : ℝ)⁻¹ * ∫ x in ε..ε⁻¹, Real.exp (-(N : ℝ) * x) / x := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _; dsimp only; rw [← neg_mul]; field_simp [hNpos.ne']
      rw [hsimp, smul_eq_mul] at hc
      have hm := congrArg ((N : ℝ) * ·) hc
      rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hNpos.ne',
          one_mul] at hm
      exact hm
    rw [hsplit, hcomp]
    have hint_all : ∀ a b : ℝ, 0 < a → 0 < b →
        IntervalIntegrable (fun x => Real.exp (-x) / x) volume a b := fun a b ha hb =>
      ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
        fun x hx => by
          rw [Set.mem_uIcc] at hx
          change x ≠ 0
          rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith).intervalIntegrable
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all ε ((N : ℝ) * ε) hε (by positivity))
      (hint_all ((N : ℝ) * ε) ε⁻¹ (by positivity) hεinv)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all ((N : ℝ) * ε) ε⁻¹ (by positivity) hεinv)
      (hint_all ε⁻¹ ((N : ℝ) * ε⁻¹) hεinv (by positivity))
    linarith
  have hlim_lhs : Tendsto (fun ε : ℝ => ∫ x in ε..ε⁻¹, g x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x in Set.Ioi 0, g x)) :=
    intervalIntegral_tendsto_Ioi_zero_inv hint_g
  have hlim_left : Tendsto (fun ε : ℝ => ∫ x in ε..(N : ℝ) * ε, Real.exp (-x) / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log N)) := by
    have hlog : ∀ ε : ℝ, 0 < ε → (∫ x in ε..(N : ℝ) * ε, (1 : ℝ) / x) = Real.log N := by
      intro ε hε
      rw [integral_one_div_of_pos hε (by positivity), mul_div_cancel_right₀ _ hε.ne']
    have hdiff : Tendsto (fun ε : ℝ => (∫ x in ε..(N : ℝ) * ε, Real.exp (-x) / x) - Real.log N)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      apply squeeze_zero_norm' (a := fun ε : ℝ => ((N : ℝ) - 1) * ε)
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := hε
        have hle : ε ≤ (N : ℝ) * ε := by nlinarith
        rw [← hlog ε hε0]
        have hint1 : IntervalIntegrable (fun x => Real.exp (-x) / x) volume ε ((N : ℝ) * ε) :=
          ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
            fun x hx => ne_of_gt (by linarith [hx.1] : (0 : ℝ) < x)).intervalIntegrable_of_Icc hle
        have hint2 : IntervalIntegrable (fun x => (1 : ℝ) / x) volume ε ((N : ℝ) * ε) :=
          (continuousOn_const.div continuousOn_id
            fun x hx => ne_of_gt (by linarith [hx.1] : (0 : ℝ) < x)).intervalIntegrable_of_Icc hle
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have hbd : ∀ᵐ x ∂volume, x ∈ Set.Ioc ε ((N : ℝ) * ε) →
            ‖Real.exp (-x) / x - 1 / x‖ ≤ 1 := by
          refine Filter.Eventually.of_forall fun x hx => ?_
          have hxpos : 0 < x := lt_trans hε0 hx.1
          rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hxpos, div_le_one hxpos]
          have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
          have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          rw [abs_le]; constructor <;> linarith
        calc ‖∫ x in ε..(N : ℝ) * ε, (Real.exp (-x) / x - 1 / x)‖
            ≤ ∫ x in ε..(N : ℝ) * ε, (1 : ℝ) :=
              intervalIntegral.norm_integral_le_of_norm_le hle hbd intervalIntegrable_const
          _ = ((N : ℝ) - 1) * ε := by simp; ring
      · have : Tendsto (fun ε : ℝ => ((N : ℝ) - 1) * ε) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (((N : ℝ) - 1) * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using this
    simpa using hdiff.add_const (Real.log N)
  have hlim_right : Tendsto (fun ε : ℝ => ∫ x in ε⁻¹..(N : ℝ) * ε⁻¹, Real.exp (-x) / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply squeeze_zero_norm' (a := fun ε : ℝ => Real.exp (-ε⁻¹) * Real.log N)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
      have hle : ε⁻¹ ≤ (N : ℝ) * ε⁻¹ := by nlinarith
      have hbd : ∀ᵐ x ∂volume, x ∈ Set.Ioc ε⁻¹ ((N : ℝ) * ε⁻¹) →
          ‖Real.exp (-x) / x‖ ≤ Real.exp (-ε⁻¹) * (1 / x) := by
        refine Filter.Eventually.of_forall fun x hx => ?_
        have hxpos : 0 < x := lt_trans hεinv hx.1
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), mul_one_div]
        gcongr; exact hx.1.le
      have hint_rhs : IntervalIntegrable (fun x => Real.exp (-ε⁻¹) * (1 / x)) volume ε⁻¹ ((N : ℝ) * ε⁻¹) :=
        (continuousOn_const.div continuousOn_id
          fun x hx => ne_of_gt (by linarith [hx.1] : (0 : ℝ) < x)).intervalIntegrable_of_Icc hle |>.const_mul _
      calc ‖∫ x in ε⁻¹..(N : ℝ) * ε⁻¹, Real.exp (-x) / x‖
          ≤ ∫ x in ε⁻¹..(N : ℝ) * ε⁻¹, Real.exp (-ε⁻¹) * (1 / x) :=
            intervalIntegral.norm_integral_le_of_norm_le hle hbd hint_rhs
        _ = Real.exp (-ε⁻¹) * ∫ x in ε⁻¹..(N : ℝ) * ε⁻¹, (1 : ℝ) / x :=
            intervalIntegral.integral_const_mul _ _
        _ = Real.exp (-ε⁻¹) * Real.log N := by
            rw [integral_one_div_of_pos hεinv (by positivity), mul_div_cancel_right₀ _ hεinv.ne']
    · have hexp0 : Tendsto (fun ε : ℝ => Real.exp (-ε⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
      simpa using hexp0.mul_const (Real.log N)
  have hlim_rhs : Tendsto (fun ε : ℝ => ∫ x in ε..ε⁻¹, g x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log N)) := by
    have h := hlim_left.sub hlim_right
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (hstep ε hε.1 hε.2).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

lemma integral_h0_eq_eulerMascheroni :
    ∫ x in Set.Ioi (0 : ℝ), h0 x = Real.eulerMascheroniConstant := by
  have hint_h0 : IntegrableOn h0 (Set.Ioi 0) :=
    integrableOn_Ioi_of_cont_exp h0 3
      contDiff_h0.continuous.continuousOn contDiff_h0.continuous.continuousOn
      (fun _ hx => h0_bound_ge_one hx)
  have hN_eq : ∀ N : ℕ, 1 ≤ N →
      (∫ x in Set.Ioi (0 : ℝ), h0 x) -
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(N : ℝ) * x) * (1 / (Real.exp x - 1) - 1 / x)) =
      (∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) - Real.log N := by
    intro N hN
    have hsum_exp : ∀ x : ℝ, 0 < x →
        (1 - Real.exp (-(N : ℝ) * x)) / (Real.exp x - 1) =
        ∑ n ∈ Finset.range N, Real.exp (-((n + 1 : ℕ) : ℝ) * x) := by
      intro x hx
      have hgt1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
      have hne : Real.exp (-x) ≠ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).ne
      have hgeom : (∑ n ∈ Finset.range N, Real.exp (-x) ^ n) =
          (1 - Real.exp (-x) ^ N) / (1 - Real.exp (-x)) := by
        rw [geom_sum_eq hne]
        have h1 : Real.exp (-x) - 1 = -(1 - Real.exp (-x)) := by ring
        have h2 : Real.exp (-x) ^ N - 1 = -(1 - Real.exp (-x) ^ N) := by ring
        rw [h1, h2, neg_div_neg_eq]
      have hlhs : ∑ n ∈ Finset.range N, Real.exp (-((n + 1 : ℕ) : ℝ) * x) =
          Real.exp (-x) * ∑ n ∈ Finset.range N, Real.exp (-x) ^ n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hlhs, hgeom, ← Real.exp_nat_mul, Real.exp_neg]
      have h1 : (N : ℝ) * (-x) = -(N : ℝ) * x := by ring
      rw [h1]
      field_simp [(Real.exp_pos x).ne', (sub_pos.mpr hgt1).ne']
    have hint_term : ∀ n : ℕ, IntegrableOn (fun x : ℝ => Real.exp (-((n + 1 : ℕ) : ℝ) * x)) (Set.Ioi 0) :=
      fun n => integrableOn_exp_mul_Ioi (by have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n); linarith) 0
    have hint_part1 : IntegrableOn (fun x => (1 - Real.exp (-(N : ℝ) * x)) / (Real.exp x - 1))
        (Set.Ioi 0) := by
      have hint_s : IntegrableOn (fun x => ∑ n ∈ Finset.range N, Real.exp (-((n + 1 : ℕ) : ℝ) * x))
          (Set.Ioi 0) :=
        MeasureTheory.integrable_finsetSum _ (fun n _ => hint_term n)
      exact hint_s.congr_fun (fun x hx => (hsum_exp x hx).symm) measurableSet_Ioi
    have hval1 : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(N : ℝ) * x)) / (Real.exp x - 1) =
        ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hsum_exp]
      rw [MeasureTheory.integral_finsetSum _ (fun n _ => hint_term n)]
      apply Finset.sum_congr rfl
      intro n _
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have h := integral_exp_mul_Ioi (a := -((n + 1 : ℕ) : ℝ)) (by linarith) (0 : ℝ)
      rw [h]; simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    have hint_rem : IntegrableOn
        (fun x : ℝ => Real.exp (-(N : ℝ) * x) * (1 / (Real.exp x - 1) - 1 / x)) (Set.Ioi 0) := by
      have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(N : ℝ) * x)) (Set.Ioi 0) :=
        integrableOn_exp_mul_Ioi (by have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; linarith) 0
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ => Real.exp (-(N : ℝ) * x) * (1 / (Real.exp x - 1) - 1 / x))
          (volume.restrict (Set.Ioi 0)) := by
        apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
        refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
        exact (continuousOn_const.div (Real.continuous_exp.continuousOn.sub continuousOn_const)
          fun x hx => (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne').sub
          (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx)
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hxpos : 0 < x := hx
      have hexp1 : x < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hxpos.ne']
      have hge0 : 0 ≤ 1 / x - 1 / (Real.exp x - 1) := by
        have h1 : 1 / (Real.exp x - 1) ≤ 1 / x := one_div_le_one_div_of_le hxpos hexp1.le
        linarith
      have hle1 : 1 / x - 1 / (Real.exp x - 1) ≤ 1 := by
        have hsub_pos : 0 < Real.exp x - 1 := by linarith
        rw [div_sub_div _ _ hxpos.ne' hsub_pos.ne', div_le_one (mul_pos hxpos hsub_pos)]
        have : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
        have hm := mul_le_mul_of_nonneg_right this (Real.exp_pos x).le
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at hm
        nlinarith
      have habs : |1 / (Real.exp x - 1) - 1 / x| ≤ 1 := by
        rw [abs_sub_comm, abs_of_nonneg hge0]; exact hle1
      nlinarith [Real.exp_pos (-(N : ℝ) * x)]
    have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
        h0 x - Real.exp (-(N : ℝ) * x) * (1 / (Real.exp x - 1) - 1 / x) =
        (1 - Real.exp (-(N : ℝ) * x)) / (Real.exp x - 1) -
        (Real.exp (-x) - Real.exp (-(N : ℝ) * x)) / x := by
      intro x hx
      rw [h0_eq_of_ne_zero (ne_of_gt hx)]
      ring
    rw [← integral_sub hint_h0 hint_rem, setIntegral_congr_fun measurableSet_Ioi hpt]
    have hint_part2 : IntegrableOn (fun x => (Real.exp (-x) - Real.exp (-(N : ℝ) * x)) / x)
        (Set.Ioi 0) := by
      have hsub := hint_part1.sub (hint_h0.sub hint_rem)
      refine hsub.congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [Pi.sub_apply]
      linarith [hpt x hx]
    rw [integral_sub hint_part1 hint_part2, hval1, integral_frullani_exp N hN]
  have hrem_tendsto : Tendsto (fun N : ℕ =>
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(N : ℝ) * x) * (1 / (Real.exp x - 1) - 1 / x))
      atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ)⁻¹)
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(N : ℝ) * x)) (Set.Ioi 0) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      calc ‖∫ x in Set.Ioi (0 : ℝ), Real.exp (-(N : ℝ) * x) * (1 / (Real.exp x - 1) - 1 / x)‖
          ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(N : ℝ) * x) := by
            refine norm_integral_le_of_norm_le hdom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hxpos : 0 < x := hx
            have hexp1 : x < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hxpos.ne']
            have hge0 : 0 ≤ 1 / x - 1 / (Real.exp x - 1) := by
              have := one_div_le_one_div_of_le hxpos hexp1.le; linarith
            have hle1 : 1 / x - 1 / (Real.exp x - 1) ≤ 1 := by
              have hsub_pos : 0 < Real.exp x - 1 := by linarith
              rw [div_sub_div _ _ hxpos.ne' hsub_pos.ne', div_le_one (mul_pos hxpos hsub_pos)]
              have : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
              have hm := mul_le_mul_of_nonneg_right this (Real.exp_pos x).le
              rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at hm
              nlinarith
            have habs : |1 / (Real.exp x - 1) - 1 / x| ≤ 1 := by
              rw [abs_sub_comm, abs_of_nonneg hge0]; exact hle1
            nlinarith [Real.exp_pos (-(N : ℝ) * x)]
        _ = (N : ℝ)⁻¹ := by
            have h := integral_exp_mul_Ioi (a := -(N : ℝ)) (by linarith) (0 : ℝ)
            rw [h]; simp [div_eq_mul_inv]
    · exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlhs : Tendsto (fun N : ℕ =>
      (∫ x in Set.Ioi (0 : ℝ), h0 x) -
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(N : ℝ) * x) * (1 / (Real.exp x - 1) - 1 / x)))
      atTop (nhds (∫ x in Set.Ioi (0 : ℝ), h0 x)) := by
    simpa using tendsto_const_nhds.sub hrem_tendsto
  have hlog_diff : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) - Real.log N) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) + (N : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simp only [Function.comp_apply]
    rw [show 1 + (N : ℝ)⁻¹ = ((N : ℝ) + 1) / (N : ℝ) by field_simp [hNpos.ne']]
    rw [Real.log_div (by positivity) hNpos.ne']
  have hrhs : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) - Real.log N)
      atTop (nhds Real.eulerMascheroniConstant) := by
    have h := Real.tendsto_eulerMascheroniSeq.add hlog_diff
    rw [add_zero] at h
    refine h.congr fun N => ?_
    simp only [Real.eulerMascheroniSeq, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have hsum : (∑ x ∈ Finset.Icc 1 N, ((x : ℝ)⁻¹)) =
        ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)),
            Finset.sum_range_succ, ih, one_div]
    rw [hsum]; ring
  have hcongr : Tendsto (fun N : ℕ =>
      (∫ x in Set.Ioi (0 : ℝ), h0 x) -
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(N : ℝ) * x) * (1 / (Real.exp x - 1) - 1 / x)))
      atTop (nhds Real.eulerMascheroniConstant) := by
    refine hrhs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hN_eq N hN).symm
  exact tendsto_nhds_unique hlhs hcongr

lemma summable_h0_mul {t : ℝ} (ht : 0 < t) : Summable (fun m : ℕ+ => h0 ((m : ℝ) * t)) := by
  have hdom : Summable (fun m : ℕ+ => 3 * Real.exp (-(m : ℝ) * t)) := by
    have h := summable_geometric_of_lt_one (Real.exp_pos (-t)).le
      (Real.exp_lt_one_iff.mpr (by linarith))
    refine ((h.comp_injective PNat.coe_injective).mul_left 3).congr fun m => ?_
    simp only [Function.comp_apply, ← Real.exp_nat_mul]; congr 2; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / t)
  have hfin : ({m : ℕ+ | M < (m : ℕ)}ᶜ : Set ℕ+).Finite := by
    have : ({m : ℕ+ | M < (m : ℕ)}ᶜ : Set ℕ+) = {m : ℕ+ | (m : ℕ) ≤ M} := by
      ext m; simp [not_lt]
    rw [this]
    exact (Set.finite_le_nat M).preimage PNat.coe_injective.injOn
  refine hdom.of_norm_bounded_eventually ?_
  filter_upwards [Filter.mem_cofinite.mpr hfin] with m hm
  have hmt : 1 ≤ (m : ℝ) * t := by
    have : (1 / t) < (m : ℝ) := lt_trans hM (Nat.cast_lt.mpr hm)
    rw [div_lt_iff₀ ht] at this
    exact this.le
  rw [Real.norm_eq_abs]
  simpa [neg_mul] using h0_bound_ge_one hmt

lemma part8_real :
    Tendsto (fun t : ℝ =>
      (∑' n : ℕ+, (σ 0 n : ℝ) * Real.exp (-(n : ℝ) * t)) -
      (Real.eulerMascheroniConstant - Real.log t) / t - 1 / 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (deriv h0) := contDiff_h0.deriv'
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv h0)) := hc1.deriv'
  have htrap := trapezoidal_tsum_tendsto h0 (deriv h0) (deriv (deriv h0))
    (fun x _ => (contDiff_h0.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hc1.differentiable (by simp) x).hasDerivAt)
    hc2.continuous.continuousOn
    (by
      apply squeeze_zero_norm' (a := fun x : ℝ => 3 * Real.exp (-x))
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.norm_eq_abs]; exact h0_bound_ge_one hx
      · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 3)
    (integrableOn_Ioi_of_cont_exp h0 3
      contDiff_h0.continuous.continuousOn contDiff_h0.continuous.continuousOn
      (fun _ hx => h0_bound_ge_one hx))
    (integrableOn_Ioi_of_cont_exp (deriv (deriv h0)) 21
      hc2.continuous.continuousOn hc2.continuous.continuousOn
      (fun _ hx => deriv_deriv_h0_bound_ge_one hx))
    (fun t ht => summable_h0_mul ht)
  rw [integral_h0_eq_eulerMascheroni, h0_zero] at htrap
  have hlog_lim : Tendsto (fun t : ℝ => -Real.log (1 - Real.exp (-t)) / t + Real.log t / t - 1 / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hd : HasDerivAt (fun x : ℝ => Real.log (den (-x))) (-1 / 2) 0 := by
      have hden0 : HasDerivAt (fun x : ℝ => den (-x)) (-1 / 2) 0 := by
        have h1 : HasDerivAt den (1 / 2) (-0) := by
          rw [neg_zero, ← deriv_den_zero]
          exact (contDiff_den.differentiable (by simp) 0).hasDerivAt
        have h2 := h1.comp 0 (hasDerivAt_neg 0)
        have hval : (1 / 2 : ℝ) * -1 = -1 / 2 := by ring
        rwa [hval] at h2
      have h2 := hden0.log (by rw [neg_zero]; exact den_ne_zero 0)
      simpa [den_zero] using h2
    have hsl := hd.tendsto_slope_zero_right
    have hsl' : Tendsto (fun t : ℝ => -(t⁻¹ * (Real.log (den (-t)) - Real.log (den (-0)))) - 1 / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := hsl.neg.sub_const (1 / 2 : ℝ)
      have hlim : -(-1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
      rw [hlim] at h
      simpa only [zero_add, smul_eq_mul] using h
    refine hsl'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hden_neg : den (-t) = (1 - Real.exp (-t)) / t := by
      have := mul_den_eq_exp_sub_one (-t)
      field_simp [ht0.ne']; linarith
    have hpos1 : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    rw [neg_zero, den_zero, Real.log_one, sub_zero, hden_neg, Real.log_div hpos1.ne' ht0.ne']
    field_simp [ht0.ne']; ring
  have hcomb := htrap.add hlog_lim
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [tsum_sigma_zero_eq_lambert ht0]
  have hsum_log : (∑' d : ℕ+, Real.exp (-((d : ℝ) * t)) / ((d : ℝ) * t)) =
      -Real.log (1 - Real.exp (-t)) / t := by
    have hr : |Real.exp (-t)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have hl := (Real.hasSum_pow_div_log_of_abs_lt_one hr).tsum_eq
    have h1 : (∑' d : ℕ+, Real.exp (-((d : ℝ) * t)) / ((d : ℝ) * t)) =
        (∑' d : ℕ+, Real.exp (-t) ^ (d : ℕ) / (d : ℝ)) / t := by
      rw [← tsum_div_const]
      congr 1; ext d
      rw [← Real.exp_nat_mul, div_div]; congr 2; ring
    rw [h1, ← hl]
    congr 1
    have hts := Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun d : ℕ+ => Real.exp (-t) ^ (d : ℕ) / (d : ℝ))
    rw [← hts]
    congr 1; ext m
    simp [Equiv.pnatEquivNat_symm_apply]
  have hsum_split : (∑' d : ℕ+, 1 / (Real.exp ((d : ℝ) * t) - 1)) =
      (∑' d : ℕ+, h0 ((d : ℝ) * t)) +
      (∑' d : ℕ+, Real.exp (-((d : ℝ) * t)) / ((d : ℝ) * t)) := by
    have hs1 : Summable (fun d : ℕ+ => h0 ((d : ℝ) * t)) := summable_h0_mul ht0
    have hs2 : Summable (fun d : ℕ+ => Real.exp (-((d : ℝ) * t)) / ((d : ℝ) * t)) := by
      have hr : |Real.exp (-t)| < 1 := by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
      have h := ((Real.hasSum_pow_div_log_of_abs_lt_one hr).summable.comp_injective
        Equiv.pnatEquivNat.injective).div_const t
      refine h.congr fun d => ?_
      simp only [Function.comp_apply, Equiv.pnatEquivNat_apply, div_div, ← Real.exp_nat_mul]
      have hd : d.natPred + 1 = (d : ℕ) := PNat.natPred_add_one d
      have hdR : (d.natPred : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd
      rw [hd, hdR]; congr 2; ring
    rw [← hs1.tsum_add hs2]
    congr 1; ext d
    have hdt : (d : ℝ) * t ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr d.ne_zero) ht0.ne'
    rw [h0_eq_of_ne_zero hdt]; ring
  rw [hsum_split, hsum_log]
  ring

-- ============================================================
-- 5. Case k ≥ 1 (C9) — uniform for BOTH even and odd k ≥ 1
-- ============================================================

noncomputable def rFun (x : ℝ) : ℝ := (den x)⁻¹

lemma contDiff_rFun : ContDiff ℝ (⊤ : ℕ∞) rFun :=
  contDiff_den.inv den_ne_zero

lemma rFun_zero : rFun 0 = 1 := by rw [rFun, den_zero, inv_one]

lemma rFun_mul_exp_sub_one (x : ℝ) : rFun x * (Real.exp x - 1) = x := by
  rw [rFun, ← mul_den_eq_exp_sub_one x]
  field_simp [den_ne_zero x]

lemma iteratedDeriv_exp_sub_one_zero (j : ℕ) :
    iteratedDeriv j (fun x : ℝ => Real.exp x - 1) 0 = if j = 0 then 0 else 1 := by
  rcases j with _ | j
  · simp
  · simp only [Nat.succ_ne_zero, ite_false]
    have hd : deriv (fun x : ℝ => Real.exp x - 1) = Real.exp := by
      ext x; exact ((Real.hasDerivAt_exp x).sub_const 1).deriv
    rw [iteratedDeriv_succ', hd]
    have hexp : ∀ n : ℕ, iteratedDeriv n Real.exp = Real.exp := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
    rw [hexp, Real.exp_zero]

lemma iteratedDeriv_rFun_zero (n : ℕ) :
    iteratedDeriv n rFun 0 = (bernoulli n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [rFun_zero, bernoulli_zero]
    · have heq : rFun * (fun x : ℝ => Real.exp x - 1) = (fun x : ℝ => x) :=
        funext rFun_mul_exp_sub_one
      have hL := iteratedDeriv_mul (n := n + 2) (x := (0 : ℝ))
        (contDiff_rFun.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (Real.contDiff_exp.sub (contDiff_const (c := (1 : ℝ)))).contDiffAt
      rw [heq] at hL
      have hId : iteratedDeriv (n + 2) (fun x : ℝ => x) 0 = 0 := by
        rw [iteratedDeriv_succ', show deriv (fun x : ℝ => x) = fun _ => 1 by ext; simp]
        rw [iteratedDeriv_succ', deriv_const']
        simp
      rw [hId] at hL
      rw [Finset.sum_range_succ] at hL
      simp only [Nat.sub_self, iteratedDeriv_exp_sub_one_zero,
        ite_true, mul_zero, add_zero] at hL
      have hsum_terms : (∑ i ∈ Finset.range (n + 2),
          ((n + 2).choose i : ℝ) * iteratedDeriv i rFun 0 *
            (if n + 2 - i = 0 then (0 : ℝ) else 1)) =
          (∑ i ∈ Finset.range (n + 1), ((n + 2).choose i : ℝ) * (bernoulli i : ℝ)) +
          ((n + 2 : ℝ) * iteratedDeriv (n + 1) rFun 0) := by
        rw [Finset.sum_range_succ]
        have hlast : (if n + 2 - (n + 1) = 0 then (0 : ℝ) else 1) = 1 := by simp
        rw [hlast, mul_one, Nat.choose_succ_self_right]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          have hne : n + 2 - i ≠ 0 := by omega
          rw [if_neg hne, mul_one, ih i (by omega)]
        · push_cast; ring
      rw [hsum_terms] at hL
      have hB := sum_bernoulli (n + 2)
      rw [if_neg (by omega : n + 2 ≠ 1), Finset.sum_range_succ, Nat.choose_succ_self_right] at hB
      have hBR : (∑ i ∈ Finset.range (n + 1), ((n + 2).choose i : ℝ) * (bernoulli i : ℝ)) +
          (n + 2 : ℝ) * (bernoulli (n + 1) : ℝ) = 0 := by
        have := congrArg (Rat.cast (K := ℝ)) hB
        push_cast at this
        linarith
      have hpos : (n + 2 : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpos
      linarith

noncomputable def numF (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / (2 * ((n + 1).factorial : ℝ)) - 1 / ((n + 2).factorial : ℝ)) * x ^ n

lemma contDiff_numF : ContDiff ℝ (⊤ : ℕ∞) numF :=
  contDiff_entire (fun n => 1 / (2 * ((n + 1).factorial : ℝ)) - 1 / ((n + 2).factorial : ℝ))
    fun R hR => by
      have hdom := ((summable_inv_fac_shift 1 hR).mul_left (1 / 2)).add (summable_inv_fac_shift 2 hR)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hdom
      have htri : |1 / (2 * ((n + 1).factorial : ℝ)) - 1 / ((n + 2).factorial : ℝ)| ≤
          1 / 2 * ((n + 1).factorial : ℝ)⁻¹ + ((n + 2).factorial : ℝ)⁻¹ := by
        calc _ ≤ |1 / (2 * ((n + 1).factorial : ℝ))| + |1 / ((n + 2).factorial : ℝ)| := abs_sub _ _
          _ = 1 / 2 * ((n + 1).factorial : ℝ)⁻¹ + ((n + 2).factorial : ℝ)⁻¹ := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring
      have hmul := mul_le_mul_of_nonneg_right htri (pow_nonneg hR n)
      linarith

lemma mul_numF_eq (x : ℝ) : x * numF x = x / 2 * den x - (den x - 1) := by
  unfold numF den
  have h1 : Summable (fun n : ℕ => 1 / (2 * ((n + 1).factorial : ℝ)) * x ^ n) := by
    refine ((summable_inv_fac_shift 1 (abs_nonneg x)).mul_left (1 / 2)).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]; ring_nf; rfl
  have h2 : Summable (fun n : ℕ => 1 / ((n + 2).factorial : ℝ) * x ^ n) := by
    refine (summable_inv_fac_shift 2 (abs_nonneg x)).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow, one_div]
  have hsplit : (∑' n : ℕ, (1 / (2 * ((n + 1).factorial : ℝ)) - 1 / ((n + 2).factorial : ℝ)) * x ^ n) =
      (∑' n : ℕ, 1 / (2 * ((n + 1).factorial : ℝ)) * x ^ n) -
      (∑' n : ℕ, 1 / ((n + 2).factorial : ℝ) * x ^ n) := by
    rw [← h1.tsum_sub h2]; congr 1; ext n; ring
  rw [hsplit, mul_sub]
  have hA : x * ∑' n : ℕ, 1 / (2 * ((n + 1).factorial : ℝ)) * x ^ n =
      x / 2 * ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ * x ^ n := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext n; ring
  have hB : x * ∑' n : ℕ, 1 / ((n + 2).factorial : ℝ) * x ^ n =
      (∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ * x ^ n) - 1 := by
    have hsum : Summable (fun n : ℕ => ((n + 1).factorial : ℝ)⁻¹ * x ^ n) := by
      refine (summable_inv_fac_shift 1 (abs_nonneg x)).of_norm_bounded fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, mul_one,
      add_sub_cancel_left]
    rw [← tsum_mul_left]
    congr 1; ext n; rw [pow_succ']; ring
  rw [hA, hB]

noncomputable def fFun (x : ℝ) : ℝ := numF x / den x

lemma contDiff_fFun : ContDiff ℝ (⊤ : ℕ∞) fFun :=
  contDiff_numF.div contDiff_den den_ne_zero

lemma fFun_zero : fFun 0 = 0 := by
  rw [fFun, den_zero, div_one, numF]
  have hsum : Summable (fun n : ℕ =>
      (1 / (2 * ((n + 1).factorial : ℝ)) - 1 / ((n + 2).factorial : ℝ)) * (0 : ℝ) ^ n) := by
    refine ((summable_inv_fac_shift 1 le_rfl).mul_left (1 / 2) |>.add
      (summable_inv_fac_shift 2 le_rfl)).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_zero]
    have htri : |1 / (2 * ((n + 1).factorial : ℝ)) - 1 / ((n + 2).factorial : ℝ)| ≤
        1 / 2 * ((n + 1).factorial : ℝ)⁻¹ + ((n + 2).factorial : ℝ)⁻¹ := by
      calc _ ≤ |1 / (2 * ((n + 1).factorial : ℝ))| + |1 / ((n + 2).factorial : ℝ)| := abs_sub _ _
        _ = 1 / 2 * ((n + 1).factorial : ℝ)⁻¹ + ((n + 2).factorial : ℝ)⁻¹ := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring
    have hmul := mul_le_mul_of_nonneg_right htri (pow_nonneg le_rfl n)
    linarith
  rw [hsum.tsum_eq_zero_add]
  simp [Nat.factorial]

lemma rFun_eq_one_add_mul_fFun (x : ℝ) : rFun x = 1 + x * (fFun x - 1 / 2) := by
  rw [rFun, fFun]
  have h := mul_numF_eq x
  have hne := den_ne_zero x
  field_simp [hne]
  linarith

lemma fFun_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    fFun x = 1 / (Real.exp x - 1) - 1 / x + 1 / 2 := by
  have h1 := rFun_eq_one_add_mul_fFun x
  have h2 := rFun_mul_exp_sub_one x
  have hexp : Real.exp x - 1 ≠ 0 := by
    intro h
    have : Real.exp x = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hx (Real.exp_injective this)
  have hr : rFun x = x / (Real.exp x - 1) := by field_simp [hexp]; linarith
  rw [hr] at h1
  field_simp [hx, hexp] at h1 ⊢
  linarith

lemma iteratedDeriv_fFun_zero (k : ℕ) (hk : 1 ≤ k) :
    iteratedDeriv k fFun 0 = (bernoulli (k + 1) : ℝ) / (k + 1) := by
  have heq : rFun = (fun _ : ℝ => (1 : ℝ)) + (fun x : ℝ => x) * (fun x : ℝ => fFun x - 1 / 2) :=
    funext rFun_eq_one_add_mul_fFun
  have h1 := congrArg (fun g => iteratedDeriv (k + 1) g 0) heq
  rw [iteratedDeriv_rFun_zero] at h1
  have hadd : iteratedDeriv (k + 1)
      ((fun _ : ℝ => (1 : ℝ)) + (fun x : ℝ => x) * (fun x : ℝ => fFun x - 1 / 2)) 0 =
      iteratedDeriv (k + 1) (fun _ : ℝ => (1 : ℝ)) 0 +
      iteratedDeriv (k + 1) ((fun x : ℝ => x) * (fun x : ℝ => fFun x - 1 / 2)) 0 :=
    iteratedDeriv_add contDiff_const.contDiffAt
      ((contDiff_id.mul (contDiff_fFun.sub contDiff_const)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  rw [hadd] at h1
  have hc0 : iteratedDeriv (k + 1) (fun _ : ℝ => (1 : ℝ)) 0 = 0 := by
    rw [iteratedDeriv_succ', deriv_const']; simp
  rw [hc0, zero_add] at h1
  have hmul := iteratedDeriv_mul (n := k + 1) (x := (0 : ℝ))
    (f := fun x : ℝ => x) (g := fun x : ℝ => fFun x - 1 / 2)
    contDiff_id.contDiffAt
    ((contDiff_fFun.sub contDiff_const).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  rw [hmul] at h1
  have hsum_id : (∑ i ∈ Finset.range (k + 2),
      ((k + 1).choose i : ℝ) * iteratedDeriv i (fun x : ℝ => x) 0 *
        iteratedDeriv (k + 1 - i) (fun x : ℝ => fFun x - 1 / 2) 0) =
      (k + 1 : ℝ) * iteratedDeriv k (fun x : ℝ => fFun x - 1 / 2) 0 := by
    have hterm : ∀ i ∈ Finset.range (k + 2), i ≠ 1 →
        ((k + 1).choose i : ℝ) * iteratedDeriv i (fun x : ℝ => x) 0 *
          iteratedDeriv (k + 1 - i) (fun x : ℝ => fFun x - 1 / 2) 0 = 0 := by
      intro i _ hi
      rcases i with _ | _ | j
      · simp
      · exact absurd rfl hi
      · have : iteratedDeriv (j + 2) (fun x : ℝ => x) 0 = 0 := by
          rw [iteratedDeriv_succ', show deriv (fun x : ℝ => x) = fun _ => 1 by ext; simp,
              iteratedDeriv_succ', deriv_const']
          simp
        rw [this, mul_zero, zero_mul]
    rw [Finset.sum_eq_single 1 hterm (by intro h; simp at h)]
    simp [Nat.choose_one_right]
  rw [hsum_id] at h1
  have hsub_deriv : iteratedDeriv k (fun x : ℝ => fFun x - 1 / 2) 0 = iteratedDeriv k fFun 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hd : deriv (fun x : ℝ => fFun x - 1 / 2) = deriv fFun := by
      ext x; exact ((contDiff_fFun.differentiable (by simp) x).hasDerivAt.sub_const _).deriv
    rw [iteratedDeriv_succ', hd, ← iteratedDeriv_succ']
  rw [hsub_deriv] at h1
  have hpos : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]
  linarith

-- Explicit formula for (-1)^k * iteratedDeriv k fFun u on u > 0
noncomputable def phiK (k : ℕ) (u : ℝ) : ℝ := (-1 : ℝ) ^ k * iteratedDeriv k fFun u

lemma contDiff_phiK (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (phiK k) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k fFun) := by
    induction k with
    | zero => simpa using contDiff_fFun
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv'
  exact contDiff_const.mul h

lemma hasDerivAt_tsum_pow_exp (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => ∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ) * x))
      (-(∑' d : ℕ+, (d : ℝ) ^ (k + 1) * Real.exp (-(d : ℝ) * u))) u := by
  set a : ℝ := u / 2
  have ha : 0 < a := by positivity
  have hnorm_lt : ‖Real.exp (-a)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hu_sum : Summable (fun d : ℕ+ => (d : ℝ) ^ (k + 1) * Real.exp (-(d : ℝ) * a)) := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one (k + 1) hnorm_lt
    refine (h0.comp_injective PNat.coe_injective).congr fun d => ?_
    simp only [Function.comp_apply, ← Real.exp_nat_mul]; congr 2; ring
  have hderiv := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi a) (y₀ := u)
    hu_sum isOpen_Ioi isPreconnected_Ioi
    (fun d y _ => by
      have hd : HasDerivAt (fun x : ℝ => Real.exp (-(d : ℝ) * x))
          (-(d : ℝ) * Real.exp (-(d : ℝ) * y)) y := by
        have h : HasDerivAt (fun x : ℝ => Real.exp (-(d : ℝ) * x))
            (Real.exp (-(d : ℝ) * y) * (-(d : ℝ) * 1)) y :=
          ((hasDerivAt_id y).const_mul (-(d : ℝ))).exp
        rwa [mul_one, mul_comm] at h
      have hm : HasDerivAt (fun x : ℝ => (d : ℝ) ^ k * Real.exp (-(d : ℝ) * x))
          ((d : ℝ) ^ k * (-(d : ℝ) * Real.exp (-(d : ℝ) * y))) y :=
        hd.const_mul ((d : ℝ) ^ k)
      have hval : (d : ℝ) ^ k * (-(d : ℝ) * Real.exp (-(d : ℝ) * y)) =
          -((d : ℝ) ^ (k + 1) * Real.exp (-(d : ℝ) * y)) := by rw [pow_succ]; ring
      rwa [hval] at hm)
    (fun d y hy => by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      nlinarith [Set.mem_Ioi.mp hy])
    (by show a < u; simp [a]; linarith)
    (by
      have hnorm_u : ‖Real.exp (-u)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      have h0 := summable_pow_mul_geometric_of_norm_lt_one k hnorm_u
      refine (h0.comp_injective PNat.coe_injective).congr fun d => ?_
      simp only [Function.comp_apply, ← Real.exp_nat_mul]; congr 2; ring)
    (by show a < u; simp [a]; linarith)
  simpa [tsum_neg] using hderiv

lemma phiK_eq_tsum_sub_pow (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    phiK k u = (∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ) * u)) -
      (Nat.factorial k : ℝ) / u ^ (k + 1) := by
  have hbase : ∀ x : ℝ, 0 < x →
      fFun x = (∑' d : ℕ+, Real.exp (-(d : ℝ) * x)) - 1 / x + 1 / 2 := by
    intro x hx
    rw [fFun_eq_of_ne_zero hx.ne']
    congr 2
    have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : (∑' d : ℕ+, Real.exp (-(d : ℝ) * x)) = Real.exp (-x) / (1 - Real.exp (-x)) := by
      have hsub : (∑' m : ℕ, Real.exp (-x) ^ (m + 1)) = Real.exp (-x) / (1 - Real.exp (-x)) := by
        simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr,
          div_eq_mul_inv]
      rw [← hsub]
      symm
      have hts := Equiv.tsum_eq Equiv.pnatEquivNat.symm (fun d : ℕ+ => Real.exp (-(d : ℝ) * x))
      rw [← hts]
      congr 1; ext m
      simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hgeom, Real.exp_neg]
    have hgt1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    field_simp [(Real.exp_pos x).ne', (sub_pos.mpr hgt1).ne']
  have hind : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x →
      phiK n x = (∑' d : ℕ+, (d : ℝ) ^ n * Real.exp (-(d : ℝ) * x)) -
        (Nat.factorial n : ℝ) / x ^ (n + 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction m with
    | zero =>
      intro x hx
      have hev : fFun =ᶠ[nhds x] (fun y => (∑' d : ℕ+, (d : ℝ) ^ 0 * Real.exp (-(d : ℝ) * y)) - 1 / y + 1 / 2) := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        simpa using hbase y hy
      have hd1 := hasDerivAt_tsum_pow_exp 0 hx
      have hd2 : HasDerivAt (fun y : ℝ => 1 / y) (-1 / x ^ 2) x := by
        have h := hasDerivAt_inv hx.ne'
        have hfun : (fun y : ℝ => y⁻¹) = (fun y => 1 / y) := by ext y; rw [one_div]
        rw [hfun] at h
        rwa [show -1 / x ^ 2 = -(x ^ 2)⁻¹ by rw [neg_div, one_div]]
      have hd : HasDerivAt (fun y : ℝ => (∑' d : ℕ+, (d : ℝ) ^ 0 * Real.exp (-(d : ℝ) * y)) - 1 / y + 1 / 2)
          (-(∑' d : ℕ+, (d : ℝ) ^ (0 + 1) * Real.exp (-(d : ℝ) * x)) - -1 / x ^ 2) x :=
        (hd1.sub hd2).add_const (1 / 2 : ℝ)
      rw [phiK, pow_one, iteratedDeriv_one, hev.deriv_eq, hd.deriv]
      simp [Nat.factorial]; ring
    | succ m ih =>
      intro x hx
      have hstep' : phiK (m + 2) x = -deriv (phiK (m + 1)) x := by
        have hcd : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv (m + 1) fFun) := by
          have h := (contDiff_const (c := (-1 : ℝ) ^ (m + 1))).mul (contDiff_phiK (m + 1))
          have h2 : (fun y => (-1 : ℝ) ^ (m + 1) * phiK (m + 1) y) = iteratedDeriv (m + 1) fFun := by
            ext y; simp [phiK, ← mul_assoc, ← mul_pow]
          rwa [h2] at h
        have hd : HasDerivAt (phiK (m + 1)) ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 2) fFun x) x := by
          have := (hcd.differentiable (by simp) x).hasDerivAt.const_mul ((-1 : ℝ) ^ (m + 1))
          rwa [← iteratedDeriv_succ] at this
        rw [hd.deriv, phiK, pow_succ]; ring
      rw [hstep']
      have hev : phiK (m + 1) =ᶠ[nhds x]
          (fun y => (∑' d : ℕ+, (d : ℝ) ^ (m + 1) * Real.exp (-(d : ℝ) * y)) -
            (Nat.factorial (m + 1) : ℝ) / y ^ (m + 2)) := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        exact ih (by omega) y hy
      have hd1 := hasDerivAt_tsum_pow_exp (m + 1) hx
      have hd2 : HasDerivAt (fun y : ℝ => (Nat.factorial (m + 1) : ℝ) / y ^ (m + 2))
          (-(Nat.factorial (m + 2) : ℝ) / x ^ (m + 3)) x := by
        have hp : HasDerivAt (fun y : ℝ => (y ^ (m + 2))⁻¹)
            (-(((m + 2 : ℕ) : ℝ) * x ^ (m + 1)) / (x ^ (m + 2)) ^ 2) x := by
          have h : HasDerivAt (fun y : ℝ => (y ^ (m + 2))⁻¹)
              (-(((m + 2 : ℕ) : ℝ) * x ^ (m + 2 - 1) * 1) / (x ^ (m + 2)) ^ 2) x :=
            ((hasDerivAt_id x).pow (m + 2)).inv (pow_ne_zero (m + 2) hx.ne')
          simpa only [show m + 2 - 1 = m + 1 by omega, mul_one] using h
        have hm : HasDerivAt (fun y : ℝ => (Nat.factorial (m + 1) : ℝ) / y ^ (m + 2))
            ((Nat.factorial (m + 1) : ℝ) * (-(((m + 2 : ℕ) : ℝ) * x ^ (m + 1)) / (x ^ (m + 2)) ^ 2)) x := by
          simpa only [div_eq_mul_inv] using hp.const_mul (Nat.factorial (m + 1) : ℝ)
        have hval : (Nat.factorial (m + 1) : ℝ) * (-(((m + 2 : ℕ) : ℝ) * x ^ (m + 1)) / (x ^ (m + 2)) ^ 2) =
            -(Nat.factorial (m + 2) : ℝ) / x ^ (m + 3) := by
          have hfac : (Nat.factorial (m + 2) : ℝ) = ((m + 2 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
            exact_mod_cast Nat.factorial_succ (m + 1)
          rw [hfac]
          have hx0 : x ≠ 0 := hx.ne'
          have hpow : (x ^ (m + 2)) ^ 2 = x ^ (m + 1) * x ^ (m + 3) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          rw [hpow]
          field_simp [pow_ne_zero _ hx0]
        rwa [hval] at hm
      have hsub : HasDerivAt
          (fun y : ℝ => (∑' d : ℕ+, (d : ℝ) ^ (m + 1) * Real.exp (-(d : ℝ) * y)) -
            (Nat.factorial (m + 1) : ℝ) / y ^ (m + 2))
          (-(∑' d : ℕ+, (d : ℝ) ^ (m + 1 + 1) * Real.exp (-(d : ℝ) * x)) -
            -(Nat.factorial (m + 2) : ℝ) / x ^ (m + 3)) x :=
        hd1.sub hd2
      rw [hev.deriv_eq, hsub.deriv]
      rw [show (m + 1).succ = m + 2 from rfl]
      ring
  exact hind k hk u hu

lemma phiK_tail_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → |phiK k u| ≤ C / u ^ (k + 1) := by
  have hnorm_lt : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hsum1 : Summable (fun d : ℕ+ => (d : ℝ) ^ k * Real.exp (-(d : ℝ))) := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one k hnorm_lt
    refine (h0.comp_injective PNat.coe_injective).congr fun d => ?_
    simp only [Function.comp_apply, ← Real.exp_nat_mul]; congr 2; ring
  -- For u ≥ 1, d^k * e^{-d*u} ≤ d^k * e^{-d} * e^{-(u-1)} ≤ d^k * e^{-d} * (k+1)! / u^{k+1} * e
  set S : ℝ := ∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ))
  refine ⟨S * Real.exp 1 * (Nat.factorial (k + 1) : ℝ) + (Nat.factorial k : ℝ), fun u hu => ?_⟩
  have hupos : 0 < u := by linarith
  rw [phiK_eq_tsum_sub_pow k hk hupos]
  have hexp_bound : Real.exp (-(u - 1)) ≤ Real.exp 1 * (Nat.factorial (k + 1) : ℝ) / u ^ (k + 1) := by
    have hfac := Real.pow_div_factorial_le_exp u hupos.le (k + 1)
    have h1 : u ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp u := hfac
    have h2 : Real.exp (-u) ≤ (Nat.factorial (k + 1) : ℝ) / u ^ (k + 1) := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hupos (k + 1)),
          inv_mul_le_iff₀ (Real.exp_pos u)]
      have hm := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (Nat.factorial (k + 1)))
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at hm
      linarith
    rw [show -(u - 1) = 1 + (-u) by ring, Real.exp_add]
    calc Real.exp 1 * Real.exp (-u)
        ≤ Real.exp 1 * ((Nat.factorial (k + 1) : ℝ) / u ^ (k + 1)) := by gcongr
      _ = Real.exp 1 * (Nat.factorial (k + 1) : ℝ) / u ^ (k + 1) := by ring
  have htsum_bound : ∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ) * u) ≤ S * Real.exp (-(u - 1)) := by
    rw [← tsum_mul_right]
    have hsum_u : Summable (fun d : ℕ+ => (d : ℝ) ^ k * Real.exp (-(d : ℝ) * u)) := by
      have hn : ‖Real.exp (-u)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by linarith)
      refine ((summable_pow_mul_geometric_of_norm_lt_one k hn).comp_injective
        PNat.coe_injective).congr fun d => ?_
      simp only [Function.comp_apply, ← Real.exp_nat_mul]; congr 2; ring
    apply Summable.tsum_le_tsum _ hsum_u (hsum1.mul_right _)
    intro d
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
    nlinarith
  have htsum_nonneg : 0 ≤ ∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ) * u) :=
    tsum_nonneg fun _ => by positivity
  calc |(∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ) * u)) - (Nat.factorial k : ℝ) / u ^ (k + 1)|
      ≤ |∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ) * u)| + |(Nat.factorial k : ℝ) / u ^ (k + 1)| :=
        abs_sub _ _
    _ = (∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ) * u)) + (Nat.factorial k : ℝ) / u ^ (k + 1) := by
        rw [abs_of_nonneg htsum_nonneg, abs_of_nonneg (by positivity)]
    _ ≤ S * Real.exp (-(u - 1)) + (Nat.factorial k : ℝ) / u ^ (k + 1) := by linarith
    _ ≤ S * (Real.exp 1 * (Nat.factorial (k + 1) : ℝ) / u ^ (k + 1)) +
        (Nat.factorial k : ℝ) / u ^ (k + 1) := by
        have hS0 : 0 ≤ S := tsum_nonneg fun _ => by positivity
        nlinarith
    _ = (S * Real.exp 1 * (Nat.factorial (k + 1) : ℝ) + (Nat.factorial k : ℝ)) / u ^ (k + 1) := by
        ring

lemma tendsto_phiK_atTop (k : ℕ) (hk : 1 ≤ k) : Tendsto (phiK k) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := phiK_tail_bound k hk
  apply squeeze_zero_norm' (a := fun u : ℝ => C / u ^ (k + 1))
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
    rw [Real.norm_eq_abs]; exact hC u hu
  · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : k + 1 ≠ 0))).const_mul C

lemma integrableOn_phiK (k : ℕ) (hk : 1 ≤ k) : IntegrableOn (phiK k) (Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := phiK_tail_bound k hk
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx); exact hx; linarith
  rw [hunion]
  apply IntegrableOn.union
  · exact ((contDiff_phiK k).continuous.continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · have hpow : IntegrableOn (fun u : ℝ => C / u ^ (k + 1)) (Set.Ioi 1) := by
      have h1 : IntegrableOn (fun u : ℝ => u ^ (-((k + 1 : ℕ) : ℝ))) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          push_cast; linarith) zero_lt_one
      have h2 : IntegrableOn (fun u : ℝ => C * u ^ (-((k + 1 : ℕ) : ℝ))) (Set.Ioi 1) :=
        h1.const_mul C
      refine h2.congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hupos : 0 < u := lt_trans zero_lt_one hu
      dsimp only
      rw [Real.rpow_neg hupos.le, Real.rpow_natCast, div_eq_mul_inv]
    refine hpow.mono' ((contDiff_phiK k).continuous.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact hC u (le_of_lt hu)

lemma summable_phiK_mul (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ+ => phiK k ((m : ℝ) * t)) := by
  obtain ⟨C, hC⟩ := phiK_tail_bound k hk
  have hp : Summable (fun m : ℕ+ => (C / t ^ (k + 1)) * ((m : ℝ) ^ (k + 1))⁻¹) := by
    have h := (Real.summable_nat_pow_inv.mpr (by omega : 1 < k + 1)).comp_injective PNat.coe_injective
    exact h.mul_left (C / t ^ (k + 1))
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / t)
  have hfin : ({m : ℕ+ | M < (m : ℕ)}ᶜ : Set ℕ+).Finite := by
    have : ({m : ℕ+ | M < (m : ℕ)}ᶜ : Set ℕ+) = {m : ℕ+ | (m : ℕ) ≤ M} := by
      ext m; simp [not_lt]
    rw [this]
    exact (Set.finite_le_nat M).preimage PNat.coe_injective.injOn
  refine hp.of_norm_bounded_eventually ?_
  filter_upwards [Filter.mem_cofinite.mpr hfin] with m hm
  have hmt : 1 ≤ (m : ℝ) * t := by
    have : (1 / t) < (m : ℝ) := lt_trans hM (Nat.cast_lt.mpr hm)
    rw [div_lt_iff₀ ht] at this
    exact this.le
  rw [Real.norm_eq_abs]
  calc |phiK k ((m : ℝ) * t)| ≤ C / ((m : ℝ) * t) ^ (k + 1) := hC _ hmt
    _ = C / t ^ (k + 1) * ((m : ℝ) ^ (k + 1))⁻¹ := by rw [mul_pow]; ring

lemma deriv_phiK (k : ℕ) : deriv (phiK k) = fun u => -phiK (k + 1) u := by
  ext u
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k fFun) := by
    have h := (contDiff_const (c := (-1 : ℝ) ^ k)).mul (contDiff_phiK k)
    have h2 : (fun y => (-1 : ℝ) ^ k * phiK k y) = iteratedDeriv k fFun := by
      ext y; simp [phiK, ← mul_assoc, ← mul_pow]
    rwa [h2] at h
  have hd : HasDerivAt (phiK k) ((-1 : ℝ) ^ k * iteratedDeriv (k + 1) fFun u) u := by
    have := (hcd.differentiable (by simp) u).hasDerivAt.const_mul ((-1 : ℝ) ^ k)
    rwa [← iteratedDeriv_succ] at this
  rw [hd.deriv, phiK, pow_succ]; ring

lemma integral_phiK (k : ℕ) (hk : 1 ≤ k) :
    ∫ u in Set.Ioi (0 : ℝ), phiK k u =
      if k = 1 then -1 / 2 else (-1 : ℝ) ^ (k - 1) * (bernoulli k : ℝ) / k := by
  have hint := integrableOn_phiK k hk
  have hlim_int : Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, phiK k u) atTop
      (nhds (∫ u in Set.Ioi 0, phiK k u)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := 0) hint tendsto_id
  have hFTC : ∀ R : ℝ, (∫ u in (0 : ℝ)..R, phiK k u) =
      (-phiK (k - 1) R) - (-phiK (k - 1) 0) := by
    intro R
    have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun y => -phiK (k - 1) y) (phiK k u) u := by
      intro u _
      have h1 := ((contDiff_phiK (k - 1)).differentiable (by simp) u).hasDerivAt.neg
      rw [deriv_phiK (k - 1), hk', neg_neg] at h1
      exact h1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((contDiff_phiK k).continuous.intervalIntegrable 0 R)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · -- k = 1: phiK 0 = fFun, fFun 0 = 0, lim_{R→∞} fFun R = 1/2
    simp only [ite_true]
    have hf_lim : Tendsto (fun R : ℝ => -phiK 0 R - (-phiK 0 0)) atTop (nhds (-1 / 2)) := by
      have hlim_f : Tendsto fFun atTop (nhds (1 / 2)) := by
        have h1 : Tendsto (fun R : ℝ => 1 / (Real.exp R - 1) - 1 / R + 1 / 2) atTop
            (nhds (0 - 0 + 1 / 2)) := by
          have ha : Tendsto (fun R : ℝ => 1 / (Real.exp R - 1)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)
          have hb : Tendsto (fun R : ℝ => 1 / R) atTop (nhds 0) := by
            simpa [one_div] using tendsto_inv_atTop_zero
          exact (ha.sub hb).add_const (1 / 2)
        simp only [sub_zero, zero_add] at h1
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        exact (fFun_eq_of_ne_zero hR.ne').symm
      have hphi0 : phiK 0 = fFun := by ext x; simp [phiK]
      rw [hphi0, fFun_zero]
      have hneg : Tendsto (fun R : ℝ => -fFun R) atTop (nhds (-1 / 2)) := by
        simpa [neg_div] using hlim_f.neg
      simpa only [neg_zero, sub_zero] using hneg
    exact tendsto_nhds_unique hlim_int (hf_lim.congr fun R => (hFTC R).symm)
  · -- k ≥ 2: phiK (k - 1) R → 0 as R → ∞
    have hk_ne : k ≠ 1 := by omega
    rw [if_neg hk_ne]
    have hlim_rhs : Tendsto (fun R : ℝ => -phiK (k - 1) R - (-phiK (k - 1) 0)) atTop
        (nhds (phiK (k - 1) 0)) := by
      have := (tendsto_phiK_atTop (k - 1) (by omega)).neg.sub_const (-phiK (k - 1) 0)
      simpa using this
    have heq := tendsto_nhds_unique hlim_int (hlim_rhs.congr fun R => (hFTC R).symm)
    rw [heq, phiK, iteratedDeriv_fFun_zero (k - 1) (by omega)]
    have hkR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    rw [show k - 1 + 1 = k by omega, hkR]
    ring

lemma part9_real (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ =>
      (∑' n : ℕ+, (σ k n : ℝ) * Real.exp (-(n : ℝ) * t)) -
      ((Nat.factorial k : ℝ) * (∑' m : ℕ+, ((m : ℝ) ^ (k + 1))⁻¹) / t ^ (k + 1) +
        (if k = 1 then -1 / 2 else (-1 : ℝ) ^ (k - 1) * (bernoulli k : ℝ) / k) / t) +
      (-1 : ℝ) ^ k * (bernoulli (k + 1) : ℝ) / (k + 1) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hderiv1 : ∀ x ≥ 0, HasDerivAt (phiK k) (-phiK (k + 1) x) x := fun x _ => by
    have h := ((contDiff_phiK k).differentiable (by simp) x).hasDerivAt
    rwa [deriv_phiK k] at h
  have hderiv2 : ∀ x ≥ 0, HasDerivAt (fun y => -phiK (k + 1) y) (phiK (k + 2) x) x := fun x _ => by
    have h := ((contDiff_phiK (k + 1)).differentiable (by simp) x).hasDerivAt.neg
    rwa [deriv_phiK (k + 1), neg_neg] at h
  have htrap := trapezoidal_tsum_tendsto (phiK k) (fun y => -phiK (k + 1) y) (phiK (k + 2))
    hderiv1 hderiv2
    (contDiff_phiK (k + 2)).continuous.continuousOn
    (tendsto_phiK_atTop k hk)
    (integrableOn_phiK k hk)
    (integrableOn_phiK (k + 2) (by omega))
    (fun t ht => summable_phiK_mul k hk ht)
  rw [integral_phiK k hk, phiK, iteratedDeriv_fFun_zero k hk] at htrap
  refine htrap.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  rw [tsum_sigma_eq_tsum_m_d k ht0]
  have hs_phi : Summable (fun m : ℕ+ => phiK k ((m : ℝ) * t)) := summable_phiK_mul k hk ht0
  have hs_pow : Summable (fun m : ℕ+ => (Nat.factorial k : ℝ) / ((m : ℝ) * t) ^ (k + 1)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by omega : 1 < k + 1)).comp_injective PNat.coe_injective
    refine (h.mul_left ((Nat.factorial k : ℝ) / t ^ (k + 1))).congr fun m => ?_
    simp only [Function.comp_apply, mul_pow]; ring
  have hsplit : (∑' m : ℕ+, ∑' d : ℕ+, (d : ℝ) ^ k * Real.exp (-(d : ℝ) * ((m : ℝ) * t))) =
      (∑' m : ℕ+, phiK k ((m : ℝ) * t)) +
      (∑' m : ℕ+, (Nat.factorial k : ℝ) / ((m : ℝ) * t) ^ (k + 1)) := by
    rw [← hs_phi.tsum_add hs_pow]
    congr 1; ext m
    have hmt : 0 < (m : ℝ) * t := mul_pos (Nat.cast_pos.mpr m.pos) ht0
    rw [phiK_eq_tsum_sub_pow k hk hmt]; ring
  have hpow_tsum : (∑' m : ℕ+, (Nat.factorial k : ℝ) / ((m : ℝ) * t) ^ (k + 1)) =
      (Nat.factorial k : ℝ) * (∑' m : ℕ+, ((m : ℝ) ^ (k + 1))⁻¹) / t ^ (k + 1) := by
    symm
    rw [← tsum_mul_left, ← tsum_div_const]
    congr 1; ext m
    rw [mul_pow]; ring
  rw [hsplit, hpow_tsum]
  ring



-- ============================================================
-- 6. Bridge from real Lambert asymptotics to C8 and C9
-- ============================================================

lemma tsum_extSigma_exp_eq_add_real (k : ℕ) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, extSigma k c n * Complex.exp (-((n : ℂ) * t))) =
      c + ((∑' n : ℕ+, (σ k n : ℝ) * Real.exp (-(n : ℝ) * t)) : ℂ) := by
  have hnorm : ‖Complex.exp (-(t : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : ∀ n : ℕ, Complex.exp (-((n : ℂ) * t)) = Complex.exp (-(t : ℂ)) ^ n := fun n => by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hsum : Summable (fun n : ℕ => extSigma k c n * Complex.exp (-((n : ℂ) * t))) := by
    have h := (summable_norm_extSigma_mul_pow k c hnorm).of_norm
    exact h.congr fun n => by rw [hpow n]
  rw [hsum.tsum_eq_zero_add]
  simp only [extSigma, Nat.cast_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  congr 1
  have hts := Equiv.tsum_eq Equiv.pnatEquivNat.symm
    (fun n : ℕ+ => (((σ k n : ℝ) : ℂ) * (Real.exp (-(n : ℝ) * t) : ℂ)))
  rw [← hts]
  congr 1; ext m
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
  congr 2; ring

lemma tendsto_extSigma_iff (k : ℕ) (P : ℝ → ℂ) (c0 : ℂ)
    (h0 : Tendsto
      (fun t : ℝ => (∑' n : ℕ, extSigma k c0 n * Complex.exp (-((n : ℂ) * t))) - P t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (c : ℂ) :
    Tendsto
      (fun t : ℝ => (∑' n : ℕ, extSigma k c n * Complex.exp (-((n : ℂ) * t))) - P t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔ c = c0 := by
  constructor
  · intro hc
    have hsub := hc.sub h0
    rw [sub_zero] at hsub
    have hconst : Tendsto (fun _ : ℝ => c - c0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [tsum_extSigma_exp_eq_add_real k c ht, tsum_extSigma_exp_eq_add_real k c0 ht]
      ring
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have heq := tendsto_nhds_unique tendsto_const_nhds hconst
    exact sub_eq_zero.mp heq
  · rintro rfl; exact h0

lemma part8 (c : ℂ) :
    Tendsto
      (fun t : ℝ =>
        (∑' n : ℕ, extSigma 0 c n * Complex.exp (-((n : ℂ) * t))) -
          (((Real.eulerMascheroniConstant - Real.log t) / t : ℝ) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
      c = riemannZeta 0 / 2 := by
  refine tendsto_extSigma_iff 0 _ (riemannZeta 0 / 2) ?_ c
  have hC := (Complex.continuous_ofReal.continuousAt.tendsto).comp part8_real
  simp only [Complex.ofReal_zero] at hC
  refine hC.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply]
  rw [tsum_extSigma_exp_eq_add_real 0 (riemannZeta 0 / 2) ht, riemannZeta_zero]
  push_cast
  ring

lemma zeta_nat_succ_eq_ofReal_tsum (k : ℕ) (hk : 1 ≤ k) :
    riemannZeta ((k : ℂ) + 1) = ((∑' m : ℕ+, ((m : ℝ) ^ (k + 1))⁻¹ : ℝ) : ℂ) := by
  have hz := zeta_nat_eq_tsum_of_gt_one (k := k + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hz
  rw [hz, Complex.ofReal_tsum]
  have hsum : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (k + 1)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by omega : 1 < k + 1))
    refine (Complex.ofRealCLM.summable h).congr fun n => ?_
    simp [one_div]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow (by omega : k + 1 ≠ 0), div_zero, zero_add]
  have hts := Equiv.tsum_eq Equiv.pnatEquivNat.symm
    (fun m : ℕ+ => ((((m : ℝ) ^ (k + 1))⁻¹ : ℝ) : ℂ))
  rw [← hts]
  congr 1; ext m
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_natCast, one_div]

lemma zeta_one_sub_eq_ofReal (k : ℕ) (hk : 1 ≤ k) :
    riemannZeta (1 - (k : ℂ)) =
      ((if k = 1 then (-1 / 2 : ℝ) else (-1 : ℝ) ^ (k - 1) * (bernoulli k : ℝ) / k : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [riemannZeta_zero]
  · have hne : k ≠ 1 := by omega
    rw [if_neg hne]
    have hcast : (1 - (k : ℂ)) = -((k - 1 : ℕ) : ℂ) := by
      have : (k : ℂ) = ((k - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hk).symm
      rw [this]; ring
    rw [hcast, riemannZeta_neg_nat_eq_bernoulli (k - 1)]
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    have hk1C : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast hk1
    rw [hk1, hk1C]
    push_cast
    rfl

lemma part9 (k : ℕ) (hk : 1 ≤ k) (c : ℂ) :
    Tendsto
      (fun t : ℝ =>
        (∑' n : ℕ, extSigma k c n * Complex.exp (-((n : ℂ) * t))) -
          ((Nat.factorial k : ℂ) * riemannZeta ((k : ℂ) + 1) / (t : ℂ) ^ (k + 1) +
            riemannZeta (1 - (k : ℂ)) / (t : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
      c = riemannZeta (-(k : ℂ)) / 2 := by
  refine tendsto_extSigma_iff k _ (riemannZeta (-(k : ℂ)) / 2) ?_ c
  have hC := (Complex.continuous_ofReal.continuousAt.tendsto).comp (part9_real k hk)
  simp only [Complex.ofReal_zero] at hC
  refine hC.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply]
  rw [tsum_extSigma_exp_eq_add_real k (riemannZeta (-(k : ℂ)) / 2) ht,
      zeta_nat_succ_eq_ofReal_tsum k hk, zeta_one_sub_eq_ofReal k hk,
      riemannZeta_neg_nat_eq_bernoulli k]
  push_cast
  ring

end OMA.P_mo_421014_c3

theorem OMA.solution : type_of% @OMA.S_mo_421014_c3.main :=
  ⟨OMA.P_mo_421014_c3.part1,
   OMA.P_mo_421014_c3.part2,
   OMA.P_mo_421014_c3.part3,
   OMA.P_mo_421014_c3.part4,
   OMA.P_mo_421014_c3.part5,
   OMA.P_mo_421014_c3.part6,
   OMA.P_mo_421014_c3.part7,
   OMA.P_mo_421014_c3.part8,
   OMA.P_mo_421014_c3.part9,
   OMA.P_mo_421014_c3.part10⟩
