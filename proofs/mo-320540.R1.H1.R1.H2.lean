import OMAReductions.R_mo_320540_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_320540_R1_H1_R1_H2

open NormedSpace Topology Filter
open scoped Matrix

/-! Section 1: Logarithm series in finite-dimensional complex normed algebras -/

section LogSeries

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℚ A] [CompleteSpace A]

noncomputable def logSeries (a : A) : A :=
  ∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1)

omit [NormedAlgebra ℚ A] [CompleteSpace A] in
lemma norm_logSeries_term_le (a : A) (n : ℕ) :
    ‖((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1)‖ ≤ ‖a‖ ^ (n + 1) := by
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_pos n
  calc
    (1 / ((n + 1 : ℕ) : ℝ)) * ‖a ^ (n + 1)‖ ≤ 1 * ‖a ^ (n + 1)‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖a ^ (n + 1)‖ := one_mul _
    _ ≤ ‖a‖ ^ (n + 1) := norm_pow_le' a (Nat.succ_pos n)

omit [NormedAlgebra ℚ A] in
lemma summable_logSeries {a : A} (ha : ‖a‖ < 1) :
    Summable fun n : ℕ => ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ‖a‖ ^ (n + 1)) ?_ (norm_logSeries_term_le a)
  simpa [pow_succ'] using (summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left ‖a‖

omit [NormedAlgebra ℚ A] in
lemma norm_logSeries_le {a : A} (ha : ‖a‖ < 1) :
    ‖logSeries a‖ ≤ ‖a‖ / (1 - ‖a‖) := by
  have hs : Summable fun n : ℕ => ‖a‖ ^ (n + 1) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left ‖a‖
  have hsn : Summable fun n : ℕ => ‖((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_logSeries_term_le a) hs
  calc
    ‖logSeries a‖ ≤ ∑' n : ℕ, ‖((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1)‖ :=
      norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, ‖a‖ ^ (n + 1) :=
      Summable.tsum_le_tsum (norm_logSeries_term_le a) hsn hs
    _ = ‖a‖ * ∑' n : ℕ, ‖a‖ ^ n := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    _ = ‖a‖ / (1 - ‖a‖) := by
      rw [tsum_geometric_of_lt_one (norm_nonneg a) ha, div_eq_mul_inv]

omit [NormedAlgebra ℚ A] in
lemma norm_exp_sub_one_le_div {x : A} (hx : ‖x‖ < 1) :
    ‖NormedSpace.exp x - 1‖ ≤ ‖x‖ / (1 - ‖x‖) := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' x
  have hsub : NormedSpace.exp x - 1 = ∑' n : ℕ, ((((n + 1).factorial : ℂ)⁻¹)) • x ^ (n + 1) := by
    have h1 := hsum.tsum_eq.symm
    rw [hsum.summable.tsum_eq_zero_add] at h1
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at h1
    exact (eq_sub_of_add_eq' h1.symm).symm
  rw [hsub]
  have hterm : ∀ n : ℕ, ‖(((n + 1).factorial : ℂ)⁻¹) • x ^ (n + 1)‖ ≤ ‖x‖ ^ (n + 1) := by
    intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : (((n + 1).factorial : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (n + 1))
    calc
      (((n + 1).factorial : ℝ))⁻¹ * ‖x ^ (n + 1)‖ ≤ 1 * ‖x ^ (n + 1)‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖x ^ (n + 1)‖ := one_mul _
      _ ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)
  have hs : Summable fun n : ℕ => ‖x‖ ^ (n + 1) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left ‖x‖
  have hs_exp : Summable fun n : ℕ => ‖(((n + 1).factorial : ℂ)⁻¹) • x ^ (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs
  calc
    ‖∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • x ^ (n + 1)‖ ≤
        ∑' n : ℕ, ‖(((n + 1).factorial : ℂ)⁻¹) • x ^ (n + 1)‖ :=
      norm_tsum_le_tsum_norm hs_exp
    _ ≤ ∑' n : ℕ, ‖x‖ ^ (n + 1) := Summable.tsum_le_tsum hterm hs_exp hs
    _ = ‖x‖ * ∑' n : ℕ, ‖x‖ ^ n := by simp_rw [pow_succ']; exact tsum_mul_left
    _ = ‖x‖ / (1 - ‖x‖) := by
      rw [tsum_geometric_of_lt_one (norm_nonneg x) hx, div_eq_mul_inv]

omit [NormedAlgebra ℚ A] in
lemma norm_exp_sub_one_sub_le_div {x : A} (hx : ‖x‖ < 1) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 / (1 - ‖x‖) := by
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' x
  have hsub : NormedSpace.exp x - 1 - x =
      ∑' n : ℕ, ((((n + 2).factorial : ℂ)⁻¹)) • x ^ (n + 2) := by
    have h1 := hsum.tsum_eq.symm
    have hs1 : Summable fun n : ℕ => (((n + 1).factorial : ℂ)⁻¹) • x ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr hsum.summable
    rw [hsum.summable.tsum_eq_zero_add, hs1.tsum_eq_zero_add] at h1
    simp only [Nat.zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero,
      pow_one, one_smul] at h1
    rw [h1]
    abel
  rw [hsub]
  have hterm : ∀ n : ℕ,
      ‖(((n + 2).factorial : ℂ)⁻¹) • x ^ (n + 2)‖ ≤ (1 / 2 : ℝ) * ‖x‖ ^ (n + 2) := by
    intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : (2 : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast (show 2 ≤ (n + 2).factorial by
        calc
          2 = (2 : ℕ).factorial := rfl
          _ ≤ (n + 2).factorial := Nat.factorial_le (by omega))
    have hinv : (((n + 2).factorial : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hfac
    calc
      (((n + 2).factorial : ℝ))⁻¹ * ‖x ^ (n + 2)‖ ≤ (1 / 2 : ℝ) * ‖x ^ (n + 2)‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ‖x‖ ^ (n + 2) :=
        mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by norm_num)
  have hs : Summable fun n : ℕ => (1 / 2 : ℝ) * ‖x‖ ^ (n + 2) := by
    have h2 : Summable fun n : ℕ => ‖x‖ ^ 2 * ‖x‖ ^ n :=
      (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left (‖x‖ ^ 2)
    have h3 : (fun n : ℕ => (1 / 2 : ℝ) * ‖x‖ ^ (n + 2)) =
        fun n : ℕ => (1 / 2 : ℝ) * (‖x‖ ^ 2 * ‖x‖ ^ n) := by
      ext n; rw [pow_add]; ring
    rw [h3]
    exact h2.mul_left (1 / 2 : ℝ)
  have hs_exp : Summable fun n : ℕ => ‖(((n + 2).factorial : ℂ)⁻¹) • x ^ (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs
  calc
    ‖∑' n : ℕ, (((n + 2).factorial : ℂ)⁻¹) • x ^ (n + 2)‖ ≤
        ∑' n : ℕ, ‖(((n + 2).factorial : ℂ)⁻¹) • x ^ (n + 2)‖ :=
      norm_tsum_le_tsum_norm hs_exp
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * ‖x‖ ^ (n + 2) := Summable.tsum_le_tsum hterm hs_exp hs
    _ = ((1 / 2 : ℝ) * ‖x‖ ^ 2) * ∑' n : ℕ, ‖x‖ ^ n := by
      have h3 : (fun n : ℕ => (1 / 2 : ℝ) * ‖x‖ ^ (n + 2)) =
          fun n : ℕ => ((1 / 2 : ℝ) * ‖x‖ ^ 2) * ‖x‖ ^ n := by
        ext n; rw [pow_add]; ring
      rw [h3, tsum_mul_left]
    _ = (1 / 2 : ℝ) * ‖x‖ ^ 2 / (1 - ‖x‖) := by
      rw [tsum_geometric_of_lt_one (norm_nonneg x) hx, div_eq_mul_inv]
      ring

omit [NormedAlgebra ℚ A] in
lemma eq_zero_of_exp_eq_one_of_norm_lt {d : A} (hd : NormedSpace.exp d = 1) (hnorm : ‖d‖ < 1 / 2) :
    d = 0 := by
  by_contra hne
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hne
  have h := norm_exp_sub_one_sub_le_div (hnorm.trans (by norm_num))
  rw [hd, sub_self, zero_sub, norm_neg] at h
  have hden : (1 / 2 : ℝ) < 1 - ‖d‖ := by linarith
  have hlt : (1 / 2 : ℝ) * ‖d‖ ^ 2 / (1 - ‖d‖) < ‖d‖ := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

omit [NormedAlgebra ℚ A] [CompleteSpace A] in
lemma logSeries_eq_sum_of_pow_eq_zero {a : A} {N : ℕ} (hN : a ^ N = 0) :
    logSeries a = ∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1) := by
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  have hle : N ≤ n + 1 := Nat.le_succ_of_le hn
  have hp : a ^ (n + 1) = 0 := by
    rw [← Nat.add_sub_of_le hle, pow_add, hN, zero_mul]
  simp [hp]

omit [NormedAlgebra ℚ A] [CompleteSpace A] in
lemma map_logSeries {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (f : A →ₐ[ℂ] B) (hf : Continuous f) {a : A}
    (hs : Summable fun n : ℕ => ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1)) :
    f (logSeries a) = logSeries (f a) := by
  unfold logSeries
  have h1 := (hs.hasSum.map f.toAddMonoidHom hf).tsum_eq
  change f.toAddMonoidHom (∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1)) = _
  rw [← h1]
  congr 1
  ext n
  simp [map_smul, map_pow]

lemma exp_logSeries_of_norm_lt [FiniteDimensional ℂ A] {a : A} (ha : ‖a‖ < 1 / 2) :
    NormedSpace.exp (logSeries a) = 1 + a := by
  let B := Algebra.adjoin ℂ ({a} : Set A)
  have hcomm_B : ∀ x y : B, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute hx
      (Algebra.commute_of_mem_adjoin_self hy).symm).eq.symm
  let : NormedCommRing B := { (inferInstance : NormedRing B) with mul_comm := hcomm_B }
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let aB : B := ⟨a, Algebra.self_mem_adjoin_singleton ℂ a⟩
  have haB : ‖aB‖ < 1 / 2 := ha
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 2), ‖z • aB‖ < 3 / 4 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_smul]
    calc
      ‖z‖ * ‖aB‖ ≤ (3 / 2) * ‖aB‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
      _ < (3 / 2) * (1 / 2) := mul_lt_mul_of_pos_left haB (by norm_num)
      _ = 3 / 4 := by norm_num
  have hpow_le_B : ∀ (x : B) (n : ℕ), ‖x ^ n‖ ≤ max ‖(1 : B)‖ 1 * ‖x‖ ^ n := by
    intro x n
    rcases n with _ | n
    · simp [le_max_left]
    · calc
        ‖x ^ (n + 1)‖ ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)
        _ = 1 * ‖x‖ ^ (n + 1) := (one_mul _).symm
        _ ≤ max ‖(1 : B)‖ 1 * ‖x‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hlog_deriv : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 2),
      HasDerivAt (fun w : ℂ => logSeries (w • aB))
        (aB * ∑' n : ℕ, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n) z := by
    intro z hz
    let g : ℕ → ℂ → B := fun n w =>
      (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)) • aB ^ (n + 1)
    let g' : ℕ → ℂ → B := fun n w =>
      ((-1 : ℂ) ^ n * w ^ n) • aB ^ (n + 1)
    have hge : (fun w : ℂ => logSeries (w • aB)) = fun w => ∑' n : ℕ, g n w := by
      ext w
      unfold logSeries
      congr 1; ext n
      simp [g, smul_pow, mul_smul]
    rw [hge]
    have hg : ∀ n (w : ℂ), w ∈ Metric.ball (0 : ℂ) (3 / 2) → HasDerivAt (g n) (g' n w) w := by
      intro n w _
      have hpow : HasDerivAt (fun u : ℂ => u ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * w ^ n) w := by
        simpa using hasDerivAt_pow (n + 1) w
      have hmul : HasDerivAt
          (fun u : ℂ => ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) * u ^ (n + 1))
          ((-1 : ℂ) ^ n * w ^ n) w := by
        have h1 := hpow.const_mul ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ))
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        exact h1.congr_deriv (by rw [← mul_assoc, div_mul_cancel₀ _ hne])
      simpa [g, g'] using hmul.smul_const (aB ^ (n + 1))
    have hu : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ n * ‖aB‖) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖aB‖
    have hbound : ∀ n (w : ℂ), w ∈ Metric.ball (0 : ℂ) (3 / 2) →
        ‖g' n w‖ ≤ (3 / 4 : ℝ) ^ n * ‖aB‖ := by
      intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      dsimp [g']
      rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      calc
        ‖w‖ ^ n * ‖aB ^ (n + 1)‖ ≤ ‖w‖ ^ n * ‖aB‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' aB (Nat.succ_pos n)) (by positivity)
        _ = (‖w‖ * ‖aB‖) ^ n * ‖aB‖ := by rw [pow_succ, mul_pow]; ring
        _ ≤ (3 / 4 : ℝ) ^ n * ‖aB‖ := by
          gcongr
          calc
            ‖w‖ * ‖aB‖ ≤ (3 / 2) * ‖aB‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)
            _ ≤ (3 / 2) * (1 / 2) := mul_le_mul_of_nonneg_left haB.le (by norm_num)
            _ = 3 / 4 := by norm_num
    have h0 : Summable fun n : ℕ => g n 0 := by
      have : (fun n : ℕ => g n 0) = fun _ => 0 := by ext n; simp [g]
      rw [this]; exact summable_zero
    have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball (0 : ℂ) (3 / 2)).isPreconnected hg hbound
      (Metric.mem_ball_self (by norm_num)) h0 hz
    have hsum : (∑' n : ℕ, g' n z) = aB * ∑' n : ℕ, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n := by
      have hs_inner : Summable fun n : ℕ => ((-1 : ℂ) ^ n * z ^ n) • aB ^ n := by
        refine Summable.of_norm_bounded (g := fun n : ℕ => max ‖(1 : B)‖ 1 * (3 / 4 : ℝ) ^ n)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun n => ?_
        rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        calc
          ‖z‖ ^ n * ‖aB ^ n‖ ≤ ‖z‖ ^ n * (max ‖(1 : B)‖ 1 * ‖aB‖ ^ n) :=
            mul_le_mul_of_nonneg_left (hpow_le_B aB n) (by positivity)
          _ = max ‖(1 : B)‖ 1 * (‖z‖ * ‖aB‖) ^ n := by rw [mul_pow]; ring
          _ ≤ max ‖(1 : B)‖ 1 * (3 / 4 : ℝ) ^ n := by
            gcongr
            have hz' := hsub z hz; rw [norm_smul] at hz'
            exact hz'.le
      change (∑' n : ℕ, g' n z) = ContinuousLinearMap.mul ℂ B aB (∑' n : ℕ, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n)
      rw [(ContinuousLinearMap.mul ℂ B aB).map_tsum hs_inner]
      congr 1; ext n
      simp [g', pow_succ', smul_mul_assoc, mul_smul_comm]
    rwa [hsum] at hd
  have hgeom : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 2),
      (∑' n : ℕ, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n) * (1 + z • aB) = 1 := by
    intro z hz
    let u : B := -(z • aB)
    have hu_norm : ‖u‖ < 1 := by rw [norm_neg]; exact (hsub z hz).trans (by norm_num)
    have hsu : Summable fun n : ℕ => u ^ n :=
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg u) hu_norm).mul_left (max ‖(1 : B)‖ 1))
        (fun n => hpow_le_B u n)
    have hterm : (fun n : ℕ => ((-1 : ℂ) ^ n * z ^ n) • aB ^ n) = fun n => u ^ n := by
      ext n
      have hu_eq : u = (-z) • aB := by dsimp [u]; rw [neg_smul]
      rw [hu_eq, smul_pow, show (-z : ℂ) ^ n = (-1 : ℂ) ^ n * z ^ n by rw [neg_eq_neg_one_mul, mul_pow]]
    rw [hterm]
    have h1 : (∑' n : ℕ, u ^ n) * (1 - u) = 1 := by
      rw [mul_sub, mul_one]
      have hmul : (∑' n : ℕ, u ^ n) * u = ∑' n : ℕ, u ^ (n + 1) := by
        rw [(hsu.hasSum.mul_right u).tsum_eq.symm]
        congr 1; ext n; rw [pow_succ]
      rw [hmul, hsu.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
    have h1u : (1 : B) - u = 1 + z • aB := by
      dsimp [u]; rw [sub_neg_eq_add]
    rwa [h1u] at h1
  let F : ℂ → B := fun z => NormedSpace.exp (-logSeries (z • aB)) * (1 + z • aB)
  have hF_deriv : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 2), HasDerivAt F 0 z := by
    intro z hz
    have h1 : HasDerivAt (fun w : ℂ => -logSeries (w • aB))
        (-(aB * ∑' n : ℕ, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n)) z := (hlog_deriv z hz).neg
    have hexp : HasDerivAt (fun w : ℂ => NormedSpace.exp (-logSeries (w • aB)))
        (NormedSpace.exp (-logSeries (z • aB)) *
          (-(aB * ∑' n : ℕ, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n))) z := by
      have h2 := (hasStrictFDerivAt_exp (𝕂 := ℂ) (𝔸 := B)
        (x := -logSeries (z • aB))).hasFDerivAt.comp_hasDerivAt z h1
      exact h2.congr_deriv (by
        change NormedSpace.exp (-logSeries (z • aB)) •
          (-(aB * ∑' n : ℕ, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n)) = _
        rw [smul_eq_mul])
    have hlin : HasDerivAt (fun w : ℂ => (1 : B) + w • aB) aB z := by
      simpa using ((hasDerivAt_id z).smul_const aB).const_add (1 : B)
    refine (hexp.mul hlin).congr_deriv ?_
    have hg := hgeom z hz
    calc
      NormedSpace.exp (-logSeries (z • aB)) *
          (-(aB * ∑' n : ℕ, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n)) * (1 + z • aB) +
        NormedSpace.exp (-logSeries (z • aB)) * aB
          = NormedSpace.exp (-logSeries (z • aB)) * aB *
              (1 - (∑' n : ℕ, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n) * (1 + z • aB)) := by ring
      _ = NormedSpace.exp (-logSeries (z • aB)) * aB * (1 - 1) := by rw [hg]
      _ = 0 := by simp
  have hF_const : F 1 = F 0 := by
    have hF_real : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 2), HasFDerivAt F (0 : ℂ →L[ℝ] B) z := fun z hz => by
      have h := (hF_deriv z hz).hasFDerivAt.restrictScalars ℝ
      refine h.congr_fderiv ?_
      ext w; simp
    apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_ball (0 : ℂ) (3 / 2))
    · intro z hz; exact (hF_real z hz).differentiableAt.differentiableWithinAt
    · intro z hz
      exact (hF_real z hz).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hz)
    · rw [Metric.mem_ball, dist_zero_right, norm_one]; norm_num
    · exact Metric.mem_ball_self (by norm_num)
  have hF0 : F 0 = 1 := by simp [F, logSeries]
  have hF1 : NormedSpace.exp (-logSeries aB) * (1 + aB) = 1 := by
    simpa [F, hF0] using hF_const
  have hB_eq : NormedSpace.exp (logSeries aB) = 1 + aB := by
    calc
      NormedSpace.exp (logSeries aB) = NormedSpace.exp (logSeries aB) * 1 := (mul_one _).symm
      _ = NormedSpace.exp (logSeries aB) * (NormedSpace.exp (-logSeries aB) * (1 + aB)) := by rw [hF1]
      _ = (NormedSpace.exp (logSeries aB) * NormedSpace.exp (-logSeries aB)) * (1 + aB) := by rw [mul_assoc]
      _ = 1 + aB := by
        rw [← exp_add_of_commute (Commute.all _ _), add_neg_cancel, exp_zero, one_mul]
  have hval := congr_arg B.val hB_eq
  rw [map_exp B.val continuous_subtype_val] at hval
  have hlog_val : B.val (logSeries aB) = logSeries a :=
    map_logSeries B.val continuous_subtype_val (summable_logSeries (haB.trans (by norm_num)))
  simpa [hlog_val, aB] using hval

lemma exp_logSeries_of_isNilpotent [FiniteDimensional ℂ A] {a : A} (ha : IsNilpotent a) :
    NormedSpace.exp (logSeries a) = 1 + a := by
  obtain ⟨N, hN⟩ := ha
  let B := Algebra.adjoin ℂ ({a} : Set A)
  have hcomm_B : ∀ x y : B, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute hx
      (Algebra.commute_of_mem_adjoin_self hy).symm).eq.symm
  let : NormedCommRing B := { (inferInstance : NormedRing B) with mul_comm := hcomm_B }
  let : CompleteSpace B := FiniteDimensional.complete ℂ B
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let aB : B := ⟨a, Algebra.self_mem_adjoin_singleton ℂ a⟩
  have hNB : aB ^ N = 0 := Subtype.ext hN
  let Lfun : ℂ → B := fun z =>
    ∑ n ∈ Finset.range N, (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)) • aB ^ (n + 1)
  have hL_deriv : ∀ z : ℂ, HasDerivAt Lfun
      (aB * ∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n) z := by
    intro z
    have hterm : ∀ n ∈ Finset.range N, HasDerivAt
        (fun w : ℂ => (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)) • aB ^ (n + 1))
        (((-1 : ℂ) ^ n * z ^ n) • aB ^ (n + 1)) z := by
      intro n _
      have hpow : HasDerivAt (fun u : ℂ => u ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * z ^ n) z := by
        simpa using hasDerivAt_pow (n + 1) z
      have hmul : HasDerivAt
          (fun u : ℂ => ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) * u ^ (n + 1))
          ((-1 : ℂ) ^ n * z ^ n) z := by
        have h1 := hpow.const_mul ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ))
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        exact h1.congr_deriv (by rw [← mul_assoc, div_mul_cancel₀ _ hne])
      exact hmul.smul_const (aB ^ (n + 1))
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_smul_comm, pow_succ']
  have hgeom : ∀ z : ℂ,
      (∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n) * (1 + z • aB) = 1 := by
    intro z
    let u : B := -(z • aB)
    have huN : u ^ N = 0 := by
      rw [show u = (-z) • aB by simp [u], smul_pow, hNB, smul_zero]
    have hterm : ∀ n, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n = u ^ n := fun n => by
      have hu_eq : u = (-z) • aB := by dsimp [u]; rw [neg_smul]
      rw [hu_eq, smul_pow, show (-z : ℂ) ^ n = (-1 : ℂ) ^ n * z ^ n by rw [neg_eq_neg_one_mul, mul_pow]]
    simp_rw [hterm]
    have h1 : (∑ n ∈ Finset.range N, u ^ n) * (1 - u) = 1 - u ^ N := geom_sum_mul_neg u N
    rw [huN, sub_zero] at h1
    have h1u : (1 : B) - u = 1 + z • aB := by dsimp [u]; rw [sub_neg_eq_add]
    rwa [h1u] at h1
  let F : ℂ → B := fun z => NormedSpace.exp (-Lfun z) * (1 + z • aB)
  have hF_deriv : ∀ z : ℂ, HasDerivAt F 0 z := by
    intro z
    have h1 := (hL_deriv z).neg
    have hexp : HasDerivAt (fun w : ℂ => NormedSpace.exp (-Lfun w))
        (NormedSpace.exp (-Lfun z) *
          (-(aB * ∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n))) z := by
      have h2 := (hasStrictFDerivAt_exp (𝕂 := ℂ) (𝔸 := B)
        (x := -Lfun z)).hasFDerivAt.comp_hasDerivAt z h1
      exact h2.congr_deriv (by
        change NormedSpace.exp (-Lfun z) •
          (-(aB * ∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n)) = _
        rw [smul_eq_mul])
    have hlin : HasDerivAt (fun w : ℂ => (1 : B) + w • aB) aB z := by
      simpa using ((hasDerivAt_id z).smul_const aB).const_add (1 : B)
    refine (hexp.mul hlin).congr_deriv ?_
    have hg := hgeom z
    calc
      NormedSpace.exp (-Lfun z) *
          (-(aB * ∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n)) * (1 + z • aB) +
        NormedSpace.exp (-Lfun z) * aB
          = NormedSpace.exp (-Lfun z) * aB *
              (1 - (∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n * z ^ n) • aB ^ n) * (1 + z • aB)) := by ring
      _ = NormedSpace.exp (-Lfun z) * aB * (1 - 1) := by rw [hg]
      _ = 0 := by simp
  have hF_const := is_const_of_deriv_eq_zero (fun z => (hF_deriv z).differentiableAt)
    (fun z => (hF_deriv z).deriv) 1 0
  have hF0 : F 0 = 1 := by simp [F, Lfun]
  have hL1 : Lfun 1 = logSeries aB := by
    rw [logSeries_eq_sum_of_pow_eq_zero hNB]; simp [Lfun]
  have hF1 : NormedSpace.exp (-logSeries aB) * (1 + aB) = 1 := by
    simpa [F, hF0, hL1] using hF_const
  have hB_eq : NormedSpace.exp (logSeries aB) = 1 + aB := by
    calc
      NormedSpace.exp (logSeries aB) = NormedSpace.exp (logSeries aB) * 1 := (mul_one _).symm
      _ = NormedSpace.exp (logSeries aB) * (NormedSpace.exp (-logSeries aB) * (1 + aB)) := by rw [hF1]
      _ = (NormedSpace.exp (logSeries aB) * NormedSpace.exp (-logSeries aB)) * (1 + aB) := by rw [mul_assoc]
      _ = 1 + aB := by
        rw [← exp_add_of_commute (Commute.all _ _), add_neg_cancel, exp_zero, one_mul]
  have hval := congr_arg B.val hB_eq
  rw [map_exp B.val continuous_subtype_val] at hval
  have hlog_val : B.val (logSeries aB) = logSeries a := by
    rw [logSeries_eq_sum_of_pow_eq_zero hNB, logSeries_eq_sum_of_pow_eq_zero hN]
    simp [aB]
  simpa [hlog_val, aB] using hval

lemma logSeries_exp_of_norm_lt [FiniteDimensional ℂ A] {b : A} (hb : ‖b‖ < 1 / 6) :
    logSeries (NormedSpace.exp b - 1) = b := by
  have hexp1 : ‖NormedSpace.exp b - 1‖ < 1 / 5 := by
    have h1 := norm_exp_sub_one_le_div (hb.trans (by norm_num))
    have hden : 0 < 1 - ‖b‖ := by linarith
    have h2 : ‖b‖ / (1 - ‖b‖) < 1 / 5 := by rw [div_lt_iff₀ hden]; linarith
    exact h1.trans_lt h2
  have hlog_norm : ‖logSeries (NormedSpace.exp b - 1)‖ < 1 / 4 := by
    have h1 := norm_logSeries_le (hexp1.trans (by norm_num))
    have hden : 0 < 1 - ‖NormedSpace.exp b - 1‖ := by linarith
    have h2 : ‖NormedSpace.exp b - 1‖ / (1 - ‖NormedSpace.exp b - 1‖) < 1 / 4 := by
      rw [div_lt_iff₀ hden]; linarith
    exact h1.trans_lt h2
  have hcomm : Commute (logSeries (NormedSpace.exp b - 1)) b := by
    have h1 : Commute (NormedSpace.exp b - 1) b :=
      (Commute.refl b).exp_left.sub_left (Commute.one_left b)
    have hs := summable_logSeries (hexp1.trans (by norm_num))
    change ((ContinuousLinearMap.mul ℂ A).flip b) (∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (NormedSpace.exp b - 1) ^ (n + 1)) =
      (ContinuousLinearMap.mul ℂ A b) (∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (NormedSpace.exp b - 1) ^ (n + 1))
    rw [((ContinuousLinearMap.mul ℂ A).flip b).map_tsum hs,
      (ContinuousLinearMap.mul ℂ A b).map_tsum hs]
    congr 1; ext n
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      smul_mul_assoc, mul_smul_comm]
    congr 1; exact h1.pow_left (n + 1)
  have hexp_eq : NormedSpace.exp (logSeries (NormedSpace.exp b - 1)) = NormedSpace.exp b := by
    rw [exp_logSeries_of_norm_lt (hexp1.trans (by norm_num)), add_sub_cancel]
  have hd_exp : NormedSpace.exp (logSeries (NormedSpace.exp b - 1) - b) = 1 := by
    rw [sub_eq_add_neg, exp_add_of_commute hcomm.neg_right, hexp_eq,
      ← exp_add_of_commute (Commute.refl b).neg_right, add_neg_cancel, exp_zero]
  have hd_norm : ‖logSeries (NormedSpace.exp b - 1) - b‖ < 1 / 2 := by
    calc
      ‖logSeries (NormedSpace.exp b - 1) - b‖ ≤ ‖logSeries (NormedSpace.exp b - 1)‖ + ‖b‖ :=
        norm_sub_le _ _
      _ < 1 / 4 + 1 / 6 := add_lt_add hlog_norm hb
      _ < 1 / 2 := by norm_num
  exact sub_eq_zero.mp (eq_zero_of_exp_eq_one_of_norm_lt hd_exp hd_norm)

omit [NormedAlgebra ℚ A] [CompleteSpace A] in
lemma isNilpotent_logSeries {a : A} (ha : IsNilpotent a) : IsNilpotent (logSeries a) := by
  obtain ⟨N, hN⟩ := ha
  rw [logSeries_eq_sum_of_pow_eq_zero hN]
  have hfac : (∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1)) =
      a * ∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_smul_comm, pow_succ']
  rw [hfac]
  have hcomm : Commute a (∑ n ∈ Finset.range N, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ n) :=
    Commute.sum_right _ _ _ fun n _ => (Commute.pow_right (Commute.refl a) n).smul_right _
  exact hcomm.isNilpotent_mul_right ⟨N, hN⟩

omit [NormedAlgebra ℚ A] in
lemma eq_zero_of_exp_eq_one_of_isNilpotent {d : A} (hd : NormedSpace.exp d = 1)
    (hnil : IsNilpotent d) : d = 0 := by
  obtain ⟨N, hN⟩ := hnil
  have hexp_sum : NormedSpace.exp d = ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • d ^ n := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    apply tsum_eq_sum
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hp : d ^ n = 0 := by rw [← Nat.add_sub_of_le hn, pow_add, hN, zero_mul]
    simp [hp]
  rcases N with _ | N
  · have h10 : (1 : A) = 0 := by simpa using hN
    calc
      d = d * 1 := (mul_one d).symm
      _ = d * 0 := by rw [h10]
      _ = 0 := mul_zero d
  · rcases N with _ | M
    · simpa using hN
    · rw [Finset.sum_range_succ'] at hexp_sum
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at hexp_sum
      have hzero : (∑ n ∈ Finset.range (M + 1), (((n + 1).factorial : ℂ)⁻¹) • d ^ (n + 1)) = 0 := by
        rw [hd] at hexp_sum
        exact add_right_cancel (hexp_sum.symm.trans (zero_add 1).symm)
      have hfac : (∑ n ∈ Finset.range (M + 1), (((n + 1).factorial : ℂ)⁻¹) • d ^ (n + 1)) =
          d * (1 + ∑ n ∈ Finset.range M, (((n + 2).factorial : ℂ)⁻¹) • d ^ (n + 1)) := by
        rw [Finset.sum_range_succ', mul_add, mul_one, Finset.mul_sum]
        simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_smul_comm, pow_succ']
      rw [hfac] at hzero
      set r : A := ∑ n ∈ Finset.range M, (((n + 2).factorial : ℂ)⁻¹) • d ^ (n + 1)
      have hr_nil : IsNilpotent r := by
        have hr_fac : r = d * ∑ n ∈ Finset.range M, (((n + 2).factorial : ℂ)⁻¹) • d ^ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [mul_smul_comm, pow_succ']
        rw [hr_fac]
        have hc : Commute d (∑ n ∈ Finset.range M, (((n + 2).factorial : ℂ)⁻¹) • d ^ n) :=
          Commute.sum_right _ _ _ fun n _ => (Commute.pow_right (Commute.refl d) n).smul_right _
        exact hc.isNilpotent_mul_right ⟨M + 2, hN⟩
      obtain ⟨u, hu⟩ := hr_nil.isUnit_one_add
      rw [← hu] at hzero
      exact u.mul_left_eq_zero.mp hzero

lemma logSeries_mul_of_commute_of_norm_lt [FiniteDimensional ℂ A] {x y : A}
    (hcomm : Commute x y) (hx : ‖x - 1‖ < 1 / 14) (hy : ‖y - 1‖ < 1 / 14) :
    logSeries (x * y - 1) = logSeries (x - 1) + logSeries (y - 1) := by
  have hx1 : ‖x - 1‖ < 1 / 2 := hx.trans (by norm_num)
  have hy1 : ‖y - 1‖ < 1 / 2 := hy.trans (by norm_num)
  have hLx_norm : ‖logSeries (x - 1)‖ < 1 / 13 := by
    have h1 := norm_logSeries_le (hx1.trans (by norm_num))
    have hden : 0 < 1 - ‖x - 1‖ := by linarith
    have h2 : ‖x - 1‖ / (1 - ‖x - 1‖) < 1 / 13 := by rw [div_lt_iff₀ hden]; linarith
    exact h1.trans_lt h2
  have hLy_norm : ‖logSeries (y - 1)‖ < 1 / 13 := by
    have h1 := norm_logSeries_le (hy1.trans (by norm_num))
    have hden : 0 < 1 - ‖y - 1‖ := by linarith
    have h2 : ‖y - 1‖ / (1 - ‖y - 1‖) < 1 / 13 := by rw [div_lt_iff₀ hden]; linarith
    exact h1.trans_lt h2
  have hcomm_sub : Commute (x - 1) (y - 1) :=
    (hcomm.sub_left (Commute.one_left y)).sub_right (Commute.one_right (x - 1))
  have hcomm_L : Commute (logSeries (x - 1)) (logSeries (y - 1)) := by
    have hsx := summable_logSeries (hx1.trans (by norm_num))
    have hsy := summable_logSeries (hy1.trans (by norm_num))
    have hmul_x : ∀ z : A, (∀ n, Commute ((x - 1) ^ (n + 1)) z) →
        Commute (logSeries (x - 1)) z := by
      intro z hz
      change ((ContinuousLinearMap.mul ℂ A).flip z) (∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (x - 1) ^ (n + 1)) =
        (ContinuousLinearMap.mul ℂ A z) (∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (x - 1) ^ (n + 1))
      rw [((ContinuousLinearMap.mul ℂ A).flip z).map_tsum hsx,
        (ContinuousLinearMap.mul ℂ A z).map_tsum hsx]
      congr 1; ext n
      simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
        smul_mul_assoc, mul_smul_comm]
      congr 1; exact hz n
    apply hmul_x
    intro n
    symm
    change ((ContinuousLinearMap.mul ℂ A).flip ((x - 1) ^ (n + 1))) (∑' m : ℕ, ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) • (y - 1) ^ (m + 1)) =
      (ContinuousLinearMap.mul ℂ A ((x - 1) ^ (n + 1))) (∑' m : ℕ, ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) • (y - 1) ^ (m + 1))
    rw [((ContinuousLinearMap.mul ℂ A).flip ((x - 1) ^ (n + 1))).map_tsum hsy,
      (ContinuousLinearMap.mul ℂ A ((x - 1) ^ (n + 1))).map_tsum hsy]
    congr 1; ext m
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      smul_mul_assoc, mul_smul_comm]
    congr 1; exact ((hcomm_sub.pow_left (n + 1)).pow_right (m + 1)).symm
  have hexp_sum : NormedSpace.exp (logSeries (x - 1) + logSeries (y - 1)) = x * y := by
    rw [exp_add_of_commute hcomm_L, exp_logSeries_of_norm_lt hx1, exp_logSeries_of_norm_lt hy1,
      add_sub_cancel, add_sub_cancel]
  have hsum_norm : ‖logSeries (x - 1) + logSeries (y - 1)‖ < 1 / 6 := by
    calc
      ‖logSeries (x - 1) + logSeries (y - 1)‖ ≤ ‖logSeries (x - 1)‖ + ‖logSeries (y - 1)‖ :=
        norm_add_le _ _
      _ < 1 / 13 + 1 / 13 := add_lt_add hLx_norm hLy_norm
      _ < 1 / 6 := by norm_num
  rw [← hexp_sum]
  exact logSeries_exp_of_norm_lt hsum_norm

lemma logSeries_mul_of_commute_of_isNilpotent [FiniteDimensional ℂ A] {x y : A}
    (hcomm : Commute x y) (hx : IsNilpotent (x - 1)) (hy : IsNilpotent (y - 1)) :
    logSeries (x * y - 1) = logSeries (x - 1) + logSeries (y - 1) := by
  have hcomm_sub : Commute (x - 1) (y - 1) :=
    (hcomm.sub_left (Commute.one_left y)).sub_right (Commute.one_right (x - 1))
  obtain ⟨Nx, hNx⟩ := hx
  obtain ⟨Ny, hNy⟩ := hy
  have hcomm_L : Commute (logSeries (x - 1)) (logSeries (y - 1)) := by
    rw [logSeries_eq_sum_of_pow_eq_zero hNx, logSeries_eq_sum_of_pow_eq_zero hNy]
    refine Commute.sum_left _ _ _ fun n _ => Commute.sum_right _ _ _ fun m _ => ?_
    exact (((hcomm_sub.pow_left (n + 1)).pow_right (m + 1)).smul_left _).smul_right _
  have hxy_nil : IsNilpotent (x * y - 1) := by
    have h1 : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by noncomm_ring
    rw [h1]
    have hmul : IsNilpotent ((x - 1) * (y - 1)) := hcomm_sub.isNilpotent_mul_right ⟨Nx, hNx⟩
    have hc1 : Commute ((x - 1) * (y - 1)) (x - 1) :=
      (Commute.refl (x - 1)).mul_left hcomm_sub.symm
    have hc2 : Commute ((x - 1) * (y - 1) + (x - 1)) (y - 1) :=
      (Commute.mul_left hcomm_sub (Commute.refl (y - 1))).add_left hcomm_sub
    exact hc2.isNilpotent_add (hc1.isNilpotent_add hmul ⟨Nx, hNx⟩) ⟨Ny, hNy⟩
  have hLxy_nil : IsNilpotent (logSeries (x * y - 1)) := isNilpotent_logSeries hxy_nil
  have hLx_nil : IsNilpotent (logSeries (x - 1)) := isNilpotent_logSeries ⟨Nx, hNx⟩
  have hLy_nil : IsNilpotent (logSeries (y - 1)) := isNilpotent_logSeries ⟨Ny, hNy⟩
  have hexp_eq : NormedSpace.exp (logSeries (x * y - 1)) =
      NormedSpace.exp (logSeries (x - 1) + logSeries (y - 1)) := by
    rw [exp_logSeries_of_isNilpotent hxy_nil, add_sub_cancel,
      exp_add_of_commute hcomm_L, exp_logSeries_of_isNilpotent ⟨Nx, hNx⟩,
      exp_logSeries_of_isNilpotent ⟨Ny, hNy⟩, add_sub_cancel, add_sub_cancel]
  have hcomm_xy_x : Commute (x * y - 1) (x - 1) :=
    ((Commute.mul_left (Commute.refl x) hcomm.symm).sub_left (Commute.one_left x)).sub_right
      (Commute.one_right _)
  have hcomm_xy_y : Commute (x * y - 1) (y - 1) :=
    ((Commute.mul_left hcomm (Commute.refl y)).sub_left (Commute.one_left y)).sub_right
      (Commute.one_right _)
  obtain ⟨Nxy, hNxy⟩ := hxy_nil
  have hcomm_Lxy_Lx : Commute (logSeries (x * y - 1)) (logSeries (x - 1)) := by
    rw [logSeries_eq_sum_of_pow_eq_zero hNxy, logSeries_eq_sum_of_pow_eq_zero hNx]
    refine Commute.sum_left _ _ _ fun n _ => Commute.sum_right _ _ _ fun m _ => ?_
    exact (((hcomm_xy_x.pow_left (n + 1)).pow_right (m + 1)).smul_left _).smul_right _
  have hcomm_Lxy_Ly : Commute (logSeries (x * y - 1)) (logSeries (y - 1)) := by
    rw [logSeries_eq_sum_of_pow_eq_zero hNxy, logSeries_eq_sum_of_pow_eq_zero hNy]
    refine Commute.sum_left _ _ _ fun n _ => Commute.sum_right _ _ _ fun m _ => ?_
    exact (((hcomm_xy_y.pow_left (n + 1)).pow_right (m + 1)).smul_left _).smul_right _
  have hcomm_all : Commute (logSeries (x * y - 1)) (logSeries (x - 1) + logSeries (y - 1)) :=
    hcomm_Lxy_Lx.add_right hcomm_Lxy_Ly
  have hd_exp : NormedSpace.exp (logSeries (x * y - 1) - (logSeries (x - 1) + logSeries (y - 1))) = 1 := by
    rw [sub_eq_add_neg, exp_add_of_commute hcomm_all.neg_right, hexp_eq,
      ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]
  have hd_nil : IsNilpotent (logSeries (x * y - 1) - (logSeries (x - 1) + logSeries (y - 1))) :=
    hcomm_all.isNilpotent_sub hLxy_nil (hcomm_L.isNilpotent_add hLx_nil hLy_nil)
  exact sub_eq_zero.mp (eq_zero_of_exp_eq_one_of_isNilpotent hd_exp hd_nil)

end LogSeries

/-! Section 2: Coordinate CLM representation of automorphisms, exponentials, and derivations -/

section CoordSetup

variable {L ι : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] [Fintype ι] [DecidableEq ι]

/-- Algebra equivalence between `(ι → ℂ) →L[ℂ] (ι → ℂ)` and `Matrix ι ι ℂ`. -/
noncomputable def clmEquivMatrix {ι : Type} [Fintype ι] [DecidableEq ι] :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) ≃ₐ[ℂ] Matrix ι ι ℂ :=
  let e1 : ((ι → ℂ) →L[ℂ] (ι → ℂ)) ≃ₐ[ℂ] Module.End ℂ (ι → ℂ) :=
    { toFun := ContinuousLinearMap.toLinearMap
      invFun := LinearMap.toContinuousLinearMap
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  e1.trans (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ ι))

lemma clmEquivMatrix_symm_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    (clmEquivMatrix.symm M) v = M *ᵥ v := by
  change Matrix.toLin (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) M v = M *ᵥ v
  simp [Matrix.toLin_eq_toLin']

/-- Automorphism as a CLM on `ι → ℂ` via basis `b`. -/
noncomputable def autCLM (b : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  (b.equivFun.toLinearMap.comp (φ.toLinearEquiv.toLinearMap.comp b.equivFun.symm.toLinearMap)).toContinuousLinearMap

/-- `ad x` as a CLM on `ι → ℂ` via basis `b`. -/
noncomputable def adOp (b : Module.Basis ι ℂ L) (x : L) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  (b.equivFun.toLinearMap.comp ((LieAlgebra.ad ℂ L x).comp b.equivFun.symm.toLinearMap)).toContinuousLinearMap

lemma autCLM_apply (b : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L) (v : ι → ℂ) :
    autCLM b φ v = b.equivFun (φ (b.equivFun.symm v)) := rfl

lemma adOp_apply (b : Module.Basis ι ℂ L) (x : L) (v : ι → ℂ) :
    adOp b x v = b.equivFun ⁅x, b.equivFun.symm v⁆ := rfl

lemma equivFun_symm_basisFun (b : Module.Basis ι ℂ L) (j : ι) :
    b.equivFun.symm (Pi.basisFun ℂ ι j) = b j := by
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext k
  simp [Pi.basisFun_apply, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

lemma clmEquivMatrix_autCLM (b : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L) :
    clmEquivMatrix (autCLM b φ) = LinearMap.toMatrix b b φ.toLinearEquiv.toLinearMap := by
  ext i j
  simp only [clmEquivMatrix, AlgEquiv.trans_apply, LinearMap.toMatrixAlgEquiv_apply,
    LinearMap.toMatrix_apply, Pi.basisFun_repr]
  change (autCLM b φ) (Pi.basisFun ℂ ι j) i = (b.repr (φ (b j))) i
  rw [autCLM_apply, equivFun_symm_basisFun, Module.Basis.equivFun_apply]

lemma clmEquivMatrix_adOp (b : Module.Basis ι ℂ L) (x : L) :
    clmEquivMatrix (adOp b x) = LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x) := by
  ext i j
  simp only [clmEquivMatrix, AlgEquiv.trans_apply, LinearMap.toMatrixAlgEquiv_apply,
    LinearMap.toMatrix_apply, Pi.basisFun_repr]
  change (adOp b x) (Pi.basisFun ℂ ι j) i = (b.repr ⁅x, b j⁆) i
  rw [adOp_apply, equivFun_symm_basisFun, Module.Basis.equivFun_apply]

lemma autCLM_refl (b : Module.Basis ι ℂ L) :
    autCLM b (.refl : L ≃ₗ⁅ℂ⁆ L) = 1 := by
  apply ContinuousLinearMap.ext; intro v
  change b.equivFun (b.equivFun.symm v) = v
  exact b.equivFun.apply_symm_apply v

lemma autCLM_trans (b : Module.Basis ι ℂ L) (φ ψ : L ≃ₗ⁅ℂ⁆ L) :
    autCLM b (φ.trans ψ) = autCLM b ψ * autCLM b φ := by
  apply ContinuousLinearMap.ext; intro v
  change b.equivFun (ψ (φ (b.equivFun.symm v))) =
    b.equivFun (ψ (b.equivFun.symm (b.equivFun (φ (b.equivFun.symm v)))))
  rw [b.equivFun.symm_apply_apply]

lemma autCLM_symm_mul (b : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L) :
    autCLM b φ.symm * autCLM b φ = 1 := by
  apply ContinuousLinearMap.ext; intro v
  change b.equivFun (φ.symm (b.equivFun.symm (b.equivFun (φ (b.equivFun.symm v))))) = v
  rw [b.equivFun.symm_apply_apply, φ.symm_apply_apply, b.equivFun.apply_symm_apply]

lemma autCLM_mul_symm (b : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L) :
    autCLM b φ * autCLM b φ.symm = 1 := by
  apply ContinuousLinearMap.ext; intro v
  change b.equivFun (φ (b.equivFun.symm (b.equivFun (φ.symm (b.equivFun.symm v))))) = v
  rw [b.equivFun.symm_apply_apply, φ.apply_symm_apply, b.equivFun.apply_symm_apply]

lemma injective_autCLM (b : Module.Basis ι ℂ L) :
    Function.Injective (autCLM b) := by
  intro φ ψ h
  ext x
  apply b.equivFun.injective
  have h1 := DFunLike.congr_fun h (b.equivFun x)
  rw [autCLM_apply, autCLM_apply, b.equivFun.symm_apply_apply] at h1
  exact h1

lemma injective_ad (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    [LieAlgebra.IsSemisimple ℂ L] : Function.Injective (LieAlgebra.ad ℂ L) := by
  intro x y h
  have h2 : LieDerivation.ad ℂ L x = LieDerivation.ad ℂ L y := by
    ext z
    simpa [LieDerivation.coe_ad_apply_eq_ad_apply] using LinearMap.congr_fun h z
  have hcenter : LieAlgebra.center ℂ L = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hk : z ∈ LinearMap.ker (killingForm ℂ L) := by
      rw [LinearMap.mem_ker]
      ext w
      change LinearMap.trace ℂ L ((LieAlgebra.ad ℂ L z).comp (LieAlgebra.ad ℂ L w)) = 0
      have haz : LieAlgebra.ad ℂ L z = 0 := by
        ext u
        change ⁅z, u⁆ = 0
        rw [← lie_skew z u]
        have hu : ⁅u, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℂ L L z).mp hz u
        rw [hu, neg_zero]
      simp [haz]
    rwa [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hk
  exact LieDerivation.injective_ad_of_center_eq_bot hcenter h2

noncomputable def adOpCLM (b : Module.Basis ι ℂ L) : (ι → ℂ) →L[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
  let : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
  let f : (ι → ℂ) →ₗ[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
    { toFun := fun v => adOp b (b.equivFun.symm v)
      map_add' := fun u v => by ext w; simp only [adOp_apply, map_add, add_lie]; rfl
      map_smul' := fun c v => by ext w; simp only [adOp_apply, map_smul, smul_lie]; rfl }
  f.toContinuousLinearMap

lemma adOpCLM_apply (b : Module.Basis ι ℂ L) (v : ι → ℂ) :
    adOpCLM b v = adOp b (b.equivFun.symm v) := rfl

lemma injective_adOpCLM (b : Module.Basis ι ℂ L) : Function.Injective (adOpCLM b) := by
  intro u v h
  apply b.equivFun.symm.injective
  apply injective_ad L
  ext w
  apply b.equivFun.injective
  have h1 := DFunLike.congr_fun h (b.equivFun w)
  rw [adOpCLM_apply, adOpCLM_apply, adOp_apply, adOp_apply, b.equivFun.symm_apply_apply] at h1
  exact h1

noncomputable def adOpLeftInv (b : Module.Basis ι ℂ L) : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (ι → ℂ) :=
  (LinearMap.exists_leftInverse_of_injective (adOpCLM b).toLinearMap
    (LinearMap.ker_eq_bot.mpr (injective_adOpCLM b))).choose.toContinuousLinearMap

lemma adOpLeftInv_adOpCLM (b : Module.Basis ι ℂ L) (v : ι → ℂ) :
    adOpLeftInv b (adOpCLM b v) = v := by
  have h := (LinearMap.exists_leftInverse_of_injective (adOpCLM b).toLinearMap
    (LinearMap.ker_eq_bot.mpr (injective_adOpCLM b))).choose_spec
  exact LinearMap.congr_fun h v

/-- The Lie automorphism `exp (ad y)`. -/
noncomputable def autExp (b : Module.Basis ι ℂ L) (y : L) : L ≃ₗ⁅ℂ⁆ L :=
  let A := LinearMap.toMatrix b b (LieAlgebra.ad ℂ L y)
  let eqv := Matrix.toLinOfInv b b (M := NormedSpace.exp A) (M' := NormedSpace.exp (-A))
    (by rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right,
      add_neg_cancel, exp_zero])
    (by rw [← Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left,
      neg_add_cancel, exp_zero])
  { eqv with map_lie' := fun {x z} => OMA.R_mo_320540_R1_H1_R1.expAd_lie b y x z }

lemma autExp_apply (b : Module.Basis ι ℂ L) (y x : L) :
    autExp b y x = OMA.S_mo_320540.expAd b y x := rfl

lemma autCLM_autExp (b : Module.Basis ι ℂ L) (y : L) :
    autCLM b (autExp b y) = NormedSpace.exp (adOp b y) := by
  let : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
  let : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let : NormedSpace ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedSpace
  let : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let : NormedAlgebra ℚ ((ι → ℂ) →L[ℂ] (ι → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  apply clmEquivMatrix.injective
  have hcont : Continuous (clmEquivMatrix (ι := ι)) :=
    (clmEquivMatrix (ι := ι)).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [clmEquivMatrix_autCLM, map_exp (clmEquivMatrix (ι := ι)) hcont (adOp b y),
    clmEquivMatrix_adOp]
  exact LinearMap.toMatrix_toLin b b _

lemma autExp_zero (b : Module.Basis ι ℂ L) : autExp b 0 = .refl := by
  apply injective_autCLM b
  rw [autCLM_autExp, autCLM_refl]
  have : adOp b (0 : L) = 0 := by ext v; simp [adOp_apply]
  rw [this, NormedSpace.exp_zero]

lemma autExp_neg (b : Module.Basis ι ℂ L) (y : L) : autExp b (-y) = (autExp b y).symm := by
  let : NormedAlgebra ℚ ((ι → ℂ) →L[ℂ] (ι → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
  apply injective_autCLM b
  have h1 : autCLM b (autExp b (-y)) * autCLM b (autExp b y) = 1 := by
    rw [autCLM_autExp, autCLM_autExp]
    have hneg : adOp b (-y) = -adOp b y := by
      apply ContinuousLinearMap.ext; intro v
      change b.equivFun ⁅-y, b.equivFun.symm v⁆ = -(b.equivFun ⁅y, b.equivFun.symm v⁆)
      rw [neg_lie, map_neg]
    rw [hneg, ← NormedSpace.exp_add_of_commute (Commute.refl (adOp b y)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  calc
    autCLM b (autExp b (-y)) = autCLM b (autExp b (-y)) * 1 := (mul_one _).symm
    _ = autCLM b (autExp b (-y)) * (autCLM b (autExp b y) * autCLM b (autExp b y).symm) := by
      rw [autCLM_mul_symm]
    _ = (autCLM b (autExp b (-y)) * autCLM b (autExp b y)) * autCLM b (autExp b y).symm := by
      rw [mul_assoc]
    _ = autCLM b (autExp b y).symm := by rw [h1, one_mul]

lemma autExp_isInIdentityComponent (b : Module.Basis ι ℂ L) (y : L) :
    OMA.S_mo_320540.IsInIdentityComponent b (autExp b y) := by
  obtain ⟨φ, hφ, h⟩ := OMA.R_mo_320540_R1_H1_R1.exponentialPath b y
  have heq : φ = autExp b y := by ext x; exact h x
  rwa [← heq]

lemma continuous_autCLM_of_toMatrix (b : Module.Basis ι ℂ L) {γ : ℝ → (L ≃ₗ⁅ℂ⁆ L)}
    (h : Continuous fun t : ℝ => LinearMap.toMatrix b b (γ t).toLinearEquiv.toLinearMap) :
    Continuous fun t : ℝ => autCLM b (γ t) := by
  have hinv : Continuous (clmEquivMatrix (ι := ι)).symm :=
    (clmEquivMatrix (ι := ι)).symm.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have heq : (fun t : ℝ => autCLM b (γ t)) =
      fun t => clmEquivMatrix.symm (LinearMap.toMatrix b b (γ t).toLinearEquiv.toLinearMap) := by
    ext t v i
    rw [← clmEquivMatrix_autCLM b (γ t), AlgEquiv.symm_apply_apply]
  rw [heq]
  exact hinv.comp h

lemma symm_isInIdentityComponent (b : Module.Basis ι ℂ L) {φ : L ≃ₗ⁅ℂ⁆ L}
    (hφ : OMA.S_mo_320540.IsInIdentityComponent b φ) :
    OMA.S_mo_320540.IsInIdentityComponent b φ.symm := by
  obtain ⟨γ, hcont, h0, h1⟩ := hφ
  refine ⟨fun t => (γ t).symm, ?_, ?_, ?_⟩
  · have hmul : ∀ t : ℝ,
        LinearMap.toMatrix b b (γ t).toLinearEquiv.toLinearMap *
          LinearMap.toMatrix b b (γ t).symm.toLinearEquiv.toLinearMap = 1 := fun t => by
      rw [← clmEquivMatrix_autCLM, ← clmEquivMatrix_autCLM, ← map_mul, autCLM_mul_symm, map_one]
    have hdet : ∀ t : ℝ, (LinearMap.toMatrix b b (γ t).toLinearEquiv.toLinearMap).det ≠ 0 := by
      intro t h0
      have := congr_arg Matrix.det (hmul t)
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have hinv_eq : ∀ t : ℝ,
        LinearMap.toMatrix b b (γ t).symm.toLinearEquiv.toLinearMap =
          ((LinearMap.toMatrix b b (γ t).toLinearEquiv.toLinearMap).det)⁻¹ •
            (LinearMap.toMatrix b b (γ t).toLinearEquiv.toLinearMap).adjugate := by
      intro t
      have h1 := (Matrix.inv_eq_right_inv (hmul t)).symm
      rw [h1, Matrix.inv_def, Ring.inverse_eq_inv']
    simp_rw [hinv_eq]
    exact (hcont.matrix_det.inv₀ hdet).smul hcont.matrix_adjugate
  · dsimp; rw [h0]; rfl
  · dsimp; rw [h1]

private lemma summable_logSeries_of_norm_lt_or_isNilpotent
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (r : R) (hr : ‖r‖ < 1 ∨ IsNilpotent r) :
    Summable fun n : ℕ => ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • r ^ (n + 1) := by
  rcases hr with hlt | ⟨N, hN⟩
  · exact summable_logSeries hlt
  · apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hle : N ≤ n + 1 := Nat.le_succ_of_le hn
    have hp : r ^ (n + 1) = 0 := by rw [← Nat.add_sub_of_le hle, pow_add, hN, zero_mul]
    simp [hp]

private lemma logSeries_map_eq_of_pow_eq
    {A B U : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    (a : A) (b : B) (f : A →L[ℂ] U) (g : B →L[ℂ] U)
    (hpow : ∀ k : ℕ, f (a ^ (k + 1)) = g (b ^ (k + 1)))
    (ha : ‖a‖ < 1 ∨ IsNilpotent a) (hb : ‖b‖ < 1 ∨ IsNilpotent b) :
    f (logSeries a) = g (logSeries b) := by
  have hfa := summable_logSeries_of_norm_lt_or_isNilpotent a ha
  have hgb := summable_logSeries_of_norm_lt_or_isNilpotent b hb
  have hf : f (∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1)) =
      ∑' n : ℕ, f (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • a ^ (n + 1)) :=
    (hfa.hasSum.map f.toAddMonoidHom f.continuous).tsum_eq.symm
  have hg : g (∑' n : ℕ, ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • b ^ (n + 1)) =
      ∑' n : ℕ, g (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • b ^ (n + 1)) :=
    (hgb.hasSum.map g.toAddMonoidHom g.continuous).tsum_eq.symm
  change f (∑' n, _) = g (∑' n, _)
  rw [hf, hg]
  congr 1; funext n
  rw [map_smul, map_smul, hpow n]

private lemma logSeries_deriv_op_aux
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (Λ₀ Λ₁ Λ₂ : V →L[ℂ] V) (μ : V)
    (hcomm12 : Commute Λ₁ Λ₂) (hcomm01 : Commute Λ₀ Λ₁) (hcomm02 : Commute Λ₀ Λ₂)
    (hμ_eq : Λ₀ μ = (Λ₁ * Λ₂) μ)
    (hcase : (‖Λ₀ - 1‖ < 1 / 14 ∧ ‖Λ₁ - 1‖ < 1 / 14 ∧ ‖Λ₂ - 1‖ < 1 / 14) ∨
             (IsNilpotent (Λ₀ - 1) ∧ IsNilpotent (Λ₁ - 1) ∧ IsNilpotent (Λ₂ - 1))) :
    logSeries (Λ₀ - 1) μ = logSeries (Λ₁ - 1) μ + logSeries (Λ₂ - 1) μ := by
  let : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ (V →L[ℂ] V)
  have hcomm012 : Commute Λ₀ (Λ₁ * Λ₂) := hcomm01.mul_right hcomm02
  have hpow_eq : ∀ k : ℕ, ((Λ₀ - 1) ^ k) μ = ((Λ₁ * Λ₂ - 1) ^ k) μ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hcomm_sub : Commute (Λ₀ - 1) (Λ₁ * Λ₂ - 1) :=
        (hcomm012.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
      calc
        ((Λ₀ - 1) ^ (k + 1)) μ = (Λ₀ - 1) (((Λ₀ - 1) ^ k) μ) := by rw [pow_succ']; rfl
        _ = (Λ₀ - 1) (((Λ₁ * Λ₂ - 1) ^ k) μ) := by rw [ih]
        _ = ((Λ₁ * Λ₂ - 1) ^ k) ((Λ₀ - 1) μ) := DFunLike.congr_fun (hcomm_sub.pow_right k).eq μ
        _ = ((Λ₁ * Λ₂ - 1) ^ k) ((Λ₁ * Λ₂ - 1) μ) := by
          congr 1; change Λ₀ μ - μ = (Λ₁ * Λ₂) μ - μ; rw [hμ_eq]
        _ = ((Λ₁ * Λ₂ - 1) ^ (k + 1)) μ := by rw [pow_succ]; rfl
  have hlog_mul : logSeries (Λ₁ * Λ₂ - 1) = logSeries (Λ₁ - 1) + logSeries (Λ₂ - 1) := by
    rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact logSeries_mul_of_commute_of_norm_lt hcomm12 h1 h2
    · exact logSeries_mul_of_commute_of_isNilpotent hcomm12 h1 h2
  have h0_ok : ‖Λ₀ - 1‖ < 1 ∨ IsNilpotent (Λ₀ - 1) :=
    hcase.imp (fun h => h.1.trans (by norm_num)) (fun h => h.1)
  have h12_ok : ‖Λ₁ * Λ₂ - 1‖ < 1 ∨ IsNilpotent (Λ₁ * Λ₂ - 1) := by
    rcases hcase with ⟨_, h1, h2⟩ | ⟨_, hN1, hN2⟩
    · left
      have heq : Λ₁ * Λ₂ - 1 = (Λ₁ - 1) * (Λ₂ - 1) + (Λ₁ - 1) + (Λ₂ - 1) := by noncomm_ring
      rw [heq]
      calc
        ‖(Λ₁ - 1) * (Λ₂ - 1) + (Λ₁ - 1) + (Λ₂ - 1)‖
            ≤ ‖(Λ₁ - 1) * (Λ₂ - 1) + (Λ₁ - 1)‖ + ‖Λ₂ - 1‖ := norm_add_le _ _
        _ ≤ ‖(Λ₁ - 1) * (Λ₂ - 1)‖ + ‖Λ₁ - 1‖ + ‖Λ₂ - 1‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖Λ₁ - 1‖ * ‖Λ₂ - 1‖ + ‖Λ₁ - 1‖ + ‖Λ₂ - 1‖ := by gcongr; exact norm_mul_le _ _
        _ < (1 / 14) * (1 / 14) + 1 / 14 + 1 / 14 := by nlinarith [norm_nonneg (Λ₁ - 1), norm_nonneg (Λ₂ - 1)]
        _ < 1 := by norm_num
    · right
      have hcomm_sub : Commute (Λ₁ - 1) (Λ₂ - 1) :=
        (hcomm12.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
      have heq : Λ₁ * Λ₂ - 1 = (Λ₁ - 1) * (Λ₂ - 1) + (Λ₁ - 1) + (Λ₂ - 1) := by noncomm_ring
      rw [heq]
      have hmul : IsNilpotent ((Λ₁ - 1) * (Λ₂ - 1)) := hcomm_sub.isNilpotent_mul_right hN1
      have hc1 : Commute ((Λ₁ - 1) * (Λ₂ - 1)) (Λ₁ - 1) := (Commute.refl _).mul_left hcomm_sub.symm
      have hc2 : Commute ((Λ₁ - 1) * (Λ₂ - 1) + (Λ₁ - 1)) (Λ₂ - 1) :=
        (Commute.mul_left hcomm_sub (Commute.refl _)).add_left hcomm_sub
      exact hc2.isNilpotent_add (hc1.isNilpotent_add hmul hN1) hN2
  have h012 : logSeries (Λ₀ - 1) μ = logSeries (Λ₁ * Λ₂ - 1) μ :=
    logSeries_map_eq_of_pow_eq (Λ₀ - 1) (Λ₁ * Λ₂ - 1)
      (ContinuousLinearMap.apply ℂ V μ) (ContinuousLinearMap.apply ℂ V μ)
      (fun k => hpow_eq (k + 1)) h0_ok h12_ok
  rw [h012, hlog_mul]
  rfl

private lemma logSeries_bilin_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (T : E →L[ℂ] E) (μ : E →L[ℂ] (E →L[ℂ] E))
    (hμ : ∀ u v : E, T (μ u v) = μ (T u) (T v))
    (hcase : ‖T - 1‖ < 1 / 14 ∨ IsNilpotent (T - 1)) :
    ∀ u v : E, logSeries (T - 1) (μ u v) = μ (logSeries (T - 1) u) v + μ u (logSeries (T - 1) v) := by
  let V := E →L[ℂ] (E →L[ℂ] E)
  let : NormedAddCommGroup V := inferInstance
  let : NormedSpace ℂ V := inferInstance
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let Λ₀ : V →L[ℂ] V :=
    ContinuousLinearMap.compL ℂ E (E →L[ℂ] E) (E →L[ℂ] E) (ContinuousLinearMap.compL ℂ E E E T)
  let Λ₁ : V →L[ℂ] V :=
    (ContinuousLinearMap.compL ℂ E E (E →L[ℂ] E)).flip T
  let Λ₂ : V →L[ℂ] V :=
    ContinuousLinearMap.compL ℂ E (E →L[ℂ] E) (E →L[ℂ] E) ((ContinuousLinearMap.compL ℂ E E E).flip T)
  have hcomm12 : Commute Λ₁ Λ₂ := by
    apply ContinuousLinearMap.ext; intro B; apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y; rfl
  have hcomm01 : Commute Λ₀ Λ₁ := by
    apply ContinuousLinearMap.ext; intro B; apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y; rfl
  have hcomm02 : Commute Λ₀ Λ₂ := by
    apply ContinuousLinearMap.ext; intro B; apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y; rfl
  have hμ_eq : Λ₀ μ = (Λ₁ * Λ₂) μ := by
    apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    exact hμ u v
  have hpow0 : ∀ k (B : V) (x y : E), (((Λ₀ - (1 : V →L[ℂ] V)) ^ k) B) x y = (((T - (1 : E →L[ℂ] E)) ^ k) (B x y)) := by
    intro k; induction k with
    | zero => intro B x y; rfl
    | succ k ih =>
      intro B x y
      rw [pow_succ']
      change T ((((Λ₀ - 1) ^ k) B) x y) - ((((Λ₀ - 1) ^ k) B) x y) = _
      rw [ih]; change (T - 1) (((T - 1) ^ k) (B x y)) = _; rw [pow_succ']; rfl
  have hpow1 : ∀ k (B : V) (x y : E), (((Λ₁ - (1 : V →L[ℂ] V)) ^ k) B) x y = B (((T - (1 : E →L[ℂ] E)) ^ k) x) y := by
    intro k; induction k with
    | zero => intro B x y; rfl
    | succ k ih =>
      intro B x y
      rw [pow_succ']
      change (((Λ₁ - 1) ^ k) B) (T x) y - (((Λ₁ - 1) ^ k) B) x y = _
      rw [ih, ih, ← ContinuousLinearMap.sub_apply, ← map_sub, ← map_sub]
      rfl
  have hpow2 : ∀ k (B : V) (x y : E), (((Λ₂ - (1 : V →L[ℂ] V)) ^ k) B) x y = B x (((T - (1 : E →L[ℂ] E)) ^ k) y) := by
    intro k; induction k with
    | zero => intro B x y; rfl
    | succ k ih =>
      intro B x y
      rw [pow_succ']
      change (((Λ₂ - 1) ^ k) B) x (T y) - (((Λ₂ - 1) ^ k) B) x y = _
      rw [ih, ih, ← map_sub, ← map_sub]
      rfl
  have hnorm_le : ∀ (Λ : V →L[ℂ] V),
      (∀ B x y, ‖Λ B x y‖ ≤ ‖T - 1‖ * ‖B‖ * ‖x‖ * ‖y‖) → ‖Λ‖ ≤ ‖T - 1‖ := by
    intro Λ hB
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun B => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    exact hB B x y
  have hnorm0 : ‖Λ₀ - 1‖ ≤ ‖T - 1‖ := hnorm_le (Λ₀ - 1) fun B x y => by
    change ‖(T - 1) (B x y)‖ ≤ _
    calc
      ‖(T - 1) (B x y)‖ ≤ ‖T - 1‖ * ‖B x y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖T - 1‖ * (‖B x‖ * ‖y‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖T - 1‖ * (‖B‖ * ‖x‖ * ‖y‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖T - 1‖ * ‖B‖ * ‖x‖ * ‖y‖ := by ring
  have hnorm1 : ‖Λ₁ - 1‖ ≤ ‖T - 1‖ := hnorm_le (Λ₁ - 1) fun B x y => by
    have heq : ((Λ₁ - 1) B) x y = B ((T - 1) x) y := by
      change B (T x) y - B x y = B (T x - x) y
      rw [← ContinuousLinearMap.sub_apply, ← map_sub]
    rw [heq]
    calc
      ‖B ((T - 1) x) y‖ ≤ ‖B ((T - 1) x)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖B‖ * ‖(T - 1) x‖ * ‖y‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖B‖ * (‖T - 1‖ * ‖x‖) * ‖y‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖T - 1‖ * ‖B‖ * ‖x‖ * ‖y‖ := by ring
  have hnorm2 : ‖Λ₂ - 1‖ ≤ ‖T - 1‖ := hnorm_le (Λ₂ - 1) fun B x y => by
    have heq : ((Λ₂ - 1) B) x y = B x ((T - 1) y) := by
      change B x (T y) - B x y = B x (T y - y)
      rw [← map_sub]
    rw [heq]
    calc
      ‖B x ((T - 1) y)‖ ≤ ‖B x‖ * ‖(T - 1) y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖ * ‖x‖) * (‖T - 1‖ * ‖y‖) := by
        gcongr
        · exact ContinuousLinearMap.le_opNorm _ _
        · exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖T - 1‖ * ‖B‖ * ‖x‖ * ‖y‖ := by ring
  have hcaseV : (‖Λ₀ - 1‖ < 1 / 14 ∧ ‖Λ₁ - 1‖ < 1 / 14 ∧ ‖Λ₂ - 1‖ < 1 / 14) ∨
      (IsNilpotent (Λ₀ - 1) ∧ IsNilpotent (Λ₁ - 1) ∧ IsNilpotent (Λ₂ - 1)) := by
    rcases hcase with hlt | ⟨N, hN⟩
    · exact Or.inl ⟨hnorm0.trans_lt hlt, hnorm1.trans_lt hlt, hnorm2.trans_lt hlt⟩
    · refine Or.inr ⟨⟨N, ?_⟩, ⟨N, ?_⟩, ⟨N, ?_⟩⟩
      · apply ContinuousLinearMap.ext; intro B; apply ContinuousLinearMap.ext; intro x
        apply ContinuousLinearMap.ext; intro y; rw [hpow0, hN]; simp
      · apply ContinuousLinearMap.ext; intro B; apply ContinuousLinearMap.ext; intro x
        apply ContinuousLinearMap.ext; intro y; rw [hpow1, hN]; simp
      · apply ContinuousLinearMap.ext; intro B; apply ContinuousLinearMap.ext; intro x
        apply ContinuousLinearMap.ext; intro y; rw [hpow2, hN]; simp
  have hlog_eq : logSeries (Λ₀ - 1) μ = logSeries (Λ₁ - 1) μ + logSeries (Λ₂ - 1) μ :=
    logSeries_deriv_op_aux Λ₀ Λ₁ Λ₂ μ hcomm12 hcomm01 hcomm02 hμ_eq hcaseV
  have hT_ok : ‖T - 1‖ < 1 ∨ IsNilpotent (T - 1) :=
    hcase.imp (fun h => h.trans (by norm_num)) id
  have h0_ok : ‖Λ₀ - 1‖ < 1 ∨ IsNilpotent (Λ₀ - 1) :=
    hcaseV.imp (fun h => h.1.trans (by norm_num)) (fun h => h.1)
  have h1_ok : ‖Λ₁ - 1‖ < 1 ∨ IsNilpotent (Λ₁ - 1) :=
    hcaseV.imp (fun h => h.2.1.trans (by norm_num)) (fun h => h.2.1)
  have h2_ok : ‖Λ₂ - 1‖ < 1 ∨ IsNilpotent (Λ₂ - 1) :=
    hcaseV.imp (fun h => h.2.2.trans (by norm_num)) (fun h => h.2.2)
  intro u v
  have hev : logSeries (Λ₀ - 1) μ u v = logSeries (Λ₁ - 1) μ u v + logSeries (Λ₂ - 1) μ u v := by
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun hlog_eq u) v
    simpa only [ContinuousLinearMap.add_apply] using h1
  let evV : (V →L[ℂ] V) →L[ℂ] E :=
    (ContinuousLinearMap.apply ℂ E v).comp
      ((ContinuousLinearMap.apply ℂ (E →L[ℂ] E) u).comp (ContinuousLinearMap.apply ℂ V μ))
  have hlhs : logSeries (Λ₀ - 1) μ u v = logSeries (T - 1) (μ u v) :=
    logSeries_map_eq_of_pow_eq (Λ₀ - 1) (T - 1) evV (ContinuousLinearMap.apply ℂ E (μ u v))
      (fun k => hpow0 (k + 1) μ u v) h0_ok hT_ok
  have hrhs1 : logSeries (Λ₁ - 1) μ u v = μ (logSeries (T - 1) u) v :=
    logSeries_map_eq_of_pow_eq (Λ₁ - 1) (T - 1) evV
      ((ContinuousLinearMap.flip μ v).comp (ContinuousLinearMap.apply ℂ E u))
      (fun k => hpow1 (k + 1) μ u v) h1_ok hT_ok
  have hrhs2 : logSeries (Λ₂ - 1) μ u v = μ u (logSeries (T - 1) v) :=
    logSeries_map_eq_of_pow_eq (Λ₂ - 1) (T - 1) evV
      ((μ u).comp (ContinuousLinearMap.apply ℂ E v))
      (fun k => hpow2 (k + 1) μ u v) h2_ok hT_ok
  rw [← hlhs, ← hrhs1, ← hrhs2, hev]

/-- Key algebraic-analytic lemma: `logSeries (autCLM b τ - 1)` is `adOp b X` for some `X : L`,
whenever `‖autCLM b τ - 1‖ < 1/14` or `autCLM b τ - 1` is nilpotent. -/
lemma logSeries_autCLM_isAd (b : Module.Basis ι ℂ L) (τ : L ≃ₗ⁅ℂ⁆ L)
    (hcase : ‖autCLM b τ - 1‖ < 1 / 14 ∨ IsNilpotent (autCLM b τ - 1)) :
    ∃ X : L, adOp b X = logSeries (autCLM b τ - 1) := by
  let E := ι → ℂ
  let T : E →L[ℂ] E := autCLM b τ
  let μ : E →L[ℂ] (E →L[ℂ] E) :=
    ({ toFun := fun u =>
        ({ toFun := fun v => b.equivFun ⁅b.equivFun.symm u, b.equivFun.symm v⁆
           map_add' := fun v₁ v₂ => by simp only [map_add, lie_add]
           map_smul' := fun c v => by simp only [map_smul, lie_smul, RingHom.id_apply] } : E →ₗ[ℂ] E).toContinuousLinearMap
       map_add' := fun u₁ u₂ => by
         apply ContinuousLinearMap.ext; intro v
         simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
           ContinuousLinearMap.add_apply, map_add, add_lie]
       map_smul' := fun c u => by
         apply ContinuousLinearMap.ext; intro v
         simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
           ContinuousLinearMap.smul_apply, map_smul, smul_lie, RingHom.id_apply] } : E →ₗ[ℂ] (E →L[ℂ] E)).toContinuousLinearMap
  have hμ : ∀ u v : E, T (μ u v) = μ (T u) (T v) := fun u v => by
    change b.equivFun (τ (b.equivFun.symm (b.equivFun ⁅b.equivFun.symm u, b.equivFun.symm v⁆))) =
      b.equivFun ⁅b.equivFun.symm (b.equivFun (τ (b.equivFun.symm u))),
        b.equivFun.symm (b.equivFun (τ (b.equivFun.symm v)))⁆
    simp only [LinearEquiv.symm_apply_apply, τ.map_lie]
  set D_clm : E →L[ℂ] E := logSeries (T - 1)
  have hder_E : ∀ u v : E, D_clm (μ u v) = μ (D_clm u) v + μ u (D_clm v) :=
    logSeries_bilin_deriv T μ hμ hcase
  let D_L : L →ₗ[ℂ] L := b.equivFun.symm.toLinearMap.comp (D_clm.toLinearMap.comp b.equivFun.toLinearMap)
  have hD_L_apply : ∀ x : L, b.equivFun (D_L x) = D_clm (b.equivFun x) := fun x => by
    change b.equivFun (b.equivFun.symm (D_clm (b.equivFun x))) = D_clm (b.equivFun x)
    exact b.equivFun.apply_symm_apply _
  have hder_L : ∀ x y : L, D_L ⁅x, y⁆ = ⁅D_L x, y⁆ + ⁅x, D_L y⁆ := by
    intro x y
    apply b.equivFun.injective
    rw [map_add, hD_L_apply]
    have h1 := hder_E (b.equivFun x) (b.equivFun y)
    have hμxy : μ (b.equivFun x) (b.equivFun y) = b.equivFun ⁅x, y⁆ := by
      change b.equivFun ⁅b.equivFun.symm (b.equivFun x), b.equivFun.symm (b.equivFun y)⁆ = _
      simp only [LinearEquiv.symm_apply_apply]
    have hμ1 : μ (D_clm (b.equivFun x)) (b.equivFun y) = b.equivFun ⁅D_L x, y⁆ := by
      rw [← hD_L_apply]
      change b.equivFun ⁅b.equivFun.symm (b.equivFun (D_L x)), b.equivFun.symm (b.equivFun y)⁆ = _
      simp only [LinearEquiv.symm_apply_apply]
    have hμ2 : μ (b.equivFun x) (D_clm (b.equivFun y)) = b.equivFun ⁅x, D_L y⁆ := by
      rw [← hD_L_apply]
      change b.equivFun ⁅b.equivFun.symm (b.equivFun x), b.equivFun.symm (b.equivFun (D_L y))⁆ = _
      simp only [LinearEquiv.symm_apply_apply]
    rw [hμxy, hμ1, hμ2] at h1
    exact h1
  let d : LieDerivation ℂ L L :=
    ⟨D_L, fun x y => by
      change D_L ⁅x, y⁆ = ⁅x, D_L y⁆ - ⁅y, D_L x⁆
      rw [hder_L x y, ← lie_skew y (D_L x), sub_neg_eq_add, add_comm]⟩
  obtain ⟨X, hX⟩ := LieDerivation.IsKilling.exists_eq_ad d
  refine ⟨X, ?_⟩
  have had : LieAlgebra.ad ℂ L X = D_L := by
    apply LinearMap.ext; intro y
    rw [← LieDerivation.coe_ad_apply_eq_ad_apply, hX]
  apply ContinuousLinearMap.ext; intro v
  change b.equivFun (LieAlgebra.ad ℂ L X (b.equivFun.symm v)) = D_clm v
  rw [had, hD_L_apply, LinearEquiv.apply_symm_apply]

lemma exists_autExp_of_unipotent (b : Module.Basis ι ℂ L) (τ : L ≃ₗ⁅ℂ⁆ L)
    (hnil : IsNilpotent (autCLM b τ - 1)) :
    ∃ X : L, τ = autExp b X := by
  let : NormedAlgebra ℚ ((ι → ℂ) →L[ℂ] (ι → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
  obtain ⟨X, hX⟩ := logSeries_autCLM_isAd b τ (Or.inr hnil)
  refine ⟨X, ?_⟩
  apply injective_autCLM b
  rw [autCLM_autExp, hX, exp_logSeries_of_isNilpotent hnil, add_sub_cancel]

lemma exists_autExp_of_near_one (b : Module.Basis ι ℂ L) :
    ∃ ε > (0 : ℝ), ∀ τ : L ≃ₗ⁅ℂ⁆ L, ‖autCLM b τ - 1‖ < ε →
      ∃ v : ι → ℂ, τ = autExp b (b.equivFun.symm v) ∧
        ‖v‖ ≤ ‖adOpLeftInv b‖ * (2 * ‖autCLM b τ - 1‖) := by
  let : NormedAlgebra ℚ ((ι → ℂ) →L[ℂ] (ι → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
  refine ⟨1 / 14, by norm_num, fun τ hτ => ?_⟩
  obtain ⟨X, hX⟩ := logSeries_autCLM_isAd b τ (Or.inl hτ)
  refine ⟨b.equivFun X, ?_, ?_⟩
  · apply injective_autCLM b
    rw [LinearEquiv.symm_apply_apply, autCLM_autExp, hX,
      exp_logSeries_of_norm_lt (hτ.trans (by norm_num)), add_sub_cancel]
  · have hv_eq : b.equivFun X = adOpLeftInv b (logSeries (autCLM b τ - 1)) := by
      have h1 : adOpCLM b (b.equivFun X) = logSeries (autCLM b τ - 1) := by
        simpa [adOpCLM_apply] using hX
      rw [← h1, adOpLeftInv_adOpCLM]
    rw [hv_eq]
    have hlog : ‖logSeries (autCLM b τ - 1)‖ ≤ 2 * ‖autCLM b τ - 1‖ := by
      have h1 := norm_logSeries_le (hτ.trans (by norm_num))
      have hden : (1 / 2 : ℝ) ≤ 1 - ‖autCLM b τ - 1‖ := by linarith
      calc
        ‖logSeries (autCLM b τ - 1)‖ ≤ ‖autCLM b τ - 1‖ / (1 - ‖autCLM b τ - 1‖) := h1
        _ ≤ ‖autCLM b τ - 1‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
        _ = 2 * ‖autCLM b τ - 1‖ := by ring
    calc
      ‖adOpLeftInv b (logSeries (autCLM b τ - 1))‖
          ≤ ‖adOpLeftInv b‖ * ‖logSeries (autCLM b τ - 1)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖adOpLeftInv b‖ * (2 * ‖autCLM b τ - 1‖) :=
        mul_le_mul_of_nonneg_left hlog (ContinuousLinearMap.opNorm_nonneg _)

/-! Section 3: Local log and semisimple conjugation chart -/

noncomputable def localLogCLM {ι : Type} [Fintype ι] [DecidableEq ι] :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) → ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
  (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := (ι → ℂ) →L[ℂ] (ι → ℂ))).localInverse
    NormedSpace.exp (ContinuousLinearEquiv.refl ℂ ((ι → ℂ) →L[ℂ] (ι → ℂ))) 0

lemma hasStrictFDerivAt_localLogCLM {ι : Type} [Fintype ι] [DecidableEq ι] :
    HasStrictFDerivAt (localLogCLM (ι := ι))
      (ContinuousLinearMap.id ℂ ((ι → ℂ) →L[ℂ] (ι → ℂ))) 1 := by
  have h := (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := (ι → ℂ) →L[ℂ] (ι → ℂ))).to_localInverse
    (f' := ContinuousLinearEquiv.refl ℂ ((ι → ℂ) →L[ℂ] (ι → ℂ)))
  simpa [localLogCLM, NormedSpace.exp_zero] using h

lemma localLogCLM_one {ι : Type} [Fintype ι] [DecidableEq ι] :
    localLogCLM (ι := ι) 1 = 0 := by
  have h := (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := (ι → ℂ) →L[ℂ] (ι → ℂ))).localInverse_apply_image
    (f' := ContinuousLinearEquiv.refl ℂ ((ι → ℂ) →L[ℂ] (ι → ℂ)))
  simpa [localLogCLM, NormedSpace.exp_zero] using h

lemma eventually_localLogCLM_exp {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ᶠ x in 𝓝 (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)), localLogCLM (NormedSpace.exp x) = x :=
  (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := (ι → ℂ) →L[ℂ] (ι → ℂ))).eventually_left_inverse
    (f' := ContinuousLinearEquiv.refl ℂ ((ι → ℂ) →L[ℂ] (ι → ℂ)))

lemma eventually_localLogCLM_aut_eq_ad (b : Module.Basis ι ℂ L) :
    ∃ r > (0 : ℝ), ∀ τ : L ≃ₗ⁅ℂ⁆ L, ‖autCLM b τ - 1‖ < r →
      autExp b (b.equivFun.symm (adOpLeftInv b (localLogCLM (autCLM b τ)))) = τ := by
  let : NormedAlgebra ℚ ((ι → ℂ) →L[ℂ] (ι → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hleft := eventually_localLogCLM_exp (ι := ι)
  rw [Metric.eventually_nhds_iff] at hleft
  obtain ⟨δ, hδ, hleft⟩ := hleft
  let r := min (1 / 14 : ℝ) (δ / 3)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  refine ⟨r, hr, fun τ hτ => ?_⟩
  have hτ12 : ‖autCLM b τ - 1‖ < 1 / 14 := hτ.trans_le (min_le_left _ _)
  obtain ⟨X, hX⟩ := logSeries_autCLM_isAd b τ (Or.inl hτ12)
  have hX_norm : ‖adOp b X‖ < δ := by
    rw [hX]
    have h1 := norm_logSeries_le (hτ12.trans (by norm_num))
    have hden : (1 / 2 : ℝ) ≤ 1 - ‖autCLM b τ - 1‖ := by linarith
    have h2 : ‖autCLM b τ - 1‖ < δ / 3 := hτ.trans_le (min_le_right _ _)
    calc
      ‖logSeries (autCLM b τ - 1)‖ ≤ ‖autCLM b τ - 1‖ / (1 - ‖autCLM b τ - 1‖) := h1
      _ ≤ ‖autCLM b τ - 1‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
      _ = 2 * ‖autCLM b τ - 1‖ := by ring
      _ < 2 * (δ / 3) := by linarith
      _ < δ := by linarith
  have hexpX : NormedSpace.exp (adOp b X) = autCLM b τ := by
    rw [hX, exp_logSeries_of_norm_lt (hτ12.trans (by norm_num)), add_sub_cancel]
  have hlog_eq : localLogCLM (autCLM b τ) = adOp b X := by
    rw [← hexpX]
    exact hleft (by simpa [dist_zero_right] using hX_norm)
  have harg : b.equivFun.symm (adOpLeftInv b (localLogCLM (autCLM b τ))) = X := by
    have h1 : adOp b X = adOpCLM b (b.equivFun X) := by simp [adOpCLM_apply]
    rw [hlog_eq, h1, adOpLeftInv_adOpCLM, LinearEquiv.symm_apply_apply]
  rw [harg]
  apply injective_autCLM b
  rw [autCLM_autExp, hexpX]

lemma hasStrictFDerivAt_clm_mul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → (F →L[ℂ] F)} {f' g' : E →L[ℂ] (F →L[ℂ] F)} {a : E}
    (hf : HasStrictFDerivAt f f' a) (hg : HasStrictFDerivAt g g' a) :
    HasStrictFDerivAt (fun x => f x * g x)
      (((ContinuousLinearMap.compL ℂ F F F).flip (g a)).comp f' +
        (ContinuousLinearMap.compL ℂ F F F (f a)).comp g') a := by
  have h1 : HasStrictFDerivAt (fun x => ContinuousLinearMap.compL ℂ F F F (f x))
      ((ContinuousLinearMap.compL ℂ F F F).comp f') a :=
    (ContinuousLinearMap.compL ℂ F F F).hasStrictFDerivAt.comp a hf
  have h2 := h1.clm_apply hg
  refine h2.congr_fderiv ?_
  ext v w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  exact add_comm _ _

lemma semisimple_conjugation_chart (b : Module.Basis ι ℂ L) (σ : L ≃ₗ⁅ℂ⁆ L)
    (hss : Module.End.IsSemisimple σ.toLinearEquiv.toLinearMap) :
    ∃ δ > (0 : ℝ), ∀ z : ι → ℂ, ‖z‖ < δ →
      ∃ (X Y : L), σ Y = Y ∧
        (autExp b (b.equivFun.symm z)).trans σ =
          ((autExp b (-X)).trans (autExp b Y)).trans (σ.trans (autExp b X)) := by
  let S : Module.End ℂ L := σ.toLinearEquiv.toLinearMap
  let L₁ : Submodule ℂ L := LinearMap.ker (S - LinearMap.id)
  let M : Submodule ℂ L := LinearMap.range (S - LinearMap.id)
  have hS_sub_ss : (S - LinearMap.id).IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (Commute.one_right S) hss
      (Module.End.isSemisimple_id (R := ℂ) (M := L))
  have hdisj : Disjoint L₁ M := by
    rw [Submodule.disjoint_def]
    intro x hx₁ hxM
    rw [LinearMap.mem_ker] at hx₁
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hxM
    have hy2 : y ∈ (S - LinearMap.id).genEigenspace 0 (2 : ℕ) := by
      rw [Module.End.mem_genEigenspace_nat]
      simp only [map_zero, zero_smul, sub_zero, pow_two, LinearMap.mem_ker, Module.End.mul_apply]
      exact hx₁
    have hy1 : y ∈ (S - LinearMap.id).eigenspace 0 := by
      rwa [hS_sub_ss.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by norm_num)] at hy2
    simpa [Module.End.mem_eigenspace_iff] using hy1
  have hcompl : IsCompl L₁ M := by
    refine ⟨hdisj, ?_⟩
    rw [codisjoint_iff, eq_top_iff]
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq L₁ M
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hfin
    have hrn := LinearMap.finrank_range_add_finrank_ker (S - LinearMap.id)
    have htop : Module.finrank ℂ ↥(L₁ ⊔ M) = Module.finrank ℂ L := by linarith
    exact (Submodule.eq_top_of_finrank_eq htop).ge
  have hSinv_maps_M : ∀ x ∈ M, σ.symm x - x ∈ M := by
    intro x _
    refine ⟨-σ.symm x, ?_⟩
    change σ (-σ.symm x) - (-σ.symm x) = σ.symm x - x
    simp [map_neg]
    abel
  let E := ι → ℂ
  let Mc : Submodule ℂ E := M.map b.equivFun.toLinearMap
  let L1c : Submodule ℂ E := L₁.map b.equivFun.toLinearMap
  have hMc_iff : ∀ v : E, v ∈ Mc ↔ b.equivFun.symm v ∈ M := fun v => by
    simp only [Mc, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using hx
    · intro hv; exact ⟨b.equivFun.symm v, hv, b.equivFun.apply_symm_apply v⟩
  have hL1c_iff : ∀ v : E, v ∈ L1c ↔ b.equivFun.symm v ∈ L₁ := fun v => by
    simp only [L1c, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using hx
    · intro hv; exact ⟨b.equivFun.symm v, hv, b.equivFun.apply_symm_apply v⟩
  let linMap : (Mc × L1c) →ₗ[ℂ] E :=
    { toFun := fun p => b.equivFun ((σ.symm (b.equivFun.symm p.1.1) - b.equivFun.symm p.1.1) +
        b.equivFun.symm p.2.1)
      map_add' := fun p q => by simp [map_add]; abel
      map_smul' := fun c p => by simp [map_smul, smul_sub, smul_add] }
  have hlin_inj : Function.Injective linMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hker
    rw [LinearMap.mem_ker] at hker
    have h0 : (σ.symm (b.equivFun.symm u) - b.equivFun.symm u) + b.equivFun.symm v = 0 :=
      b.equivFun.injective (by simpa [linMap] using hker)
    set x := b.equivFun.symm u
    set y := b.equivFun.symm v
    have hxM : x ∈ M := (hMc_iff u).mp hu
    have hy1 : y ∈ L₁ := (hL1c_iff v).mp hv
    have hyM : y ∈ M := by
      rw [eq_neg_of_add_eq_zero_right h0]
      exact M.neg_mem (hSinv_maps_M x hxM)
    have hy0 : y = 0 := Submodule.disjoint_def.mp hdisj y hy1 hyM
    have hx_fix : σ.symm x = x := sub_eq_zero.mp (by simpa [hy0] using h0)
    have hx1 : x ∈ L₁ := by
      rw [LinearMap.mem_ker]; change σ x - x = 0
      calc
        σ x - x = σ (σ.symm x) - x := by rw [hx_fix]
        _ = x - x := by rw [σ.apply_symm_apply]
        _ = 0 := sub_self x
    have hx0 : x = 0 := Submodule.disjoint_def.mp hdisj x hx1 hxM
    have hu0 : u = 0 := b.equivFun.symm.injective (hx0.trans (map_zero b.equivFun.symm).symm)
    have hv0 : v = 0 := b.equivFun.symm.injective (hy0.trans (map_zero b.equivFun.symm).symm)
    ext <;> simp [hu0, hv0]
  have hlin_fin : Module.finrank ℂ (Mc × L1c) = Module.finrank ℂ E := by
    rw [Module.finrank_prod]
    have hMc_fin : Module.finrank ℂ Mc = Module.finrank ℂ M :=
      (b.equivFun.submoduleMap M).finrank_eq.symm
    have hL1c_fin : Module.finrank ℂ L1c = Module.finrank ℂ L₁ :=
      (b.equivFun.submoduleMap L₁).finrank_eq.symm
    have hE_fin : Module.finrank ℂ E = Module.finrank ℂ L := b.equivFun.finrank_eq.symm
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq L₁ M
    rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h1
    rw [hMc_fin, hL1c_fin, hE_fin]
    omega
  let DF : (Mc × L1c) ≃L[ℂ] E :=
    (LinearEquiv.ofBijective linMap
      ⟨hlin_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hlin_fin).mp hlin_inj⟩).toContinuousLinearEquiv
  let g : Mc × L1c → (E →L[ℂ] E) := fun p =>
    autCLM b σ.symm * NormedSpace.exp (adOpCLM b p.1.1) * autCLM b σ *
      NormedSpace.exp (adOpCLM b p.2.1) * NormedSpace.exp (-adOpCLM b p.1.1)
  let F : Mc × L1c → E := fun p => adOpLeftInv b (localLogCLM (g p))
  have hg0 : g (0, 0) = 1 := by simp [g, autCLM_symm_mul]
  have hF0 : F (0, 0) = 0 := by simp [F, hg0, localLogCLM_one]
  let p1 : (Mc × L1c) →L[ℂ] E := Mc.subtype.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ Mc L1c)
  let p2 : (Mc × L1c) →L[ℂ] E := L1c.subtype.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℂ Mc L1c)
  have h_e1 : HasStrictFDerivAt (fun p : Mc × L1c => NormedSpace.exp (adOpCLM b p.1.1))
      ((adOpCLM b).comp p1) (0, 0) := by
    have h1 : HasStrictFDerivAt (fun p : Mc × L1c => adOpCLM b p.1.1) ((adOpCLM b).comp p1) (0, 0) :=
      ((adOpCLM b).comp p1).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E))
        (1 : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) (adOpCLM b (0 : Mc × L1c).1.1) := by
      have h0 : adOpCLM b (0 : Mc × L1c).1.1 = 0 := by simp
      rw [h0]
      exact hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := E →L[ℂ] E)
    exact (h2.comp (0, 0) h1).congr_fderiv (by apply ContinuousLinearMap.ext; intro p; rfl)
  have h_e2 : HasStrictFDerivAt (fun p : Mc × L1c => NormedSpace.exp (adOpCLM b p.2.1))
      ((adOpCLM b).comp p2) (0, 0) := by
    have h1 : HasStrictFDerivAt (fun p : Mc × L1c => adOpCLM b p.2.1) ((adOpCLM b).comp p2) (0, 0) :=
      ((adOpCLM b).comp p2).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E))
        (1 : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) (adOpCLM b (0 : Mc × L1c).2.1) := by
      have h0 : adOpCLM b (0 : Mc × L1c).2.1 = 0 := by simp
      rw [h0]
      exact hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := E →L[ℂ] E)
    exact (h2.comp (0, 0) h1).congr_fderiv (by apply ContinuousLinearMap.ext; intro p; rfl)
  have h_e3 : HasStrictFDerivAt (fun p : Mc × L1c => NormedSpace.exp (-adOpCLM b p.1.1))
      (-((adOpCLM b).comp p1)) (0, 0) := by
    have h1 : HasStrictFDerivAt (fun p : Mc × L1c => -adOpCLM b p.1.1) (-((adOpCLM b).comp p1)) (0, 0) :=
      (-((adOpCLM b).comp p1)).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E))
        (1 : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) (-adOpCLM b (0 : Mc × L1c).1.1) := by
      have h0 : -adOpCLM b (0 : Mc × L1c).1.1 = 0 := by simp
      rw [h0]
      exact hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := E →L[ℂ] E)
    exact (h2.comp (0, 0) h1).congr_fderiv (by apply ContinuousLinearMap.ext; intro p; rfl)
  have h_conj : HasStrictFDerivAt
      (fun p : Mc × L1c => autCLM b σ.symm * NormedSpace.exp (adOpCLM b p.1.1) * autCLM b σ)
      (((ContinuousLinearMap.compL ℂ E E E).flip (autCLM b σ)).comp
        ((ContinuousLinearMap.compL ℂ E E E (autCLM b σ.symm)).comp ((adOpCLM b).comp p1))) (0, 0) := by
    have hleft : HasStrictFDerivAt
        (fun p : Mc × L1c => autCLM b σ.symm * NormedSpace.exp (adOpCLM b p.1.1))
        ((ContinuousLinearMap.compL ℂ E E E (autCLM b σ.symm)).comp ((adOpCLM b).comp p1)) (0, 0) :=
      (ContinuousLinearMap.compL ℂ E E E (autCLM b σ.symm)).hasStrictFDerivAt.comp (0, 0) h_e1
    exact ((ContinuousLinearMap.compL ℂ E E E).flip (autCLM b σ)).hasStrictFDerivAt.comp (0, 0) hleft
  have h_g_deriv : HasStrictFDerivAt g ((adOpCLM b).comp DF.toContinuousLinearMap) (0, 0) := by
    have h123 := hasStrictFDerivAt_clm_mul (hasStrictFDerivAt_clm_mul h_conj h_e2) h_e3
    refine h123.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    have hconj_val : autCLM b σ.symm * adOpCLM b p.1.1 * autCLM b σ =
        adOp b (σ.symm (b.equivFun.symm p.1.1)) := by
      apply ContinuousLinearMap.ext; intro w
      change b.equivFun (σ.symm (b.equivFun.symm (b.equivFun ⁅b.equivFun.symm p.1.1,
        b.equivFun.symm (b.equivFun (σ (b.equivFun.symm w)))⁆))) =
        b.equivFun ⁅σ.symm (b.equivFun.symm p.1.1), b.equivFun.symm w⁆
      rw [b.equivFun.symm_apply_apply, b.equivFun.symm_apply_apply, σ.symm.map_lie, σ.symm_apply_apply]
    have hmat_eq : adOpCLM b (DF p) =
        ((autCLM b σ.symm * adOpCLM b p.1.1 * autCLM b σ) + adOpCLM b p.2.1) + (-adOpCLM b p.1.1) := by
      rw [hconj_val]
      apply ContinuousLinearMap.ext; intro w
      change b.equivFun ⁅b.equivFun.symm (b.equivFun ((σ.symm (b.equivFun.symm p.1.1) - b.equivFun.symm p.1.1) +
          b.equivFun.symm p.2.1)), b.equivFun.symm w⁆ =
        (b.equivFun ⁅σ.symm (b.equivFun.symm p.1.1), b.equivFun.symm w⁆ +
          b.equivFun ⁅b.equivFun.symm p.2.1, b.equivFun.symm w⁆) +
        -(b.equivFun ⁅b.equivFun.symm p.1.1, b.equivFun.symm w⁆)
      rw [b.equivFun.symm_apply_apply, add_lie, sub_lie, map_add, map_sub]
      abel
    have hsim : (((ContinuousLinearMap.compL ℂ E E E).flip (NormedSpace.exp (-adOpCLM b (0 : Mc × L1c).1.1))).comp
        (((ContinuousLinearMap.compL ℂ E E E).flip (NormedSpace.exp (adOpCLM b (0 : Mc × L1c).2.1))).comp
            (((ContinuousLinearMap.compL ℂ E E E).flip (autCLM b σ)).comp
              ((ContinuousLinearMap.compL ℂ E E E (autCLM b σ.symm)).comp ((adOpCLM b).comp p1))) +
          (ContinuousLinearMap.compL ℂ E E E
            (autCLM b σ.symm * NormedSpace.exp (adOpCLM b (0 : Mc × L1c).1.1) * autCLM b σ)).comp
            ((adOpCLM b).comp p2)) +
      (ContinuousLinearMap.compL ℂ E E E
        (autCLM b σ.symm * NormedSpace.exp (adOpCLM b (0 : Mc × L1c).1.1) * autCLM b σ *
          NormedSpace.exp (adOpCLM b (0 : Mc × L1c).2.1))).comp (-((adOpCLM b).comp p1))) p =
      ((autCLM b σ.symm * adOpCLM b p.1.1 * autCLM b σ) + adOpCLM b p.2.1) + (-adOpCLM b p.1.1) := by
      simp only [Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, map_zero, neg_zero,
        NormedSpace.exp_zero, mul_one, one_mul, autCLM_symm_mul]
      apply ContinuousLinearMap.ext; intro w
      rfl
    exact hsim.trans hmat_eq.symm
  have h_F_deriv : HasStrictFDerivAt F DF.toContinuousLinearMap (0, 0) := by
    have h1 : HasStrictFDerivAt (fun p => localLogCLM (g p))
        ((adOpCLM b).comp DF.toContinuousLinearMap) (0, 0) := by
      have hlog := hasStrictFDerivAt_localLogCLM (ι := ι)
      rw [← hg0] at hlog
      exact (hlog.comp (0, 0) h_g_deriv).congr_fderiv (ContinuousLinearMap.id_comp _)
    have h2 := (adOpLeftInv b).hasStrictFDerivAt.comp (0, 0) h1
    refine h2.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro p
    exact adOpLeftInv_adOpCLM b (DF p)
  obtain ⟨r, hr, hlocal⟩ := eventually_localLogCLM_aut_eq_ad b
  have hU_mem : {p : Mc × L1c | ‖g p - 1‖ < r} ∈ 𝓝 ((0 : Mc), (0 : L1c)) := by
    have hball : Metric.ball (1 : E →L[ℂ] E) r ∈ 𝓝 (g (0, 0)) := by
      rw [hg0]; exact Metric.ball_mem_nhds 1 hr
    have hpre := h_g_deriv.continuousAt.preimage_mem_nhds hball
    exact Filter.mem_of_superset hpre fun p hp => by
      change ‖g p - 1‖ < r
      rw [← dist_eq_norm]; exact hp
  have hF_img : F '' {p : Mc × L1c | ‖g p - 1‖ < r} ∈ 𝓝 (0 : E) := by
    rw [← hF0, ← h_F_deriv.map_nhds_eq_of_equiv (f' := DF)]
    exact Filter.image_mem_map hU_mem
  rw [Metric.mem_nhds_iff] at hF_img
  obtain ⟨δ, hδ, hball_sub⟩ := hF_img
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hpU, hFz⟩ :=
    hball_sub (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  set X := b.equivFun.symm u
  set Y := b.equivFun.symm v
  have hYfix : σ Y = Y := by
    have hY1 : Y ∈ L₁ := (hL1c_iff v).mp hv
    rw [LinearMap.mem_ker] at hY1
    exact sub_eq_zero.mp hY1
  refine ⟨X, Y, hYfix, ?_⟩
  let τ : L ≃ₗ⁅ℂ⁆ L :=
    (((autExp b (-X)).trans (autExp b Y)).trans (σ.trans (autExp b X))).trans σ.symm
  have hτ_clm : autCLM b τ = g (⟨u, hu⟩, ⟨v, hv⟩) := by
    have hneg : adOp b (-X) = -adOp b X := by
      apply ContinuousLinearMap.ext; intro w
      change b.equivFun ⁅-X, b.equivFun.symm w⁆ = -(b.equivFun ⁅X, b.equivFun.symm w⁆)
      rw [neg_lie, map_neg]
    simp only [τ, g, autCLM_trans, autCLM_autExp, adOpCLM_apply, X, Y, hneg, mul_assoc]
  have hτ_eq : autExp b (b.equivFun.symm z) = τ := by
    rw [← hFz]
    simpa [F, hτ_clm] using hlocal τ (hτ_clm.symm ▸ hpU)
  calc
    (autExp b (b.equivFun.symm z)).trans σ = τ.trans σ := by rw [hτ_eq]
    _ = ((autExp b (-X)).trans (autExp b Y)).trans (σ.trans (autExp b X)) := by
      ext w; simp [τ]

/-! Section 4: Shifted characteristic polynomial coefficients and analytic continuation -/

noncomputable def charpolyShiftCoeff (k : ℕ) (T : (ι → ℂ) →L[ℂ] (ι → ℂ)) : ℂ :=
  (LinearMap.charpoly (T.toLinearMap - LinearMap.id)).coeff k

lemma charpolyShiftCoeff_autCLM (b : Module.Basis ι ℂ L) (k : ℕ) (φ : L ≃ₗ⁅ℂ⁆ L) :
    charpolyShiftCoeff k (autCLM b φ) =
      (LinearMap.charpoly (φ.toLinearEquiv.toLinearMap - LinearMap.id)).coeff k := by
  unfold charpolyShiftCoeff
  congr 1
  have heq : (autCLM b φ).toLinearMap - LinearMap.id =
      b.equivFun.conj (φ.toLinearEquiv.toLinearMap - LinearMap.id) := by
    apply LinearMap.ext; intro v
    change b.equivFun (φ (b.equivFun.symm v)) - v =
      b.equivFun (φ (b.equivFun.symm v) - b.equivFun.symm v)
    rw [map_sub, b.equivFun.apply_symm_apply]
  rw [heq, LinearEquiv.charpoly_conj]

lemma charpolyShiftCoeff_conj (k : ℕ) (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (T : (ι → ℂ) →L[ℂ] (ι → ℂ)) :
    charpolyShiftCoeff k
        ((e.toLinearMap.comp (T.toLinearMap.comp e.symm.toLinearMap)).toContinuousLinearMap) =
      charpolyShiftCoeff k T := by
  unfold charpolyShiftCoeff
  congr 1
  have heq : ((e.toLinearMap.comp (T.toLinearMap.comp e.symm.toLinearMap)).toContinuousLinearMap).toLinearMap -
      LinearMap.id = e.conj (T.toLinearMap - LinearMap.id) := by
    ext v; simp [LinearEquiv.conj_apply]
  rw [heq, LinearEquiv.charpoly_conj]

lemma analyticOnNhd_coeff_mul {P Q : ℂ → Polynomial ℂ}
    (hP : ∀ k, AnalyticOnNhd ℂ (fun z => (P z).coeff k) Set.univ)
    (hQ : ∀ k, AnalyticOnNhd ℂ (fun z => (Q z).coeff k) Set.univ) :
    ∀ k, AnalyticOnNhd ℂ (fun z => (P z * Q z).coeff k) Set.univ := by
  intro k
  simp_rw [Polynomial.coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun x _ => (hP x.1).mul (hQ x.2)

lemma analyticOnNhd_coeff_prod {α : Type*} (s : Finset α) (P : α → ℂ → Polynomial ℂ)
    (hP : ∀ a ∈ s, ∀ k, AnalyticOnNhd ℂ (fun z => (P a z).coeff k) Set.univ) :
    ∀ k, AnalyticOnNhd ℂ (fun z => (∏ a ∈ s, P a z).coeff k) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    have heq : (fun _ : ℂ => (1 : Polynomial ℂ).coeff k) = fun _ => if k = 0 then 1 else 0 := by
      ext z; simp [Polynomial.coeff_one]
    simpa [heq] using analyticOnNhd_const (𝕜 := ℂ)
  | insert a s ha ih =>
    intro k
    have hsplit : (fun z => (∏ c ∈ insert a s, P c z).coeff k) =
        fun z => (P a z * ∏ c ∈ s, P c z).coeff k := by
      ext z; rw [Finset.prod_insert ha]
    rw [hsplit]
    exact analyticOnNhd_coeff_mul
      (hP a (Finset.mem_insert_self a s))
      (ih fun c hc => hP c (Finset.mem_insert_of_mem hc)) k

lemma analyticOnNhd_charpolyShiftCoeff (b : Module.Basis ι ℂ L) (k : ℕ)
    (σ : L ≃ₗ⁅ℂ⁆ L) (z₁ z₂ : ι → ℂ) :
    AnalyticOnNhd ℂ
      (fun z : ℂ => charpolyShiftCoeff k (autCLM b σ * NormedSpace.exp (adOpCLM b (z₁ + z • z₂))))
      Set.univ := by
  let E := ι → ℂ
  let Tfun : ℂ → (E →L[ℂ] E) := fun z =>
    autCLM b σ * NormedSpace.exp (adOpCLM b (z₁ + z • z₂)) - 1
  let M : ℂ → Matrix ι ι ℂ := fun z => clmEquivMatrix (Tfun z)
  have hchar : ∀ z : ℂ,
      charpolyShiftCoeff k (autCLM b σ * NormedSpace.exp (adOpCLM b (z₁ + z • z₂))) =
        (Matrix.charpoly (M z)).coeff k := by
    intro z
    unfold charpolyShiftCoeff
    rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℂ ι)]
    rfl
  simp_rw [hchar]
  have hM_entry : ∀ i j : ι, AnalyticOnNhd ℂ (fun z : ℂ => M z i j) Set.univ := by
    intro i j
    let entryCLM : (E →L[ℂ] E) →L[ℂ] ℂ :=
      ({ toFun := fun A => A (Pi.basisFun ℂ ι j) i
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : (E →L[ℂ] E) →ₗ[ℂ] ℂ).toContinuousLinearMap
    have haff : AnalyticOnNhd ℂ (fun z : ℂ => adOpCLM b (z₁ + z • z₂)) Set.univ := by
      have heq : (fun z : ℂ => adOpCLM b (z₁ + z • z₂)) =
          fun z => adOpCLM b z₁ + z • adOpCLM b z₂ := by
        ext z; simp [map_add, map_smul]
      rw [heq]
      exact analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)
    have hexp : AnalyticOnNhd ℂ (fun z : ℂ => NormedSpace.exp (adOpCLM b (z₁ + z • z₂))) Set.univ :=
      fun z _ => (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (haff z (Set.mem_univ z))
    have hmul : AnalyticOnNhd ℂ
        (fun z : ℂ => autCLM b σ * NormedSpace.exp (adOpCLM b (z₁ + z • z₂))) Set.univ :=
      fun z _ => ((ContinuousLinearMap.compL ℂ E E E (autCLM b σ)).analyticAt _).comp
        (hexp z (Set.mem_univ z))
    have hsub : AnalyticOnNhd ℂ Tfun Set.univ := hmul.sub analyticOnNhd_const
    have hMeq : (fun z : ℂ => M z i j) = fun z => entryCLM (Tfun z) := by
      ext z
      change (LinearMap.toMatrix (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) (Tfun z).toLinearMap) i j =
        (Tfun z (Pi.basisFun ℂ ι j)) i
      simp [LinearMap.toMatrix_apply]
    rw [hMeq]
    exact fun z _ => (entryCLM.analyticAt _).comp (hsub z (Set.mem_univ z))
  have hcm : ∀ (i j : ι) (m : ℕ),
      AnalyticOnNhd ℂ (fun z : ℂ => (Matrix.charmatrix (M z) i j).coeff m) Set.univ := by
    intro i j m
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply_eq, Polynomial.coeff_sub, Polynomial.coeff_X,
        Polynomial.coeff_C]
      by_cases hm0 : m = 0
      · subst hm0
        exact analyticOnNhd_const.sub (hM_entry i i)
      · simp only [hm0, ↓reduceIte, sub_zero]
        exact analyticOnNhd_const
    · simp only [Matrix.charmatrix_apply_ne _ _ _ hij, Polynomial.coeff_neg, Polynomial.coeff_C]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte]
        exact (hM_entry i j).neg
      · simp only [hm0, ↓reduceIte, neg_zero]
        exact analyticOnNhd_const
  have hdet : (fun z : ℂ => (Matrix.charpoly (M z)).coeff k) =
      fun z => ∑ s : Equiv.Perm ι,
        ((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ i : ι, Matrix.charmatrix (M z) (s i) i).coeff k := by
    ext z
    rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Units.smul_def, Polynomial.coeff_smul, zsmul_eq_mul]
  rw [hdet]
  refine Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul ?_
  exact analyticOnNhd_coeff_prod Finset.univ (fun i z => Matrix.charmatrix (M z) (s i) i)
    (fun i _ m => hcm (s i) i m) k

def LocallyZeroAt (b : Module.Basis ι ℂ L) (P : ((ι → ℂ) →L[ℂ] (ι → ℂ)) → ℂ)
    (σ : L ≃ₗ⁅ℂ⁆ L) : Prop :=
  ∃ δ > (0 : ℝ), ∀ z : ι → ℂ, ‖z‖ < δ → P (autCLM b σ * NormedSpace.exp (adOpCLM b z)) = 0

lemma locallyZeroAt_of_path (b : Module.Basis ι ℂ L) (P : ((ι → ℂ) →L[ℂ] (ι → ℂ)) → ℂ)
    (hP : ∀ (σ : L ≃ₗ⁅ℂ⁆ L) (z₁ z₂ : ι → ℂ),
      AnalyticOnNhd ℂ
        (fun z : ℂ => P (autCLM b σ * NormedSpace.exp (adOpCLM b (z₁ + z • z₂)))) Set.univ)
    {γ : ℝ → (L ≃ₗ⁅ℂ⁆ L)}
    (hcont : Continuous fun t : ℝ => LinearMap.toMatrix b b (γ t).toLinearEquiv.toLinearMap) :
    LocallyZeroAt b P (γ 0) ↔ LocallyZeroAt b P (γ 1) := by
  have hγ : Continuous fun t : ℝ => autCLM b (γ t) := continuous_autCLM_of_toMatrix b hcont
  let S : Set ℝ := {t : ℝ | LocallyZeroAt b P (γ t)}
  have hchart_open : ∀ (σ : L ≃ₗ⁅ℂ⁆ L) {δ : ℝ}, 0 < δ →
      ∃ η > (0 : ℝ), ∀ τ : L ≃ₗ⁅ℂ⁆ L, ‖autCLM b (τ.trans σ.symm) - 1‖ < η →
        ∃ z : ι → ℂ, ‖z‖ < δ ∧ τ = (autExp b (b.equivFun.symm z)).trans σ := by
    intro σ δ hδ
    obtain ⟨ε, hε, hnear⟩ := exists_autExp_of_near_one b
    let C := ‖adOpLeftInv b‖ + 1
    have hC : 0 < C := by positivity
    let η := min ε (δ / (2 * C))
    have hη : 0 < η := lt_min hε (by positivity)
    refine ⟨η, hη, fun τ hτ => ?_⟩
    obtain ⟨z, hzeq, hznorm⟩ := hnear (τ.trans σ.symm) (hτ.trans_le (min_le_left _ _))
    refine ⟨z, ?_, ?_⟩
    · have h2 : ‖autCLM b (τ.trans σ.symm) - 1‖ < δ / (2 * C) := hτ.trans_le (min_le_right _ _)
      have h3 : ‖adOpLeftInv b‖ ≤ C := by dsimp [C]; linarith
      calc
        ‖z‖ ≤ ‖adOpLeftInv b‖ * (2 * ‖autCLM b (τ.trans σ.symm) - 1‖) := hznorm
        _ ≤ C * (2 * ‖autCLM b (τ.trans σ.symm) - 1‖) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        _ < C * (2 * (δ / (2 * C))) := by nlinarith
        _ = δ := by field_simp [hC.ne']
    · calc
        τ = (τ.trans σ.symm).trans σ := by ext w; simp
        _ = (autExp b (b.equivFun.symm z)).trans σ := by rw [hzeq]
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    obtain ⟨δ, hδ, hzero⟩ := ht₀
    obtain ⟨η, hη, hchart⟩ := hchart_open (γ t₀) hδ
    have hcont_rel : Continuous (fun t : ℝ => autCLM b ((γ t).trans (γ t₀).symm) - 1) := by
      have heq : (fun t : ℝ => autCLM b ((γ t).trans (γ t₀).symm) - 1) =
          fun t => autCLM b (γ t₀).symm * autCLM b (γ t) - 1 := by
        ext t; rw [autCLM_trans]
      rw [heq]
      exact (continuous_const.mul hγ).sub continuous_const
    have hrel0 : autCLM b ((γ t₀).trans (γ t₀).symm) - 1 = 0 := by
      rw [autCLM_trans, autCLM_symm_mul, sub_self]
    have hnhds : {t : ℝ | ‖autCLM b ((γ t).trans (γ t₀).symm) - 1‖ < η / 2} ∈ 𝓝 t₀ := by
      have hpre := hcont_rel.continuousAt.preimage_mem_nhds
        (show Metric.ball (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) (η / 2) ∈
            𝓝 (autCLM b ((γ t₀).trans (γ t₀).symm) - 1) by
          rw [hrel0]; exact Metric.ball_mem_nhds 0 (by linarith))
      exact Filter.mem_of_superset hpre fun t ht => by
        simpa [Metric.mem_ball, dist_zero_right] using ht
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ρ, hρ, hρsub⟩ := hnhds
    refine ⟨ρ, hρ, fun t ht => ?_⟩
    have ht_lt : ‖autCLM b ((γ t).trans (γ t₀).symm) - 1‖ < η / 2 := hρsub ht
    have hcont_z : Continuous (fun z : ι → ℂ =>
        autCLM b (((autExp b (b.equivFun.symm z)).trans (γ t)).trans (γ t₀).symm) - 1) := by
      let : NormedAlgebra ℚ ((ι → ℂ) →L[ℂ] (ι → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
      have heq : (fun z : ι → ℂ =>
          autCLM b (((autExp b (b.equivFun.symm z)).trans (γ t)).trans (γ t₀).symm) - 1) =
          fun z => (autCLM b (γ t₀).symm * autCLM b (γ t)) * NormedSpace.exp (adOpCLM b z) - 1 := by
        ext z; simp [autCLM_trans, autCLM_autExp, adOpCLM_apply, mul_assoc]
      rw [heq]
      exact (continuous_const.mul (NormedSpace.exp_continuous.comp (adOpCLM b).continuous)).sub
        continuous_const
    have hz0 : ‖autCLM b (((autExp b (b.equivFun.symm 0)).trans (γ t)).trans (γ t₀).symm) - 1‖ < η := by
      have : ((autExp b (b.equivFun.symm 0)).trans (γ t)).trans (γ t₀).symm = (γ t).trans (γ t₀).symm := by
        ext w; simp [autExp_zero]
      rw [this]; linarith
    have hnhdsz : {z : ι → ℂ |
        ‖autCLM b (((autExp b (b.equivFun.symm z)).trans (γ t)).trans (γ t₀).symm) - 1‖ < η} ∈ 𝓝 (0 : ι → ℂ) := by
      have hopen : IsOpen {T : (ι → ℂ) →L[ℂ] (ι → ℂ) | ‖T‖ < η} := isOpen_lt continuous_norm continuous_const
      exact hcont_z.continuousAt.preimage_mem_nhds (hopen.mem_nhds hz0)
    rw [Metric.mem_nhds_iff] at hnhdsz
    obtain ⟨δ', hδ', hδ'sub⟩ := hnhdsz
    refine ⟨δ', hδ', fun z hz => ?_⟩
    have hzin := hδ'sub (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    obtain ⟨w, hwnorm, hweq⟩ := hchart ((autExp b (b.equivFun.symm z)).trans (γ t)) hzin
    have hmat_eq : autCLM b (γ t) * NormedSpace.exp (adOpCLM b z) =
        autCLM b (γ t₀) * NormedSpace.exp (adOpCLM b w) := by
      have := congr_arg (autCLM b) hweq
      simpa [autCLM_trans, autCLM_autExp, adOpCLM_apply] using this
    rw [hmat_eq]
    exact hzero w hwnorm
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro t₀ ht₀
    obtain ⟨η, hη, hchart⟩ := hchart_open (γ t₀) (by norm_num : (0 : ℝ) < 1)
    have hcont_rel : Continuous (fun t : ℝ => autCLM b ((γ t).trans (γ t₀).symm) - 1) := by
      have heq : (fun t : ℝ => autCLM b ((γ t).trans (γ t₀).symm) - 1) =
          fun t => autCLM b (γ t₀).symm * autCLM b (γ t) - 1 := by
        ext t; rw [autCLM_trans]
      rw [heq]
      exact (continuous_const.mul hγ).sub continuous_const
    have hrel0 : autCLM b ((γ t₀).trans (γ t₀).symm) - 1 = 0 := by
      rw [autCLM_trans, autCLM_symm_mul, sub_self]
    have hnhds : {t : ℝ | ‖autCLM b ((γ t).trans (γ t₀).symm) - 1‖ < η} ∈ 𝓝 t₀ := by
      have hpre := hcont_rel.continuousAt.preimage_mem_nhds
        (show Metric.ball (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) η ∈
            𝓝 (autCLM b ((γ t₀).trans (γ t₀).symm) - 1) by
          rw [hrel0]; exact Metric.ball_mem_nhds 0 hη)
      exact Filter.mem_of_superset hpre fun t ht => by
        simpa [Metric.mem_ball, dist_zero_right] using ht
    rw [mem_closure_iff_nhds] at ht₀
    obtain ⟨t₁, ht₁_nhds, ht₁_S⟩ := ht₀ _ hnhds
    obtain ⟨z₁, _, hz₁_eq⟩ := hchart (γ t₁) ht₁_nhds
    obtain ⟨δ₁, hδ₁, hzero₁⟩ := ht₁_S
    obtain ⟨η₁, hη₁, hchart₁⟩ := hchart_open (γ t₁) hδ₁
    have hcont_z : Continuous (fun z : ι → ℂ =>
        autCLM b (((autExp b (b.equivFun.symm z)).trans (γ t₀)).trans (γ t₁).symm) - 1) := by
      let : NormedAlgebra ℚ ((ι → ℂ) →L[ℂ] (ι → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
      have heq : (fun z : ι → ℂ =>
          autCLM b (((autExp b (b.equivFun.symm z)).trans (γ t₀)).trans (γ t₁).symm) - 1) =
          fun z => (autCLM b (γ t₁).symm * autCLM b (γ t₀)) * NormedSpace.exp (adOpCLM b z) - 1 := by
        ext z; simp [autCLM_trans, autCLM_autExp, adOpCLM_apply, mul_assoc]
      rw [heq]
      exact (continuous_const.mul (NormedSpace.exp_continuous.comp (adOpCLM b).continuous)).sub
        continuous_const
    have hAtz1 : autCLM b (((autExp b (b.equivFun.symm z₁)).trans (γ t₀)).trans (γ t₁).symm) - 1 = 0 := by
      rw [← hz₁_eq, autCLM_trans, autCLM_symm_mul, sub_self]
    have hnhdsz1 : {z : ι → ℂ |
        ‖autCLM b (((autExp b (b.equivFun.symm z)).trans (γ t₀)).trans (γ t₁).symm) - 1‖ < η₁} ∈ 𝓝 z₁ := by
      have hopen : IsOpen {T : (ι → ℂ) →L[ℂ] (ι → ℂ) | ‖T‖ < η₁} := isOpen_lt continuous_norm continuous_const
      exact hcont_z.continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (show ‖autCLM b (((autExp b (b.equivFun.symm z₁)).trans (γ t₀)).trans (γ t₁).symm) - 1‖ < η₁ by
          rw [hAtz1, norm_zero]; exact hη₁))
    rw [Metric.mem_nhds_iff] at hnhdsz1
    obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := hnhdsz1
    refine ⟨1, by norm_num, fun z _ => ?_⟩
    let g : ℂ → ℂ := fun w =>
      P (autCLM b (γ t₀) * NormedSpace.exp (adOpCLM b (z₁ + w • (z - z₁))))
    have hg_an : AnalyticOnNhd ℂ g Set.univ := hP (γ t₀) z₁ (z - z₁)
    have hg_ev : g =ᶠ[𝓝 (0 : ℂ)] 0 := by
      have hcont_line : Continuous (fun w : ℂ => z₁ + w • (z - z₁)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : (fun w : ℂ => z₁ + w • (z - z₁)) ⁻¹' Metric.ball z₁ ρ₁ ∈ 𝓝 (0 : ℂ) := by
        apply hcont_line.continuousAt.preimage_mem_nhds
        simpa using Metric.ball_mem_nhds z₁ hρ₁
      filter_upwards [hmem] with w hw
      have hw' := hρ₁sub hw
      obtain ⟨v, hvnorm, hveq⟩ := hchart₁ ((autExp b (b.equivFun.symm (z₁ + w • (z - z₁)))).trans (γ t₀)) hw'
      have hmat_eq : autCLM b (γ t₀) * NormedSpace.exp (adOpCLM b (z₁ + w • (z - z₁))) =
          autCLM b (γ t₁) * NormedSpace.exp (adOpCLM b v) := by
        have := congr_arg (autCLM b) hveq
        simpa [autCLM_trans, autCLM_autExp, adOpCLM_apply] using this
      dsimp [g]
      rw [hmat_eq]
      exact hzero₁ v hvnorm
    have hg_zero : g 1 = 0 :=
      hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ 0) hg_ev (Set.mem_univ 1)
    simpa [g] using hg_zero
  rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with hEmpty | hUniv
  · have h0 : (0 : ℝ) ∉ S := by rw [hEmpty]; simp
    have h1 : (1 : ℝ) ∉ S := by rw [hEmpty]; simp
    exact iff_of_false h0 h1
  · have h0 : (0 : ℝ) ∈ S := by rw [hUniv]; trivial
    have h1 : (1 : ℝ) ∈ S := by rw [hUniv]; trivial
    exact iff_of_true h0 h1

end CoordSetup


/-! Section 5: Regular Cartan element and rank lower bound on `charpolyShiftCoeff` -/

section CartanRank

variable {L ι : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] [Fintype ι] [DecidableEq ι]

abbrev autEnd (φ : L ≃ₗ⁅ℂ⁆ L) : Module.End ℂ L := φ.toLinearEquiv.toLinearMap

lemma exp_adOp_apply_of_eigen (b : Module.Basis ι ℂ L) {y x : L} {c : ℂ} (h : ⁅y, x⁆ = c • x) :
    autExp b y x = Complex.exp c • x := by
  have hpow : ∀ n : ℕ, ((adOp b y) ^ n) (b.equivFun x) = c ^ n • b.equivFun x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ]
      change adOp b y (((adOp b y) ^ n) (b.equivFun x)) = _
      rw [ih, map_smul, adOp_apply, LinearEquiv.symm_apply_apply, h, map_smul, smul_smul, mul_comm]
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((adOp b y) ^ n))
      (NormedSpace.exp (adOp b y)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (adOp b y)
  have hmul : NormedSpace.exp (adOp b y) (b.equivFun x) = Complex.exp c • b.equivFun x := by
    let ev := ContinuousLinearMap.apply ℂ (ι → ℂ) (b.equivFun x)
    have h1 : ev (NormedSpace.exp (adOp b y)) =
        ∑' n : ℕ, ev (((n.factorial : ℂ)⁻¹) • ((adOp b y) ^ n)) :=
      (hsum.map ev.toAddMonoidHom ev.continuous).tsum_eq.symm
    change ev (NormedSpace.exp (adOp b y)) = _
    rw [h1]
    have h2 : (fun n : ℕ => ev (((n.factorial : ℂ)⁻¹) • ((adOp b y) ^ n))) =
        fun n => (((n.factorial : ℂ)⁻¹) * c ^ n) • b.equivFun x := by
      funext n
      change (((n.factorial : ℂ)⁻¹) • ((adOp b y) ^ n)) (b.equivFun x) = _
      simp only [ContinuousLinearMap.smul_apply, hpow n, smul_smul]
    rw [h2]
    have hsc : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * c ^ n) (Complex.exp c) := by
      rw [Complex.exp_eq_exp_ℂ]
      simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c
    let sm : ℂ →L[ℂ] (ι → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (b.equivFun x)
    exact (hsc.map sm.toAddMonoidHom sm.continuous).tsum_eq
  apply b.equivFun.injective
  have h1 : b.equivFun (autExp b y x) = autCLM b (autExp b y) (b.equivFun x) := by
    simp [autCLM_apply]
  rw [h1, autCLM_autExp, hmul, map_smul]

/-- Over an infinite field `ℂ`, a finite family of proper subspaces cannot cover the whole space. -/
lemma exists_notMem_finset_submodules {V α : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset α) (U : α → Submodule ℂ V) (hU : ∀ a ∈ s, U a ≠ ⊤) :
    ∃ v : V, ∀ a ∈ s, v ∉ U a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih (fun b hb => hU b (Finset.mem_insert_of_mem hb))
    by_cases hva : v ∉ U a
    · exact ⟨v, fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hva
        · exact hv b hbs⟩
    · push Not at hva
      have hne : U a ≠ ⊤ := hU a (Finset.mem_insert_self a s)
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ U a := by
        by_contra hall
        push Not at hall
        exact hne (eq_top_iff.mpr fun x _ => hall x)
      have hsub_fin : ∀ b ∈ s, ({c : ℂ | v + c • w ∈ U b}).Subsingleton := by
        intro b hb c₁ hc₁ c₂ hc₂
        by_contra hne_c
        have hdiff : (c₁ - c₂) • w ∈ U b := by
          have := (U b).sub_mem hc₁ hc₂
          simpa [sub_smul] using this
        have hw_mem : w ∈ U b := by
          have hnz : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne_c
          simpa [hnz] using (U b).smul_mem (c₁ - c₂)⁻¹ hdiff
        have hv_mem : v ∈ U b := by
          have := (U b).sub_mem hc₁ ((U b).smul_mem c₁ hw_mem)
          simpa using this
        exact hv b hb hv_mem
      have hfin_bad : (({0} : Set ℂ) ∪ ⋃ b ∈ s, {c : ℂ | v + c • w ∈ U b}).Finite := by
        refine (Set.finite_singleton 0).union ?_
        exact s.finite_toSet.biUnion fun b hb => (hsub_fin b hb).finite
      obtain ⟨c, hc⟩ := (Set.infinite_univ.diff hfin_bad).nonempty
      have hc0 : c ≠ 0 := fun h0 => hc.2 (Or.inl (by simpa using h0))
      refine ⟨v + c • w, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with hba | hbs
      · subst hba
        intro hmem
        have hcw : c • w ∈ U b := by
          have := (U b).sub_mem hmem hva
          simpa using this
        exact hw (by simpa [hc0] using (U b).smul_mem c⁻¹ hcw)
      · intro hmem
        exact hc.2 (Or.inr (Set.mem_biUnion hbs hmem))

lemma exists_regular_cartan_elem (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ h₀ : H, ∀ α : LieModule.Weight ℂ H L, α.IsNonZero →
      Complex.exp (α h₀) ≠ 1 := by
  classical
  let s : Finset (LieModule.Weight ℂ H L) :=
    Finset.univ.filter fun α => α.IsNonZero
  have hker : ∀ α ∈ s, LinearMap.ker α.toLinear ≠ ⊤ := by
    intro α hα htop
    have hnz : α.IsNonZero := (Finset.mem_filter.mp hα).2
    apply hnz
    ext x
    have hx : x ∈ LinearMap.ker α.toLinear := by rw [htop]; trivial
    simpa using hx
  obtain ⟨h₁, hh₁⟩ := exists_notMem_finset_submodules s (fun α => LinearMap.ker α.toLinear) hker
  let M : ℝ := 1 + ∑ α ∈ s, ‖α h₁‖
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ α ∈ s, ‖α h₁‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let h₀ : H := ((M⁻¹ : ℝ) : ℂ) • h₁
  refine ⟨h₀, fun α hα => ?_⟩
  have hαs : α ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
  have hα1 : α h₁ ≠ 0 := fun h0 => hh₁ α hαs (by simpa [LinearMap.mem_ker] using h0)
  have hval : α h₀ = ((M⁻¹ : ℝ) : ℂ) * α h₁ := by
    change (LieModule.Weight.toLinear ℂ H L α) (((M⁻¹ : ℝ) : ℂ) • h₁) = _
    rw [map_smul, smul_eq_mul]; rfl
  have hnz : α h₀ ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hM_pos.ne')) hα1
  have hnorm : ‖α h₀‖ < 1 := by
    rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    have hle : ‖α h₁‖ ≤ ∑ β ∈ s, ‖β h₁‖ :=
      Finset.single_le_sum (f := fun β : LieModule.Weight ℂ H L => ‖β h₁‖)
        (fun _ _ => norm_nonneg _) hαs
    rw [inv_mul_lt_iff₀ hM_pos, mul_one]
    linarith
  intro hexp1
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨n, hn⟩ := hexp1
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at hn; exact hnz hn
  · have hnorm_ge : (2 * Real.pi : ℝ) ≤ ‖α h₀‖ := by
      rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hpi
      linarith
    linarith [Real.pi_gt_three]

lemma squarefree_prod_X_sub_C (s : Finset ℂ) :
    Squarefree (∏ μ ∈ s, (Polynomial.X - Polynomial.C μ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a) (∏ μ ∈ s, (Polynomial.X - Polynomial.C μ)) :=
      IsCoprime.prod_right fun μ hμ =>
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (fun h => ha (by rwa [h]))).isUnit
    have hsq_a : Squarefree (Polynomial.X - Polynomial.C a) := by
      intro q hq
      by_cases hq0 : q = 0
      · subst hq0; simp at hq; exact absurd hq (Polynomial.X_sub_C_ne_zero a)
      · have hle := Polynomial.natDegree_le_of_dvd hq (Polynomial.X_sub_C_ne_zero a)
        rw [Polynomial.natDegree_mul hq0 hq0, Polynomial.natDegree_X_sub_C] at hle
        have hdeg0 : q.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        have hc0 : q.coeff 0 ≠ 0 := by
          intro hc; apply hq0; rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hsq_a, ih⟩

lemma isSemisimple_of_iSup_eigenspace_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V}
    (h : ⨆ μ : ℂ, f.eigenspace μ = ⊤) : f.IsSemisimple := by
  classical
  let s : Finset ℂ := f.charpoly.roots.toFinset
  let p : Polynomial ℂ := ∏ μ ∈ s, (Polynomial.X - Polynomial.C μ)
  have hsq : Squarefree p := squarefree_prod_X_sub_C s
  have haeval : Polynomial.aeval f p = 0 := by
    apply LinearMap.ext; intro v
    have hv : v ∈ ⨆ μ : ℂ, f.eigenspace μ := by rw [h]; trivial
    induction hv using Submodule.iSup_induction' with
    | mem μ x hx =>
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hμ_eig : f.HasEigenvalue μ := by
          rw [Module.End.hasEigenvalue_iff]
          intro hbot; rw [hbot, Submodule.mem_bot] at hx; exact hx0 hx
        have hμs : μ ∈ s := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero]
          exact (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mp hμ_eig
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun ν => Polynomial.X - Polynomial.C ν) hμs
        have hpq : p = (Polynomial.X - Polynomial.C μ) * q := hq
        have hfx : f x = μ • x := Module.End.mem_eigenspace_iff.mp hx
        rw [hpq, mul_comm, map_mul, Module.End.mul_apply, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, hfx, sub_self,
          map_zero]
        rfl
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [map_add, h1, h2]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq haeval

lemma charpolyShiftCoeff_eq_zero_iff_lt_finrank (b : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L) (r : ℕ) :
    (∀ k < r, charpolyShiftCoeff k (autCLM b φ) = 0) ↔
      r ≤ Module.finrank ℂ ((autEnd φ).maxGenEigenspace 1) := by
  have hfin : Module.finrank ℂ ((autEnd φ).maxGenEigenspace 1) =
      (LinearMap.charpoly (φ.toLinearEquiv.toLinearMap - LinearMap.id)).natTrailingDegree := by
    have h1 := LinearMap.finrank_maxGenEigenspace_zero_eq (autEnd φ - LinearMap.id)
    have h2 : Module.End.maxGenEigenspace (autEnd φ - LinearMap.id) 0 =
        (autEnd φ).maxGenEigenspace 1 := by
      change (autEnd φ - 1).maxGenEigenspace 0 = (autEnd φ).maxGenEigenspace 1
      simpa only [one_smul] using ((autEnd φ).maxGenEigenspace_eq_maxGenEigenspace_zero 1).symm
    rw [← h2, h1]
  simp_rw [charpolyShiftCoeff_autCLM, hfin]
  have hne : LinearMap.charpoly (φ.toLinearEquiv.toLinearMap - LinearMap.id) ≠ 0 :=
    (LinearMap.charpoly_monic _).ne_zero
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hne) (h _ hlt)
  · intro hle k hk
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hk hle)

lemma charpolyShiftCoeff_rank_bounds (b : Module.Basis ι ℂ L)
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    (∀ φ : L ≃ₗ⁅ℂ⁆ L, OMA.S_mo_320540.IsInIdentityComponent b φ →
      ∀ k < Module.finrank ℂ H, charpolyShiftCoeff k (autCLM b φ) = 0) ∧
    (∀ φ : L ≃ₗ⁅ℂ⁆ L, OMA.S_mo_320540.IsInIdentityComponent b φ →
      ¬ LocallyZeroAt b (charpolyShiftCoeff (Module.finrank ℂ H)) φ) := by
  let r := Module.finrank ℂ H
  obtain ⟨h₀, hh₀⟩ := exists_regular_cartan_elem H
  let t₀ : L ≃ₗ⁅ℂ⁆ L := autExp b (h₀ : L)
  have ht₀_root : ∀ (α : LieModule.Weight ℂ H L) (x : L),
      x ∈ LieAlgebra.rootSpace H α → t₀ x = Complex.exp (α h₀) • x := by
    intro α x hx
    exact exp_adOp_apply_of_eigen b (LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hx h₀)
  have ht₀_ss : Module.End.IsSemisimple t₀.toLinearEquiv.toLinearMap := by
    apply isSemisimple_of_iSup_eigenspace_eq_top
    rw [eq_top_iff]
    rintro v -
    have hv' : v ∈ ⨆ α : H → ℂ, (LieAlgebra.rootSpace H α : Submodule ℂ L) := by
      rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top ℂ H L)]
      trivial
    induction hv' using Submodule.iSup_induction' with
    | mem α x hx =>
      by_cases hbot : LieAlgebra.rootSpace H α = ⊥
      · rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hx
        simp [hx]
      · exact Submodule.mem_iSup_of_mem (Complex.exp (α h₀))
          (Module.End.mem_eigenspace_iff.mpr (ht₀_root ⟨α, hbot⟩ x hx))
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  have ht₀_eig1 : (autEnd t₀).eigenspace 1 = (H : Submodule ℂ L) := by
    apply le_antisymm
    · intro v hv
      have htv : t₀ v = v := by simpa [Module.End.mem_eigenspace_iff] using hv
      have hcompl : IsCompl (H : Submodule ℂ L)
          (⨆ (α : H → ℂ) (_ : α ≠ 0), (LieAlgebra.rootSpace H α : Submodule ℂ L)) := by
        have hind := LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace ℂ H L)
        have htop := LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top ℂ H L)
        have h0 : (LieAlgebra.rootSpace H (0 : H → ℂ) : Submodule ℂ L) = (H : Submodule ℂ L) := by
          rw [LieAlgebra.rootSpace_zero_eq ℂ L H]; rfl
        rw [← h0]
        refine ⟨hind.disjoint_biSup (x := (0 : H → ℂ)) (y := {α | α ≠ 0}) (by simp), ?_⟩
        rw [codisjoint_iff, eq_top_iff, ← htop]
        exact iSup_le fun α => by
          by_cases hα0 : α = 0
          · subst hα0; exact le_sup_left
          · exact le_sup_of_le_right (le_biSup (fun β => (LieAlgebra.rootSpace H β : Submodule ℂ L)) hα0)
      have hv_split : v ∈ (H : Submodule ℂ L) ⊔
          (⨆ (α : H → ℂ) (_ : α ≠ 0), (LieAlgebra.rootSpace H α : Submodule ℂ L)) := by
        rw [hcompl.codisjoint.eq_top]; trivial
      obtain ⟨h_part, hh_part, m_part, hm_part, rfl⟩ := Submodule.mem_sup.mp hv_split
      have h_fix : t₀ h_part = h_part := by
        have hh0' : h_part ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
          rwa [LieAlgebra.rootSpace_zero_eq ℂ L H]
        simpa using exp_adOp_apply_of_eigen b (y := (h₀ : L)) (x := h_part) (c := 0)
          (by simpa using LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hh0' h₀)
      have hm_fix : t₀ m_part = m_part := by
        rw [map_add, h_fix] at htv
        exact add_left_cancel htv
      suffices m_part = 0 by simpa [this] using hh_part
      have hsub_all : ∀ w ∈ (⨆ (α : H → ℂ) (_ : α ≠ 0), (LieAlgebra.rootSpace H α : Submodule ℂ L)),
          w ∈ ⨆ (μ : ℂ) (_ : μ ≠ 1), (autEnd t₀).eigenspace μ := by
        intro w hw
        induction hw using Submodule.iSup_induction' with
        | mem α x hx =>
          induction hx using Submodule.iSup_induction' with
          | mem hα0 y hy =>
            by_cases hbot : LieAlgebra.rootSpace H α = ⊥
            · rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hy
              simp [hy]
            · let w' : LieModule.Weight ℂ H L := ⟨α, hbot⟩
              have hne1 : Complex.exp (w' h₀) ≠ 1 := hh₀ w' hα0
              exact Submodule.mem_iSup_of_mem (Complex.exp (w' h₀))
                (Submodule.mem_iSup_of_mem hne1
                  (Module.End.mem_eigenspace_iff.mpr (ht₀_root w' y hy)))
          | zero => exact Submodule.zero_mem _
          | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
      have hsub : m_part ∈ ⨆ (μ : ℂ) (_ : μ ≠ 1), (autEnd t₀).eigenspace μ := hsub_all m_part hm_part
      have hdisj := (autEnd t₀).eigenspaces_iSupIndep.disjoint_biSup
        (x := (1 : ℂ)) (y := {μ : ℂ | μ ≠ 1}) (by simp)
      have hm1 : m_part ∈ (autEnd t₀).eigenspace 1 :=
        Module.End.mem_eigenspace_iff.mpr (by simpa using hm_fix)
      exact Submodule.disjoint_def.mp hdisj m_part hm1 hsub
    · intro x hx
      rw [Module.End.mem_eigenspace_iff, one_smul]
      have hx0 : x ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
        rwa [LieAlgebra.rootSpace_zero_eq ℂ L H]
      simpa using exp_adOp_apply_of_eigen b (y := (h₀ : L)) (x := x) (c := 0)
        (by simpa using LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hx0 h₀)
  have ht₀_max1 : (autEnd t₀).maxGenEigenspace 1 = (H : Submodule ℂ L) := by
    rw [ht₀_ss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, ht₀_eig1]
  have ht₀_cr_ne : charpolyShiftCoeff r (autCLM b t₀) ≠ 0 := by
    rw [charpolyShiftCoeff_autCLM]
    have hdeg : (LinearMap.charpoly (t₀.toLinearEquiv.toLinearMap - LinearMap.id)).natTrailingDegree = r := by
      have h1 := LinearMap.finrank_maxGenEigenspace_zero_eq (autEnd t₀ - LinearMap.id)
      have h2 : Module.End.maxGenEigenspace (autEnd t₀ - LinearMap.id) 0 =
          (autEnd t₀).maxGenEigenspace 1 := by
        change (autEnd t₀ - 1).maxGenEigenspace 0 = (autEnd t₀).maxGenEigenspace 1
        simpa only [one_smul] using ((autEnd t₀).maxGenEigenspace_eq_maxGenEigenspace_zero 1).symm
      rw [← h1, h2, ht₀_max1]
      rfl
    rw [← hdeg]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero
  have ht₀_not_loc : ¬ LocallyZeroAt b (charpolyShiftCoeff r) t₀ := by
    intro ⟨δ, hδ, hz⟩
    have h0 := hz 0 (by simpa using hδ)
    simp only [map_zero, NormedSpace.exp_zero, mul_one] at h0
    exact ht₀_cr_ne h0
  have ht₀_loc_lt : ∀ k < r, LocallyZeroAt b (charpolyShiftCoeff k) t₀ := by
    obtain ⟨δ, hδ, hchart⟩ := semisimple_conjugation_chart b t₀ ht₀_ss
    intro k hk
    refine ⟨δ, hδ, fun z hz => ?_⟩
    obtain ⟨X, Y, hYfix, hconj⟩ := hchart z hz
    have hY_H : Y ∈ H := by
      have hY1 : Y ∈ (autEnd t₀).eigenspace 1 :=
        Module.End.mem_eigenspace_iff.mpr (by simpa using hYfix)
      rwa [ht₀_eig1] at hY1
    let φY : L ≃ₗ⁅ℂ⁆ L := (autExp b Y).trans t₀
    have hφY_fix : ∀ u ∈ H, φY u = u := by
      intro u hu
      have hYu : ⁅Y, u⁆ = 0 := by
        have := trivial_lie_zero H H ⟨Y, hY_H⟩ ⟨u, hu⟩
        simpa [Subtype.ext_iff] using this
      have h1 : autExp b Y u = u := by
        simpa using exp_adOp_apply_of_eigen b (y := Y) (x := u) (c := 0) (by simpa using hYu)
      have h2 : t₀ u = u := by
        have hu1 : u ∈ (autEnd t₀).eigenspace 1 := by
          rw [ht₀_eig1]; exact hu
        simpa [Module.End.mem_eigenspace_iff] using hu1
      change t₀ (autExp b Y u) = u
      rw [h1, h2]
    have hle : (H : Submodule ℂ L) ≤ (autEnd φY).maxGenEigenspace 1 := by
      intro u hu
      exact Module.End.eigenspace_le_maxGenEigenspace
        ((Module.End.mem_eigenspace_iff (f := autEnd φY)).mpr (by rw [one_smul]; exact hφY_fix u hu))
    have hφY_zero : charpolyShiftCoeff k (autCLM b φY) = 0 :=
      (charpolyShiftCoeff_eq_zero_iff_lt_finrank b φY r).mpr (Submodule.finrank_mono hle) k hk
    let Q : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := b.equivFun.symm.trans ((autExp b X).toLinearEquiv.trans b.equivFun)
    have hconj_clm : autCLM b t₀ * NormedSpace.exp (adOpCLM b z) =
        (Q.toLinearMap.comp ((autCLM b φY).toLinearMap.comp Q.symm.toLinearMap)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext; intro v
      have h1 := DFunLike.congr_fun hconj (b.equivFun.symm v)
      rw [autExp_neg] at h1
      have h2 : (autCLM b t₀ * NormedSpace.exp (adOpCLM b z)) v =
          b.equivFun (((autExp b (b.equivFun.symm z)).trans t₀) (b.equivFun.symm v)) := by
        change (autCLM b t₀ * NormedSpace.exp (adOp b (b.equivFun.symm z))) v = _
        rw [← autCLM_autExp, ← autCLM_trans]; rfl
      rw [h2, h1]
      simp only [φY, Q, ContinuousLinearMap.coe_coe, autCLM_apply, LinearEquiv.trans_apply,
        LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearMap.coe_toContinuousLinearMap',
        LinearMap.comp_apply, LinearEquiv.coe_coe, LieEquiv.trans_apply,
        LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      rfl
    rw [hconj_clm, charpolyShiftCoeff_conj, hφY_zero]
  let γ₀ : ℝ → (L ≃ₗ⁅ℂ⁆ L) := fun s => autExp b ((s : ℂ) • (h₀ : L))
  have hγ₀_cont : Continuous fun s : ℝ =>
      LinearMap.toMatrix b b (γ₀ s).toLinearEquiv.toLinearMap := by
    let : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
    let : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    let : NormedSpace ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedSpace
    let : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
    let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    have heq : (fun s : ℝ => LinearMap.toMatrix b b (γ₀ s).toLinearEquiv.toLinearMap) =
        fun s : ℝ => NormedSpace.exp ((s : ℂ) • LinearMap.toMatrix b b (LieAlgebra.ad ℂ L (h₀ : L))) := by
      funext s
      change LinearMap.toMatrix b b
        (Matrix.toLin b b (NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L ((s : ℂ) • (h₀ : L)))))) = _
      rw [LinearMap.toMatrix_toLin, map_smul, map_smul]
    rw [heq]
    exact NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  have hγ₀_0 : γ₀ 0 = .refl := by simp [γ₀, autExp_zero]
  have hγ₀_1 : γ₀ 1 = t₀ := by simp [γ₀, t₀]
  have hrefl_lt : ∀ k < r, LocallyZeroAt b (charpolyShiftCoeff k) .refl := by
    intro k hk
    have hiff := locallyZeroAt_of_path b (charpolyShiftCoeff k)
      (analyticOnNhd_charpolyShiftCoeff b k) hγ₀_cont
    rw [hγ₀_0, hγ₀_1] at hiff
    exact hiff.mpr (ht₀_loc_lt k hk)
  have hrefl_r : ¬ LocallyZeroAt b (charpolyShiftCoeff r) .refl := by
    have hiff := locallyZeroAt_of_path b (charpolyShiftCoeff r)
      (analyticOnNhd_charpolyShiftCoeff b r) hγ₀_cont
    rw [hγ₀_0, hγ₀_1] at hiff
    exact mt hiff.mp ht₀_not_loc
  constructor
  · intro φ hφ k hk
    obtain ⟨γ, hcont, h0, h1⟩ := hφ
    have hiff := locallyZeroAt_of_path b (charpolyShiftCoeff k)
      (analyticOnNhd_charpolyShiftCoeff b k) hcont
    rw [h0, h1] at hiff
    obtain ⟨δ, hδ, hz⟩ := hiff.mp (hrefl_lt k hk)
    simpa [map_zero, NormedSpace.exp_zero, mul_one] using hz 0 (by simpa using hδ)
  · intro φ hφ
    obtain ⟨γ, hcont, h0, h1⟩ := hφ
    have hiff := locallyZeroAt_of_path b (charpolyShiftCoeff r)
      (analyticOnNhd_charpolyShiftCoeff b r) hcont
    rw [h0, h1] at hiff
    exact mt hiff.mpr hrefl_r

end CartanRank

/-! Section 6: From `φ` to a Cartan subalgebra fixed pointwise by `ψ` -/

section CartanFixed

variable {L ι : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] [Fintype ι] [DecidableEq ι]

lemma lie_mem_genEigenspace_mul (φ : L ≃ₗ⁅ℂ⁆ L) (μ ν : ℂ) :
    ∀ k : ℕ, ∀ m n : ℕ, m + n = k → ∀ x y : L,
      x ∈ (autEnd φ).genEigenspace μ m →
      y ∈ (autEnd φ).genEigenspace ν n →
      ⁅x, y⁆ ∈ (autEnd φ).genEigenspace (μ * ν) k := by
  intro k
  induction k with
  | zero =>
    intro m n hmn x y hx hy
    have hm : m = 0 := by omega
    subst hm
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx
    simp only [pow_zero, Module.End.one_apply] at hx
    rw [hx, zero_lie]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro m n hmn x y hx hy
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx hy ⊢
    let F : Module.End ℂ L := φ.toLinearEquiv.toLinearMap
    change ((F - algebraMap ℂ (Module.End ℂ L) (μ * ν)) ^ (k + 1)) ⁅x, y⁆ = 0
    have hstep : (F - algebraMap ℂ (Module.End ℂ L) (μ * ν)) ⁅x, y⁆ =
        ⁅(F - algebraMap ℂ (Module.End ℂ L) μ) x, F y⁆ +
          μ • ⁅x, (F - algebraMap ℂ (Module.End ℂ L) ν) y⁆ := by
      change φ ⁅x, y⁆ - (μ * ν) • ⁅x, y⁆ =
        ⁅φ x - μ • x, φ y⁆ + μ • ⁅x, φ y - ν • y⁆
      rw [φ.map_lie, sub_lie, lie_sub, smul_lie, lie_smul, smul_sub, smul_smul]
      abel
    rw [pow_succ, Module.End.mul_apply, hstep, map_add, map_smul]
    have h1 : ((F - algebraMap ℂ (Module.End ℂ L) (μ * ν)) ^ k)
        ⁅(F - algebraMap ℂ (Module.End ℂ L) μ) x, F y⁆ = 0 := by
      rcases m with _ | m
      · simp only [pow_zero, Module.End.one_apply] at hx
        simp [hx]
      · have hx' : (F - algebraMap ℂ (Module.End ℂ L) μ) x ∈ F.genEigenspace μ m := by
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
          rw [pow_succ, Module.End.mul_apply] at hx
          exact hx
        have hy' : F y ∈ F.genEigenspace ν n := by
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
          have hcomm : Commute F (F - algebraMap ℂ (Module.End ℂ L) ν) :=
            Commute.sub_right (Commute.refl F) (Algebra.commute_algebraMap_right ν F)
          have hceq := LinearMap.congr_fun (hcomm.pow_right n).eq y
          change ((F - algebraMap ℂ (Module.End ℂ L) ν) ^ n) (F y) = 0
          rw [← Module.End.mul_apply, ← hceq, Module.End.mul_apply]
          have hy'0 : ((F - algebraMap ℂ (Module.End ℂ L) ν) ^ n) y = 0 := hy
          rw [hy'0, map_zero]
        have hmem := ih m n (by omega) _ _ hx' hy'
        rwa [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hmem
    have h2 : ((F - algebraMap ℂ (Module.End ℂ L) (μ * ν)) ^ k)
        ⁅x, (F - algebraMap ℂ (Module.End ℂ L) ν) y⁆ = 0 := by
      rcases n with _ | n
      · simp only [pow_zero, Module.End.one_apply] at hy
        simp [hy]
      · have hy' : (F - algebraMap ℂ (Module.End ℂ L) ν) y ∈ F.genEigenspace ν n := by
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
          rw [pow_succ, Module.End.mul_apply] at hy
          exact hy
        have hx' : x ∈ F.genEigenspace μ m := by
          rwa [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
        have hmem := ih m n (by omega) _ _ hx' hy'
        rwa [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hmem
    rw [h1, h2, smul_zero, add_zero]

lemma lie_mem_maxGenEigenspace_mul (φ : L ≃ₗ⁅ℂ⁆ L) {μ ν : ℂ} {x y : L}
    (hx : x ∈ (autEnd φ).maxGenEigenspace μ)
    (hy : y ∈ (autEnd φ).maxGenEigenspace ν) :
    ⁅x, y⁆ ∈ (autEnd φ).maxGenEigenspace (μ * ν) := by
  rw [Module.End.mem_maxGenEigenspace] at hx hy ⊢
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  exact ⟨m + n, by
    have := lie_mem_genEigenspace_mul φ μ ν (m + n) m n rfl x y
      (Module.End.mem_genEigenspace_nat.mpr (LinearMap.mem_ker.mpr hm))
      (Module.End.mem_genEigenspace_nat.mpr (LinearMap.mem_ker.mpr hn))
    exact LinearMap.mem_ker.mp (Module.End.mem_genEigenspace_nat.mp this)⟩

lemma lie_mem_maxGenEigenspace_add_ad (x : L) {μ ν : ℂ} {y z : L}
    (hy : y ∈ (LieAlgebra.ad ℂ L x).maxGenEigenspace μ)
    (hz : z ∈ (LieAlgebra.ad ℂ L x).maxGenEigenspace ν) :
    ⁅y, z⁆ ∈ (LieAlgebra.ad ℂ L x).maxGenEigenspace (μ + ν) := by
  have haux : ∀ k m n : ℕ, m + n = k → ∀ u v : L,
      u ∈ (LieAlgebra.ad ℂ L x).genEigenspace μ m →
      v ∈ (LieAlgebra.ad ℂ L x).genEigenspace ν n →
      ⁅u, v⁆ ∈ (LieAlgebra.ad ℂ L x).genEigenspace (μ + ν) k := by
    intro k
    induction k with
    | zero =>
      intro m n hmn u v hu hv
      have hm : m = 0 := by omega
      subst hm
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hu
      simp only [pow_zero, Module.End.one_apply] at hu
      rw [hu, zero_lie]; exact Submodule.zero_mem _
    | succ k ih =>
      intro m n hmn u v hu hv
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hu hv ⊢
      let A : Module.End ℂ L := LieAlgebra.ad ℂ L x
      have hstep : (A - algebraMap ℂ (Module.End ℂ L) (μ + ν)) ⁅u, v⁆ =
          ⁅(A - algebraMap ℂ (Module.End ℂ L) μ) u, v⁆ +
            ⁅u, (A - algebraMap ℂ (Module.End ℂ L) ν) v⁆ := by
        change ⁅x, ⁅u, v⁆⁆ - (μ + ν) • ⁅u, v⁆ =
          ⁅⁅x, u⁆ - μ • u, v⁆ + ⁅u, ⁅x, v⁆ - ν • v⁆
        rw [leibniz_lie, sub_lie, lie_sub, smul_lie, lie_smul, add_smul]
        abel
      change ((A - algebraMap ℂ (Module.End ℂ L) (μ + ν)) ^ (k + 1)) ⁅u, v⁆ = 0
      rw [pow_succ, Module.End.mul_apply, hstep, map_add]
      have h1 : ((A - algebraMap ℂ (Module.End ℂ L) (μ + ν)) ^ k)
          ⁅(A - algebraMap ℂ (Module.End ℂ L) μ) u, v⁆ = 0 := by
        rcases m with _ | m
        · simp only [pow_zero, Module.End.one_apply] at hu; simp [hu]
        · have hu' : (A - algebraMap ℂ (Module.End ℂ L) μ) u ∈ A.genEigenspace μ m := by
            rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
            rw [pow_succ, Module.End.mul_apply] at hu; exact hu
          have hv' : v ∈ A.genEigenspace ν n :=
            Module.End.mem_genEigenspace_nat.mpr (LinearMap.mem_ker.mpr hv)
          exact LinearMap.mem_ker.mp (Module.End.mem_genEigenspace_nat.mp (ih m n (by omega) _ _ hu' hv'))
      have h2 : ((A - algebraMap ℂ (Module.End ℂ L) (μ + ν)) ^ k)
          ⁅u, (A - algebraMap ℂ (Module.End ℂ L) ν) v⁆ = 0 := by
        rcases n with _ | n
        · simp only [pow_zero, Module.End.one_apply] at hv; simp [hv]
        · have hv' : (A - algebraMap ℂ (Module.End ℂ L) ν) v ∈ A.genEigenspace ν n := by
            rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
            rw [pow_succ, Module.End.mul_apply] at hv; exact hv
          have hu' : u ∈ A.genEigenspace μ m :=
            Module.End.mem_genEigenspace_nat.mpr (LinearMap.mem_ker.mpr hu)
          exact LinearMap.mem_ker.mp (Module.End.mem_genEigenspace_nat.mp (ih m n (by omega) _ _ hu' hv'))
      rw [h1, h2, add_zero]
  rw [Module.End.mem_maxGenEigenspace] at hy hz ⊢
  obtain ⟨m, hm⟩ := hy
  obtain ⟨n, hn⟩ := hz
  exact ⟨m + n, LinearMap.mem_ker.mp <| Module.End.mem_genEigenspace_nat.mp <|
    haux (m + n) m n rfl y z
      (Module.End.mem_genEigenspace_nat.mpr (LinearMap.mem_ker.mpr hm))
      (Module.End.mem_genEigenspace_nat.mpr (LinearMap.mem_ker.mpr hn))⟩

/-- Jordan-Chevalley semisimple part of `ad ℂ L x` is inner (`ad ℂ L x_s`), and lies in `ℂ[ad ℂ L x]`. -/
lemma exists_ad_jc_semisimple (x : L) :
    ∃ x_s : L, (LieAlgebra.ad ℂ L x_s).IsSemisimple ∧
      IsNilpotent (LieAlgebra.ad ℂ L (x - x_s)) ∧
      LieAlgebra.ad ℂ L x_s ∈ Algebra.adjoin ℂ ({LieAlgebra.ad ℂ L x} : Set (Module.End ℂ L)) := by
  obtain ⟨N, _, S, hS_adj, hN, hS, hSN⟩ := (LieAlgebra.ad ℂ L x).exists_isNilpotent_isSemisimple
  have hS_comm : Commute (LieAlgebra.ad ℂ L x) S := Algebra.commute_of_mem_adjoin_self hS_adj
  have hsub_nil : IsNilpotent (LieAlgebra.ad ℂ L x - S) := by
    rwa [eq_sub_of_add_eq hSN.symm] at hN
  have hS_on_gen : ∀ (μ : ℂ) {y : L}, y ∈ (LieAlgebra.ad ℂ L x).maxGenEigenspace μ →
      S y = μ • y := by
    intro μ y hy
    rw [Module.End.maxGenEigenspace_eq] at hy
    exact Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hy hS_comm
      hS.isFinitelySemisimple hsub_nil
  have hder : ∀ y z : L, S ⁅y, z⁆ = ⁅S y, z⁆ + ⁅y, S z⁆ := by
    intro y z
    have hy : y ∈ ⨆ μ : ℂ, (LieAlgebra.ad ℂ L x).maxGenEigenspace μ := by
      rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
    have hz : z ∈ ⨆ ν : ℂ, (LieAlgebra.ad ℂ L x).maxGenEigenspace ν := by
      rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
    induction hy using Submodule.iSup_induction' with
    | mem μ u hu =>
      induction hz using Submodule.iSup_induction' with
      | mem ν v hv =>
        have huv := lie_mem_maxGenEigenspace_add_ad x hu hv
        rw [hS_on_gen _ hu, hS_on_gen _ hv, hS_on_gen _ huv, smul_lie, lie_smul, add_smul]
      | zero => simp
      | add _ _ _ _ h1 h2 => simp only [lie_add, map_add, h1, h2]; abel
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [add_lie, map_add, h1, h2]; abel
  let d : LieDerivation ℂ L L :=
    ⟨S, fun y z => by
      change S ⁅y, z⁆ = ⁅y, S z⁆ - ⁅z, S y⁆
      rw [hder y z, ← lie_skew z (S y), sub_neg_eq_add, add_comm]⟩
  obtain ⟨x_s, hx_s⟩ := LieDerivation.IsKilling.exists_eq_ad d
  have hSeq : LieAlgebra.ad ℂ L x_s = S := by
    rw [← LieDerivation.coe_ad_apply_eq_ad_apply, hx_s]
  refine ⟨x_s, hSeq ▸ hS, ?_, hSeq ▸ hS_adj⟩
  rwa [map_sub, hSeq]

/-- Multiplicative Jordan-Chevalley decomposition of `φ ∈ Aut(L)°`. -/
lemma exists_mul_jc_aut (b : Module.Basis ι ℂ L) (φ : L ≃ₗ⁅ℂ⁆ L)
    (hφ : OMA.S_mo_320540.IsInIdentityComponent b φ) :
    ∃ φ_s : L ≃ₗ⁅ℂ⁆ L,
      OMA.S_mo_320540.IsInIdentityComponent b φ_s ∧
      Module.End.IsSemisimple φ_s.toLinearEquiv.toLinearMap ∧
      (∀ (μ : ℂ) (x : L), x ∈ (autEnd φ).maxGenEigenspace μ → φ_s x = μ • x) ∧
      (autEnd φ_s).eigenspace 1 =
        (autEnd φ).maxGenEigenspace 1 := by
  let F : Module.End ℂ L := φ.toLinearEquiv.toLinearMap
  obtain ⟨N, hN_adj, S, hS_adj, hN, hS, hSN⟩ := F.exists_isNilpotent_isSemisimple
  have hS_comm : Commute F S := Algebra.commute_of_mem_adjoin_self hS_adj
  have hsub_nil : IsNilpotent (F - S) := by rwa [eq_sub_of_add_eq hSN.symm] at hN
  have hS_on_gen : ∀ (μ : ℂ) {x : L}, x ∈ F.maxGenEigenspace μ → S x = μ • x := by
    intro μ x hx
    rw [Module.End.maxGenEigenspace_eq] at hx
    exact Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hx hS_comm
      hS.isFinitelySemisimple hsub_nil
  have hS_lie : ∀ x y : L, S ⁅x, y⁆ = ⁅S x, S y⁆ := by
    intro x y
    have hx : x ∈ ⨆ μ : ℂ, F.maxGenEigenspace μ := by
      rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
    have hy : y ∈ ⨆ ν : ℂ, F.maxGenEigenspace ν := by
      rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem μ u hu =>
      induction hy using Submodule.iSup_induction' with
      | mem ν v hv =>
        have huv := lie_mem_maxGenEigenspace_mul φ hu hv
        rw [hS_on_gen _ hu, hS_on_gen _ hv, hS_on_gen _ huv, smul_lie, lie_smul, smul_smul]
      | zero => simp
      | add _ _ _ _ h1 h2 => simp only [lie_add, map_add, h1, h2]
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [add_lie, map_add, h1, h2]
  have hS_inj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx0 : x ∈ S.eigenspace 0 := Module.End.mem_eigenspace_iff.mpr (by simpa using hx)
    have hcomm_NS : Commute N S :=
      (Algebra.commute_of_mem_adjoin_singleton_of_commute hN_adj hS_comm.symm).symm
    have hx_gen0 : x ∈ F.maxGenEigenspace 0 := by
      obtain ⟨k, hk⟩ := hN
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨k, ?_⟩
      simp only [zero_smul, sub_zero]
      have hpow : (F ^ k) x = (N ^ k) x := by
        have hstep : ∀ m : ℕ, (F ^ m) x = (N ^ m) x := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hSN]
            change N ((N ^ m) x) + S ((N ^ m) x) = N ((N ^ m) x)
            have hSNm : S ((N ^ m) x) = (N ^ m) (S x) :=
              LinearMap.congr_fun (hcomm_NS.symm.pow_right m).eq x
            rw [hSNm, hx, map_zero, add_zero]
        exact hstep k
      rw [hpow, hk]; rfl
    -- Since `φ` is injective, `F.maxGenEigenspace 0 = ⊥`
    rw [Module.End.mem_maxGenEigenspace] at hx_gen0
    obtain ⟨m, hm⟩ := hx_gen0
    simp only [zero_smul, sub_zero] at hm
    have hFm_inj : ∀ k : ℕ, Function.Injective (F ^ k) := by
      intro k
      induction k with
      | zero => exact Function.injective_id
      | succ k ih =>
        rw [pow_succ']
        exact φ.injective.comp ih
    exact hFm_inj m (by simpa using hm)
  let S_equiv : L ≃ₗ[ℂ] L :=
    LinearEquiv.ofBijective S ⟨hS_inj, LinearMap.injective_iff_surjective.mp hS_inj⟩
  let φ_s : L ≃ₗ⁅ℂ⁆ L := { S_equiv with map_lie' := fun {x y} => hS_lie x y }
  let φ_u : L ≃ₗ⁅ℂ⁆ L := φ_s.symm.trans φ
  have hφ_u_nil : IsNilpotent (autCLM b φ_u - 1) := by
    have hlin : φ_u.toLinearEquiv.toLinearMap - LinearMap.id =
        N.comp S_equiv.symm.toLinearMap := by
      apply LinearMap.ext; intro v
      have hFv : F (S_equiv.symm v) = N (S_equiv.symm v) + v := by
        have h1 := LinearMap.congr_fun hSN (S_equiv.symm v)
        have h2 : S (S_equiv.symm v) = v := S_equiv.apply_symm_apply v
        rw [LinearMap.add_apply, h2] at h1
        exact h1
      change φ (φ_s.symm v) - v = N (S_equiv.symm v)
      have : φ (φ_s.symm v) = F (S_equiv.symm v) := rfl
      rw [this, hFv, add_sub_cancel_right]
    have hcomm_NS : Commute N S :=
      (Algebra.commute_of_mem_adjoin_singleton_of_commute hN_adj hS_comm.symm).symm
    have hcomm_NSinv : Commute N S_equiv.symm.toLinearMap := by
      apply LinearMap.ext; intro v
      apply S_equiv.injective
      change S_equiv (N (S_equiv.symm v)) = S_equiv (S_equiv.symm (N v))
      rw [S_equiv.apply_symm_apply]
      have h1 := LinearMap.congr_fun hcomm_NS.symm.eq (S_equiv.symm v)
      have h2 : S (S_equiv.symm v) = v := S_equiv.apply_symm_apply v
      change S (N (S_equiv.symm v)) = N v
      conv_rhs => rw [← h2]
      exact h1
    have hlin_nil : IsNilpotent (φ_u.toLinearEquiv.toLinearMap - LinearMap.id) := by
      rw [hlin]
      exact hcomm_NSinv.isNilpotent_mul_right hN
    obtain ⟨m, hm⟩ := hlin_nil
    refine ⟨m, ?_⟩
    have h1 : ((autCLM b φ_u - 1) ^ m).toLinearMap =
        b.equivFun.conj ((φ_u.toLinearEquiv.toLinearMap - LinearMap.id) ^ m) := by
      have hconj1 : (autCLM b φ_u - 1).toLinearMap =
          b.equivFun.conj (φ_u.toLinearEquiv.toLinearMap - LinearMap.id) := by
        apply LinearMap.ext; intro v
        change b.equivFun (φ_u (b.equivFun.symm v)) - v =
          b.equivFun (φ_u (b.equivFun.symm v) - b.equivFun.symm v)
        rw [map_sub, b.equivFun.apply_symm_apply]
      have hpow : ∀ k : ℕ, ((autCLM b φ_u - 1) ^ k).toLinearMap =
          b.equivFun.conj ((φ_u.toLinearEquiv.toLinearMap - LinearMap.id) ^ k) := by
        intro k
        induction k with
        | zero =>
          apply LinearMap.ext; intro v
          change v = b.equivFun (b.equivFun.symm v)
          exact (b.equivFun.apply_symm_apply v).symm
        | succ k ih =>
          rw [pow_succ, pow_succ]
          apply LinearMap.ext; intro v
          have hstep := LinearMap.congr_fun ih ((autCLM b φ_u - 1).toLinearMap v)
          have hstep1 := LinearMap.congr_fun hconj1 v
          change (((autCLM b φ_u - 1) ^ k).toLinearMap) ((autCLM b φ_u - 1).toLinearMap v) = _
          rw [hstep, hstep1]
          simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            Module.End.mul_apply, LinearEquiv.symm_apply_apply]
      exact hpow m
    apply ContinuousLinearMap.ext; intro v
    change ((autCLM b φ_u - 1) ^ m).toLinearMap v = 0
    rw [h1, hm]
    simp [LinearEquiv.conj_apply]
  obtain ⟨z, hz⟩ := exists_autExp_of_unipotent b φ_u hφ_u_nil
  have hφ_u_conn : OMA.S_mo_320540.IsInIdentityComponent b φ_u := by
    rw [hz]; exact autExp_isInIdentityComponent b z
  have hφ_s_eq' : φ_s = φ.trans φ_u.symm := by
    ext v
    change φ_s v = φ_u.symm (φ v)
    apply φ_u.injective
    simp [φ_u]
  have hφ_s_conn : OMA.S_mo_320540.IsInIdentityComponent b φ_s := by
    rw [hφ_s_eq']
    exact OMA.R_mo_320540_R1_H1_R1.trans_path hφ (symm_isInIdentityComponent b hφ_u_conn)
  have heig1 : (autEnd φ_s).eigenspace 1 = F.maxGenEigenspace 1 := by
    apply le_antisymm
    · intro v hv
      have hSv : S v = v := by
        rw [Module.End.mem_eigenspace_iff, one_smul] at hv
        exact hv
      obtain ⟨k, hk⟩ := hN
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨k, ?_⟩
      have hcomm_NS : Commute N S :=
        (Algebra.commute_of_mem_adjoin_singleton_of_commute hN_adj hS_comm.symm).symm
      have hstep : ∀ m : ℕ, ((F - (1 : ℂ) • (1 : Module.End ℂ L)) ^ m) v = (N ^ m) v := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hSN, one_smul]
          change N ((N ^ m) v) + S ((N ^ m) v) - (N ^ m) v = N ((N ^ m) v)
          have hSNm : S ((N ^ m) v) = (N ^ m) (S v) :=
            LinearMap.congr_fun (hcomm_NS.symm.pow_right m).eq v
          rw [hSNm, hSv, add_sub_cancel_right]
      rw [hstep k, hk]; rfl
    · intro v hv
      rw [Module.End.mem_eigenspace_iff, one_smul]
      change S v = v
      simpa using hS_on_gen 1 hv
  exact ⟨φ_s, hφ_s_conn, hS, fun μ x hx => hS_on_gen μ hx, heig1⟩

end CartanFixed

/-! Section 6b: Nilpotency, Cartan subalgebra extraction, and `ψ|_K = id` -/

section CartanExtraction

variable {L ι : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] [Fintype ι] [DecidableEq ι]

lemma isNilpotent_of_eigenvalues_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V}
    (h : ∀ μ : ℂ, f.HasEigenvalue μ → μ = 0) : IsNilpotent f := by
  have hroots : ∀ μ ∈ f.charpoly.roots, μ = 0 := by
    intro μ hμ
    have hroot : f.charpoly.IsRoot μ := (Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero).mp hμ
    exact h μ ((Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mpr hroot)
  have hsplit : f.charpoly.Splits := IsAlgClosed.splits f.charpoly
  have hprod := hsplit.eq_prod_roots_of_monic (LinearMap.charpoly_monic f)
  have hX : f.charpoly = Polynomial.X ^ f.charpoly.roots.card := by
    have hmap : (f.charpoly.roots.map fun a => Polynomial.X - Polynomial.C a) =
        Multiset.replicate f.charpoly.roots.card Polynomial.X := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun q hq => ?_⟩
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hq
      simp [hroots μ hμ]
    conv_lhs => rw [hprod, hmap, Multiset.prod_replicate]
  refine ⟨f.charpoly.roots.card, ?_⟩
  have hch := LinearMap.aeval_self_charpoly f
  rw [hX, map_pow, Polynomial.aeval_X] at hch
  exact hch

lemma isNilpotent_eigenspace_one_of_finrank_eq (b : Module.Basis ι ℂ L)
    (φ_s : L ≃ₗ⁅ℂ⁆ L)
    (hφ_s_conn : OMA.S_mo_320540.IsInIdentityComponent b φ_s)
    (hφ_s_ss : Module.End.IsSemisimple φ_s.toLinearEquiv.toLinearMap)
    (r : ℕ)
    (hr_bound : ∀ σ : L ≃ₗ⁅ℂ⁆ L, OMA.S_mo_320540.IsInIdentityComponent b σ →
      ∀ k < r, charpolyShiftCoeff k (autCLM b σ) = 0)
    (K : LieSubalgebra ℂ L)
    (hK_eq : (K : Submodule ℂ L) = (autEnd φ_s).eigenspace 1)
    (hK_fin : Module.finrank ℂ K = r) :
    LieRing.IsNilpotent K := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
  intro x
  by_contra hnotnil
  have hex : ∃ μ : ℂ, μ ≠ 0 ∧ (LieAlgebra.ad ℂ K x).HasEigenvalue μ := by
    by_contra hall
    push Not at hall
    exact hnotnil (isNilpotent_of_eigenvalues_zero fun μ hμ => by
      by_contra hμ0; exact hall μ hμ0 hμ)
  obtain ⟨μ, hμ0, hμ_eig⟩ := hex
  obtain ⟨v, hv_mem, hv0⟩ := (Submodule.ne_bot_iff _).mp hμ_eig
  have hv_eq : ⁅x, v⁆ = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  have hv_L : ⁅(x : L), (v : L)⁆ = μ • (v : L) := by
    have := congr_arg Subtype.val hv_eq
    simpa using this
  let F : Module.End ℂ L := φ_s.toLinearEquiv.toLinearMap
  let M : Submodule ℂ L := ⨆ (α : ℂ) (_ : α ≠ 1), F.eigenspace α
  have hcompl : IsCompl (K : Submodule ℂ L) M := by
    rw [hK_eq]
    refine ⟨F.eigenspaces_iSupIndep.disjoint_biSup (x := (1 : ℂ)) (y := {α | α ≠ 1}) (by simp), ?_⟩
    rw [codisjoint_iff, eq_top_iff, ← hφ_s_ss.iSup_eigenspace_eq_top]
    exact iSup_le fun α => by
      by_cases hα1 : α = 1
      · subst hα1; exact le_sup_left
      · exact le_sup_of_le_right (le_biSup (fun ν => F.eigenspace ν) hα1)
  have hx_fix : φ_s (x : L) = (x : L) := by
    have hx1 : (x : L) ∈ F.eigenspace 1 := by rw [← hK_eq]; exact x.property
    simpa [F, Module.End.mem_eigenspace_iff] using hx1
  have had_comm : ∀ t : ℝ, Commute (autCLM b φ_s) (adOp b ((t : ℂ) • (x : L))) := by
    intro t
    change autCLM b φ_s * adOp b ((t : ℂ) • (x : L)) = adOp b ((t : ℂ) • (x : L)) * autCLM b φ_s
    ext w i
    simp only [ContinuousLinearMap.mul_apply, autCLM_apply, adOp_apply, LinearEquiv.symm_apply_apply]
    rw [φ_s.map_lie, map_smul, hx_fix]
  have hexp_comm : ∀ t : ℝ, ∀ w : L,
      φ_s (autExp b ((t : ℂ) • (x : L)) w) = autExp b ((t : ℂ) • (x : L)) (φ_s w) := by
    intro t w
    have h1 : Commute (autCLM b φ_s) (NormedSpace.exp (adOp b ((t : ℂ) • (x : L)))) :=
      (had_comm t).exp_right
    have h2 : autCLM b ((autExp b ((t : ℂ) • (x : L))).trans φ_s) =
        autCLM b (φ_s.trans (autExp b ((t : ℂ) • (x : L)))) := by
      rw [autCLM_trans, autCLM_trans, autCLM_autExp, h1.eq]
    have h3 := injective_autCLM b h2
    exact DFunLike.congr_fun h3 w
  let φ_t : ℝ → (L ≃ₗ⁅ℂ⁆ L) := fun t => (autExp b ((t : ℂ) • (x : L))).trans φ_s
  have hK_inv : ∀ t : ℝ, ∀ u ∈ (K : Submodule ℂ L), φ_t t u ∈ (K : Submodule ℂ L) := by
    intro t u hu
    rw [hK_eq, Module.End.mem_eigenspace_iff, one_smul] at hu ⊢
    have hu' : φ_s u = u := hu
    change φ_s (φ_s (autExp b ((t : ℂ) • (x : L)) u)) = φ_s (autExp b ((t : ℂ) • (x : L)) u)
    rw [hexp_comm t u, hu', hexp_comm t u, hu']
  have hM_inv : ∀ t : ℝ, ∀ u ∈ M, φ_t t u ∈ M := by
    intro t u hu
    induction hu using Submodule.iSup_induction' with
    | mem α w hw =>
      induction hw using Submodule.iSup_induction' with
      | mem hα1 y hy =>
        refine Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα1 ?_)
        rw [Module.End.mem_eigenspace_iff] at hy ⊢
        have hy' : φ_s y = α • y := hy
        change φ_s (φ_s (autExp b ((t : ℂ) • (x : L)) y)) =
          α • φ_s (autExp b ((t : ℂ) • (x : L)) y)
        rw [hexp_comm t y, hy', map_smul, map_smul, hexp_comm t y, hy', map_smul]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact M.add_mem h1 h2
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact M.add_mem h1 h2
  let fK : ℝ → Module.End ℂ K := fun t =>
    ((φ_t t).toLinearEquiv.toLinearMap - LinearMap.id).restrict (fun u hu =>
      (K : Submodule ℂ L).sub_mem (hK_inv t u hu) hu)
  let fM : ℝ → Module.End ℂ M := fun t =>
    ((φ_t t).toLinearEquiv.toLinearMap - LinearMap.id).restrict (fun u hu =>
      M.sub_mem (hM_inv t u hu) hu)
  have hfM0_inj : Function.Injective (fM 0) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨u, huM⟩ hker
    rw [LinearMap.mem_ker] at hker
    have h1 : φ_s u = u := by
      have := congr_arg Subtype.val hker
      simpa [fM, φ_t, autExp_zero, sub_eq_zero] using this
    have huK : u ∈ (K : Submodule ℂ L) := by
      rw [hK_eq, Module.End.mem_eigenspace_iff, one_smul]; exact h1
    ext
    exact Submodule.disjoint_def.mp hcompl.disjoint u huK huM
  have hdet0 : (fM 0).det ≠ 0 := by
    have hbij : Function.Bijective (fM 0) :=
      ⟨hfM0_inj, LinearMap.injective_iff_surjective.mp hfM0_inj⟩
    let e0 := LinearEquiv.ofBijective (fM 0) hbij
    have hmul : (fM 0) * e0.symm.toLinearMap = 1 := by
      apply LinearMap.ext; intro w; exact e0.apply_symm_apply w
    have hd := congr_arg LinearMap.det hmul
    rw [map_mul, map_one] at hd
    exact left_ne_zero_of_mul_eq_one hd
  have hdet_cont : Continuous (fun t : ℝ => (fM t).det) := by
    let bM := Module.finBasis ℂ M
    have hmat : ∀ t : ℝ, (fM t).det = (LinearMap.toMatrix bM bM (fM t)).det := fun t =>
      (LinearMap.det_toMatrix bM (fM t)).symm
    simp_rw [hmat]
    apply Continuous.matrix_det
    change Continuous fun t : ℝ => (fun i j => LinearMap.toMatrix bM bM (fM t) i j)
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    let projM : L →ₗ[ℂ] M :=
      (LinearMap.snd ℂ (K : Submodule ℂ L) M).comp
        (Submodule.prodEquivOfIsCompl (K : Submodule ℂ L) M hcompl).symm.toLinearMap
    let entryCLM : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] ℂ :=
      ({ toFun := fun A => bM.repr (projM (b.equivFun.symm (A (b.equivFun (bM j : L))))) i
         map_add' := fun A B => by simp [map_add]
         map_smul' := fun c A => by simp [map_smul] } : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →ₗ[ℂ] ℂ).toContinuousLinearMap
    have hval : ∀ t : ℝ, LinearMap.toMatrix bM bM (fM t) i j =
        entryCLM (autCLM b (φ_t t) - 1) := by
      intro t
      have hproj : projM ((autEnd (φ_t t) - (LinearMap.id : Module.End ℂ L)) (bM j : L)) =
          fM t (bM j) := by
        have hmem : (autEnd (φ_t t) - (LinearMap.id : Module.End ℂ L)) (bM j : L) =
            (fM t (bM j) : L) := rfl
        rw [hmem]
        have hpe := (Submodule.prodEquivOfIsCompl (K : Submodule ℂ L) M hcompl).symm_apply_apply (0, fM t (bM j))
        simpa [projM] using congr_arg Prod.snd hpe
      rw [LinearMap.toMatrix_apply]
      change bM.repr (fM t (bM j)) i =
        bM.repr (projM (b.equivFun.symm ((autCLM b (φ_t t) - 1) (b.equivFun (bM j : L))))) i
      rw [← hproj]
      apply congr_arg (fun z => bM.repr (projM z) i)
      change (φ_t t) (bM j : L) - (bM j : L) =
        b.equivFun.symm ((autCLM b (φ_t t) - 1) (b.equivFun (bM j : L)))
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub, autCLM_apply,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    simp_rw [hval]
    have hφ_cont : Continuous fun t : ℝ => autCLM b (φ_t t) - 1 := by
      let : NormedAlgebra ℚ ((ι → ℂ) →L[ℂ] (ι → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
      have heq : (fun t : ℝ => autCLM b (φ_t t) - 1) =
          fun t : ℝ => autCLM b φ_s * NormedSpace.exp ((t : ℂ) • adOp b (x : L)) - 1 := by
        funext t
        rw [autCLM_trans, autCLM_autExp]
        have hsmul : adOp b ((t : ℂ) • (x : L)) = (t : ℂ) • adOp b (x : L) := by
          apply ContinuousLinearMap.ext; intro w
          rw [ContinuousLinearMap.smul_apply, adOp_apply, adOp_apply, smul_lie, map_smul]
        rw [hsmul]
      rw [heq]
      exact (continuous_const.mul (NormedSpace.exp_continuous.comp
        (Complex.continuous_ofReal.smul continuous_const))).sub continuous_const
    exact entryCLM.continuous.comp hφ_cont
  have hnhds : {t : ℝ | (fM t).det ≠ 0} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_ne.preimage hdet_cont).mem_nhds hdet0
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hδsub⟩ := hnhds
  let t : ℝ := min (δ / 2) (1 / (‖μ‖ + 1))
  have ht_pos : 0 < t := lt_min (by linarith) (by positivity)
  have ht_det : (fM t).det ≠ 0 := by
    apply hδsub
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hφt_conn : OMA.S_mo_320540.IsInIdentityComponent b (φ_t t) :=
    OMA.R_mo_320540_R1_H1_R1.trans_path (autExp_isInIdentityComponent b _) hφ_s_conn
  have hchar_prod : LinearMap.charpoly ((φ_t t).toLinearEquiv.toLinearMap - LinearMap.id) =
      (fK t).charpoly * (fM t).charpoly := by
    let e := Submodule.prodEquivOfIsCompl (K : Submodule ℂ L) M hcompl
    have hconj : e.conj ((fK t).prodMap (fM t)) =
        (φ_t t).toLinearEquiv.toLinearMap - LinearMap.id := by
      ext u
      have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
      rw [LinearEquiv.conj_apply]
      set p := e.symm u
      have hpu : (p.1 : L) + (p.2 : L) = u := by
        simpa [e] using congr_arg id hu.symm
      change (fK t p.1 : L) + (fM t p.2 : L) = (φ_t t) u - u
      rw [← hpu]
      change ((φ_t t) p.1.1 - p.1.1) + ((φ_t t) p.2.1 - p.2.1) = (φ_t t) (p.1.1 + p.2.1) - (p.1.1 + p.2.1)
      rw [map_add]
      abel
    rw [← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]
  have hM_c0 : (fM t).charpoly.coeff 0 ≠ 0 := by
    intro hc0
    have h0 := LinearMap.det_eq_sign_charpoly_coeff (fM t)
    rw [hc0, mul_zero] at h0
    exact ht_det h0
  have hM_ntd : (fM t).charpoly.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hM_c0)
  have htot_ntd : r ≤ (LinearMap.charpoly ((φ_t t).toLinearEquiv.toLinearMap - LinearMap.id)).natTrailingDegree := by
    by_contra hlt
    push Not at hlt
    have hzero := hr_bound (φ_t t) hφt_conn _ hlt
    rw [charpolyShiftCoeff_autCLM] at hzero
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero hzero
  have hK_ntd : r ≤ (fK t).charpoly.natTrailingDegree := by
    rw [hchar_prod, Polynomial.natTrailingDegree_mul (LinearMap.charpoly_monic _).ne_zero
      (LinearMap.charpoly_monic _).ne_zero, hM_ntd, add_zero] at htot_ntd
    exact htot_ntd
  have hK_max_fin : r ≤ Module.finrank ℂ ((fK t).maxGenEigenspace 0) := by
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq]
    exact hK_ntd
  have hK_max_top : (fK t).maxGenEigenspace 0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle : Module.finrank ℂ ((fK t).maxGenEigenspace 0) ≤ Module.finrank ℂ K :=
      Submodule.finrank_le _
    omega
  have hv_mem0 : v ∈ (fK t).maxGenEigenspace 0 := by rw [hK_max_top]; trivial
  rw [Module.End.mem_maxGenEigenspace] at hv_mem0
  obtain ⟨m_nil, hm_nil⟩ := hv_mem0
  simp only [zero_smul, sub_zero] at hm_nil
  have hv_exp : autExp b ((t : ℂ) • (x : L)) (v : L) = Complex.exp ((t : ℂ) * μ) • (v : L) := by
    apply exp_adOp_apply_of_eigen b
    rw [smul_lie, hv_L, smul_smul]
  have hv_φt : φ_t t (v : L) = Complex.exp ((t : ℂ) * μ) • (v : L) := by
    change φ_s (autExp b ((t : ℂ) • (x : L)) (v : L)) = _
    rw [hv_exp, map_smul]
    have hv1 : φ_s (v : L) = (v : L) := by
      have hv_in : (v : L) ∈ F.eigenspace 1 := by rw [← hK_eq]; exact v.property
      simpa [F, Module.End.mem_eigenspace_iff] using hv_in
    rw [hv1]
  have hv_fK : fK t v = (Complex.exp ((t : ℂ) * μ) - 1) • v := by
    ext
    change φ_t t (v : L) - (v : L) = (Complex.exp ((t : ℂ) * μ) - 1) • (v : L)
    rw [hv_φt, sub_smul, one_smul]
  have hv_pow : ∀ m : ℕ, ((fK t) ^ m) v = (Complex.exp ((t : ℂ) * μ) - 1) ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ, Module.End.mul_apply, ih, map_smul, hv_fK, smul_smul, mul_comm]
  have hzero_v : (Complex.exp ((t : ℂ) * μ) - 1) ^ m_nil • v = 0 := by
    rw [← hv_pow m_nil, hm_nil]
  have hexp_ne : Complex.exp ((t : ℂ) * μ) ≠ 1 := by
    intro heq1
    rw [Complex.exp_eq_one_iff] at heq1
    obtain ⟨n, hn⟩ := heq1
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hn
      rcases hn with ht0 | hμ'
      · exact ht_pos.ne' ht0
      · exact hμ0 hμ'
    · have hnorm_lt : ‖(t : ℂ) * μ‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have hle : t ≤ 1 / (‖μ‖ + 1) := min_le_right _ _
        calc
          t * ‖μ‖ ≤ (1 / (‖μ‖ + 1)) * ‖μ‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg μ)
          _ < 1 := by
            rw [one_div, inv_mul_lt_iff₀ (by positivity)]
            linarith
      have hnorm_ge : 2 * Real.pi ≤ ‖(t : ℂ) * μ‖ := by
        rw [hn, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        have h2 := mul_le_mul_of_nonneg_right h1 hpi
        linarith
      linarith [Real.pi_gt_three]
  exact hv0 ((smul_eq_zero.mp hzero_v).resolve_left (pow_ne_zero m_nil (sub_ne_zero.mpr hexp_ne)))

lemma isSemisimple_ad_of_abelian_nondegenerate
    (A : LieSubalgebra ℂ L) [IsLieAbelian A]
    (hker : LinearMap.ker ((killingForm ℂ L).restrict A) = ⊥)
    (hjc : ∀ x ∈ A, ∀ x_s : L,
      LieAlgebra.ad ℂ L x_s ∈ Algebra.adjoin ℂ ({LieAlgebra.ad ℂ L x} : Set (Module.End ℂ L)) →
      x_s ∈ A) :
    ∀ x ∈ A, (LieAlgebra.ad ℂ L x).IsSemisimple := by
  intro x hx
  obtain ⟨x_s, hss, hnil, hadj⟩ := exists_ad_jc_semisimple x
  have hx_s : x_s ∈ A := hjc x hx x_s hadj
  have hdiff_zero : x - x_s = 0 := by
    have hmem_ker : (⟨x - x_s, A.sub_mem hx hx_s⟩ : A) ∈
        LinearMap.ker ((killingForm ℂ L).restrict A) := by
      rw [LinearMap.mem_ker]
      ext y
      change LinearMap.trace ℂ L ((LieAlgebra.ad ℂ L (x - x_s)).comp (LieAlgebra.ad ℂ L (y : L))) = 0
      have hcomm : Commute (LieAlgebra.ad ℂ L (x - x_s)) (LieAlgebra.ad ℂ L (y : L)) := by
        let : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
        rw [commute_iff_lie_eq, ← LieHom.map_lie]
        have h0 : ⁅(⟨x - x_s, A.sub_mem hx hx_s⟩ : A), y⁆ = 0 := trivial_lie_zero _ _ _ _
        have h0L : ⁅x - x_s, (y : L)⁆ = 0 := congr_arg Subtype.val h0
        rw [h0L, map_zero]
      exact (LinearMap.isNilpotent_trace_of_isNilpotent (hcomm.isNilpotent_mul_right hnil)).eq_zero
    rw [hker, Submodule.mem_bot] at hmem_ker
    exact congr_arg Subtype.val hmem_ker
  have hxeq : x = x_s := sub_eq_zero.mp hdiff_zero
  rwa [hxeq]

/-- Any toral (abelian + `ad`-semisimple) subalgebra of dimension `r` (where `r` is the Cartan rank)
is a Cartan subalgebra. -/
lemma isCartanSubalgebra_of_toral_of_finrank_eq
    (b : Module.Basis ι ℂ L) (r : ℕ)
    (hr_max : ∀ T : LieSubalgebra ℂ L, T.IsCartanSubalgebra → Module.finrank ℂ T ≤ r)
    (K : LieSubalgebra ℂ L) [IsLieAbelian K]
    (hK_ss : ∀ x ∈ K, (LieAlgebra.ad ℂ L x).IsSemisimple)
    (hK_fin : Module.finrank ℂ K = r) :
    K.IsCartanSubalgebra := by
  let IsToral (T : LieSubalgebra ℂ L) : Prop :=
    K ≤ T ∧ IsLieAbelian T ∧ ∀ x ∈ T, (LieAlgebra.ad ℂ L x).IsSemisimple
  have hS_nonempty : ({n : ℕ | ∃ T : LieSubalgebra ℂ L, IsToral T ∧ Module.finrank ℂ T = n}).Nonempty :=
    ⟨r, K, ⟨le_rfl, inferInstance, hK_ss⟩, hK_fin⟩
  have hS_bdd : BddAbove {n : ℕ | ∃ T : LieSubalgebra ℂ L, IsToral T ∧ Module.finrank ℂ T = n} := by
    refine ⟨Module.finrank ℂ L, ?_⟩
    rintro n ⟨T, _, rfl⟩
    exact Submodule.finrank_le (T : Submodule ℂ L)
  let m := sSup {n : ℕ | ∃ T : LieSubalgebra ℂ L, IsToral T ∧ Module.finrank ℂ T = n}
  have hm_mem : m ∈ {n : ℕ | ∃ T : LieSubalgebra ℂ L, IsToral T ∧ Module.finrank ℂ T = n} :=
    Nat.sSup_mem hS_nonempty hS_bdd
  obtain ⟨T, ⟨hKT, hT_ab, hT_ss⟩, hT_fin⟩ := hm_mem
  let : IsLieAbelian T := hT_ab
  have hT_max : ∀ T' : LieSubalgebra ℂ L, IsToral T' → Module.finrank ℂ T' ≤ Module.finrank ℂ T := by
    intro T' hT'
    rw [hT_fin]
    exact le_csSup hS_bdd ⟨T', hT', rfl⟩
  let C : LieSubalgebra ℂ L := T.normalizer
  -- Every `z ∈ C = T.normalizer` actually centralizes `T`.
  have hC_cent : ∀ z ∈ C, ∀ t ∈ T, ⁅t, z⁆ = 0 := by
    intro z hz t ht
    have htz : ⁅t, z⁆ ∈ T := by
      have h1 := (T.mem_normalizer_iff z).mp hz t ht
      rw [← lie_skew t z]
      exact T.neg_mem h1
    have h2 : ⁅t, ⁅t, z⁆⁆ = 0 := by
      have := trivial_lie_zero T T ⟨t, ht⟩ ⟨⁅t, z⁆, htz⟩
      simpa [Subtype.ext_iff] using this
    have hz2 : z ∈ (LieAlgebra.ad ℂ L t).genEigenspace 0 (2 : ℕ) := by
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
      simpa [pow_two, Module.End.mul_apply] using h2
    have hz1 : z ∈ (LieAlgebra.ad ℂ L t).eigenspace 0 := by
      rwa [(hT_ss t ht).isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by norm_num)] at hz2
    simpa [Module.End.mem_eigenspace_iff] using hz1
  -- `C` equals the `0`-weight space of `T` on `L`.
  have hC_eq_zeroWeight : (C : Submodule ℂ L) = (LieModule.genWeightSpace L (0 : T → ℂ) : Submodule ℂ L) := by
    apply le_antisymm
    · intro z hz
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_genWeightSpace]
      intro t
      exact ⟨1, by simpa using hC_cent z hz t.1 t.2⟩
    · intro z hz
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_genWeightSpace] at hz
      change z ∈ C
      rw [T.mem_normalizer_iff]
      intro t ht
      obtain ⟨k, hk⟩ := hz ⟨t, ht⟩
      have hzk : z ∈ (LieAlgebra.ad ℂ L t).genEigenspace 0 k := by
        rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
        simp only [zero_smul, sub_zero]
        change ((LieModule.toEnd ℂ L L t) ^ k) z = 0
        simpa using hk
      have hz0 : ⁅t, z⁆ = 0 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [pow_zero, Module.End.one_apply] at hk
          simp [hk]
        · have hz1 : z ∈ (LieAlgebra.ad ℂ L t).eigenspace 0 := by
            rwa [(hT_ss t ht).isFinitelySemisimple.genEigenspace_eq_eigenspace 0
              (by exact_mod_cast Nat.pos_of_ne_zero hk0)] at hzk
          simpa [Module.End.mem_eigenspace_iff] using hz1
      rw [← lie_skew, hz0, neg_zero]
      exact T.zero_mem
  -- Nondegeneracy of Killing form restricted to `C` (exact mirror of `Weights/Killing.lean:57-69`).
  have hC_ker : LinearMap.ker ((killingForm ℂ L).restrict C) = ⊥ := by
    have h := (LieModule.isCompl_genWeightSpace_zero_posFittingComp ℂ T L).codisjoint
    have hcod : Codisjoint (C : Submodule ℂ L) (LieModule.posFittingComp ℂ T L : Submodule ℂ L) := by
      rwa [codisjoint_iff, ← LieSubmodule.toSubmodule_inj, LieSubmodule.sup_toSubmodule,
        LieSubmodule.top_toSubmodule, ← hC_eq_zeroWeight, ← codisjoint_iff] at h
    suffices horth : ∀ m₀ ∈ C, ∀ m₁ ∈ LieModule.posFittingComp ℂ T L, killingForm ℂ L m₀ m₁ = 0 by
      have h1 := LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hcod horth
      simpa [LieAlgebra.IsKilling.ker_killingForm_eq_bot] using h1
    intro m₀ hm₀ m₁ hm₁
    have hm₀' : m₀ ∈ LieModule.genWeightSpace L (0 : T → ℂ) := by
      rwa [← LieSubmodule.mem_toSubmodule, ← hC_eq_zeroWeight]
    exact killingForm_eq_zero_of_mem_zeroRoot_mem_posFitting ℂ L T
      (by simpa [LieAlgebra.zeroRootSubalgebra, LieAlgebra.rootSpace] using hm₀') hm₁
  -- `C` is closed under Jordan-Chevalley semisimple part.
  have hC_jc : ∀ x ∈ C, ∀ x_s : L,
      LieAlgebra.ad ℂ L x_s ∈ Algebra.adjoin ℂ ({LieAlgebra.ad ℂ L x} : Set (Module.End ℂ L)) →
      x_s ∈ C := by
    intro x hx x_s hadj
    rw [T.mem_normalizer_iff]
    intro t ht
    have hcomm_tx : Commute (LieAlgebra.ad ℂ L t) (LieAlgebra.ad ℂ L x) := by
      let : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
      rw [commute_iff_lie_eq, ← LieHom.map_lie, hC_cent x hx t ht, map_zero]
    have hcomm_txs : Commute (LieAlgebra.ad ℂ L t) (LieAlgebra.ad ℂ L x_s) :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute hadj hcomm_tx
    have hlie0 : ⁅t, x_s⁆ = 0 := by
      apply injective_ad L
      let : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
      rw [LieHom.map_lie, map_zero, ← commute_iff_lie_eq]
      exact hcomm_txs
    rw [← lie_skew, hlie0, neg_zero]
    exact T.zero_mem
  have hT_eq_C : T = C := by
    by_contra hne
    have hT_lt_C : T < C := lt_of_le_of_ne T.le_normalizer hne
    by_cases hC_nil : LieRing.IsNilpotent C
    · have hC_ab : IsLieAbelian C :=
        LieModule.isLieAbelian_of_ker_traceForm_eq_bot ℂ C L hC_ker
      have hC_ss : ∀ x ∈ C, (LieAlgebra.ad ℂ L x).IsSemisimple :=
        isSemisimple_ad_of_abelian_nondegenerate C hC_ker hC_jc
      have hfin_lt : Module.finrank ℂ T < Module.finrank ℂ C :=
        Submodule.finrank_lt_finrank_of_lt hT_lt_C
      have hfin_le := hT_max C ⟨hKT.trans T.le_normalizer, hC_ab, hC_ss⟩
      omega
    · rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)] at hC_nil
      push Not at hC_nil
      obtain ⟨x, hx_notnil⟩ := hC_nil
      obtain ⟨x_s, hxs_ss, hdiff_nil, hadj⟩ := exists_ad_jc_semisimple (x : L)
      have hxs_C : x_s ∈ C := hC_jc x.1 x.2 x_s hadj
      have hxs_not_T : x_s ∉ T := by
        intro hxs_T
        apply hx_notnil
        -- If `x_s ∈ T`, then `ad_C x_s = 0`, so `ad_C x = ad_C (x - x_s)` is nilpotent!
        obtain ⟨N, hN⟩ := hdiff_nil
        refine ⟨N, ?_⟩
        ext y
        have hstep : ∀ k : ℕ, (((LieAlgebra.ad ℂ C x) ^ k) y : L) =
            ((LieAlgebra.ad ℂ L (x.1 - x_s)) ^ k) (y : L) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
            have h1 : ⁅x_s, (((LieAlgebra.ad ℂ C x) ^ k) y : L)⁆ = 0 :=
              hC_cent _ (((LieAlgebra.ad ℂ C x) ^ k) y).property x_s hxs_T
            change ⁅x.1, (((LieAlgebra.ad ℂ C x) ^ k) y : L)⁆ =
              ⁅x.1 - x_s, ((LieAlgebra.ad ℂ L (x.1 - x_s)) ^ k) (y : L)⁆
            rw [← ih, sub_lie, h1, sub_zero]
        rw [hstep N, hN]; rfl
      -- Build `T' = T ⊔ ℂ • x_s`, strictly larger toral subalgebra!
      let T' : LieSubalgebra ℂ L :=
        { ((T : Submodule ℂ L) ⊔ Submodule.span ℂ ({x_s} : Set L)) with
          lie_mem' := by
            intro u v hu hv
            obtain ⟨t₁, ht₁, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp hu
            obtain ⟨t₂, ht₂, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp hv
            obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hs₁
            obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hs₂
            have h12 : ⁅t₁, t₂⁆ = 0 := by
              have := trivial_lie_zero T T ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
              simpa [Subtype.ext_iff] using this
            have h1s : ⁅t₁, x_s⁆ = 0 := hC_cent x_s hxs_C t₁ ht₁
            have h2s : ⁅x_s, t₂⁆ = 0 := by
              rw [← lie_skew, hC_cent x_s hxs_C t₂ ht₂, neg_zero]
            have hss0 : ⁅x_s, x_s⁆ = 0 := lie_self x_s
            have hzero : ⁅t₁ + c₁ • x_s, t₂ + c₂ • x_s⁆ = 0 := by
              simp [add_lie, lie_add, smul_lie, lie_smul, h12, h1s, h2s, hss0]
            rw [hzero]
            exact Submodule.zero_mem _ }
      have hT'_ab : IsLieAbelian T' := by
        refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
        apply Subtype.ext
        obtain ⟨t₁, ht₁, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp hu
        obtain ⟨t₂, ht₂, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hs₁
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hs₂
        have h12 : ⁅t₁, t₂⁆ = 0 := by
          have := trivial_lie_zero T T ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
          simpa [Subtype.ext_iff] using this
        have h1s : ⁅t₁, x_s⁆ = 0 := hC_cent x_s hxs_C t₁ ht₁
        have h2s : ⁅x_s, t₂⁆ = 0 := by rw [← lie_skew, hC_cent x_s hxs_C t₂ ht₂, neg_zero]
        simp [add_lie, lie_add, smul_lie, lie_smul, h12, h1s, h2s]
      have hT'_ss : ∀ u ∈ T', (LieAlgebra.ad ℂ L u).IsSemisimple := by
        intro u hu
        obtain ⟨t₁, ht₁, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp hu
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hs₁
        rw [map_add, map_smul]
        have hcomm : Commute (LieAlgebra.ad ℂ L t₁) (c₁ • LieAlgebra.ad ℂ L x_s) := by
          let : LieRing (Module.End ℂ L) := LieRing.ofAssociativeRing
          rw [commute_iff_lie_eq, lie_smul, ← LieHom.map_lie, hC_cent x_s hxs_C t₁ ht₁, map_zero,
            smul_zero]
        have hsmul_ss : (c₁ • LieAlgebra.ad ℂ L x_s).IsSemisimple := by
          apply isSemisimple_of_iSup_eigenspace_eq_top
          rw [eq_top_iff]
          rintro w -
          have hw : w ∈ ⨆ μ : ℂ, (LieAlgebra.ad ℂ L x_s).eigenspace μ := by
            rw [hxs_ss.iSup_eigenspace_eq_top]; trivial
          induction hw using Submodule.iSup_induction' with
          | mem μ y hy =>
            refine Submodule.mem_iSup_of_mem (c₁ * μ) ?_
            rw [Module.End.mem_eigenspace_iff] at hy ⊢
            simp [hy, mul_smul]
          | zero => exact Submodule.zero_mem _
          | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
        exact Module.End.IsSemisimple.add_of_commute hcomm (hT_ss t₁ ht₁) hsmul_ss
      have hT_lt_T' : T < T' := by
        refine lt_of_le_of_ne (fun u hu => Submodule.mem_sup_left hu) fun heq => hxs_not_T ?_
        rw [heq]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x_s)
      have hfin_lt : Module.finrank ℂ T < Module.finrank ℂ T' :=
        Submodule.finrank_lt_finrank_of_lt hT_lt_T'
      have hfin_le := hT_max T' ⟨hKT.trans hT_lt_T'.le, hT'_ab, hT'_ss⟩
      omega
  have hT_cartan : T.IsCartanSubalgebra :=
    { nilpotent := inferInstance
      self_normalizing := hT_eq_C.symm }
  have hT_le_r : Module.finrank ℂ T ≤ r := hr_max T hT_cartan
  have hK_eq_T : K = T := by
    apply LieSubalgebra.toSubmodule_injective
    apply Submodule.eq_of_le_of_finrank_eq hKT
    have hle : Module.finrank ℂ K ≤ Module.finrank ℂ T := Submodule.finrank_mono hKT
    exact le_antisymm hle (hT_le_r.trans hK_fin.symm.le)
  rwa [hK_eq_T]

end CartanExtraction

/-! Section 6c & Section 7: Fixed Cartan subalgebra -> `ψ = autExp h` -> `H2` -/

section FinalAssembly

variable {L ι : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  [LieAlgebra.IsSemisimple ℂ L] [Fintype ι] [DecidableEq ι]

/-- Every semisimple `ψ ∈ Aut(L)°` fixes some Cartan subalgebra `K` of `L` pointwise. -/
lemma exists_cartan_fixed_pointwise (b : Module.Basis ι ℂ L) (ψ : L ≃ₗ⁅ℂ⁆ L)
    (hψ_conn : OMA.S_mo_320540.IsInIdentityComponent b ψ)
    (hψ_ss : Module.End.IsSemisimple ψ.toLinearEquiv.toLinearMap) :
    ∃ K : LieSubalgebra ℂ L, K.IsCartanSubalgebra ∧ ∀ h ∈ K, ψ h = h := by
  obtain ⟨x₀, hH₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℂ) (L := L)
  let H₀ : LieSubalgebra ℂ L := LieSubalgebra.engel ℂ x₀
  let : H₀.IsCartanSubalgebra := hH₀
  let r := Module.finrank ℂ H₀
  obtain ⟨hr_lt, hr_notloc⟩ := charpolyShiftCoeff_rank_bounds b H₀
  obtain ⟨δ, hδ, hchart⟩ := semisimple_conjugation_chart b ψ hψ_ss
  have hnotz := hr_notloc ψ hψ_conn
  unfold LocallyZeroAt at hnotz
  push Not at hnotz
  obtain ⟨z, hz_norm, hcr_ne⟩ := hnotz δ hδ
  obtain ⟨X, Y, hYfix, hconj⟩ := hchart z hz_norm
  let φ : L ≃ₗ⁅ℂ⁆ L := (autExp b Y).trans ψ
  have hφ_conn : OMA.S_mo_320540.IsInIdentityComponent b φ :=
    OMA.R_mo_320540_R1_H1_R1.trans_path (autExp_isInIdentityComponent b Y) hψ_conn
  have hφ_cr_ne : charpolyShiftCoeff r (autCLM b φ) ≠ 0 := by
    let Q : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := b.equivFun.symm.trans ((autExp b X).toLinearEquiv.trans b.equivFun)
    have hconj_clm : autCLM b ψ * NormedSpace.exp (adOpCLM b z) =
        (Q.toLinearMap.comp ((autCLM b φ).toLinearMap.comp Q.symm.toLinearMap)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext; intro v
      have h1 := DFunLike.congr_fun hconj (b.equivFun.symm v)
      have hneg := autExp_neg b X
      rw [hneg] at h1
      have h2 : (autCLM b ψ * NormedSpace.exp (adOpCLM b z)) v =
          b.equivFun (((autExp b (b.equivFun.symm z)).trans ψ) (b.equivFun.symm v)) := by
        change (autCLM b ψ * NormedSpace.exp (adOp b (b.equivFun.symm z))) v = _
        rw [← autCLM_autExp, ← autCLM_trans]
        rfl
      rw [h2, h1]
      simp only [φ, Q, ContinuousLinearMap.coe_coe, autCLM_apply, LinearEquiv.trans_apply,
        LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearMap.coe_toContinuousLinearMap',
        LinearMap.comp_apply, LinearEquiv.coe_coe, LieEquiv.trans_apply,
        LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      rfl
    rw [hconj_clm, charpolyShiftCoeff_conj] at hcr_ne
    exact hcr_ne
  -- Compute `finrank (maxGenEigenspace φ 1) = r`.
  have hφ_fin : Module.finrank ℂ ((autEnd φ).maxGenEigenspace 1) = r := by
    have hntd : Module.finrank ℂ ((autEnd φ).maxGenEigenspace 1) =
        (LinearMap.charpoly (φ.toLinearEquiv.toLinearMap - LinearMap.id)).natTrailingDegree := by
      have h1 := LinearMap.finrank_maxGenEigenspace_zero_eq (autEnd φ - LinearMap.id)
      have h2 : Module.End.maxGenEigenspace (autEnd φ - LinearMap.id) 0 =
          (autEnd φ).maxGenEigenspace 1 := by
        change (autEnd φ - 1).maxGenEigenspace 0 = (autEnd φ).maxGenEigenspace 1
        simpa only [one_smul] using ((autEnd φ).maxGenEigenspace_eq_maxGenEigenspace_zero 1).symm
      rw [← h2, h1]
    rw [hntd]
    have hge : r ≤ (LinearMap.charpoly (φ.toLinearEquiv.toLinearMap - LinearMap.id)).natTrailingDegree := by
      by_contra hlt
      push Not at hlt
      have h0 := hr_lt φ hφ_conn _ hlt
      rw [charpolyShiftCoeff_autCLM] at h0
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero h0
    have hle : (LinearMap.charpoly (φ.toLinearEquiv.toLinearMap - LinearMap.id)).natTrailingDegree ≤ r := by
      by_contra hgt
      push Not at hgt
      rw [charpolyShiftCoeff_autCLM] at hφ_cr_ne
      exact hφ_cr_ne (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hgt)
    omega
  -- Multiplicative Jordan-Chevalley decomposition `φ_s` of `φ`.
  obtain ⟨φ_s, hφ_s_conn, hφ_s_ss, _, hφ_s_eig1⟩ := exists_mul_jc_aut b φ hφ_conn
  let K : LieSubalgebra ℂ L :=
    { ((autEnd φ_s).eigenspace 1) with
      lie_mem' := by
        intro x y hx hy
        change x ∈ (autEnd φ_s).eigenspace 1 at hx
        change y ∈ (autEnd φ_s).eigenspace 1 at hy
        change ⁅x, y⁆ ∈ (autEnd φ_s).eigenspace 1
        rw [Module.End.mem_eigenspace_iff, one_smul] at hx hy ⊢
        have hx' : φ_s x = x := hx
        have hy' : φ_s y = y := hy
        change φ_s ⁅x, y⁆ = ⁅x, y⁆
        rw [φ_s.map_lie, hx', hy'] }
  have hK_sub : (K : Submodule ℂ L) = (autEnd φ_s).eigenspace 1 := rfl
  have hK_fin : Module.finrank ℂ K = r := by
    rw [← hφ_fin]
    have : (K : Submodule ℂ L) = (autEnd φ).maxGenEigenspace 1 := by
      rw [hK_sub, hφ_s_eig1]
    exact congr_arg (fun S : Submodule ℂ L => Module.finrank ℂ S) this
  have hK_nil : LieRing.IsNilpotent K :=
    isNilpotent_eigenspace_one_of_finrank_eq b φ_s hφ_s_conn hφ_s_ss r hr_lt K hK_sub hK_fin
  -- Killing form restricted to `K` is nondegenerate (using `φ_s`-invariance of Killing form!).
  have hK_ker : LinearMap.ker ((killingForm ℂ L).restrict K) = ⊥ := by
    let F : Module.End ℂ L := φ_s.toLinearEquiv.toLinearMap
    let M : Submodule ℂ L := ⨆ (α : ℂ) (_ : α ≠ 1), F.eigenspace α
    have hcod : Codisjoint (K : Submodule ℂ L) M := by
      rw [codisjoint_iff, eq_top_iff, ← hφ_s_ss.iSup_eigenspace_eq_top, hK_sub]
      exact iSup_le fun α => by
        by_cases hα1 : α = 1
        · subst hα1; exact le_sup_left
        · exact le_sup_of_le_right (le_biSup (fun ν => F.eigenspace ν) hα1)
    have hkill_inv : ∀ u v : L, killingForm ℂ L (φ_s u) (φ_s v) = killingForm ℂ L u v := by
      intro u v
      change LinearMap.trace ℂ L ((LieAlgebra.ad ℂ L (φ_s u)).comp (LieAlgebra.ad ℂ L (φ_s v))) =
        LinearMap.trace ℂ L ((LieAlgebra.ad ℂ L u).comp (LieAlgebra.ad ℂ L v))
      have hconj : (LieAlgebra.ad ℂ L (φ_s u)).comp (LieAlgebra.ad ℂ L (φ_s v)) =
          φ_s.toLinearEquiv.conj ((LieAlgebra.ad ℂ L u).comp (LieAlgebra.ad ℂ L v)) := by
        ext w
        change ⁅φ_s u, ⁅φ_s v, w⁆⁆ = φ_s ⁅u, ⁅v, φ_s.toLinearEquiv.symm w⁆⁆
        rw [φ_s.map_lie, φ_s.map_lie]
        have hw : φ_s (φ_s.toLinearEquiv.symm w) = w := φ_s.toLinearEquiv.apply_symm_apply w
        rw [hw]
      rw [hconj, LinearMap.trace_conj']
    have horth : ∀ m₀ ∈ K, ∀ m₁ ∈ M, killingForm ℂ L m₀ m₁ = 0 := by
      intro m₀ hm₀ m₁ hm₁
      have hm₀_fix : φ_s m₀ = m₀ := by
        simpa [K, Module.End.mem_eigenspace_iff] using hm₀
      induction hm₁ using Submodule.iSup_induction' with
      | mem α w hw =>
        induction hw using Submodule.iSup_induction' with
        | mem hα1 y hy =>
          have hy_eq : φ_s y = α • y := Module.End.mem_eigenspace_iff.mp hy
          have h1 := hkill_inv m₀ y
          rw [hm₀_fix, hy_eq, map_smul] at h1
          have h2 : (α - 1) * killingForm ℂ L m₀ y = 0 := by
            have : α * killingForm ℂ L m₀ y = killingForm ℂ L m₀ y := by simpa using h1
            linear_combination this
          exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hα1)
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    have h1 := LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hcod horth
    simpa [LieAlgebra.IsKilling.ker_killingForm_eq_bot] using h1
  have hK_ab : IsLieAbelian K :=
    LieModule.isLieAbelian_of_ker_traceForm_eq_bot ℂ K L hK_ker
  have hK_jc : ∀ x ∈ K, ∀ x_s : L,
      LieAlgebra.ad ℂ L x_s ∈ Algebra.adjoin ℂ ({LieAlgebra.ad ℂ L x} : Set (Module.End ℂ L)) →
      x_s ∈ K := by
    intro x hx x_s hadj
    have hx_fix : φ_s x = x := by simpa [K, Module.End.mem_eigenspace_iff] using hx
    have hcomm_x : Commute φ_s.toLinearEquiv.toLinearMap (LieAlgebra.ad ℂ L x) := by
      ext w
      change φ_s ⁅x, w⁆ = ⁅x, φ_s w⁆
      rw [φ_s.map_lie, hx_fix]
    have hcomm_xs : Commute φ_s.toLinearEquiv.toLinearMap (LieAlgebra.ad ℂ L x_s) :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute hadj hcomm_x
    have hxs_fix : φ_s x_s = x_s := by
      apply injective_ad L
      ext w
      change ⁅φ_s x_s, w⁆ = ⁅x_s, w⁆
      have h1 := LinearMap.congr_fun hcomm_xs.eq (φ_s.symm w)
      change φ_s ⁅x_s, φ_s.symm w⁆ = ⁅x_s, φ_s (φ_s.symm w)⁆ at h1
      rw [φ_s.map_lie, φ_s.apply_symm_apply] at h1
      exact h1
    change x_s ∈ (autEnd φ_s).eigenspace 1
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact hxs_fix
  have hK_ss : ∀ x ∈ K, (LieAlgebra.ad ℂ L x).IsSemisimple :=
    isSemisimple_ad_of_abelian_nondegenerate K hK_ker hK_jc
  have hr_max : ∀ T : LieSubalgebra ℂ L, T.IsCartanSubalgebra → Module.finrank ℂ T ≤ r := by
    intro T hT
    let : T.IsCartanSubalgebra := hT
    have hT_lt := (charpolyShiftCoeff_rank_bounds b T).1
    by_contra hgt
    push Not at hgt
    exact hφ_cr_ne (hT_lt φ hφ_conn r hgt)
  have hK_cartan : K.IsCartanSubalgebra :=
    isCartanSubalgebra_of_toral_of_finrank_eq b r hr_max K hK_ss hK_fin
  -- Prove `ψ` fixes `K` pointwise!
  have hY_K : Y ∈ K := by
    have hY_φ : φ Y = Y := by
      change ψ (autExp b Y Y) = Y
      have h1 : autExp b Y Y = Y := by
        simpa using exp_adOp_apply_of_eigen b (y := Y) (x := Y) (c := 0) (by simp)
      rw [h1, hYfix]
    have hY_max : Y ∈ (autEnd φ).maxGenEigenspace 1 :=
      Module.End.eigenspace_le_maxGenEigenspace
        ((Module.End.mem_eigenspace_iff (f := autEnd φ)).mpr (by rw [one_smul]; exact hY_φ))
    change Y ∈ (autEnd φ_s).eigenspace 1
    rwa [hφ_s_eig1]
  have hψ_eq_φ_on_K : ∀ h ∈ K, ψ h = φ h := by
    intro h hh
    have hYh : ⁅Y, h⁆ = 0 := by
      have := trivial_lie_zero K K ⟨Y, hY_K⟩ ⟨h, hh⟩
      simpa [Subtype.ext_iff] using this
    have hexp_h : autExp b Y h = h := by
      simpa using exp_adOp_apply_of_eigen b (y := Y) (x := h) (c := 0) (by simpa using hYh)
    change ψ h = ψ (autExp b Y h)
    rw [hexp_h]
  have hψ_inv_K : ∀ h ∈ (K : Submodule ℂ L), ψ.toLinearEquiv.toLinearMap h ∈ (K : Submodule ℂ L) := by
    intro h hh
    change ψ h ∈ K
    rw [hψ_eq_φ_on_K h hh]
    have hh_max : h ∈ (autEnd φ).maxGenEigenspace 1 := by
      rw [← hφ_s_eig1]; exact hh
    change φ h ∈ (autEnd φ_s).eigenspace 1
    rw [hφ_s_eig1]
    exact Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) 1 hh_max
  let ψK : Module.End ℂ K := ψ.toLinearEquiv.toLinearMap.restrict hψ_inv_K
  have hψK_ss : ψK.IsSemisimple := hψ_ss.restrict hψ_inv_K
  have hψK_sub_ss : (ψK - LinearMap.id).IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (Commute.one_right ψK) hψK_ss
      (Module.End.isSemisimple_id (R := ℂ) (M := K))
  have hψK_sub_nil : IsNilpotent (ψK - LinearMap.id) := by
    have hle : (K : Submodule ℂ L) ≤ (autEnd φ).maxGenEigenspace 1 := by
      rw [hK_sub, hφ_s_eig1]
    rw [Module.End.maxGenEigenspace_eq] at hle
    let N := (autEnd φ).maxGenEigenspaceIndex 1
    refine ⟨N, ?_⟩
    ext ⟨h, hh⟩
    have hstep : ∀ k : ℕ, (((ψK - (LinearMap.id : Module.End ℂ K)) ^ k) ⟨h, hh⟩ : L) =
        ((autEnd φ - (1 : ℂ) • (1 : Module.End ℂ L)) ^ k) h := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change ψ (((ψK - (LinearMap.id : Module.End ℂ K)) ^ k) ⟨h, hh⟩ : L) -
            (((ψK - (LinearMap.id : Module.End ℂ K)) ^ k) ⟨h, hh⟩ : L) = _
        rw [hψ_eq_φ_on_K _ (((ψK - (LinearMap.id : Module.End ℂ K)) ^ k) ⟨h, hh⟩).property, ih]
        simp [autEnd]
    rw [hstep N]
    have hmem := hle hh
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hmem
    exact hmem
  have hψK_eq_id : ψK - LinearMap.id = 0 :=
    Module.End.eq_zero_of_isNilpotent_of_isFinitelySemisimple hψK_sub_nil
      hψK_sub_ss.isFinitelySemisimple
  refine ⟨K, hK_cartan, fun h hh => ?_⟩
  have h1 := LinearMap.congr_fun hψK_eq_id ⟨h, hh⟩
  have h2 := congr_arg Subtype.val h1
  change ψ h - h = 0 at h2
  exact sub_eq_zero.mp h2

/-! Section 7: From `ψ|_K = id` to `ψ = autExp b h` and final proof of `H2` -/

lemma exists_bracket_ne_zero_of_root_add (K : LieSubalgebra ℂ L) [K.IsCartanSubalgebra]
    {α β γ : LieModule.Weight ℂ K L}
    (hα : α.IsNonZero) (hβ : β.IsNonZero) (hγ : γ.IsNonZero)
    (hsum : (γ : K → ℂ) = (α : K → ℂ) + (β : K → ℂ)) :
    ∃ x ∈ LieAlgebra.rootSpace K α, ∃ y ∈ LieAlgebra.rootSpace K β, ⁅x, y⁆ ≠ 0 := by
  -- Use the `sl₂`-triple for `-β` acting on the `(-β)`-chain through `γ`: `f' ∈ L_β`, `w ∈ L_α`, `⁅f', w⁆ ≠ 0`.
  obtain ⟨xtop', hxtop', hxtop'_ne⟩ := (LieModule.chainTop (-β) γ).exists_ne_zero
  obtain ⟨h', e', f', isSl2', he', hf'⟩ :=
    LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero (LieModule.Weight.isNonZero_neg.mpr hβ)
  obtain rfl := isSl2'.h_eq_coroot (LieModule.Weight.isNonZero_neg.mpr hβ) he' hf'
  have hprim' : isSl2'.HasPrimitiveVectorWith xtop' (LieAlgebra.IsKilling.chainLength (-β) γ : ℂ) :=
    have htop0 := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace he' hxtop'
    ⟨hxtop'_ne, (LieAlgebra.IsKilling.chainLength_smul (-β) γ hxtop').symm,
      by rwa [LieModule.genWeightSpace_add_chainTop (-β) γ (LieModule.Weight.isNonZero_neg.mpr hβ)] at htop0⟩
  have h1_le_top' : 1 ≤ LieModule.chainTopCoeff (-β) γ := by
    have hne : LieAlgebra.rootSpace K ((1 : ℤ) • ((-β : LieModule.Weight ℂ K L) : K → ℂ) + (γ : K → ℂ)) ≠ ⊥ := by
      have heq : ((1 : ℤ) • ((-β : LieModule.Weight ℂ K L) : K → ℂ) + (γ : K → ℂ)) = (α : K → ℂ) := by
        rw [one_zsmul, LieModule.Weight.coe_neg, hsum]; abel
      rw [heq]
      exact α.genWeightSpace_ne_bot
    have hmem := (LieAlgebra.IsKilling.rootSpace_zsmul_add_ne_bot_iff (-β) γ
      (LieModule.Weight.isNonZero_neg.mpr hβ) 1).mp hne
    omega
  let n' := LieModule.chainTopCoeff (-β) γ
  have hn'_le : n' ≤ LieAlgebra.IsKilling.chainLength (-β) γ :=
    LieAlgebra.IsKilling.chainTopCoeff_le_chainLength (-β) γ
  have hpow'_ne : ((LieModule.toEnd ℂ L L f') ^ n') xtop' ≠ 0 :=
    hprim'.pow_toEnd_f_ne_zero_of_eq_nat rfl hn'_le
  have hf'_mem : f' ∈ LieAlgebra.rootSpace K β := by
    have : (-(-β : LieModule.Weight ℂ K L) : K → ℂ) = (β : K → ℂ) := by simp
    simpa [this] using hf'
  set w : L := ((LieModule.toEnd ℂ L L f') ^ (n' - 1)) xtop'
  have hw_mem : w ∈ LieAlgebra.rootSpace K α := by
    have h1 := LieAlgebra.toEnd_pow_apply_mem hf' hxtop' (n' - 1)
    have hwt : (n' - 1) • (-((-β : LieModule.Weight ℂ K L) : K → ℂ)) +
        (LieModule.chainTop (-β) γ : K → ℂ) = (α : K → ℂ) := by
      rw [LieModule.coe_chainTop', LieModule.Weight.coe_neg, neg_neg]
      ext u
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.mul_apply, nsmul_eq_mul, hsum, n']
      have hcast : ((n' - 1 : ℕ) : ℂ) + 1 = (n' : ℂ) := by exact_mod_cast Nat.sub_add_cancel h1_le_top'
      linear_combination (β u) * hcast
    rwa [hwt] at h1
  have hfw_ne : ⁅f', w⁆ ≠ 0 := by
    have h1 : ⁅f', w⁆ = ((LieModule.toEnd ℂ L L f') ^ n') xtop' := by
      have hn'_eq : (n' - 1) + 1 = n' := Nat.sub_add_cancel h1_le_top'
      conv_rhs => rw [← hn'_eq, pow_succ']
      rfl
    rw [h1]
    exact hpow'_ne
  exact ⟨w, hw_mem, f', hf'_mem, fun h0 => hfw_ne (by rw [← lie_skew, h0, neg_zero])⟩

/-- If `ψ ∈ Aut(L)` fixes a Cartan subalgebra `K` pointwise, then `ψ = autExp b h` for some `h ∈ K`. -/
lemma exists_autExp_of_fix_cartan (b : Module.Basis ι ℂ L)
    (K : LieSubalgebra ℂ L) [K.IsCartanSubalgebra]
    (ψ : L ≃ₗ⁅ℂ⁆ L) (hfix : ∀ h ∈ K, ψ h = h) :
    ∃ h : K, ψ = autExp b (h : L) := by
  classical
  -- Step 1: `ψ` preserves every root space `rootSpace K α`, hence acts on each nonzero root space by a scalar `c α`.
  have hpres : ∀ (α : K → ℂ) {x : L}, x ∈ LieAlgebra.rootSpace K α →
      ψ x ∈ LieAlgebra.rootSpace K α := by
    intro α x hx
    rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace] at hx ⊢
    intro h
    obtain ⟨k, hk⟩ := hx h
    refine ⟨k, ?_⟩
    have hcomm : ∀ m : ℕ, ((LieModule.toEnd ℂ K L h - α h • (1 : Module.End ℂ L)) ^ m) (ψ x) =
        ψ (((LieModule.toEnd ℂ K L h - α h • (1 : Module.End ℂ L)) ^ m) x) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        change ⁅(h : L), ψ _⁆ - α h • ψ _ = ψ (⁅(h : L), _⁆ - α h • _)
        rw [map_sub, map_smul, ψ.map_lie, hfix h.1 h.2, Module.End.one_apply]
    rw [hcomm k, hk, map_zero]
  have hex_scalar : ∀ α : K.root, ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ LieAlgebra.rootSpace K α.1, ψ x = c • x := by
    intro α
    have hnz : α.1.IsNonZero := LieSubalgebra.isNonZero_coe_root α
    obtain ⟨e, he_mem, he_ne⟩ := α.1.exists_ne_zero
    have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one α.1 hnz
    have hspan := (finrank_eq_one_iff_of_nonzero' ⟨e, he_mem⟩ (by simpa using he_ne)).mp h1
    obtain ⟨c, hc⟩ := hspan ⟨ψ e, hpres α.1 he_mem⟩
    have hce : ψ e = c • e := (congr_arg Subtype.val hc).symm
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hce
      exact he_ne (ψ.injective (hce.trans (map_zero ψ).symm))
    refine ⟨c, hc_ne, fun x hx => ?_⟩
    obtain ⟨t, ht⟩ := hspan ⟨x, hx⟩
    have hxt : x = t • e := (congr_arg Subtype.val ht).symm
    rw [hxt, map_smul, hce, smul_comm]
  choose c hc_ne hc_eq using hex_scalar
  -- Step 2: `c` is multiplicative on sums of roots and respects negation.
  have hc_neg : ∀ α : K.root, c ⟨-α.1, by simpa using LieSubalgebra.isNonZero_coe_root α⟩ = (c α)⁻¹ := by
    intro α
    have hnz := LieSubalgebra.isNonZero_coe_root α
    let α' : K.root := ⟨-α.1, by simpa using hnz⟩
    obtain ⟨h, e, f, isSl2, he, hf⟩ := LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hnz
    have h_ne : h ≠ 0 := isSl2.h_ne_zero
    have h_mem_K : h ∈ K := by
      rw [isSl2.h_eq_coroot hnz he hf]
      exact (LieAlgebra.IsKilling.coroot α.1).property
    have hef : ⁅e, f⁆ = h := isSl2.lie_e_f
    have h1 : ψ h = h := hfix h h_mem_K
    have h2 : ψ ⁅e, f⁆ = (c α * c α') • ⁅e, f⁆ := by
      rw [ψ.map_lie, hc_eq α e he, hc_eq α' f hf, smul_lie, lie_smul, smul_smul]
    rw [hef, h1] at h2
    have hmul1 : c α * c α' = 1 := by
      have h3 : (c α * c α' - 1) • h = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right h_ne)
    exact eq_inv_of_mul_eq_one_right hmul1
  have hc_add : ∀ α β γ : K.root, (γ.1 : K → ℂ) = (α.1 : K → ℂ) + (β.1 : K → ℂ) →
      c γ = c α * c β := by
    intro α β γ hsum
    obtain ⟨x, hx, y, hy, hxy_ne⟩ := exists_bracket_ne_zero_of_root_add K
      (LieSubalgebra.isNonZero_coe_root α) (LieSubalgebra.isNonZero_coe_root β)
      (LieSubalgebra.isNonZero_coe_root γ) hsum
    have hxy_mem : ⁅x, y⁆ ∈ LieAlgebra.rootSpace K γ.1 := by
      have h1 := LieAlgebra.mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L K L α.1 β.1 hx hy
      simpa [hsum] using h1
    have h1 : ψ ⁅x, y⁆ = c γ • ⁅x, y⁆ := hc_eq γ ⁅x, y⁆ hxy_mem
    have h2 : ψ ⁅x, y⁆ = (c α * c β) • ⁅x, y⁆ := by
      rw [ψ.map_lie, hc_eq α x hx, hc_eq β y hy, smul_lie, lie_smul, smul_smul]
    have h3 : (c γ - c α * c β) • ⁅x, y⁆ = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hxy_ne)
  -- Step 3: Pick a base `B` of the root system `P := rootSystem K`, choose logarithms on `B.support`,
  -- solve for `h : K`, and prove `Complex.exp (α.1 h) = c α` for all `α : K.root` via `B.induction_add`!
  let P := LieAlgebra.IsKilling.rootSystem (K := ℂ) (L := L) K
  obtain ⟨B⟩ := RootPairing.nonempty_base P
  let dualBasis : Module.Basis B.support ℂ (Module.Dual ℂ K) := B.toWeightBasis
  let Φ : Module.Dual ℂ (Module.Dual ℂ K) :=
    dualBasis.constr ℂ (fun i : B.support => Complex.log (c i.1))
  let h : K := (Module.evalEquiv ℂ K).symm Φ
  have hh_base : ∀ i : K.root, i ∈ B.support → i.1 h = Complex.log (c i) := by
    intro i hi
    have h1 : (Module.evalEquiv ℂ K h) (P.root i) = Φ (P.root i) := by
      simp [h]
    have h2 : Φ (P.root i) = Complex.log (c i) := by
      have hb : dualBasis ⟨i, hi⟩ = P.root i := by simp [dualBasis]
      rw [← hb, Module.Basis.constr_basis]
    simpa [Module.evalEquiv, P] using h1.trans h2
  have hexp_eq : ∀ α : K.root, Complex.exp (α.1 h) = c α := by
    intro α
    refine B.induction_add α (p := fun i => Complex.exp (i.1 h) = c i) ?_ ?_ ?_
    · intro i hi
      have hrefl : P.reflectionPerm i i = ⟨-i.1, by simpa using LieSubalgebra.isNonZero_coe_root i⟩ := by
        apply P.root.injective
        have h1 : P.root (P.reflectionPerm i i) = -P.root i := by
          rw [P.root_reflectionPerm, P.reflection_apply_self]
        simpa [P] using h1
      rw [hrefl, hc_neg i]
      change Complex.exp (-(i.1 h)) = (c i)⁻¹
      rw [Complex.exp_neg, hi]
    · intro i hi
      rw [hh_base i hi, Complex.exp_log (hc_ne i)]
    · intro i j k hroot hi _
      have hsum : (k.1 : K → ℂ) = (i.1 : K → ℂ) + (j.1 : K → ℂ) := by
        ext u
        exact LinearMap.congr_fun hroot u
      have hj : Complex.exp (j.1 h) = c j := by
        rw [hh_base j ‹_›, Complex.exp_log (hc_ne j)]
      rw [hc_add i j k hsum, ← hi, ← hj, ← Complex.exp_add]
      congr 1
      exact congr_fun hsum h
  -- Step 4: Conclude `ψ = autExp b (h : L)` by agreeing on every root space `rootSpace K α`!
  refine ⟨h, ?_⟩
  ext x
  have hx : x ∈ ⨆ α : K → ℂ, (LieAlgebra.rootSpace K α : Submodule ℂ L) := by
    rw [LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top ℂ K L)]
    trivial
  induction hx using Submodule.iSup_induction' with
  | mem α y hy =>
    by_cases hbot : LieAlgebra.rootSpace K α = ⊥
    · rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hy
      simp [hy]
    · by_cases hα0 : α = 0
      · subst hα0
        have hyK : y ∈ K := by
          simpa [LieAlgebra.rootSpace_zero_eq ℂ L K] using hy
        rw [hfix y hyK]
        have hlie0 : ⁅(h : L), y⁆ = 0 := by
          have := trivial_lie_zero K K h ⟨y, hyK⟩
          simpa [Subtype.ext_iff] using this
        simpa using (exp_adOp_apply_of_eigen b (y := (h : L)) (x := y) (c := 0) (by simpa using hlie0)).symm
      · let rα : K.root := ⟨⟨α, hbot⟩, by simpa [LieSubalgebra.root] using (fun h0 => hα0 h0.eq)⟩
        rw [hc_eq rα y hy, ← hexp_eq rα]
        exact (exp_adOp_apply_of_eigen b (y := (h : L)) (x := y) (c := rα.1 h)
          (LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hy h)).symm
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [map_add, h1, h2]

/-- Main theorem proving `OMA.R_mo_320540_R1_H1_R1.H2`. -/
theorem solve_H2 (b : Module.Basis ι ℂ L) (ψ : L ≃ₗ⁅ℂ⁆ L)
    (hψ_conn : OMA.S_mo_320540.IsInIdentityComponent b ψ)
    (hψ_ss : Module.End.IsSemisimple ψ.toLinearEquiv.toLinearMap) :
    ∃ (e : Module.Basis ι ℂ L) (γ : ℝ → (L ≃ₗ⁅ℂ⁆ L)) (u : ι → C(ℝ, ℂ)),
      γ 0 = .refl ∧ γ 1 = ψ ∧ ∀ i t, γ t (e i) = u i t • e i := by
  classical
  obtain ⟨K, hK_cartan, hfix⟩ := exists_cartan_fixed_pointwise b ψ hψ_conn hψ_ss
  let : K.IsCartanSubalgebra := hK_cartan
  obtain ⟨h, hψ_eq⟩ := exists_autExp_of_fix_cartan b K ψ hfix
  have had_ss : (LieAlgebra.ad ℂ L (h : L)).IsSemisimple :=
    LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra h.property
  -- Build a basis of `L` consisting of eigenvectors of `ad ℂ L h`.
  have hds : DirectSum.IsInternal (fun μ : ℂ => (LieAlgebra.ad ℂ L (h : L)).eigenspace μ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieAlgebra.ad ℂ L (h : L)).eigenspaces_iSupIndep
      had_ss.iSup_eigenspace_eq_top
  let e_raw := hds.collectedBasis fun μ => Module.Basis.ofVectorSpace ℂ ((LieAlgebra.ad ℂ L (h : L)).eigenspace μ)
  let eqv := Module.Basis.indexEquiv e_raw b
  let e : Module.Basis ι ℂ L := e_raw.reindex eqv
  let eigVal : ι → ℂ := fun i => (eqv.symm i).1
  have he_eig : ∀ i : ι, ⁅(h : L), e i⁆ = eigVal i • e i := by
    intro i
    have hmem : e i ∈ (LieAlgebra.ad ℂ L (h : L)).eigenspace (eigVal i) := by
      simp only [e, Module.Basis.reindex_apply, e_raw, eigVal]
      exact hds.collectedBasis_mem _ (eqv.symm i)
    exact Module.End.mem_eigenspace_iff.mp hmem
  let γ : ℝ → (L ≃ₗ⁅ℂ⁆ L) := fun t => autExp b ((t : ℂ) • (h : L))
  let u : ι → C(ℝ, ℂ) := fun i =>
    ⟨fun t : ℝ => Complex.exp ((t : ℂ) * eigVal i),
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)⟩
  refine ⟨e, γ, u, ?_, ?_, ?_⟩
  · simp [γ, autExp_zero]
  · simp [γ, hψ_eq]
  · intro i t
    apply exp_adOp_apply_of_eigen b
    rw [smul_lie, he_eig i, smul_smul]

end FinalAssembly

end OMA.P_mo_320540_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_320540_R1_H1_R1.H2 := by
  intro L _ _ _ _ _ ι _ _ b ψ hψ hss
  exact OMA.P_mo_320540_R1_H1_R1_H2.solve_H2 b ψ hψ hss
