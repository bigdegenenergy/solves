import OMAStatements.S_mo_368982_c3

/-!
Proof of `OMA.S_mo_368982_c3.main` (MathOverflow 368982,
https://mathoverflow.net/questions/368982).

The statement reuses `germ`, `axis`, and `fieldConditions` from `mo-368982-c2`
and replaces the existential auxiliary-series condition with an explicit
origin-coefficient criterion using conformal continuation polynomials along rays.
-/

namespace OMA.P_mo_368982_c3

open OMA.S_mo_368982_c3
open scoped Topology BigOperators

/-! Section 0: Basic 1D power series and embeddings -/

def ofRealV {n : ℕ} (x : V n) : Fin n → ℂ := fun k => (x k : ℂ)

def reV {n : ℕ} (z : Fin n → ℂ) : V n := fun k => (z k).re

lemma norm_ofRealV {n : ℕ} (x : V n) : ‖ofRealV x‖ = ‖x‖ := by
  simp only [Pi.norm_def, ofRealV, Complex.nnnorm_real]

lemma norm_ofRealV_sub {n : ℕ} (x y : V n) : ‖ofRealV x - ofRealV y‖ = ‖x - y‖ := by
  have h : ofRealV x - ofRealV y = ofRealV (x - y) := by ext k; simp [ofRealV]
  rw [h, norm_ofRealV]

lemma norm_reV_sub_le {n : ℕ} (z : Fin n → ℂ) (y : V n) :
    ‖reV z - y‖ ≤ ‖z - ofRealV y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  have h1 : ‖(reV z - y) k‖ = |(z k - (y k : ℂ)).re| := by
    simp [reV, Real.norm_eq_abs]
  rw [h1]
  exact le_trans (Complex.abs_re_le_norm _) (norm_le_pi_norm (z - ofRealV y) k)

lemma hasFPowerSeriesOnBall_tsum_pow {𝕜 : Type*} [RCLike 𝕜] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (a : ℕ → F) {r : ℝ} (hr : 0 < r) {C : ℝ}
    (hb : ∀ m : ℕ, ‖a m‖ * r ^ m ≤ C) :
    HasFPowerSeriesOnBall (fun z : 𝕜 => ∑' m : ℕ, z ^ m • a m)
      (fun m => ContinuousMultilinearMap.mkPiRing 𝕜 (Fin m) (a m)) 0 (ENNReal.ofReal r) := by
  let p : FormalMultilinearSeries 𝕜 𝕜 F := fun m => ContinuousMultilinearMap.mkPiRing 𝕜 (Fin m) (a m)
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    let r_nn : NNReal := ⟨r, hr.le⟩
    have hnn : ENNReal.ofReal r = (r_nn : ENNReal) := by
      rw [ENNReal.ofReal]; congr 1; ext; exact Real.coe_toNNReal r hr.le
    rw [hnn]
    refine p.le_radius_of_bound C (r := r_nn) fun m => ?_
    have hnorm : ‖p m‖ = ‖a m‖ := by simp [p, ContinuousMultilinearMap.norm_mkPiRing]
    rw [hnorm]
    exact hb m
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr, fun {y} hy => ?_⟩
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
    ENNReal.ofReal_lt_ofReal_iff hr] at hy
  have hsum_norm : Summable (fun m : ℕ => ‖y ^ m • a m‖) := by
    have hgeom : Summable (fun m : ℕ => C * (‖y‖ / r) ^ m) :=
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hy)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
    rw [norm_smul, norm_pow, div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hr m)]
    calc ‖y‖ ^ m * ‖a m‖ * r ^ m = (‖a m‖ * r ^ m) * ‖y‖ ^ m := by ring
      _ ≤ C * ‖y‖ ^ m := mul_le_mul_of_nonneg_right (hb m) (pow_nonneg (norm_nonneg y) m)
  have hterm : (fun m : ℕ => p m fun _ => y) = fun m : ℕ => y ^ m • a m := by
    ext m
    simp [p, ContinuousMultilinearMap.mkPiRing_apply]
  rw [hterm, zero_add]
  exact hsum_norm.of_norm.hasSum

lemma iteratedDeriv_tsum_pow {𝕜 : Type*} [RCLike 𝕜] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (a : ℕ → F) {r : ℝ} (hr : 0 < r) {C : ℝ}
    (hb : ∀ m : ℕ, ‖a m‖ * r ^ m ≤ C) (k : ℕ) :
    iteratedDeriv k (fun z : 𝕜 => ∑' m : ℕ, z ^ m • a m) 0 = (k.factorial : 𝕜) • a k := by
  have hp := hasFPowerSeriesOnBall_tsum_pow (𝕜 := 𝕜) a hr hb
  rw [iteratedDeriv_eq_iteratedFDeriv, hp.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

/-! Section 1: `logPowCoeff` and `-log (1 - w)` -/

lemma logPowCoeff_nonneg : ∀ m N : ℕ, 0 ≤ logPowCoeff m N
  | 0, N => by
    simp only [logPowCoeff]
    split_ifs <;> norm_num
  | m + 1, N => by
    simp only [logPowCoeff]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (logPowCoeff_nonneg m (N - k))
    positivity

lemma logPowCoeff_eq_zero_of_lt : ∀ {m N : ℕ}, N < m → logPowCoeff m N = 0
  | 0, _, h => by omega
  | m + 1, N, h => by
    simp only [logPowCoeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hlt : N - k < m := by omega
    rw [logPowCoeff_eq_zero_of_lt hlt, mul_zero]

lemma summable_norm_neg_log_series {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun k : ℕ => ‖w ^ k / (k : ℂ)‖) := by
  have hgeom : Summable (fun k : ℕ => ‖w‖ ^ k) := summable_geometric_of_lt_one (norm_nonneg w) hw
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hgeom
  by_cases hk : k = 0
  · subst hk; simp
  · rw [norm_div, norm_pow, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    exact div_le_self (pow_nonneg (norm_nonneg w) k) h1

lemma hasSum_logPowCoeff_and_norm {w : ℂ} (hw : ‖w‖ < 1) :
    ∀ m : ℕ,
      HasSum (fun N : ℕ => (logPowCoeff m N : ℂ) * w ^ N) ((-Complex.log (1 - w)) ^ m) ∧
      Summable (fun N : ℕ => ‖(logPowCoeff m N : ℂ) * w ^ N‖)
  | 0 => by
    constructor
    · simp only [pow_zero]
      have h : (fun N : ℕ => (logPowCoeff 0 N : ℂ) * w ^ N) = fun N => if N = 0 then (1 : ℂ) else 0 := by
        ext N; simp only [logPowCoeff]; split_ifs with hN <;> simp [hN]
      rw [h]
      exact hasSum_ite_eq 0 (1 : ℂ)
    · have h : (fun N : ℕ => ‖(logPowCoeff 0 N : ℂ) * w ^ N‖) = fun N => if N = 0 then (1 : ℝ) else 0 := by
        ext N; simp only [logPowCoeff]; split_ifs with hN <;> simp [hN]
      rw [h]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  | m + 1 => by
    obtain ⟨hm_sum, hm_norm⟩ := hasSum_logPowCoeff_and_norm hw m
    have hlog_sum : HasSum (fun k : ℕ => w ^ k / (k : ℂ)) (-Complex.log (1 - w)) :=
      Complex.hasSum_taylorSeries_neg_log hw
    have hlog_norm : Summable (fun k : ℕ => ‖w ^ k / (k : ℂ)‖) :=
      summable_norm_neg_log_series hw
    have hprod := hasSum_sum_range_mul_of_summable_norm hlog_norm hm_norm
    rw [hlog_sum.tsum_eq, hm_sum.tsum_eq] at hprod
    have hterm : ∀ N : ℕ,
        (∑ k ∈ Finset.range (N + 1), (w ^ k / (k : ℂ)) * ((logPowCoeff m (N - k) : ℂ) * w ^ (N - k))) =
        (logPowCoeff (m + 1) N : ℂ) * w ^ N := by
      intro N
      simp only [logPowCoeff, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast, Finset.sum_mul]
      rw [Finset.range_eq_Ico]
      have h0 : (0 : ℕ) ∈ Finset.Ico 0 (N + 1) := Finset.mem_Ico.mpr ⟨le_rfl, Nat.succ_pos N⟩
      rw [← Finset.add_sum_erase _ _ h0]
      have hzero : (w ^ 0 / ((0 : ℕ) : ℂ)) * ((logPowCoeff m (N - 0) : ℂ) * w ^ (N - 0)) = 0 := by simp
      rw [hzero, zero_add]
      have herase : (Finset.Ico 0 (N + 1)).erase 0 = Finset.Icc 1 N := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [herase]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hpow : w ^ k * w ^ (N - k) = w ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' hk.2]
      calc (w ^ k / (k : ℂ)) * ((logPowCoeff m (N - k) : ℂ) * w ^ (N - k))
          = (1 / (k : ℂ)) * (logPowCoeff m (N - k) : ℂ) * (w ^ k * w ^ (N - k)) := by ring
        _ = (1 / (k : ℂ)) * (logPowCoeff m (N - k) : ℂ) * w ^ N := by rw [hpow]
    have hsum : HasSum (fun N : ℕ => (logPowCoeff (m + 1) N : ℂ) * w ^ N) ((-Complex.log (1 - w)) ^ (m + 1)) := by
      simpa only [hterm, pow_succ'] using hprod
    refine ⟨hsum, ?_⟩
    have hw' : ‖(‖w‖ : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hw
    have hlog_norm' : Summable (fun k : ℕ => ‖((‖w‖ : ℂ) ^ k / (k : ℂ))‖) :=
      summable_norm_neg_log_series hw'
    have hm_norm' : Summable (fun N : ℕ => ‖(logPowCoeff m N : ℂ) * (‖w‖ : ℂ) ^ N‖) := by
      convert hm_norm using 1
      ext N
      simp [norm_pow, Complex.norm_real]
    have hprod_norm := (hasSum_sum_range_mul_of_summable_norm hlog_norm' hm_norm').summable
    have hprod_re : Summable (fun N : ℕ => (∑ k ∈ Finset.range (N + 1),
        ((‖w‖ : ℂ) ^ k / (k : ℂ)) * ((logPowCoeff m (N - k) : ℂ) * (‖w‖ : ℂ) ^ (N - k))).re) :=
      Complex.reCLM.summable hprod_norm
    refine hprod_re.congr fun N => ?_
    have hN : (∑ k ∈ Finset.range (N + 1),
        ((‖w‖ : ℂ) ^ k / (k : ℂ)) * ((logPowCoeff m (N - k) : ℂ) * (‖w‖ : ℂ) ^ (N - k))) =
        (logPowCoeff (m + 1) N : ℂ) * (‖w‖ : ℂ) ^ N := by
      simp only [logPowCoeff, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast, Finset.sum_mul]
      rw [Finset.range_eq_Ico]
      have h0 : (0 : ℕ) ∈ Finset.Ico 0 (N + 1) := Finset.mem_Ico.mpr ⟨le_rfl, Nat.succ_pos N⟩
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [pow_zero, Nat.cast_zero, div_zero, zero_mul, zero_add]
      have herase : (Finset.Ico 0 (N + 1)).erase 0 = Finset.Icc 1 N := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [herase]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hpow : (‖w‖ : ℂ) ^ k * (‖w‖ : ℂ) ^ (N - k) = (‖w‖ : ℂ) ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' hk.2]
      calc ((‖w‖ : ℂ) ^ k / (k : ℂ)) * ((logPowCoeff m (N - k) : ℂ) * (‖w‖ : ℂ) ^ (N - k))
          = (1 / (k : ℂ)) * (logPowCoeff m (N - k) : ℂ) * ((‖w‖ : ℂ) ^ k * (‖w‖ : ℂ) ^ (N - k)) := by ring
        _ = (1 / (k : ℂ)) * (logPowCoeff m (N - k) : ℂ) * (‖w‖ : ℂ) ^ N := by rw [hpow]
    rw [hN, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (logPowCoeff_nonneg (m + 1) N)]

lemma hasSum_logPowCoeff {w : ℂ} (hw : ‖w‖ < 1) (m : ℕ) :
    HasSum (fun N : ℕ => (logPowCoeff m N : ℂ) * w ^ N) ((-Complex.log (1 - w)) ^ m) :=
  (hasSum_logPowCoeff_and_norm hw m).1

lemma summable_norm_logPowCoeff {w : ℂ} (hw : ‖w‖ < 1) (m : ℕ) :
    Summable (fun N : ℕ => ‖(logPowCoeff m N : ℂ) * w ^ N‖) :=
  (hasSum_logPowCoeff_and_norm hw m).2

lemma iteratedDeriv_pow_mul_eq_zero {k : ℕ} {w g : ℂ → ℂ}
    (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = 0) (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv k (fun z => w z ^ (k + 1) * g z) 0 = 0 := by
  suffices ∀ (k m : ℕ) (g : ℂ → ℂ), k < m → AnalyticAt ℂ g 0 →
      iteratedDeriv k (fun z => w z ^ m * g z) 0 = 0 from
    this k (k + 1) g (Nat.lt_succ_self k) hg
  intro k
  induction k with
  | zero =>
    intro m g hm _
    have hm' : m ≠ 0 := by omega
    simp [iteratedDeriv_zero, hw0, zero_pow hm']
  | succ k ih =>
    intro m g hm hg
    rw [iteratedDeriv_succ']
    have heq : deriv (fun z => w z ^ m * g z) =ᶠ[𝓝 0]
        fun z => w z ^ (m - 1) * ((m : ℂ) * deriv w z * g z + w z * deriv g z) := by
      filter_upwards [hw.eventually_analyticAt, hg.eventually_analyticAt] with z hwz hgz
      have h1 : HasDerivAt (fun x => w x ^ m) ((m : ℂ) * w z ^ (m - 1) * deriv w z) z := by
        have h := hwz.differentiableAt.hasDerivAt.fun_pow m
        simpa [mul_comm, mul_assoc] using h
      have h2 : HasDerivAt g (deriv g z) z := hgz.differentiableAt.hasDerivAt
      rw [(h1.fun_mul h2).deriv]
      have hm1 : m = (m - 1) + 1 := by omega
      have hpow : w z ^ m = w z ^ (m - 1) * w z := by conv_lhs => rw [hm1, pow_succ]
      rw [hpow]
      ring
    rw [heq.iteratedDeriv_eq k]
    refine ih (m - 1) (fun z => (m : ℂ) * deriv w z * g z + w z * deriv g z) (by omega) ?_
    exact ((analyticAt_const.mul hw.deriv).mul hg).add (hw.mul hg.deriv)

lemma iteratedDeriv_logPowCoeff_comp_exp {M : ℕ} (hM : 0 < M) (m k : ℕ) :
    iteratedDeriv k (fun ζ : ℂ =>
      ∑ N ∈ Finset.range (k + 1),
        (logPowCoeff m N : ℂ) * (1 - Complex.exp (-(M : ℂ) * ζ)) ^ N) 0 =
    if k = m then (k.factorial : ℂ) * (M : ℂ) ^ m else 0 := by
  let w : ℂ → ℂ := fun ζ => 1 - Complex.exp (-(M : ℂ) * ζ)
  have hw_an : AnalyticAt ℂ w 0 :=
    analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).cexp)
  have hw0 : w 0 = 0 := by simp [w]
  have hhalf_lt : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num
  have hs_half := summable_norm_logPowCoeff hhalf_lt m
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ N : ℕ, ‖(logPowCoeff m N : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ N‖ ≤ C :=
    ⟨∑' N : ℕ, ‖(logPowCoeff m N : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ N‖,
      fun N => Summable.le_tsum hs_half N fun _ _ => norm_nonneg _⟩
  let a : ℕ → ℂ := fun j => (logPowCoeff m (k + 1 + j) : ℂ)
  have ha_bd : ∀ j : ℕ, ‖a j‖ * (1 / 2 : ℝ) ^ j ≤ C * 2 ^ (k + 1) := by
    intro j
    have h1 := hC (k + 1 + j)
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), pow_add] at h1
    have hmul : (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (k + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    have hle : ‖a j‖ * (1 / 2 : ℝ) ^ j =
        (‖logPowCoeff m (k + 1 + j)‖ * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ j)) * 2 ^ (k + 1) := by
      dsimp [a]
      rw [Complex.norm_real]
      calc ‖logPowCoeff m (k + 1 + j)‖ * (1 / 2 : ℝ) ^ j
          = ‖logPowCoeff m (k + 1 + j)‖ * ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ j := by
            rw [hmul, mul_one]
        _ = (‖logPowCoeff m (k + 1 + j)‖ * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ j)) * 2 ^ (k + 1) := by ring
    rw [hle]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  let tail : ℂ → ℂ := fun z => ∑' j : ℕ, z ^ j • a j
  have htail_an : AnalyticAt ℂ tail 0 :=
    (hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) a (by norm_num) ha_bd).analyticAt
  have hcomp_an : AnalyticAt ℂ (fun ζ => tail (w ζ)) 0 := by
    rw [← hw0] at htail_an
    exact htail_an.comp hw_an
  have htail_zero : iteratedDeriv k (fun ζ => w ζ ^ (k + 1) * tail (w ζ)) 0 = 0 :=
    iteratedDeriv_pow_mul_eq_zero hw_an hw0 hcomp_an
  have hev : (fun ζ : ℂ =>
      (∑ N ∈ Finset.range (k + 1), (logPowCoeff m N : ℂ) * w ζ ^ N) +
      w ζ ^ (k + 1) * tail (w ζ)) =ᶠ[𝓝 0] (fun ζ : ℂ => ((M : ℂ) * ζ) ^ m) := by
    have hcont_w : ContinuousAt w 0 := hw_an.continuousAt
    have hsmall_w : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖w ζ‖ < 1 / 2 := by
      have : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (w 0) := by
        rw [hw0]; exact Metric.ball_mem_nhds 0 (by norm_num)
      filter_upwards [hcont_w.eventually this] with ζ hζ
      simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hsmall_im : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ‖ < Real.pi / (2 * (M : ℝ)) := by
      have hpos : 0 < Real.pi / (2 * (M : ℝ)) := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hpos] with ζ hζ
      simpa [Metric.mem_ball, dist_zero_right] using hζ
    filter_upwards [hsmall_w, hsmall_im] with ζ hζw hζim
    have hζw1 : ‖w ζ‖ < 1 := lt_trans hζw (by norm_num)
    have hfull := hasSum_logPowCoeff hζw1 m
    have hsplit := hfull.summable.sum_add_tsum_nat_add (k + 1)
    rw [hfull.tsum_eq] at hsplit
    have hlog : -Complex.log (1 - w ζ) = (M : ℂ) * ζ := by
      have h1 : 1 - w ζ = Complex.exp (-(M : ℂ) * ζ) := by simp [w]
      rw [h1]
      have him_abs : |(-(M : ℂ) * ζ).im| < Real.pi := by
        have hle : |(-(M : ℂ) * ζ).im| ≤ ‖-(M : ℂ) * ζ‖ := Complex.abs_im_le_norm _
        have hnorm : ‖-(M : ℂ) * ζ‖ = (M : ℝ) * ‖ζ‖ := by simp
        have hlt : (M : ℝ) * ‖ζ‖ < Real.pi / 2 := by
          have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          calc (M : ℝ) * ‖ζ‖ < (M : ℝ) * (Real.pi / (2 * (M : ℝ))) :=
                mul_lt_mul_of_pos_left hζim hMpos
            _ = Real.pi / 2 := by field_simp
        linarith [Real.pi_pos]
      rw [abs_lt] at him_abs
      rw [Complex.log_exp him_abs.1 him_abs.2.le]
      ring
    rw [hlog] at hsplit
    have htail_eq : ∑' j : ℕ, (logPowCoeff m (j + (k + 1)) : ℂ) * w ζ ^ (j + (k + 1)) =
        w ζ ^ (k + 1) * tail (w ζ) := by
      dsimp [tail, a]
      rw [← tsum_mul_left]
      congr 1; ext j
      rw [add_comm j (k + 1), pow_add]
      ring
    rw [← htail_eq, hsplit]
  have hdiff_eq : (fun ζ : ℂ =>
      ∑ N ∈ Finset.range (k + 1), (logPowCoeff m N : ℂ) * w ζ ^ N) =ᶠ[𝓝 0]
      (fun ζ : ℂ => ((M : ℂ) * ζ) ^ m - w ζ ^ (k + 1) * tail (w ζ)) := by
    filter_upwards [hev] with ζ hζ
    exact eq_sub_of_add_eq hζ
  change iteratedDeriv k (fun ζ : ℂ => ∑ N ∈ Finset.range (k + 1), (logPowCoeff m N : ℂ) * w ζ ^ N) 0 = _
  rw [hdiff_eq.iteratedDeriv_eq k]
  have hcd1 : ContDiffAt ℂ k (fun ζ : ℂ => ((M : ℂ) * ζ) ^ m) 0 :=
    ((contDiffAt_const.mul contDiffAt_id).pow m)
  have hcd2 : ContDiffAt ℂ k (fun ζ : ℂ => w ζ ^ (k + 1) * tail (w ζ)) 0 :=
    ((hw_an.pow (k + 1)).mul hcomp_an).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_sub hcd1 hcd2, htail_zero, sub_zero]
  have hpow_eq : (fun ζ : ℂ => ((M : ℂ) * ζ) ^ m) = fun ζ : ℂ => (M : ℂ) ^ m * ζ ^ m := by
    ext ζ; rw [mul_pow]
  rw [hpow_eq, iteratedDeriv_const_mul_field]
  have hmono : iteratedDeriv k (fun ζ : ℂ => ζ ^ m) 0 = if k = m then (k.factorial : ℂ) else 0 := by
    let e : ℕ → ℂ := fun j => if j = m then 1 else 0
    have he_bd : ∀ j : ℕ, ‖e j‖ * (1 : ℝ) ^ j ≤ 1 := by
      intro j; simp [e]; split_ifs <;> norm_num
    have htsum : (fun ζ : ℂ => ∑' j : ℕ, ζ ^ j • e j) = fun ζ : ℂ => ζ ^ m := by
      ext ζ
      have : (fun j : ℕ => ζ ^ j • e j) = fun j : ℕ => if j = m then ζ ^ m else 0 := by
        ext j; simp only [e]; split_ifs with h <;> simp [h]
      rw [this, tsum_ite_eq]
    have hres := iteratedDeriv_tsum_pow (𝕜 := ℂ) e one_pos he_bd k
    rw [htsum] at hres
    simpa [e] using hres
  rw [hmono]
  split_ifs <;> ring

/-! Section 2: Complex `contPolyC` and Bernstein Inequality -/

noncomputable def contPolyC {n : ℕ} (c : Coeff n) (M N : ℕ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ m ∈ Finset.range (N + 1),
    ((logPowCoeff m N / (M : ℝ) ^ m : ℝ) : ℂ) *
      ∑ j ∈ multiIndicesOfDegree n m, (c j i : ℂ) * ∏ k : Fin n, z k ^ j k

lemma contPolyC_ofReal {n : ℕ} (c : Coeff n) (M N : ℕ) (x : V n) (i : Fin n) :
    contPolyC c M N (ofRealV x) i = (contPoly c M N x i : ℂ) := by
  simp [contPolyC, contPoly, ofRealV]

lemma bernstein_1d (N : ℕ) (a : ℕ → ℂ) {B r : ℝ} (_hB : 0 ≤ B) (hr : 1 < r)
    (hbound : ∀ t : ℝ, |t| ≤ 1 → ‖∑ k ∈ Finset.range (N + 1), a k * (t : ℂ) ^ k‖ ≤ B) :
    ∀ w : ℂ, ‖w‖ ≤ (r - r⁻¹) / 2 →
      ‖∑ k ∈ Finset.range (N + 1), a k * w ^ k‖ ≤ B * r ^ N := by
  intro w hw
  let g : ℂ → ℂ := fun u =>
    ∑ k ∈ Finset.range (N + 1), a k * ((u ^ 2 + 1) / 2) ^ k * u ^ (N - k)
  have hg_diff : Differentiable ℂ g := by
    refine Differentiable.fun_sum fun k _ => ?_
    exact ((differentiable_const _).mul
      ((((differentiable_id.pow 2).add (differentiable_const 1)).div_const 2).pow k)).mul
      (differentiable_id.pow (N - k))
  have hg_frontier : ∀ u ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g u‖ ≤ B := by
    intro u hu
    rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hu
    have hu_inv : (u ^ 2 + 1) / 2 = (u.re : ℂ) * u := by
      have hmul : u * starRingEnd ℂ u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
      have hadd : u + starRingEnd ℂ u = 2 * (u.re : ℂ) := by
        simpa [mul_comm] using Complex.add_conj u
      calc (u ^ 2 + 1) / 2 = (u ^ 2 + u * starRingEnd ℂ u) / 2 := by rw [hmul]
        _ = (u + starRingEnd ℂ u) / 2 * u := by ring
        _ = (2 * (u.re : ℂ)) / 2 * u := by rw [hadd]
        _ = (u.re : ℂ) * u := by ring
    have hg_eq : g u = u ^ N * ∑ k ∈ Finset.range (N + 1), a k * (u.re : ℂ) ^ k := by
      simp only [g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hu_inv, mul_pow]
      calc a k * ((u.re : ℂ) ^ k * u ^ k) * u ^ (N - k)
          = (u ^ k * u ^ (N - k)) * (a k * (u.re : ℂ) ^ k) := by ring
        _ = u ^ N * (a k * (u.re : ℂ) ^ k) := by rw [← pow_add, Nat.add_sub_cancel' hkN]
    rw [hg_eq, norm_mul, norm_pow, hu, one_pow, one_mul]
    exact hbound u.re (by simpa [hu] using Complex.abs_re_le_norm u)
  have hg_le : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖g u‖ ≤ B := by
    intro u hu
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hg_diff.differentiableOn.diffContOnCl hg_frontier ?_
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
    exact hu
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d * d = w ^ 2 - 1 := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 1) (by omega : 0 < 2)
    exact ⟨d, by simpa [sq] using hd⟩
  have hprod : (w + d) * (w - d) = 1 := by linear_combination -hd
  have hnorm_prod : ‖w + d‖ * ‖w - d‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  have hex : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u ≠ 0 ∧ u ^ 2 + 1 = 2 * w * u := by
    by_cases h1 : ‖w + d‖ ≤ 1
    · refine ⟨w + d, h1, ?_, ?_⟩
      · intro hz; rw [hz, zero_mul] at hprod; exact zero_ne_one hprod
      · linear_combination hd
    · push Not at h1
      have h2 : ‖w - d‖ ≤ 1 := by nlinarith [norm_nonneg (w - d)]
      refine ⟨w - d, h2, ?_, ?_⟩
      · intro hz; rw [hz, mul_zero] at hprod; exact zero_ne_one hprod
      · linear_combination hd
  obtain ⟨u, hu_le, hu_ne, hu_eq⟩ := hex
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hu_inv_eq : u + u⁻¹ = 2 * w := by
    have h1 : (u ^ 2 + 1) / u = 2 * w := by rw [hu_eq]; field_simp
    calc u + u⁻¹ = (u ^ 2 + 1) / u := by field_simp
      _ = 2 * w := h1
  have hu_inv_le : ‖u‖⁻¹ ≤ r := by
    have htri : ‖u‖⁻¹ - ‖u‖ ≤ 2 * ‖w‖ := by
      have h1 : ‖u⁻¹‖ - ‖u‖ ≤ ‖u⁻¹ + u‖ := by
        have := norm_sub_norm_le u⁻¹ (-u)
        simpa [sub_neg_eq_add] using this
      rw [norm_inv, add_comm, hu_inv_eq, norm_mul, Complex.norm_ofNat] at h1
      exact h1
    have hr_pos : 0 < r := lt_trans zero_lt_one hr
    have h2 : ‖u‖⁻¹ - ‖u‖ ≤ r - r⁻¹ := by linarith
    have h3 : (r - ‖u‖⁻¹) * (1 + (r * ‖u‖⁻¹)⁻¹) ≥ 0 := by
      have hcalc : (r - ‖u‖⁻¹) * (1 + (r * ‖u‖⁻¹)⁻¹) = (r - r⁻¹) - (‖u‖⁻¹ - ‖u‖) := by
        field_simp
        ring
      rw [hcalc]
      linarith
    have hpos : 0 < 1 + (r * ‖u‖⁻¹)⁻¹ := by positivity
    nlinarith
  have hg_val : g u = u ^ N * ∑ k ∈ Finset.range (N + 1), a k * w ^ k := by
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdiv : (u ^ 2 + 1) / 2 = w * u := by rw [hu_eq]; ring
    rw [hdiv, mul_pow]
    calc a k * (w ^ k * u ^ k) * u ^ (N - k)
        = (u ^ k * u ^ (N - k)) * (a k * w ^ k) := by ring
      _ = u ^ N * (a k * w ^ k) := by rw [← pow_add, Nat.add_sub_cancel' hkN]
  have hnorm_g : ‖u‖ ^ N * ‖∑ k ∈ Finset.range (N + 1), a k * w ^ k‖ ≤ B := by
    rw [← norm_pow, ← norm_mul, ← hg_val]
    exact hg_le u hu_le
  calc ‖∑ k ∈ Finset.range (N + 1), a k * w ^ k‖
      = (‖u‖⁻¹) ^ N * (‖u‖ ^ N * ‖∑ k ∈ Finset.range (N + 1), a k * w ^ k‖) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu_pos.ne', one_pow, one_mul]
    _ ≤ r ^ N * B := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) hu_inv_le N) hnorm_g (by positivity) (by positivity)
    _ = B * r ^ N := mul_comm _ _

lemma bernstein_nd {n N : ℕ} (S : Finset (Fin n → ℕ)) (coeff : (Fin n → ℕ) → ℂ)
    (hdeg : ∀ j ∈ S, ∀ k : Fin n, j k ≤ N)
    (x₀ : Fin n → ℝ) {ρ B r : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hr : 1 < r)
    (hbound : ∀ x : Fin n → ℝ, (∀ k : Fin n, |x k - x₀ k| ≤ ρ) →
      ‖∑ j ∈ S, coeff j * ∏ k : Fin n, (x k : ℂ) ^ j k‖ ≤ B) :
    ∀ z : Fin n → ℂ, (∀ k : Fin n, ‖z k - (x₀ k : ℂ)‖ ≤ ρ * ((r - r⁻¹) / 2)) →
      ‖∑ j ∈ S, coeff j * ∏ k : Fin n, z k ^ j k‖ ≤ B * r ^ (n * N) := by
  have hstep : ∀ (s : ℕ), s ≤ n →
      ∀ z : Fin n → ℂ,
        (∀ k : Fin n, (k : ℕ) < s → ‖z k - (x₀ k : ℂ)‖ ≤ ρ * ((r - r⁻¹) / 2)) →
        (∀ k : Fin n, s ≤ (k : ℕ) → ∃ t : ℝ, z k = (t : ℂ) ∧ |t - x₀ k| ≤ ρ) →
        ‖∑ j ∈ S, coeff j * ∏ k : Fin n, z k ^ j k‖ ≤ B * r ^ (s * N) := by
    intro s
    induction s with
    | zero =>
      intro _ z _ hreal
      have hx : ∀ k : Fin n, ∃ t : ℝ, z k = (t : ℂ) ∧ |t - x₀ k| ≤ ρ := fun k => hreal k (Nat.zero_le _)
      choose x hx_eq hx_bd using hx
      have hzeq : z = fun k => (x k : ℂ) := funext hx_eq
      rw [hzeq]
      simpa using hbound x hx_bd
    | succ s ih =>
      intro hs z hlt hge
      let k₀ : Fin n := ⟨s, hs⟩
      let P : ℂ → ℂ := fun w =>
        ∑ j ∈ S, coeff j * ∏ k : Fin n,
          (Function.update z k₀ ((x₀ k₀ : ℂ) + (ρ : ℂ) * w) k) ^ j k
      have hpoly : ∃ a : ℕ → ℂ, ∀ w : ℂ, P w = ∑ d ∈ Finset.range (N + 1), a d * w ^ d := by
        let a : ℕ → ℂ := fun d =>
          ∑ j ∈ S, coeff j *
            (∏ k ∈ Finset.univ.erase k₀, z k ^ j k) *
            if d ≤ j k₀ then ((j k₀).choose d : ℂ) * (x₀ k₀ : ℂ) ^ (j k₀ - d) * (ρ : ℂ) ^ d else 0
        refine ⟨a, fun w => ?_⟩
        dsimp [P, a]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hsplit : (∏ k : Fin n, Function.update z k₀ ((x₀ k₀ : ℂ) + (ρ : ℂ) * w) k ^ j k) =
            (∏ k ∈ Finset.univ.erase k₀, z k ^ j k) * ((x₀ k₀ : ℂ) + (ρ : ℂ) * w) ^ j k₀ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun k hk => ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
          · simp
        rw [hsplit]
        have hbin : ((x₀ k₀ : ℂ) + (ρ : ℂ) * w) ^ j k₀ =
            ∑ d ∈ Finset.range (N + 1),
              (if d ≤ j k₀ then ((j k₀).choose d : ℂ) * (x₀ k₀ : ℂ) ^ (j k₀ - d) * (ρ : ℂ) ^ d else 0) * w ^ d := by
          rw [add_comm, add_pow]
          have hsub : Finset.range (j k₀ + 1) ⊆ Finset.range (N + 1) :=
            Finset.range_mono (Nat.succ_le_succ (hdeg j hj k₀))
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun d hd => ?_
            have hdle : d ≤ j k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            rw [if_pos hdle, mul_pow]
            ring
          · intro d _ hnot
            have : ¬ d ≤ j k₀ := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
            simp [this]
        rw [hbin, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      obtain ⟨a, ha⟩ := hpoly
      have hP_real : ∀ t : ℝ, |t| ≤ 1 → ‖P (t : ℂ)‖ ≤ B * r ^ (s * N) := by
        intro t ht
        refine ih (Nat.le_of_succ_le hs) (Function.update z k₀ ((x₀ k₀ : ℂ) + (ρ : ℂ) * (t : ℂ))) ?_ ?_
        · intro k hk
          have hne : k ≠ k₀ := fun h => by subst h; exact lt_irrefl s hk
          rw [Function.update_of_ne hne]
          exact hlt k (Nat.lt_succ_of_lt hk)
        · intro k hk
          by_cases hkeq : k = k₀
          · subst hkeq
            refine ⟨x₀ k₀ + ρ * t, by simp, ?_⟩
            have : x₀ k₀ + ρ * t - x₀ k₀ = ρ * t := by ring
            rw [this, abs_mul, abs_of_pos hρ]
            nlinarith
          · rw [Function.update_of_ne hkeq]
            have hge' : s + 1 ≤ (k : ℕ) := by
              have : (k : ℕ) ≠ s := fun h => hkeq (Fin.ext h)
              omega
            exact hge k hge'
      let w₀ : ℂ := (z k₀ - (x₀ k₀ : ℂ)) / (ρ : ℂ)
      have hw₀ : ‖w₀‖ ≤ (r - r⁻¹) / 2 := by
        dsimp [w₀]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ, mul_comm]
        exact hlt k₀ (Nat.lt_succ_self s)
      have hP_w₀ : P w₀ = ∑ j ∈ S, coeff j * ∏ k : Fin n, z k ^ j k := by
        dsimp [P, w₀]
        have hupd : Function.update z k₀ ((x₀ k₀ : ℂ) + (ρ : ℂ) * ((z k₀ - (x₀ k₀ : ℂ)) / (ρ : ℂ))) = z := by
          have hne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
          have : (x₀ k₀ : ℂ) + (ρ : ℂ) * ((z k₀ - (x₀ k₀ : ℂ)) / (ρ : ℂ)) = z k₀ := by
            field_simp; ring
          rw [this, Function.update_eq_self]
        rw [hupd]
      rw [← hP_w₀, ha w₀]
      have hBs : 0 ≤ B * r ^ (s * N) := by positivity
      have hbern := bernstein_1d N a hBs hr (fun t ht => by simpa [ha] using hP_real t ht) w₀ hw₀
      calc ‖∑ d ∈ Finset.range (N + 1), a d * w₀ ^ d‖
          ≤ B * r ^ (s * N) * r ^ N := hbern
        _ = B * r ^ ((s + 1) * N) := by rw [mul_assoc, ← pow_add, Nat.succ_mul]
  intro z hz
  exact hstep n le_rfl z (fun k _ => hz k) (fun k hk => absurd k.isLt (not_lt.mpr hk))

def multiIndicesBox (n N : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ : Fin n => Finset.range (N + 1)

lemma mem_multiIndicesOfDegree_iff {n m : ℕ} {β : Fin n → ℕ} :
    β ∈ multiIndicesOfDegree n m ↔ ∑ k : Fin n, β k = m := by
  simp only [multiIndicesOfDegree, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h k
  have hle : β k ≤ ∑ j : Fin n, β j :=
    Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  omega

lemma contPolyC_eq_box_sum {n : ℕ} (c : Coeff n) (M N : ℕ) (z : Fin n → ℂ) (i : Fin n) :
    contPolyC c M N z i =
      ∑ j ∈ multiIndicesBox n N,
        (((logPowCoeff (∑ k : Fin n, j k) N / (M : ℝ) ^ (∑ k : Fin n, j k) : ℝ) : ℂ) * (c j i : ℂ)) *
          ∏ k : Fin n, z k ^ j k := by
  dsimp only [contPolyC]
  have hbox : (multiIndicesBox n N).filter (fun j => ∑ k : Fin n, j k ≤ N) ⊆ multiIndicesBox n N :=
    Finset.filter_subset _ _
  rw [← Finset.sum_subset hbox]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin n → ℕ => ∑ k : Fin n, j k)
      (t := Finset.range (N + 1)) (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Finset.mul_sum]
    have hset : ((multiIndicesBox n N).filter (fun j => ∑ k : Fin n, j k ≤ N)).filter
        (fun j => ∑ k : Fin n, j k = m) = multiIndicesOfDegree n m := by
      ext j
      simp only [Finset.mem_filter, multiIndicesBox, Fintype.mem_piFinset, Finset.mem_range,
        mem_multiIndicesOfDegree_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        refine ⟨⟨fun k => ?_, by omega⟩, h⟩
        have hle := Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        omega
    rw [hset]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_multiIndicesOfDegree_iff.mp hj]
    ring
  · intro j _ hnot
    have hgt : N < ∑ k : Fin n, j k := by
      by_contra h; push Not at h; exact hnot (Finset.mem_filter.mpr ⟨‹_›, h⟩)
    rw [logPowCoeff_eq_zero_of_lt hgt]
    simp

lemma complex_bound_of_real_bound {n : ℕ} (c : Coeff n) (x₀ : V n) {M : ℕ} {R ρ C : ℝ}
    (hM : 0 < M) (hR : 1 - Real.exp (-(M : ℝ)) < R) (hρ : 0 < ρ)
    (hbound : ∀ (N : ℕ) (x : V n), ‖x - x₀‖ < ρ → ‖contPoly c M N x‖ * R ^ N ≤ C) :
    ∃ (Rc ρc : ℝ), 1 - Real.exp (-(M : ℝ)) < Rc ∧ 0 < ρc ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (z : Fin n → ℂ), ‖z - ofRealV x₀‖ < ρc → ‖contPolyC c M N z‖ * Rc ^ N ≤ C := by
  have hwM_pos : 0 < 1 - Real.exp (-(M : ℝ)) := by
    have : Real.exp (-(M : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr hM))
    linarith
  have hR_pos : 0 < R := lt_trans hwM_pos hR
  have hC_nonneg : 0 ≤ C := by
    have h0 := hbound 0 x₀ (by simpa using hρ)
    have : 0 ≤ ‖contPoly c M 0 x₀‖ * R ^ 0 := by positivity
    linarith
  have hratio_gt : 1 < R / (1 - Real.exp (-(M : ℝ))) := (one_lt_div hwM_pos).mpr hR
  have hex_r : ∃ r : ℝ, 1 < r ∧ r ^ n < R / (1 - Real.exp (-(M : ℝ))) := by
    have hcont : Continuous (fun r : ℝ => r ^ n) := continuous_pow n
    have hmem : Set.Iio (R / (1 - Real.exp (-(M : ℝ)))) ∈ 𝓝 ((1 : ℝ) ^ n) := by
      rw [one_pow]; exact Iio_mem_nhds hratio_gt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hcont.continuousAt hmem)
    refine ⟨1 + δ / 2, by linarith, hδ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : 1 + δ / 2 - 1 = δ / 2 := by ring
    rw [this, abs_of_pos (by positivity)]
    linarith
  obtain ⟨r, hr1, hrn⟩ := hex_r
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  let Rc : ℝ := R / r ^ n
  have hRc_gt : 1 - Real.exp (-(M : ℝ)) < Rc := by
    dsimp [Rc]
    rw [lt_div_iff₀ (pow_pos hr_pos n)]
    have h1 := (lt_div_iff₀ hwM_pos).mp hrn
    linarith
  let ρc : ℝ := (ρ / 2) * ((r - r⁻¹) / 2)
  have hρc_pos : 0 < ρc := by
    have hr_sub : 0 < r - r⁻¹ := by
      have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
      linarith
    positivity
  refine ⟨Rc, ρc, hRc_gt, hρc_pos, hC_nonneg, fun N z hz => ?_⟩
  have hB_nonneg : 0 ≤ C / R ^ N := div_nonneg hC_nonneg (pow_nonneg hR_pos.le N)
  have hnorm_le : ‖contPolyC c M N z‖ ≤ (C / R ^ N) * r ^ (n * N) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [contPolyC_eq_box_sum]
    refine bernstein_nd (multiIndicesBox n N)
      (fun j => (((logPowCoeff (∑ k : Fin n, j k) N / (M : ℝ) ^ (∑ k : Fin n, j k) : ℝ) : ℂ) * (c j i : ℂ)))
      (fun j hj k => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hj k)))
      x₀ (by positivity : 0 < ρ / 2) hB_nonneg hr1 ?_ z ?_
    · intro x hx
      rw [← contPolyC_eq_box_sum]
      change ‖contPolyC c M N (ofRealV x) i‖ ≤ C / R ^ N
      rw [contPolyC_ofReal, Complex.norm_real]
      have hx_norm : ‖x - x₀‖ < ρ := by
        have hle : ‖x - x₀‖ ≤ ρ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => by
          simpa [Real.norm_eq_abs] using hx k
        linarith
      have hbd := hbound N x hx_norm
      have hi : ‖contPoly c M N x i‖ ≤ ‖contPoly c M N x‖ := norm_le_pi_norm _ i
      rw [le_div_iff₀ (pow_pos hR_pos N)]
      exact le_trans (mul_le_mul_of_nonneg_right hi (pow_nonneg hR_pos.le N)) hbd
    · intro k
      have hk := lt_of_le_of_lt (norm_le_pi_norm (z - ofRealV x₀) k) hz
      simpa [ofRealV, ρc] using hk.le
  calc ‖contPolyC c M N z‖ * Rc ^ N
      ≤ ((C / R ^ N) * r ^ (n * N)) * (R / r ^ n) ^ N :=
        mul_le_mul_of_nonneg_right hnorm_le (pow_nonneg (by positivity) N)
    _ = C := by
        rw [div_pow, ← pow_mul]
        have hRne : R ^ N ≠ 0 := pow_ne_zero N hR_pos.ne'
        have hrne : r ^ (n * N) ≠ 0 := pow_ne_zero (n * N) hr_pos.ne'
        field_simp

/-! Section 3: Torus orthogonality, polydisk Cauchy, multivariate power series, and shift expansion -/

lemma integral_exp_int_mul_I (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
    if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have h2pi : Complex.exp (Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      have : Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h2pi]

lemma norm_coeff_le_of_poly_bound_1d (S : Finset ℕ) (a : ℕ → ℂ) {τ B : ℝ}
    (hτ : 0 < τ) (_hB : 0 ≤ B)
    (hbound : ∀ w : ℂ, ‖w‖ = τ → ‖∑ k ∈ S, a k * w ^ k‖ ≤ B) :
    ∀ k₀ ∈ S, ‖a k₀‖ * τ ^ k₀ ≤ B := by
  intro k₀ hk₀
  let f : ℝ → ℂ := fun θ =>
    (∑ k ∈ S, a k * ((τ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
      Complex.exp (-(Complex.I * (k₀ : ℂ) * (θ : ℂ)))
  have hf_eq : ∀ θ : ℝ, f θ =
      ∑ k ∈ S, (a k * (τ : ℂ) ^ k) * Complex.exp (Complex.I * (((k : ℤ) - (k₀ : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    dsimp [f]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← Complex.exp_nat_mul]
    calc a k * ((τ : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ)))) *
          Complex.exp (-(Complex.I * (k₀ : ℂ) * (θ : ℂ)))
        = (a k * (τ : ℂ) ^ k) *
            (Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
             Complex.exp (-(Complex.I * (k₀ : ℂ) * (θ : ℂ)))) := by ring
      _ = (a k * (τ : ℂ) ^ k) * Complex.exp (Complex.I * (((k : ℤ) - (k₀ : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) = (2 * Real.pi : ℂ) * (a k₀ * (τ : ℂ) ^ k₀) := by
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ k ∈ S, (a k * (τ : ℂ) ^ k) * Complex.exp (Complex.I * (((k : ℤ) - (k₀ : ℤ) : ℤ) : ℂ) * (θ : ℂ)) :=
      intervalIntegral.integral_congr fun θ _ => hf_eq θ
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      have hsingle : (∑ k ∈ S, (a k * (τ : ℂ) ^ k) *
            if (k : ℤ) - (k₀ : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
          (a k₀ * (τ : ℂ) ^ k₀) * (2 * Real.pi : ℂ) := by
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hne
          have : (k : ℤ) - (k₀ : ℤ) ≠ 0 := by omega
          simp [this]
        · intro h; exact absurd hk₀ h
      rw [hsingle, mul_comm]
    · intro k _
      exact (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hf_norm : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖f θ‖ ≤ B := by
    intro θ _
    dsimp [f]
    rw [norm_mul]
    have h1 : ‖Complex.exp (-(Complex.I * (k₀ : ℂ) * (θ : ℂ)))‖ = 1 := by
      have : -(Complex.I * (k₀ : ℂ) * (θ : ℂ)) = ((-((k₀ : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(τ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = τ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [h1, mul_one]
    exact hbound _ h2
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hf_norm
  rw [hint_eq] at hle
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm_lhs : ‖(2 * Real.pi : ℂ) * (a k₀ * (τ : ℂ) ^ k₀)‖ = (2 * Real.pi) * (‖a k₀‖ * τ ^ k₀) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hτ.le]
  rw [hnorm_lhs, sub_zero, abs_of_pos h2pi_pos] at hle
  nlinarith

lemma sum_split_head_tail {n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin (n + 1) → ℕ)) (a : (Fin (n + 1) → ℕ) → R) (w : R) (h_tail : Fin n → R) :
    (∑ d ∈ S.image (fun β => β 0),
      (∑ γ ∈ S.image Fin.tail,
        (if Fin.cons d γ ∈ S then a (Fin.cons d γ) else 0) * ∏ k : Fin n, h_tail k ^ γ k) * w ^ d) =
    ∑ β ∈ S, a β * ∏ k : Fin (n + 1), Fin.cons w h_tail k ^ β k := by
  let S_tail : Finset (Fin n → ℕ) := S.image Fin.tail
  let K : Finset ℕ := S.image (fun β => β 0)
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_product']
  have hsub : (K ×ˢ S_tail).filter (fun p => Fin.cons p.1 p.2 ∈ S) ⊆ K ×ˢ S_tail :=
    Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun p _ => Fin.cons (α := fun _ => ℕ) p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      have h0 : p₁.1 = p₂.1 := by simpa using congr_fun h 0
      have ht : p₁.2 = p₂.2 := funext fun j => by simpa using congr_fun h j.succ
      exact Prod.ext h0 ht
    · intro β hβ
      refine ⟨(β 0, Fin.tail β), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hβ, Finset.mem_image_of_mem _ hβ⟩, ?_⟩, Fin.cons_self_tail β⟩
      simpa [Fin.cons_self_tail] using hβ
    · intro p hp
      rw [if_pos (Finset.mem_filter.mp hp).2, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
  · intro p _ hnot
    have hnotS : Fin.cons p.1 p.2 ∉ S := fun hS =>
      hnot (Finset.mem_filter.mpr ⟨‹_›, hS⟩)
    simp [hnotS]

lemma norm_coeff_le_of_poly_bound {n : ℕ} :
    ∀ (S : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℂ)
      {τ B : ℝ}, 0 < τ → 0 ≤ B →
      (∀ h : Fin n → ℂ, (∀ k : Fin n, ‖h k‖ = τ) →
        ‖∑ β ∈ S, a β * ∏ k : Fin n, h k ^ β k‖ ≤ B) →
      ∀ β₀ ∈ S, ‖a β₀‖ * τ ^ (∑ k : Fin n, β₀ k) ≤ B := by
  induction n with
  | zero =>
    intro S a τ B _ _ hbound β₀ hβ₀
    have hS : S = {β₀} := by
      ext β
      have huniq : β = β₀ := funext fun k => Fin.elim0 k
      simp [huniq, hβ₀]
    have h0 := hbound (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    simpa [hS] using h0
  | succ n ih =>
    intro S a τ B hτ hB hbound β₀ hβ₀
    let S_tail : Finset (Fin n → ℕ) := S.image Fin.tail
    let K : Finset ℕ := S.image (fun β => β 0)
    let a_tail : (Fin n → ℕ) → ℂ := fun γ => if Fin.cons (β₀ 0) γ ∈ S then a (Fin.cons (β₀ 0) γ) else 0
    have hbound_tail : ∀ h_tail : Fin n → ℂ, (∀ k : Fin n, ‖h_tail k‖ = τ) →
        ‖∑ γ ∈ S_tail, a_tail γ * ∏ k : Fin n, h_tail k ^ γ k‖ ≤ B / τ ^ (β₀ 0) := by
      intro h_tail hh_tail
      let c1 : ℕ → ℂ := fun d =>
        ∑ γ ∈ S_tail, (if Fin.cons d γ ∈ S then a (Fin.cons d γ) else 0) *
          ∏ k : Fin n, h_tail k ^ γ k
      have h1d : ∀ w : ℂ, ‖w‖ = τ → ‖∑ d ∈ K, c1 d * w ^ d‖ ≤ B := by
        intro w hw
        rw [sum_split_head_tail S a w h_tail]
        refine hbound (Fin.cons w h_tail) fun k => ?_
        refine Fin.cases ?_ ?_ k
        · simpa using hw
        · intro j; simpa using hh_tail j
      have hk₀ : β₀ 0 ∈ K := Finset.mem_image_of_mem _ hβ₀
      have hres := norm_coeff_le_of_poly_bound_1d K c1 hτ hB h1d (β₀ 0) hk₀
      exact (le_div_iff₀ (pow_pos hτ _)).mpr hres
    have hγ₀ : Fin.tail β₀ ∈ S_tail := Finset.mem_image_of_mem _ hβ₀
    have hih := ih S_tail a_tail hτ (div_nonneg hB (pow_nonneg hτ.le _)) hbound_tail (Fin.tail β₀) hγ₀
    dsimp [a_tail] at hih
    rw [Fin.cons_self_tail, if_pos hβ₀] at hih
    rw [Fin.sum_univ_succ, pow_add, ← mul_assoc]
    have hle := (le_div_iff₀ (pow_pos hτ (β₀ 0))).mp hih
    calc ‖a β₀‖ * τ ^ β₀ 0 * τ ^ ∑ i : Fin n, β₀ i.succ
        = (‖a β₀‖ * τ ^ (∑ i : Fin n, Fin.tail β₀ i)) * τ ^ β₀ 0 := by
            have : (∑ i : Fin n, β₀ i.succ) = ∑ i : Fin n, Fin.tail β₀ i := rfl
            rw [this]; ring
      _ ≤ B := hle

def countIdx {n m : ℕ} (a : Fin m → Fin n) : Fin n → ℕ :=
  fun k => (Finset.univ.filter fun r : Fin m => a r = k).card

lemma sum_countIdx {n m : ℕ} (a : Fin m → Fin n) :
    ∑ k : Fin n, countIdx a k = m := by
  dsimp [countIdx]
  have h := Finset.card_eq_sum_card_fiberwise (f := a) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

lemma countIdx_mem_multiIndicesOfDegree {n m : ℕ} (a : Fin m → Fin n) :
    countIdx a ∈ multiIndicesOfDegree n m :=
  mem_multiIndicesOfDegree_iff.mpr (sum_countIdx a)

lemma countIdx_comp_perm {n m : ℕ} (a : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    countIdx (a ∘ σ) = countIdx a := by
  ext k
  dsimp [countIdx]
  refine Finset.card_bij (fun r _ => σ r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ h; exact σ.injective h
  · intro r hr
    refine ⟨σ.symm r, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simpa using hr

lemma prod_eq_prod_pow_countIdx {R : Type*} [CommMonoid R] {n m : ℕ}
    (a : Fin m → Fin n) (x : Fin n → R) :
    ∏ r : Fin m, x (a r) = ∏ k : Fin n, x k ^ countIdx a k := by
  dsimp [countIdx]
  rw [← Finset.prod_fiberwise_of_maps_to (g := a) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]), Finset.prod_const]

lemma exists_countIdx_eq {n : ℕ} : ∀ {m : ℕ} (β : Fin n → ℕ),
    ∑ k : Fin n, β k = m → ∃ a : Fin m → Fin n, countIdx a = β
  | 0, β, hβ => by
    refine ⟨Fin.elim0, funext fun k => ?_⟩
    have hle := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h0 : β k = 0 := by omega
    simp [countIdx, h0]
  | m + 1, β, hβ => by
    have hpos : ∃ k₀ : Fin n, 0 < β k₀ := by
      by_contra h
      push Not at h
      have : ∑ k : Fin n, β k = 0 := Finset.sum_eq_zero fun k _ => Nat.le_zero.mp (h k)
      omega
    obtain ⟨k₀, hk₀⟩ := hpos
    let β' : Fin n → ℕ := Function.update β k₀ (β k₀ - 1)
    have hsum' : ∑ k : Fin n, β' k = m := by
      have h1 : ∑ k : Fin n, β' k + 1 = ∑ k : Fin n, β k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
          ← Finset.add_sum_erase _ β (Finset.mem_univ k₀)]
        have herase : ∑ k ∈ Finset.univ.erase k₀, β' k = ∑ k ∈ Finset.univ.erase k₀, β k :=
          Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
        have hself : β' k₀ = β k₀ - 1 := Function.update_self k₀ (β k₀ - 1) β
        rw [herase, hself]
        omega
      omega
    obtain ⟨a', ha'⟩ := exists_countIdx_eq β' hsum'
    refine ⟨Fin.cons k₀ a', funext fun k => ?_⟩
    dsimp [countIdx]
    rw [Fin.card_filter_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have htail : (Finset.univ.filter fun r : Fin m => a' r = k).card = β' k := congr_fun ha' k
    rw [htail]
    by_cases hk : k = k₀
    · subst hk; simp [β']; omega
    · simp [β', Function.update_of_ne hk, Ne.symm hk]

lemma card_fiber_countIdx {n m : ℕ} (β : Fin n → ℕ) (hβ : ∑ k : Fin n, β k = m) :
    ((Finset.univ.filter fun a : Fin m → Fin n => countIdx a = β).card : ℝ) *
      (∏ k : Fin n, ((β k).factorial : ℝ)) = (m.factorial : ℝ) := by
  suffices hnat : (Finset.univ.filter fun a : Fin m → Fin n => countIdx a = β).card *
      (∏ k : Fin n, (β k).factorial) = m.factorial by
    exact_mod_cast hnat
  obtain ⟨a₀, ha₀⟩ := exists_countIdx_eq β hβ
  let F : Finset (Fin m → Fin n) := Finset.univ.filter fun a => countIdx a = β
  have hmaps : ∀ σ : Equiv.Perm (Fin m), a₀ ∘ σ ∈ F := fun σ => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, countIdx_comp_perm, ha₀]
  have hfiber_card : ∀ a ∈ F,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => a₀ ∘ σ = a).card =
      ∏ k : Fin n, (β k).factorial := by
    intro a ha
    have ha_eq : countIdx a = β := (Finset.mem_filter.mp ha).2
    let S₁ (k : Fin n) := {r : Fin m // a r = k}
    let S₀ (k : Fin n) := {r : Fin m // a₀ r = k}
    have hcard_eq : ∀ k : Fin n, Fintype.card (S₁ k) = β k ∧ Fintype.card (S₀ k) = β k := by
      intro k
      exact ⟨by simpa [S₁, Fintype.card_subtype, countIdx] using congr_fun ha_eq k,
             by simpa [S₀, Fintype.card_subtype, countIdx] using congr_fun ha₀ k⟩
    let e : {σ : Equiv.Perm (Fin m) // a₀ ∘ σ = a} ≃ (∀ k : Fin n, S₁ k ≃ S₀ k) :=
      { toFun := fun ⟨σ, hσ⟩ k =>
          { toFun := fun ⟨r, hr⟩ => ⟨σ r, by simpa [hr] using congr_fun hσ r⟩
            invFun := fun ⟨r, hr⟩ => ⟨σ.symm r, by
              have := congr_fun hσ (σ.symm r)
              simpa [hr] using this.symm⟩
            left_inv := fun ⟨r, _⟩ => by ext; simp
            right_inv := fun ⟨r, _⟩ => by ext; simp }
        invFun := fun f =>
          ⟨{ toFun := fun r => (f (a r) ⟨r, rfl⟩).1
             invFun := fun r => ((f (a₀ r)).symm ⟨r, rfl⟩).1
             left_inv := fun r => by
               have hcast : ∀ (k : Fin n) (x : S₀ k),
                   ((f (a₀ x.1)).symm ⟨x.1, rfl⟩).1 = ((f k).symm x).1 := by
                 rintro _ ⟨v, rfl⟩; rfl
               change ((f (a₀ (f (a r) ⟨r, rfl⟩).1)).symm ⟨(f (a r) ⟨r, rfl⟩).1, rfl⟩).1 = r
               rw [hcast (a r) (f (a r) ⟨r, rfl⟩), Equiv.symm_apply_apply]
             right_inv := fun r => by
               have hcast : ∀ (k : Fin n) (x : S₁ k),
                   (f (a x.1) ⟨x.1, rfl⟩).1 = (f k x).1 := by
                 rintro _ ⟨v, rfl⟩; rfl
               change (f (a ((f (a₀ r)).symm ⟨r, rfl⟩).1) ⟨((f (a₀ r)).symm ⟨r, rfl⟩).1, rfl⟩).1 = r
               rw [hcast (a₀ r) ((f (a₀ r)).symm ⟨r, rfl⟩), Equiv.apply_symm_apply] },
           funext fun r => (f (a r) ⟨r, rfl⟩).2⟩
        left_inv := fun ⟨σ, _⟩ => by ext r; rfl
        right_inv := fun f => by
          funext k; ext ⟨r, hr⟩; subst hr; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hS1 : Fintype.card (S₁ k) = β k := (hcard_eq k).1
    have hS0 : Fintype.card (S₀ k) = β k := (hcard_eq k).2
    have hEquiv : S₁ k ≃ S₀ k := Fintype.equivOfCardEq (hS1.trans hS0.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) hEquiv.symm), Fintype.card_perm, hS1]
  have htotal := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin m) => a₀ ∘ σ)
    (s := Finset.univ) (t := F) (fun σ _ => hmaps σ)
  rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul] at htotal
  simpa [Fintype.card_perm, Fintype.card_fin] using htotal.symm

lemma card_multiIndicesOfDegree_le (n m : ℕ) :
    (multiIndicesOfDegree n m).card ≤ (m + 1) ^ n := by
  calc (multiIndicesOfDegree n m).card
      ≤ (Fintype.piFinset fun _ : Fin n => Finset.range (m + 1)).card := Finset.card_filter_le _ _
    _ = (m + 1) ^ n := by simp

noncomputable def mvFormalSeries (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : (Fin n → ℕ) → E) : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) E :=
  fun m =>
    ∑ a : Fin m → Fin n,
      (ContinuousMultilinearMap.mkPiRing 𝕜 (Fin m)
        (((∏ k : Fin n, ((countIdx a k).factorial : 𝕜)) / (m.factorial : 𝕜)) • b (countIdx a))).compContinuousLinearMap
        (fun r => ContinuousLinearMap.proj (R := 𝕜) (a r))

lemma mvFormalSeries_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : (Fin n → ℕ) → E) (m : ℕ) (v : Fin m → Fin n → 𝕜) :
    mvFormalSeries 𝕜 b m v =
      ∑ a : Fin m → Fin n,
        (∏ r : Fin m, v r (a r)) •
          (((∏ k : Fin n, ((countIdx a k).factorial : 𝕜)) / (m.factorial : 𝕜)) • b (countIdx a)) := by
  simp [mvFormalSeries]

lemma mvFormalSeries_diag (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : (Fin n → ℕ) → E) (m : ℕ) (h : Fin n → 𝕜) :
    mvFormalSeries 𝕜 b m (fun _ => h) =
      ∑ β ∈ multiIndicesOfDegree n m, (∏ k : Fin n, h k ^ β k) • b β := by
  rw [mvFormalSeries_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := countIdx)
    (t := multiIndicesOfDegree n m) (fun a _ => countIdx_mem_multiIndicesOfDegree a)]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hβ_sum : ∑ k : Fin n, β k = m := mem_multiIndicesOfDegree_iff.mp hβ
  have hcongr : ∀ a ∈ Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β),
      (∏ r : Fin m, h (a r)) •
        (((∏ k : Fin n, ((countIdx a k).factorial : 𝕜)) / (m.factorial : 𝕜)) • b (countIdx a)) =
      (((∏ k : Fin n, ((β k).factorial : 𝕜)) / (m.factorial : 𝕜)) * (∏ k : Fin n, h k ^ β k)) • b β := by
    intro a ha
    have ha_eq : countIdx a = β := (Finset.mem_filter.mp ha).2
    rw [prod_eq_prod_pow_countIdx, ha_eq, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  congr 1
  have hcard : ((Finset.univ.filter fun a : Fin m → Fin n => countIdx a = β).card : 𝕜) *
      (∏ k : Fin n, ((β k).factorial : 𝕜)) = (m.factorial : 𝕜) := by
    have hnat : (Finset.univ.filter fun a : Fin m → Fin n => countIdx a = β).card *
        (∏ k : Fin n, (β k).factorial) = m.factorial := by
      have hr := card_fiber_countIdx β hβ_sum
      exact_mod_cast hr
    exact_mod_cast hnat
  have hm_ne : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc ((Finset.univ.filter fun a : Fin m → Fin n => countIdx a = β).card : 𝕜) *
        ((∏ k : Fin n, ((β k).factorial : 𝕜)) / (m.factorial : 𝕜) * ∏ k : Fin n, h k ^ β k)
      = (((Finset.univ.filter fun a : Fin m → Fin n => countIdx a = β).card : 𝕜) *
          (∏ k : Fin n, ((β k).factorial : 𝕜))) / (m.factorial : 𝕜) * ∏ k : Fin n, h k ^ β k := by ring
    _ = (m.factorial : 𝕜) / (m.factorial : 𝕜) * ∏ k : Fin n, h k ^ β k := by rw [hcard]
    _ = ∏ k : Fin n, h k ^ β k := by rw [div_self hm_ne, one_mul]

lemma mvFormalSeries_apply_axis {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : (Fin n → ℕ) → E) (a : Fin m → Fin n) :
    mvFormalSeries ℝ b m (axis ∘ a) =
      ((∏ k : Fin n, ((countIdx a k).factorial : ℝ)) / (m.factorial : ℝ)) • b (countIdx a) := by
  rw [mvFormalSeries_apply]
  rw [Finset.sum_eq_single a]
  · have hprod : (∏ r : Fin m, (axis ∘ a) r (a r)) = 1 :=
      Finset.prod_eq_one fun r _ => by simp [axis]
    rw [hprod, one_smul]
  · intro a' _ hne
    have hex : ∃ r : Fin m, a' r ≠ a r := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨r₀, hr₀⟩ := hex
    have hprod : (∏ r : Fin m, (axis ∘ a) r (a' r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [axis, hr₀])
    rw [hprod, zero_smul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma norm_mvFormalSeries_le (𝕜 : Type*) [RCLike 𝕜]
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : (Fin n → ℕ) → E) {τ K : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K)
    (hb : ∀ β : Fin n → ℕ, ‖b β‖ * τ ^ (∑ k : Fin n, β k) ≤ K) (m : ℕ) :
    ‖mvFormalSeries 𝕜 b m‖ ≤ (m + 1 : ℝ) ^ n * K * τ⁻¹ ^ m := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [mvFormalSeries_apply]
  calc ‖∑ a : Fin m → Fin n,
          (∏ r : Fin m, v r (a r)) •
            (((∏ k : Fin n, ((countIdx a k).factorial : 𝕜)) / (m.factorial : 𝕜)) • b (countIdx a))‖
      ≤ ∑ a : Fin m → Fin n,
          ‖(∏ r : Fin m, v r (a r)) •
            (((∏ k : Fin n, ((countIdx a k).factorial : 𝕜)) / (m.factorial : 𝕜)) • b (countIdx a))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : Fin m → Fin n,
          ((∏ k : Fin n, ((countIdx a k).factorial : ℝ)) / (m.factorial : ℝ) * ‖b (countIdx a)‖) *
            ∏ r : Fin m, ‖v r‖ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul, norm_smul, norm_prod, norm_div, norm_prod]
        have hnat1 : ‖(m.factorial : 𝕜)‖ = (m.factorial : ℝ) := by simp
        have hnat2 : (∏ k : Fin n, ‖((countIdx a k).factorial : 𝕜)‖) =
            ∏ k : Fin n, ((countIdx a k).factorial : ℝ) := by simp
        rw [hnat1, hnat2]
        have hv : (∏ r : Fin m, ‖v r (a r)‖) ≤ ∏ r : Fin m, ‖v r‖ :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun r _ => norm_le_pi_norm (v r) (a r))
        rw [mul_comm (∏ r : Fin m, ‖v r (a r)‖)]
        exact mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (∑ a : Fin m → Fin n,
          ((∏ k : Fin n, ((countIdx a k).factorial : ℝ)) / (m.factorial : ℝ) * ‖b (countIdx a)‖)) *
          ∏ r : Fin m, ‖v r‖ := by rw [Finset.sum_mul]
    _ = (∑ β ∈ multiIndicesOfDegree n m, ‖b β‖) * ∏ r : Fin m, ‖v r‖ := by
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (g := countIdx)
          (t := multiIndicesOfDegree n m) (fun a _ => countIdx_mem_multiIndicesOfDegree a)]
        refine Finset.sum_congr rfl fun β hβ => ?_
        have hβ_sum : ∑ k : Fin n, β k = m := mem_multiIndicesOfDegree_iff.mp hβ
        have hcongr : ∀ a ∈ Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β),
            (∏ k : Fin n, ((countIdx a k).factorial : ℝ)) / (m.factorial : ℝ) * ‖b (countIdx a)‖ =
            (∏ k : Fin n, ((β k).factorial : ℝ)) / (m.factorial : ℝ) * ‖b β‖ := by
          intro a ha; rw [(Finset.mem_filter.mp ha).2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hcard := card_fiber_countIdx β hβ_sum
        have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        calc ((Finset.univ.filter fun a : Fin m → Fin n => countIdx a = β).card : ℝ) *
              ((∏ k : Fin n, ((β k).factorial : ℝ)) / (m.factorial : ℝ) * ‖b β‖)
            = (((Finset.univ.filter fun a : Fin m → Fin n => countIdx a = β).card : ℝ) *
                (∏ k : Fin n, ((β k).factorial : ℝ))) / (m.factorial : ℝ) * ‖b β‖ := by ring
          _ = (m.factorial : ℝ) / (m.factorial : ℝ) * ‖b β‖ := by rw [hcard]
          _ = ‖b β‖ := by rw [div_self hm_ne, one_mul]
    _ ≤ ((m + 1 : ℝ) ^ n * K * τ⁻¹ ^ m) * ∏ r : Fin m, ‖v r‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        calc ∑ β ∈ multiIndicesOfDegree n m, ‖b β‖
            ≤ ∑ _β ∈ multiIndicesOfDegree n m, K * τ⁻¹ ^ m := by
              refine Finset.sum_le_sum fun β hβ => ?_
              have hβ_sum : ∑ k : Fin n, β k = m := mem_multiIndicesOfDegree_iff.mp hβ
              have h1 := hb β
              rw [hβ_sum] at h1
              rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hτ m)]
              exact h1
          _ = ((multiIndicesOfDegree n m).card : ℝ) * (K * τ⁻¹ ^ m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m + 1 : ℝ) ^ n * (K * τ⁻¹ ^ m) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast card_multiIndicesOfDegree_le n m
          _ = (m + 1 : ℝ) ^ n * K * τ⁻¹ ^ m := by ring

lemma hasSum_degree_of_hasSum {n : ℕ} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : (Fin n → ℕ) → E} {s : E} (hf : HasSum f s) :
    HasSum (fun m : ℕ => ∑ β ∈ multiIndicesOfDegree n m, f β) s := by
  have hfib := hf.tsum_fiberwise (fun β : Fin n → ℕ => ∑ k : Fin n, β k)
  refine hfib.congr_fun fun m => ?_
  let e : ((fun β : Fin n → ℕ => ∑ k : Fin n, β k) ⁻¹' {m}) ≃ (multiIndicesOfDegree n m) :=
    { toFun := fun ⟨β, hβ⟩ => ⟨β, mem_multiIndicesOfDegree_iff.mpr hβ⟩
      invFun := fun ⟨β, hβ⟩ => ⟨β, mem_multiIndicesOfDegree_iff.mp hβ⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h1 : (∑' (b : ((fun β : Fin n → ℕ => ∑ k : Fin n, β k) ⁻¹' {m})), f b.1) =
      ∑' (x : multiIndicesOfDegree n m), f x.1 :=
    Equiv.tsum_eq e (fun x : multiIndicesOfDegree n m => f x.1)
  rw [h1, tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach (multiIndicesOfDegree n m) f]

lemma summable_prod_pow_of_lt_one {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun β : Fin n → ℕ => ∏ k : Fin n, q ^ β k) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let f1 : ℕ → ℝ := fun d => q ^ d
    let f2 : (Fin n → ℕ) → ℝ := fun β => ∏ k : Fin n, q ^ β k
    have hf1 : Summable (fun d => ‖f1 d‖) :=
      (summable_geometric_of_lt_one hq0 hq1).congr fun d => (Real.norm_of_nonneg (pow_nonneg hq0 d)).symm
    have hf2 : Summable (fun β => ‖f2 β‖) :=
      ih.congr fun β => (Real.norm_of_nonneg (Finset.prod_nonneg fun k _ => pow_nonneg hq0 _)).symm
    have hprod : Summable (fun p : ℕ × (Fin n → ℕ) => f1 p.1 * f2 p.2) :=
      summable_mul_of_summable_norm hf1 hf2
    have hinj : Function.Injective (fun β : Fin (n + 1) → ℕ => (β 0, Fin.tail β)) := by
      intro β₁ β₂ h
      have h0 : β₁ 0 = β₂ 0 := congr_arg Prod.fst h
      have ht : Fin.tail β₁ = Fin.tail β₂ := congr_arg Prod.snd h
      funext k
      refine Fin.cases h0 (fun j => congr_fun ht j) k
    have hcomp := hprod.comp_injective hinj
    refine hcomp.congr fun β => ?_
    change q ^ β 0 * ∏ k : Fin n, q ^ Fin.tail β k = ∏ k : Fin (n + 1), q ^ β k
    rw [Fin.prod_univ_succ]; rfl

lemma summable_norm_mvSeries {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : (Fin n → ℕ) → E) {τ K : ℝ} (hτ : 0 < τ) (_hK : 0 ≤ K)
    (hb : ∀ β : Fin n → ℕ, ‖b β‖ * τ ^ (∑ k : Fin n, β k) ≤ K)
    {h : Fin n → 𝕜} (hh : ‖h‖ < τ) :
    Summable (fun β : Fin n → ℕ => ‖(∏ k : Fin n, h k ^ β k) • b β‖) := by
  have hnd : Summable (fun β : Fin n → ℕ => ∏ k : Fin n, (‖h‖ / τ) ^ β k) :=
    summable_prod_pow_of_lt_one (by positivity) ((div_lt_one hτ).mpr hh)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun β => ?_) (hnd.mul_left K)
  rw [norm_smul, norm_prod]
  have h1 : (∏ k : Fin n, ‖h k ^ β k‖) ≤ ‖h‖ ^ (∑ k : Fin n, β k) := by
    calc ∏ k : Fin n, ‖h k ^ β k‖
        = ∏ k : Fin n, ‖h k‖ ^ β k := Finset.prod_congr rfl fun k _ => norm_pow _ _
      _ ≤ ∏ k : Fin n, ‖h‖ ^ β k := Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
            (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm h k) _)
      _ = ‖h‖ ^ (∑ k : Fin n, β k) := by rw [Finset.prod_pow_eq_pow_sum]
  have h2 : (∏ k : Fin n, (‖h‖ / τ) ^ β k) = (‖h‖ / τ) ^ (∑ k : Fin n, β k) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [h2, div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hτ _)]
  calc (∏ k : Fin n, ‖h k ^ β k‖) * ‖b β‖ * τ ^ ∑ k : Fin n, β k
      ≤ ‖h‖ ^ (∑ k : Fin n, β k) * (‖b β‖ * τ ^ ∑ k : Fin n, β k) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ‖h‖ ^ (∑ k : Fin n, β k) * K := mul_le_mul_of_nonneg_left (hb β) (by positivity)
    _ = K * ‖h‖ ^ ∑ k : Fin n, β k := mul_comm _ _

lemma hasFPowerSeriesOnBall_of_mvSeries (𝕜 : Type*) [RCLike 𝕜]
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (b : (Fin n → ℕ) → E) {x₀ : Fin n → 𝕜} {f : (Fin n → 𝕜) → E}
    {τ K : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K)
    (hb : ∀ β : Fin n → ℕ, ‖b β‖ * τ ^ (∑ k : Fin n, β k) ≤ K)
    (hsum : ∀ h : Fin n → 𝕜, ‖h‖ < τ →
      HasSum (fun β : Fin n → ℕ => (∏ k : Fin n, h k ^ β k) • b β) (f (x₀ + h))) :
    ∀ r : ℝ, 0 < r → r < τ →
      HasFPowerSeriesOnBall f (mvFormalSeries 𝕜 b) x₀ (ENNReal.ofReal r) := by
  intro r hr hrtau
  have hratio : r / τ < 1 := (div_lt_one hτ).mpr hrtau
  let g : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ n * (r / τ) ^ m
  have htend : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one n (r := r / τ) (by positivity) hratio
    have h2 : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ n * (r / τ) ^ (m + 1)) Filter.atTop (𝓝 0) :=
      h1.comp (Filter.tendsto_add_atTop_nat 1)
    have h3 : g = fun m => (r / τ)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ n * (r / τ) ^ (m + 1)) := by
      ext m
      have hne : r / τ ≠ 0 := div_ne_zero hr.ne' hτ.ne'
      dsimp [g]; push_cast; rw [pow_succ]; field_simp
    rw [h3]
    simpa using h2.const_mul (r / τ)⁻¹
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
  let C₁ : ℝ := max 1 ((Finset.range (M₀ + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M₀)) g)
  have hC₁ : ∀ m : ℕ, g m ≤ C₁ := by
    intro m
    by_cases hm : m < M₀ + 1
    · exact le_trans (Finset.le_sup' g (Finset.mem_range.mpr hm)) (le_max_right _ _)
    · have hge : M₀ ≤ m := by omega
      have hdist := hM₀ m hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [g]; positivity)] at hdist
      exact le_trans hdist.le (le_max_left _ _)
  have hrad : ENNReal.ofReal r ≤ (mvFormalSeries 𝕜 b).radius := by
    have hnn : (⟨r, hr.le⟩ : NNReal) = Real.toNNReal r := by ext; simp [hr.le]
    rw [ENNReal.ofReal, ← hnn]
    refine (mvFormalSeries 𝕜 b).le_radius_of_bound (C₁ * K) fun m => ?_
    have h1 := norm_mvFormalSeries_le 𝕜 b hτ hK hb m
    calc ‖mvFormalSeries 𝕜 b m‖ * r ^ m
        ≤ (((m : ℝ) + 1) ^ n * K * τ⁻¹ ^ m) * r ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le m)
      _ = g m * K := by dsimp [g]; rw [div_pow, inv_pow]; ring
      _ ≤ C₁ * K := mul_le_mul_of_nonneg_right (hC₁ m) hK
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr, fun {h} hh => ?_⟩
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hr] at hh
  have hdeg := hasSum_degree_of_hasSum (hsum h (lt_trans hh hrtau))
  simpa only [mvFormalSeries_diag] using hdeg

lemma iteratedFDeriv_of_mvSeries {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : (Fin n → ℕ) → E) {x₀ : V n} {f : V n → E}
    {r : ℝ} (_hr : 0 < r)
    (hp : HasFPowerSeriesOnBall f (mvFormalSeries ℝ b) x₀ (ENNReal.ofReal r))
    (m : ℕ) (a : Fin m → Fin n) :
    iteratedFDeriv ℝ m f x₀ (axis ∘ a) =
      (∏ k : Fin n, ((countIdx a k).factorial : ℝ)) • b (countIdx a) := by
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      mvFormalSeries ℝ b m (fun r => (axis ∘ a) (σ r)) =
        ((∏ k : Fin n, ((countIdx a k).factorial : ℝ)) / (m.factorial : ℝ)) • b (countIdx a) := by
    intro σ
    have hcomp : (fun r => (axis ∘ a) (σ r)) = axis ∘ (a ∘ σ) := rfl
    rw [hcomp, mvFormalSeries_apply_axis, countIdx_comp_perm]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-! Section 3d: `contPolyC` shift expansion & geometric limit -/

lemma prod_add_pow_expand {n : ℕ} (z₀ h : Fin n → ℂ) (j : Fin n → ℕ) :
    (∏ k : Fin n, (z₀ k + h k) ^ j k) =
      ∑ α ∈ Fintype.piFinset (fun k : Fin n => Finset.range (j k + 1)),
        (∏ k : Fin n, ((j k).choose (α k) : ℂ) * z₀ k ^ (j k - α k)) * ∏ k : Fin n, h k ^ α k := by
  have h1 : (∏ k : Fin n, (z₀ k + h k) ^ j k) =
      ∏ k : Fin n, ∑ d ∈ Finset.range (j k + 1),
        (((j k).choose d : ℂ) * z₀ k ^ (j k - d)) * h k ^ d := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [add_comm (z₀ k) (h k), add_pow]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [h1, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_mul_distrib]

lemma contPolyC_shift_expand {n : ℕ} (c : Coeff n) (M N : ℕ) (x₀ : V n) (h : Fin n → ℂ) (i : Fin n) :
    contPolyC c M N (fun k => (x₀ k : ℂ) + h k) i =
      ∑ α ∈ multiIndicesBox n N,
        ((∏ k : Fin n, ((α k).factorial : ℂ))⁻¹ * (contDerivPoly c α M N x₀ i : ℂ)) *
          ∏ k : Fin n, h k ^ α k := by
  dsimp only [contPolyC]
  have hstep1 : ∀ m ∈ Finset.range (N + 1),
      (∑ j ∈ multiIndicesOfDegree n m, (c j i : ℂ) * ∏ k : Fin n, ((x₀ k : ℂ) + h k) ^ j k) =
      ∑ α ∈ multiIndicesBox n N,
        (∑ ℓ ∈ multiIndicesOfDegree n (m - ∑ k : Fin n, α k),
          if ∑ k : Fin n, (ℓ k + α k) = m then
            (c (fun k => ℓ k + α k) i : ℂ) *
              ∏ k : Fin n, (((ℓ k + α k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ ℓ k)
          else 0) * ∏ k : Fin n, h k ^ α k := by
    intro m hm
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hexp : ∀ j ∈ multiIndicesOfDegree n m,
        (c j i : ℂ) * ∏ k : Fin n, ((x₀ k : ℂ) + h k) ^ j k =
        ∑ α ∈ multiIndicesBox n N,
          (if ∀ k, α k ≤ j k then
            (c j i : ℂ) * ∏ k : Fin n, (((j k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ (j k - α k))
          else 0) * ∏ k : Fin n, h k ^ α k := by
      intro j hj
      rw [prod_add_pow_expand, Finset.mul_sum]
      have hsub : Fintype.piFinset (fun k : Fin n => Finset.range (j k + 1)) ⊆ multiIndicesBox n N := by
        intro α hα
        simp only [Fintype.mem_piFinset, Finset.mem_range, multiIndicesBox] at hα ⊢
        intro k
        have hjk : j k ≤ m := by
          have := mem_multiIndicesOfDegree_iff.mp hj
          have hle := Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          omega
        have := hα k
        omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun α hα => ?_
        have hle : ∀ k, α k ≤ j k := fun k => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hα k))
        rw [if_pos hle, mul_assoc]
      · intro α _ hnot
        have hnotle : ¬ ∀ k, α k ≤ j k := fun hle =>
          hnot (Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle k)))
        rw [if_neg hnotle, zero_mul]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    by_cases hsum_le : ∑ k : Fin n, α k ≤ m
    · have hsub1 : (multiIndicesOfDegree n m).filter (fun j => ∀ k, α k ≤ j k) ⊆ multiIndicesOfDegree n m :=
        Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub1]
      · refine Finset.sum_bij (fun j _ => fun k => j k - α k) ?_ ?_ ?_ ?_
        · intro j hj
          have ⟨hjm, hle⟩ := Finset.mem_filter.mp hj
          rw [mem_multiIndicesOfDegree_iff] at hjm ⊢
          have hadd : (∑ k : Fin n, (j k - α k)) + (∑ k : Fin n, α k) = m := by
            rw [← Finset.sum_add_distrib]
            have : ∑ k : Fin n, (j k - α k + α k) = ∑ k : Fin n, j k :=
              Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hle k)
            rw [this, hjm]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have hle₁ := (Finset.mem_filter.mp hj₁).2
          have hle₂ := (Finset.mem_filter.mp hj₂).2
          funext k
          have hk := congr_fun heq k
          have := Nat.sub_add_cancel (hle₁ k)
          have := Nat.sub_add_cancel (hle₂ k)
          omega
        · intro ℓ hℓ
          have hℓm := mem_multiIndicesOfDegree_iff.mp hℓ
          refine ⟨fun k => ℓ k + α k, Finset.mem_filter.mpr ⟨mem_multiIndicesOfDegree_iff.mpr ?_, fun k => Nat.le_add_left _ _⟩,
            funext fun k => Nat.add_sub_cancel _ _⟩
          rw [Finset.sum_add_distrib, hℓm, Nat.sub_add_cancel hsum_le]
        · intro j hj
          have ⟨hjm, hle⟩ := Finset.mem_filter.mp hj
          have hj_eq : (fun k => j k - α k + α k) = j := funext fun k => Nat.sub_add_cancel (hle k)
          rw [if_pos hle, if_pos (by simpa [hj_eq] using mem_multiIndicesOfDegree_iff.mp hjm)]
          congr 1
          · rw [hj_eq]
          · refine Finset.prod_congr rfl fun k _ => ?_
            rw [Nat.sub_add_cancel (hle k)]
      · intro j hj hnot
        have hnotle : ¬ ∀ k, α k ≤ j k := fun hle => hnot (Finset.mem_filter.mpr ⟨hj, hle⟩)
        rw [if_neg hnotle]
    · have hlhs : (∑ j ∈ multiIndicesOfDegree n m,
          if ∀ k, α k ≤ j k then
            (c j i : ℂ) * ∏ k : Fin n, (((j k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ (j k - α k))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnotle : ¬ ∀ k, α k ≤ j k := by
          intro hle
          have := Finset.sum_le_sum (s := Finset.univ) fun k _ => hle k
          rw [mem_multiIndicesOfDegree_iff.mp hj] at this
          exact hsum_le this
        rw [if_neg hnotle]
      have hrhs : (∑ ℓ ∈ multiIndicesOfDegree n (m - ∑ k : Fin n, α k),
          if ∑ k : Fin n, (ℓ k + α k) = m then
            (c (fun k => ℓ k + α k) i : ℂ) *
              ∏ k : Fin n, (((ℓ k + α k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ ℓ k)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ => ?_
        have hne : ∑ k : Fin n, (ℓ k + α k) ≠ m := by rw [Finset.sum_add_distrib]; omega
        rw [if_neg hne]
      rw [hlhs, hrhs]
  have houter : (∑ m ∈ Finset.range (N + 1),
      ((logPowCoeff m N / (M : ℝ) ^ m : ℝ) : ℂ) *
        ∑ j ∈ multiIndicesOfDegree n m, (c j i : ℂ) * ∏ k : Fin n, ((x₀ k : ℂ) + h k) ^ j k) =
      ∑ m ∈ Finset.range (N + 1), ∑ α ∈ multiIndicesBox n N,
        (((logPowCoeff m N / (M : ℝ) ^ m : ℝ) : ℂ) *
          (∑ ℓ ∈ multiIndicesOfDegree n (m - ∑ k : Fin n, α k),
            if ∑ k : Fin n, (ℓ k + α k) = m then
              (c (fun k => ℓ k + α k) i : ℂ) *
                ∏ k : Fin n, (((ℓ k + α k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ ℓ k)
            else 0)) * ∏ k : Fin n, h k ^ α k := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hstep1 m hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [houter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  dsimp only [contDerivPoly]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  have hchoose : ∀ (ℓ : Fin n → ℕ),
      (∏ k : Fin n, ((α k).factorial : ℂ))⁻¹ *
        ∏ k : Fin n, (((ℓ k + α k).descFactorial (α k) : ℂ) * (x₀ k : ℂ) ^ ℓ k) =
      ∏ k : Fin n, (((ℓ k + α k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ ℓ k) := by
    intro ℓ
    have hfac_ne : (∏ k : Fin n, ((α k).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [inv_mul_eq_iff_eq_mul₀ hfac_ne, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hdesc : ((ℓ k + α k).descFactorial (α k) : ℂ) =
        ((α k).factorial : ℂ) * ((ℓ k + α k).choose (α k) : ℂ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (ℓ k + α k) (α k)
    rw [hdesc]; ring
  let Sα := ∑ k : Fin n, α k
  have hlhs_filter : (∑ m ∈ Finset.range (N + 1),
      ((logPowCoeff m N / (M : ℝ) ^ m : ℝ) : ℂ) *
        ∑ ℓ ∈ multiIndicesOfDegree n (m - Sα),
          if ∑ k : Fin n, (ℓ k + α k) = m then
            (c (fun k => ℓ k + α k) i : ℂ) *
              ∏ k : Fin n, (((ℓ k + α k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ ℓ k)
          else 0) =
      ∑ m ∈ (Finset.range (N + 1)).filter (fun m => Sα ≤ m),
        ((logPowCoeff m N : ℂ) / (M : ℂ) ^ m) *
          ∑ ℓ ∈ multiIndicesOfDegree n (m - Sα),
            (c (fun k => ℓ k + α k) i : ℂ) *
              ∏ k : Fin n, (((ℓ k + α k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ ℓ k) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun m => Sα ≤ m) (Finset.range (N + 1)))]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hge : Sα ≤ m := (Finset.mem_filter.mp hm).2
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓm := mem_multiIndicesOfDegree_iff.mp hℓ
      have hsum_eq : ∑ k : Fin n, (ℓ k + α k) = m := by
        rw [Finset.sum_add_distrib, hℓm, Nat.sub_add_cancel hge]
      rw [if_pos hsum_eq]
    · intro m _ hnot
      have hlt : m < Sα := by
        by_contra h; push Not at h; exact hnot (Finset.mem_filter.mpr ⟨‹_›, h⟩)
      have hzero : (∑ ℓ ∈ multiIndicesOfDegree n (m - Sα),
          if ∑ k : Fin n, (ℓ k + α k) = m then
            (c (fun k => ℓ k + α k) i : ℂ) *
              ∏ k : Fin n, (((ℓ k + α k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ ℓ k)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ => ?_
        have hne : ∑ k : Fin n, (ℓ k + α k) ≠ m := by rw [Finset.sum_add_distrib]; omega
        rw [if_neg hne]
      rw [hzero, mul_zero]
  have hrhs_filter : (∑ r ∈ Finset.range (N + 1),
      (∏ k : Fin n, ((α k).factorial : ℂ))⁻¹ *
        (((logPowCoeff (r + Sα) N / (M : ℝ) ^ (r + Sα)) *
          ∑ ℓ ∈ multiIndicesOfDegree n r,
            c (fun k => ℓ k + α k) i *
              ∏ k : Fin n, ((ℓ k + α k).descFactorial (α k) : ℝ) * x₀ k ^ ℓ k : ℝ) : ℂ)) =
      ∑ r ∈ (Finset.range (N + 1)).filter (fun r => r + Sα ≤ N),
        ((logPowCoeff (r + Sα) N : ℂ) / (M : ℂ) ^ (r + Sα)) *
          ∑ ℓ ∈ multiIndicesOfDegree n r,
            (c (fun k => ℓ k + α k) i : ℂ) *
              ∏ k : Fin n, (((ℓ k + α k).choose (α k) : ℂ) * (x₀ k : ℂ) ^ ℓ k) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun r => r + Sα ≤ N) (Finset.range (N + 1)))]
    · refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      rw [← mul_assoc, mul_comm (∏ k : Fin n, ((α k).factorial : ℂ))⁻¹, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← mul_assoc, mul_comm (∏ k : Fin n, ((α k).factorial : ℂ))⁻¹, mul_assoc, hchoose ℓ]
    · intro r _ hnot
      have hgt : N < r + Sα := by
        by_contra h; push Not at h; exact hnot (Finset.mem_filter.mpr ⟨‹_›, h⟩)
      rw [logPowCoeff_eq_zero_of_lt hgt]
      simp
  rw [hlhs_filter, hrhs_filter]
  refine Finset.sum_bij (fun m _ => m - Sα) ?_ ?_ ?_ ?_
  · intro m hm
    have ⟨hmr, hge⟩ := Finset.mem_filter.mp hm
    have hmN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmr)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro m₁ hm₁ m₂ hm₂ h
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    omega
  · intro r hr
    have ⟨_, hle⟩ := Finset.mem_filter.mp hr
    exact ⟨r + Sα, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, Nat.add_sub_cancel r Sα⟩
  · intro m hm
    have hge := (Finset.mem_filter.mp hm).2
    rw [Nat.sub_add_cancel hge]

lemma contDerivPoly_eq_zero_of_lt {n : ℕ} (c : Coeff n) (α : Fin n → ℕ) (M N : ℕ) (x₀ : V n)
    (h : N < ∑ k : Fin n, α k) : contDerivPoly c α M N x₀ = 0 := by
  ext i
  dsimp [contDerivPoly]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hlt : N < r + ∑ k : Fin n, α k := by omega
  rw [logPowCoeff_eq_zero_of_lt hlt]
  simp

lemma poly_geom_limit_analytic {n : ℕ} (c : Coeff n) (x₀ : V n) {M : ℕ} {R ρ C : ℝ}
    (hM : 0 < M) (hR : 1 - Real.exp (-(M : ℝ)) < R) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hbound : ∀ (N : ℕ) (z : Fin n → ℂ), ‖z - ofRealV x₀‖ < ρ → ‖contPolyC c M N z‖ * R ^ N ≤ C) :
    let wM := 1 - Real.exp (-(M : ℝ))
    let U : V n → V n := fun x => ∑' N : ℕ, wM ^ N • contPoly c M N x
    (∀ x : V n, ‖x - x₀‖ < ρ → HasSum (fun N : ℕ => wM ^ N • contPoly c M N x) (U x)) ∧
    AnalyticAt ℝ U x₀ ∧
    (∀ (m : ℕ) (a : Fin m → Fin n),
      HasSum (fun N : ℕ => wM ^ N • contDerivPoly c (countIdx a) M N x₀)
        (iteratedFDeriv ℝ m U x₀ (axis ∘ a))) := by
  intro wM U
  have hwM_pos : 0 < wM := by
    have : Real.exp (-(M : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr hM))
    dsimp [wM]; linarith
  have hR_pos : 0 < R := lt_trans hwM_pos hR
  let θ : ℝ := wM / R
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hθ_lt : θ < 1 := (div_lt_one hR_pos).mpr hR
  have hgeom : Summable (fun N : ℕ => C * θ ^ N) :=
    (summable_geometric_of_lt_one hθ_nonneg hθ_lt).mul_left C
  have hU_hasSum : ∀ x : V n, ‖x - x₀‖ < ρ → HasSum (fun N : ℕ => wM ^ N • contPoly c M N x) (U x) := by
    intro x hx
    have hnorm : Summable (fun N : ℕ => ‖wM ^ N • contPoly c M N x‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => ?_) hgeom
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hwM_pos.le N)]
      have h1 := hbound N (ofRealV x) (by rwa [norm_ofRealV_sub])
      have h2 : ‖contPoly c M N x‖ = ‖contPolyC c M N (ofRealV x)‖ := by
        simp only [Pi.norm_def, contPolyC_ofReal, Complex.nnnorm_real]
      rw [h2]
      dsimp [θ]
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hR_pos N)]
      calc wM ^ N * ‖contPolyC c M N (ofRealV x)‖ * R ^ N
          = (‖contPolyC c M N (ofRealV x)‖ * R ^ N) * wM ^ N := by ring
        _ ≤ C * wM ^ N := mul_le_mul_of_nonneg_right h1 (pow_nonneg hwM_pos.le N)
    exact hnorm.of_norm.hasSum
  let τ : ℝ := ρ / 2
  have hτ_pos : 0 < τ := by positivity
  let aTerm : ℕ → (Fin n → ℕ) → V n := fun N α =>
    (wM ^ N * (∏ k : Fin n, ((α k).factorial : ℝ))⁻¹) • contDerivPoly c α M N x₀
  have haTerm_bd : ∀ N : ℕ, ∀ α : Fin n → ℕ, ‖aTerm N α‖ * τ ^ (∑ k : Fin n, α k) ≤ C * θ ^ N := by
    intro N α
    by_cases hα : α ∈ multiIndicesBox n N
    · have hpi : ‖aTerm N α‖ ≤ C * θ ^ N / τ ^ (∑ k : Fin n, α k) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        rw [le_div_iff₀ (pow_pos hτ_pos _)]
        have hpoly_bd : ∀ h : Fin n → ℂ, (∀ k : Fin n, ‖h k‖ = τ) →
            ‖∑ β ∈ multiIndicesBox n N,
              ((wM ^ N : ℂ) * ((∏ k : Fin n, ((β k).factorial : ℂ))⁻¹ * (contDerivPoly c β M N x₀ i : ℂ))) *
                ∏ k : Fin n, h k ^ β k‖ ≤ C * θ ^ N := by
          intro h hh
          have hsum_eq : (∑ β ∈ multiIndicesBox n N,
              ((wM ^ N : ℂ) * ((∏ k : Fin n, ((β k).factorial : ℂ))⁻¹ * (contDerivPoly c β M N x₀ i : ℂ))) *
                ∏ k : Fin n, h k ^ β k) = (wM ^ N : ℂ) * contPolyC c M N (fun k => (x₀ k : ℂ) + h k) i := by
            rw [contPolyC_shift_expand, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
          rw [hsum_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hwM_pos.le]
          have hh_norm : ‖(fun k => (x₀ k : ℂ) + h k) - ofRealV x₀‖ < ρ := by
            have hle : ‖(fun k => (x₀ k : ℂ) + h k) - ofRealV x₀‖ ≤ τ :=
              (pi_norm_le_iff_of_nonneg hτ_pos.le).mpr fun k => by
                simp [ofRealV, hh k]
            dsimp [τ] at hle; linarith
          have hbd := hbound N (fun k => (x₀ k : ℂ) + h k) hh_norm
          have hi := norm_le_pi_norm (contPolyC c M N (fun k => (x₀ k : ℂ) + h k)) i
          dsimp [θ]
          rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hR_pos N)]
          calc wM ^ N * ‖contPolyC c M N (fun k => (x₀ k : ℂ) + h k) i‖ * R ^ N
              ≤ wM ^ N * ‖contPolyC c M N (fun k => (x₀ k : ℂ) + h k)‖ * R ^ N := by
                have := mul_le_mul_of_nonneg_left hi (pow_nonneg hwM_pos.le N)
                exact mul_le_mul_of_nonneg_right this (pow_nonneg hR_pos.le N)
            _ = (‖contPolyC c M N (fun k => (x₀ k : ℂ) + h k)‖ * R ^ N) * wM ^ N := by ring
            _ ≤ C * wM ^ N := mul_le_mul_of_nonneg_right hbd (pow_nonneg hwM_pos.le N)
        have hcauchy := norm_coeff_le_of_poly_bound (multiIndicesBox n N)
          (fun β => (wM ^ N : ℂ) * ((∏ k : Fin n, ((β k).factorial : ℂ))⁻¹ * (contDerivPoly c β M N x₀ i : ℂ)))
          hτ_pos (by positivity) hpoly_bd α hα
        have hnorm_eq : ‖aTerm N α i‖ =
            ‖(wM ^ N : ℂ) * ((∏ k : Fin n, ((α k).factorial : ℂ))⁻¹ * (contDerivPoly c α M N x₀ i : ℂ))‖ := by
          dsimp [aTerm]
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          congr 1
          push_cast
          ring
        rw [hnorm_eq]
        exact hcauchy
      exact (le_div_iff₀ (pow_pos hτ_pos _)).mp hpi
    · have hgt : N < ∑ k : Fin n, α k := by
        simp only [multiIndicesBox, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hα
        obtain ⟨k₀, hk₀⟩ := hα
        have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
        omega
      rw [show aTerm N α = 0 by simp [aTerm, contDerivPoly_eq_zero_of_lt c α M N x₀ hgt], norm_zero, zero_mul]
      positivity
  have haTerm_sum : ∀ α : Fin n → ℕ, Summable (fun N : ℕ => ‖aTerm N α‖) := by
    intro α
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => ?_) (hgeom.mul_right (τ ^ (∑ k : Fin n, α k))⁻¹)
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hτ_pos _)]
    exact haTerm_bd N α
  let b : (Fin n → ℕ) → V n := fun α => ∑' N : ℕ, aTerm N α
  have hb_bd : ∀ α : Fin n → ℕ, ‖b α‖ * τ ^ (∑ k : Fin n, α k) ≤ C / (1 - θ) := by
    intro α
    have htsum_le : ‖b α‖ ≤ ∑' N : ℕ, ‖aTerm N α‖ := norm_tsum_le_tsum_norm (haTerm_sum α)
    have hsum_le : (∑' N : ℕ, ‖aTerm N α‖) * τ ^ (∑ k : Fin n, α k) ≤ C / (1 - θ) := by
      rw [← tsum_mul_right]
      have h1 : (∑' N : ℕ, ‖aTerm N α‖ * τ ^ (∑ k : Fin n, α k)) ≤ ∑' N : ℕ, C * θ ^ N :=
        Summable.tsum_le_tsum (fun N => haTerm_bd N α) ((haTerm_sum α).mul_right _) hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one hθ_nonneg hθ_lt, ← div_eq_mul_inv] at h1
      exact h1
    exact le_trans (mul_le_mul_of_nonneg_right htsum_le (pow_nonneg hτ_pos.le _)) hsum_le
  have hU_mv : ∀ h : V n, ‖h‖ < τ → HasSum (fun α : Fin n → ℕ => (∏ k : Fin n, h k ^ α k) • b α) (U (x₀ + h)) := by
    intro h hh
    have hnd : Summable (fun α : Fin n → ℕ => ‖∏ k : Fin n, h k ^ α k‖ * (τ ^ (∑ k : Fin n, α k))⁻¹) := by
      have h1 := summable_norm_mvSeries (𝕜 := ℝ) (E := ℝ) (fun α => (τ ^ (∑ k : Fin n, α k))⁻¹)
        hτ_pos zero_le_one (fun α => by
          rw [Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (pow_ne_zero _ hτ_pos.ne')]) hh
      refine h1.congr fun α => ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (τ ^ (∑ k : Fin n, α k))⁻¹)]
    have hdbl_norm : Summable (fun p : ℕ × (Fin n → ℕ) => ‖(∏ k : Fin n, h k ^ p.2 k) • aTerm p.1 p.2‖) := by
      let f1 : ℕ → ℝ := fun N => C * θ ^ N
      let f2 : (Fin n → ℕ) → ℝ := fun α => ‖∏ k : Fin n, h k ^ α k‖ * (τ ^ (∑ k : Fin n, α k))⁻¹
      have hf1 : Summable (fun N => ‖f1 N‖) := hgeom.congr fun N => (Real.norm_of_nonneg (by positivity)).symm
      have hf2 : Summable (fun α => ‖f2 α‖) := hnd.congr fun α => (Real.norm_of_nonneg (by positivity)).symm
      have hprod : Summable (fun p : ℕ × (Fin n → ℕ) => f1 p.1 * f2 p.2) :=
        summable_mul_of_summable_norm hf1 hf2
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hprod
      rw [norm_smul]
      have h1 := haTerm_bd p.1 p.2
      have h2 : ‖aTerm p.1 p.2‖ ≤ f1 p.1 * (τ ^ (∑ k : Fin n, p.2 k))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hτ_pos _)]; exact h1
      dsimp [f2]
      calc ‖∏ k : Fin n, h k ^ p.2 k‖ * ‖aTerm p.1 p.2‖
          ≤ ‖∏ k : Fin n, h k ^ p.2 k‖ * (f1 p.1 * (τ ^ (∑ k : Fin n, p.2 k))⁻¹) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = f1 p.1 * (‖∏ k : Fin n, h k ^ p.2 k‖ * (τ ^ (∑ k : Fin n, p.2 k))⁻¹) := by ring
    have hdbl : Summable (fun p : ℕ × (Fin n → ℕ) => (∏ k : Fin n, h k ^ p.2 k) • aTerm p.1 p.2) :=
      hdbl_norm.of_norm
    have hrow : ∀ N : ℕ, HasSum (fun α : Fin n → ℕ => (∏ k : Fin n, h k ^ α k) • aTerm N α)
        (wM ^ N • contPoly c M N (x₀ + h)) := by
      intro N
      have heq_sum : (∑ α ∈ multiIndicesBox n N, (∏ k : Fin n, h k ^ α k) • aTerm N α) =
          wM ^ N • contPoly c M N (x₀ + h) := by
        ext i
        have hC := contPolyC_shift_expand c M N x₀ (ofRealV h) i
        have hlhs_eq : (fun k => (x₀ k : ℂ) + ofRealV h k) = ofRealV (x₀ + h) := by
          ext k; simp [ofRealV]
        rw [hlhs_eq, contPolyC_ofReal] at hC
        have hre := congr_arg Complex.re hC
        simp only [Complex.ofReal_re] at hre
        have hsum_re : (∑ α ∈ multiIndicesBox n N,
            ((∏ k : Fin n, ((α k).factorial : ℂ))⁻¹ * (contDerivPoly c α M N x₀ i : ℂ)) *
              ∏ k : Fin n, (ofRealV h k) ^ α k).re =
            ∑ α ∈ multiIndicesBox n N,
              ((∏ k : Fin n, ((α k).factorial : ℝ))⁻¹ * contDerivPoly c α M N x₀ i) *
                ∏ k : Fin n, h k ^ α k := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hprod_eq : (∏ k : Fin n, (ofRealV h k) ^ α k) = ((∏ k : Fin n, h k ^ α k : ℝ) : ℂ) := by
            simp [ofRealV]
          have hfac_eq : (∏ k : Fin n, ((α k).factorial : ℂ))⁻¹ = (((∏ k : Fin n, ((α k).factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
            simp
          rw [hprod_eq, hfac_eq]
          norm_cast
        rw [hsum_re] at hre
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aTerm, hre, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [← heq_sum]
      refine hasSum_sum_of_ne_finset_zero fun α hα => ?_
      have hgt : N < ∑ k : Fin n, α k := by
        simp only [multiIndicesBox, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hα
        obtain ⟨k₀, hk₀⟩ := hα
        have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
        omega
      simp [aTerm, contDerivPoly_eq_zero_of_lt c α M N x₀ hgt]
    have hcol : ∀ α : Fin n → ℕ, HasSum (fun N : ℕ => (∏ k : Fin n, h k ^ α k) • aTerm N α)
        ((∏ k : Fin n, h k ^ α k) • b α) := by
      intro α
      exact (haTerm_sum α).of_norm.hasSum.const_smul (∏ k : Fin n, h k ^ α k)
    have hsum_eq : (∑' α : Fin n → ℕ, (∏ k : Fin n, h k ^ α k) • b α) = U (x₀ + h) := by
      have h1 : (∑' α : Fin n → ℕ, (∏ k : Fin n, h k ^ α k) • b α) =
          ∑' α : Fin n → ℕ, ∑' N : ℕ, (∏ k : Fin n, h k ^ α k) • aTerm N α := by
        refine tsum_congr fun α => (hcol α).tsum_eq.symm
      rw [h1]
      have hcomm := Summable.tsum_comm' (f := fun (N : ℕ) (α : Fin n → ℕ) => (∏ k : Fin n, h k ^ α k) • aTerm N α)
        hdbl (fun N => (hrow N).summable) (fun α => (hcol α).summable)
      rw [hcomm]
      exact tsum_congr fun N => (hrow N).tsum_eq
    have hsumm_b : Summable (fun α : Fin n → ℕ => (∏ k : Fin n, h k ^ α k) • b α) :=
      (summable_norm_mvSeries (𝕜 := ℝ) b hτ_pos (div_nonneg hC (sub_pos.mpr hθ_lt).le) hb_bd hh).of_norm
    rw [← hsum_eq]
    exact hsumm_b.hasSum
  have hp := hasFPowerSeriesOnBall_of_mvSeries ℝ b hτ_pos (div_nonneg hC (sub_pos.mpr hθ_lt).le)
    hb_bd hU_mv (τ / 2) (by positivity) (by linarith)
  refine ⟨hU_hasSum, hp.analyticAt, fun m a => ?_⟩
  rw [iteratedFDeriv_of_mvSeries b (by positivity) hp m a]
  let α := countIdx a
  have hfac_ne : (∏ k : Fin n, ((α k).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hhas_b : HasSum (fun N : ℕ => aTerm N α) (b α) := (haTerm_sum α).of_norm.hasSum
  have hscaled := hhas_b.const_smul (∏ k : Fin n, ((α k).factorial : ℝ))
  refine hscaled.congr_fun fun N => ?_
  dsimp [aTerm]
  rw [smul_smul]
  congr 1
  field_simp

/-! Section 3e: Uniqueness of multivariate power series vanishing on a real ball -/

lemma poly_eq_zero_of_vanish_box {n : ℕ} :
    ∀ (S : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℂ)
      {δ : ℝ}, 0 < δ →
      (∀ x : Fin n → ℝ, (∀ k : Fin n, |x k| < δ) →
        (∑ j ∈ S, a j * ∏ k : Fin n, (x k : ℂ) ^ j k) = 0) →
      ∀ j ∈ S, a j = 0 := by
  induction n with
  | zero =>
    intro S a δ _ hzero j hj
    have hS : S = {j} := by
      ext j'
      have : j' = j := funext fun k => Fin.elim0 k
      simp [this, hj]
    have h0 := hzero (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
    simpa [hS] using h0
  | succ n ih =>
    intro S a δ hδ hzero j₀ hj₀
    let S_tail : Finset (Fin n → ℕ) := S.image Fin.tail
    let K : Finset ℕ := S.image (fun j => j 0)
    let a_tail : (Fin n → ℕ) → ℂ := fun γ => if Fin.cons (j₀ 0) γ ∈ S then a (Fin.cons (j₀ 0) γ) else 0
    have htail_zero : ∀ x_tail : Fin n → ℝ, (∀ k : Fin n, |x_tail k| < δ) →
        (∑ γ ∈ S_tail, a_tail γ * ∏ k : Fin n, (x_tail k : ℂ) ^ γ k) = 0 := by
      intro x_tail hx_tail
      let c1 : ℕ → ℂ := fun d =>
        ∑ γ ∈ S_tail, (if Fin.cons d γ ∈ S then a (Fin.cons d γ) else 0) *
          ∏ k : Fin n, (x_tail k : ℂ) ^ γ k
      let P : Polynomial ℂ := ∑ d ∈ K, Polynomial.C (c1 d) * Polynomial.X ^ d
      have hP_eval : ∀ t : ℝ, |t| < δ → P.eval (t : ℂ) = 0 := by
        intro t ht
        have heval : P.eval (t : ℂ) = ∑ d ∈ K, c1 d * (t : ℂ) ^ d := by
          simp [P, Polynomial.eval_finsetSum]
        rw [heval, sum_split_head_tail S a (t : ℂ) (fun k => (x_tail k : ℂ))]
        have hcons_eq : ∀ k : Fin (n + 1),
            Fin.cons (α := fun _ => ℂ) (t : ℂ) (fun j => (x_tail j : ℂ)) k =
            ((Fin.cons (α := fun _ => ℝ) t x_tail k : ℝ) : ℂ) := fun k => by
          refine Fin.cases ?_ ?_ k <;> simp
        simp_rw [hcons_eq]
        refine hzero (Fin.cons t x_tail) fun k => ?_
        refine Fin.cases ?_ ?_ k
        · simpa using ht
        · intro k'; simpa using hx_tail k'
      have hP_zero : P = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot P ?_
        have hinf : (Set.Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
        have hinj : Set.InjOn (fun t : ℝ => (t : ℂ)) (Set.Ioo (-δ) δ) :=
          Complex.ofReal_injective.injOn
        refine (hinf.image hinj).mono ?_
        rintro _ ⟨t, ht, rfl⟩
        exact hP_eval t (abs_lt.mpr ht)
      have hcoeff := congr_arg (fun Q : Polynomial ℂ => Q.coeff (j₀ 0)) hP_zero
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hcoeff
      have hsingle : (∑ d ∈ K, if j₀ 0 = d then c1 d else 0) = c1 (j₀ 0) := by
        rw [Finset.sum_eq_single (j₀ 0)]
        · simp
        · intro d _ hne; exact if_neg (Ne.symm hne)
        · intro h; exact absurd (Finset.mem_image_of_mem _ hj₀) h
      rw [hsingle] at hcoeff
      exact hcoeff
    have hih := ih S_tail a_tail hδ htail_zero (Fin.tail j₀) (Finset.mem_image_of_mem _ hj₀)
    dsimp [a_tail] at hih
    simpa [Fin.cons_self_tail, hj₀] using hih

lemma mvSeries_unique_of_hasSum_nhds {n : ℕ} (a : (Fin n → ℕ) → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ x : V n, ‖x‖ < δ → HasSum (fun j : Fin n → ℕ => a j * ∏ k : Fin n, (x k : ℂ) ^ j k) 0) :
    ∀ j : Fin n → ℕ, a j = 0 := by
  intro j₀
  let m₀ := ∑ k : Fin n, j₀ k
  have hhom_zero : ∀ x : V n, (∀ k : Fin n, |x k| < δ / 2) →
      (∑ j ∈ multiIndicesOfDegree n m₀, a j * ∏ k : Fin n, (x k : ℂ) ^ j k) = 0 := by
    intro x hx
    have hx_norm : ‖x‖ ≤ δ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => by
      simpa [Real.norm_eq_abs] using (hx k).le
    let d : ℕ → ℂ := fun m => ∑ j ∈ multiIndicesOfDegree n m, a j * ∏ k : Fin n, (x k : ℂ) ^ j k
    have hd_has : ∀ t : ℝ, |t| < 1 → HasSum (fun m : ℕ => (t ^ m) • d m) 0 := by
      intro t ht
      have htx : ‖t • x‖ < δ := by
        rw [norm_smul, Real.norm_eq_abs]
        have : |t| * ‖x‖ ≤ 1 * (δ / 2) := mul_le_mul ht.le hx_norm (norm_nonneg _) zero_le_one
        linarith
      have hdeg := hasSum_degree_of_hasSum (hzero (t • x) htx)
      refine hdeg.congr_fun fun m => ?_
      dsimp [d]
      rw [Complex.ofReal_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hprod : (∏ k : Fin n, ((t * x k : ℝ) : ℂ) ^ j k) = (t : ℂ) ^ m * ∏ k : Fin n, (x k : ℂ) ^ j k := by
        simp only [Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, mem_multiIndicesOfDegree_iff.mp hj]
      rw [hprod]; ring
    have hd_summ : Summable d := (hasSum_degree_of_hasSum (hzero x (by linarith))).summable
    have hd_tend : Filter.Tendsto d Filter.atTop (𝓝 0) :=
      hd_summ.tendsto_cofinite_zero.comp (Nat.cofinite_eq_atTop ▸ Filter.tendsto_id)
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hd_tend 1 one_pos
    let Bd : ℝ := max 1 ((Finset.range (M₀ + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M₀)) (fun m => ‖d m‖))
    have hd_bd : ∀ m : ℕ, ‖d m‖ * (1 : ℝ) ^ m ≤ Bd := by
      intro m
      rw [one_pow, mul_one]
      by_cases hm : m < M₀ + 1
      · exact le_trans (Finset.le_sup' (fun m => ‖d m‖) (Finset.mem_range.mpr hm)) (le_max_right _ _)
      · have hdist := hM₀ m (by omega)
        rw [dist_zero_right] at hdist
        exact le_trans hdist.le (le_max_left _ _)
    have hzero_fn : (fun t : ℝ => ∑' m : ℕ, t ^ m • d m) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℂ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact (hd_has t ht).tsum_eq
    have hder := iteratedDeriv_tsum_pow (𝕜 := ℝ) (F := ℂ) d one_pos hd_bd m₀
    rw [hzero_fn.iteratedDeriv_eq m₀] at hder
    have hzero_der : iteratedDeriv m₀ (fun _ : ℝ => (0 : ℂ)) 0 = 0 := by
      cases m₀ with
      | zero => simp
      | succ k => simp
    rw [hzero_der] at hder
    have hfac_ne : (m₀.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₀)
    have h1 : (m₀.factorial : ℝ) • d m₀ = 0 := hder.symm
    exact (smul_eq_zero.mp h1).resolve_left hfac_ne
  exact poly_eq_zero_of_vanish_box (multiIndicesOfDegree n m₀) a (by positivity) hhom_zero j₀
    (mem_multiIndicesOfDegree_iff.mpr rfl)



/-! Section 4a: Converting `HasFPowerSeriesOnBall` to multivariate series, origin germ, and coordinate derivatives -/

def axisK (𝕜 : Type*) [Semiring 𝕜] {n : ℕ} (i : Fin n) : Fin n → 𝕜 := Pi.single i 1

lemma norm_axisK_le_one (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (i : Fin n) :
    ‖axisK 𝕜 i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  by_cases h : k = i
  · subst h; simp [axisK]
  · simp [axisK, h]

lemma vec_eq_sum_axisK (𝕜 : Type*) [Semiring 𝕜] {n : ℕ} (h : Fin n → 𝕜) :
    h = ∑ k : Fin n, h k • axisK 𝕜 k := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, axisK]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hne; simp [Ne.symm hne]
  · intro habs; exact absurd (Finset.mem_univ j) habs

lemma hasSum_proj {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} {n : ℕ}
    {f : ι → (Fin n → 𝕜)} {a : Fin n → 𝕜} (hf : HasSum f a) (i : Fin n) :
    HasSum (fun x => f x i) (a i) :=
  (ContinuousLinearMap.proj (R := 𝕜) i).hasSum hf

lemma iteratedDeriv_pi_apply {n : ℕ} : ∀ (k : ℕ) (f : ℂ → (Fin n → ℂ)) (z : ℂ),
    AnalyticAt ℂ f z → (iteratedDeriv k f z) = fun i => iteratedDeriv k (fun w => f w i) z := by
  intro k
  induction k with
  | zero => intro f z _; ext i; simp
  | succ k ih =>
    intro f z hf
    ext i
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hder_eq : (fun w => deriv f w i) =ᶠ[𝓝 z] (fun w => deriv (fun ζ => f ζ i) w) := by
      filter_upwards [hf.eventually_analyticAt] with w hw
      have hpi : ∀ j : Fin n, DifferentiableAt ℂ (fun ζ => f ζ j) w := fun j =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt.comp w
          hw.differentiableAt.hasFDerivAt).differentiableAt
      exact congr_fun (deriv_pi hpi) i
    have hih := congr_fun (ih (deriv f) z hf.deriv) i
    rw [hih, hder_eq.iteratedDeriv_eq k]

lemma mvSeries_of_hasFPowerSeriesOnBall {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {u : (Fin n → 𝕜) → E} {p : FormalMultilinearSeries 𝕜 (Fin n → 𝕜) E}
    {y : Fin n → 𝕜} {r : ENNReal} (hp : HasFPowerSeriesOnBall u p y r) :
    ∃ (b : (Fin n → ℕ) → E) (τ K : ℝ), 0 < τ ∧ 0 ≤ K ∧
      (∀ β : Fin n → ℕ, ‖b β‖ * τ ^ (∑ k : Fin n, β k) ≤ K) ∧
      (∀ h : Fin n → 𝕜, ‖h‖ < τ →
        HasSum (fun β : Fin n → ℕ => (∏ k : Fin n, h k ^ β k) • b β) (u (y + h))) := by
  have hr₀ : ∃ r₀ : NNReal, 0 < r₀ ∧ (r₀ : ENNReal) < r := by
    by_cases htop : r = ⊤
    · subst htop; exact ⟨1, one_pos, ENNReal.coe_lt_top⟩
    · have hpos : (0 : NNReal) < r.toNNReal := ENNReal.toNNReal_pos hp.r_pos.ne' htop
      refine ⟨r.toNNReal / 2, half_pos hpos, ?_⟩
      rw [← ENNReal.coe_toNNReal htop]
      exact ENNReal.coe_lt_coe.mpr (half_lt_self hpos)
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := hr₀
  obtain ⟨C, hC_pos, hC⟩ := p.norm_mul_pow_le_of_lt_radius (lt_of_lt_of_le hr₀_lt hp.r_le)
  let b : (Fin n → ℕ) → E := fun β =>
    ∑ a ∈ Finset.univ.filter (fun a : Fin (∑ k : Fin n, β k) → Fin n => countIdx a = β),
      p (∑ k : Fin n, β k) (axisK 𝕜 ∘ a)
  let τ : ℝ := (r₀ : ℝ) / ((n : ℝ) + 1)
  have hτ_pos : 0 < τ := by
    have : (0 : ℝ) < (r₀ : ℝ) := NNReal.coe_pos.mpr hr₀_pos
    positivity
  have hτ_le : τ ≤ (r₀ : ℝ) := by
    dsimp [τ]
    exact div_le_self (NNReal.coe_nonneg r₀) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
  have hb_bd : ∀ β : Fin n → ℕ, ‖b β‖ * τ ^ (∑ k : Fin n, β k) ≤ C := by
    intro β
    let m := ∑ k : Fin n, β k
    have hnorm_b : ‖b β‖ ≤ ((n : ℝ) + 1) ^ m * ‖p m‖ := by
      dsimp [b]
      calc ‖∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β), p m (axisK 𝕜 ∘ a)‖
          ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β), ‖p m (axisK 𝕜 ∘ a)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β), ‖p m‖ := by
            refine Finset.sum_le_sum fun a _ => ?_
            calc ‖p m (axisK 𝕜 ∘ a)‖
                ≤ ‖p m‖ * ∏ r : Fin m, ‖axisK 𝕜 (a r)‖ := (p m).le_opNorm _
              _ ≤ ‖p m‖ * ∏ _r : Fin m, (1 : ℝ) := by
                  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun r _ => norm_axisK_le_one 𝕜 _)
              _ = ‖p m‖ := by simp
        _ = ((Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β)).card : ℝ) * ‖p m‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) ^ m * ‖p m‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hcard : (Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β)).card ≤ n ^ m := by
              calc (Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β)).card
                  ≤ (Finset.univ : Finset (Fin m → Fin n)).card := Finset.card_filter_le _ _
                _ = n ^ m := by simp
            calc ((Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β)).card : ℝ)
                ≤ (n : ℝ) ^ m := by exact_mod_cast hcard
              _ ≤ ((n : ℝ) + 1) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) m
    have hpow : ((n : ℝ) + 1) ^ m * τ ^ m = (r₀ : ℝ) ^ m := by
      dsimp [τ]
      rw [← mul_pow]
      congr 1
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    calc ‖b β‖ * τ ^ m
        ≤ (((n : ℝ) + 1) ^ m * ‖p m‖) * τ ^ m := mul_le_mul_of_nonneg_right hnorm_b (pow_nonneg hτ_pos.le m)
      _ = ‖p m‖ * (((n : ℝ) + 1) ^ m * τ ^ m) := by ring
      _ = ‖p m‖ * (r₀ : ℝ) ^ m := by rw [hpow]
      _ ≤ C := hC m
  refine ⟨b, τ, C, hτ_pos, hC_pos.le, hb_bd, fun h hh => ?_⟩
  have hpm_eq : ∀ m : ℕ, p m (fun _ => h) = ∑ β ∈ multiIndicesOfDegree n m, (∏ k : Fin n, h k ^ β k) • b β := by
    intro m
    have hvec : (fun _ : Fin m => h) = fun _ : Fin m => ∑ k ∈ Finset.univ, h k • axisK 𝕜 k :=
      funext fun _ => vec_eq_sum_axisK 𝕜 h
    rw [hvec, (p m).map_sum_finset]
    have hpi : Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin n))) = Finset.univ := by
      ext a; simp
    rw [hpi]
    have hsmul : ∀ a : Fin m → Fin n,
        p m (fun r => h (a r) • axisK 𝕜 (a r)) = (∏ k : Fin n, h k ^ countIdx a k) • p m (axisK 𝕜 ∘ a) := by
      intro a
      rw [(p m).map_smul_univ, prod_eq_prod_pow_countIdx]
      rfl
    rw [Finset.sum_congr rfl (fun a _ => hsmul a)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := countIdx)
      (t := multiIndicesOfDegree n m) (fun a _ => countIdx_mem_multiIndicesOfDegree a)]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hβ_sum : ∑ k : Fin n, β k = m := mem_multiIndicesOfDegree_iff.mp hβ
    have hcongr : ∀ a ∈ Finset.univ.filter (fun a : Fin m → Fin n => countIdx a = β),
        (∏ k : Fin n, h k ^ countIdx a k) • p m (axisK 𝕜 ∘ a) =
        (∏ k : Fin n, h k ^ β k) • p m (axisK 𝕜 ∘ a) := by
      intro a ha; rw [(Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl hcongr, ← Finset.smul_sum]
    dsimp [b]
    subst hβ_sum
    rfl
  have hh_ball : h ∈ Metric.eball (0 : Fin n → 𝕜) r := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    have hlt1 : ENNReal.ofReal ‖h‖ < ENNReal.ofReal (r₀ : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr₀_pos)).mpr (lt_of_lt_of_le hh hτ_le)
    rw [ENNReal.ofReal_coe_nnreal] at hlt1
    exact lt_trans hlt1 hr₀_lt
  have hhas_u : HasSum (fun m : ℕ => p m (fun _ => h)) (u (y + h)) := hp.hasSum hh_ball
  have hsumm_b : Summable (fun β : Fin n → ℕ => (∏ k : Fin n, h k ^ β k) • b β) :=
    (summable_norm_mvSeries b hτ_pos hC_pos.le hb_bd hh).of_norm
  have hdeg := hasSum_degree_of_hasSum hsumm_b.hasSum
  simp_rw [← hpm_eq] at hdeg
  have heq : (∑' β : Fin n → ℕ, (∏ k : Fin n, h k ^ β k) • b β) = u (y + h) :=
    hdeg.unique hhas_u
  rw [← heq]
  exact hsumm_b.hasSum

lemma origin_coeff_eq_of_germ {n : ℕ} {c : Coeff n} {u : V n → V n}
    (hu : AnalyticAt ℝ u 0) (hg : germ c u) :
    ∃ (τ K : ℝ), 0 < τ ∧ 0 ≤ K ∧
      (∀ j : Fin n → ℕ, ‖c j‖ * τ ^ (∑ k : Fin n, j k) ≤ K) ∧
      (∀ x : V n, ‖x‖ < τ →
        HasSum (fun j : Fin n → ℕ => (∏ k : Fin n, x k ^ j k) • c j) (u x)) := by
  obtain ⟨p, r, hp⟩ := hu
  obtain ⟨b, τ, K, hτ_pos, hK_nonneg, hb_bd, hb_sum⟩ := mvSeries_of_hasFPowerSeriesOnBall hp
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hg
  let δ' : ℝ := min τ δ
  have hδ'_pos : 0 < δ' := lt_min hτ_pos hδ_pos
  have hc_eq_b : c = b := by
    funext j i
    have hzero : ∀ x : V n, ‖x‖ < δ' →
        HasSum (fun j : Fin n → ℕ => ((c j i - b j i : ℝ) : ℂ) * ∏ k : Fin n, (x k : ℂ) ^ j k) 0 := by
      intro x hx
      have hx_τ : ‖x‖ < τ := lt_of_lt_of_le hx (min_le_left _ _)
      have hx_δ : dist x 0 < δ := by simpa [dist_zero_right] using lt_of_lt_of_le hx (min_le_right _ _)
      have hc_x : HasSum (fun j : Fin n → ℕ => c j i * ∏ k : Fin n, x k ^ j k) (u x i) :=
        hδ hx_δ i
      have hb_x : HasSum (fun j : Fin n → ℕ => b j i * ∏ k : Fin n, x k ^ j k) (u x i) := by
        have hpi := hasSum_proj (by simpa using hb_sum x hx_τ) i
        refine hpi.congr_fun fun j => by simp [mul_comm]
      have hsub := hc_x.sub hb_x
      rw [sub_self] at hsub
      have hC := Complex.ofRealCLM.hasSum hsub
      rw [map_zero] at hC
      refine hC.congr_fun fun j => ?_
      simp [Complex.ofRealCLM_apply]
      ring
    have h0 := mvSeries_unique_of_hasSum_nhds (fun j => ((c j i - b j i : ℝ) : ℂ)) hδ'_pos hzero j
    have h0' : c j i - b j i = 0 := Complex.ofReal_eq_zero.mp h0
    linarith
  subst hc_eq_b
  refine ⟨τ, K, hτ_pos, hK_nonneg, hb_bd, fun x hx => ?_⟩
  simpa using hb_sum x hx

lemma hasSum_fderiv_axis_of_germ {n : ℕ} {c : Coeff n} {u : V n → V n}
    (hu : AnalyticAt ℝ u 0) (hg : germ c u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : V n, ‖x‖ < δ → ∀ i : Fin n,
      HasSum (fun j : Fin n → ℕ =>
        ((j i + 1 : ℕ) : ℝ) * c (Function.update j i (j i + 1)) i * ∏ k : Fin n, x k ^ j k)
        (fderiv ℝ u x (axis i) i) := by
  obtain ⟨τ, K, hτ_pos, hK_nonneg, hc_bd, hc_sum⟩ := origin_coeff_eq_of_germ hu hg
  have hp_an : AnalyticOnNhd ℝ u (Metric.ball 0 (τ / 2)) := by
    have hp := hasFPowerSeriesOnBall_of_mvSeries ℝ c (x₀ := 0) (f := u) hτ_pos hK_nonneg hc_bd
      (fun h hh => by simpa using hc_sum h hh) (τ / 2) (by positivity) (by linarith)
    intro x hx
    refine hp.analyticOnNhd x ?_
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    simpa [Metric.mem_ball, dist_zero_right] using hx
  refine ⟨τ / 4, by positivity, fun x hx i => ?_⟩
  have hdiff_u : DifferentiableAt ℝ u x :=
    (hp_an x (by rw [Metric.mem_ball, dist_zero_right]; linarith)).differentiableAt
  have hderiv_eq : deriv (fun t : ℝ => u (x + t • axis i) i) 0 = fderiv ℝ u x (axis i) i := by
    have hline : HasDerivAt (fun t : ℝ => x + t • axis i) (axis i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (axis i) |>.const_add x
    have hfd : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • axis i) := by
      simpa using hdiff_u.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => u (x + t • axis i)) (fderiv ℝ u x (axis i)) 0 :=
      hfd.comp_hasDerivAt 0 hline
    exact ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hcomp).deriv
  let aTerm : ℕ → (Fin n → ℕ) → ℝ := fun d ℓ =>
    ((ℓ i + d).choose d : ℝ) * c (Function.update ℓ i (ℓ i + d)) i * ∏ k : Fin n, x k ^ ℓ k
  have hchoose_le : ∀ a b : ℕ, (a + b).choose b ≤ 2 ^ (a + b) := fun a b => by
    calc (a + b).choose b ≤ ∑ k ∈ Finset.range (a + b + 1), (a + b).choose k :=
          Finset.single_le_sum (f := fun k => (a + b).choose k) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (a + b) := Nat.sum_range_choose (a + b)
  have hsum_upd : ∀ (ℓ : Fin n → ℕ) (d : ℕ),
      ∑ k : Fin n, Function.update ℓ i (ℓ i + d) k = (∑ k : Fin n, ℓ k) + d := by
    intro ℓ d
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ ℓ (Finset.mem_univ i)]
    have herase : ∑ k ∈ Finset.univ.erase i, Function.update ℓ i (ℓ i + d) k =
        ∑ k ∈ Finset.univ.erase i, ℓ k :=
      Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    rw [herase, Function.update_self]; ring
  have haTerm_bd : ∀ d : ℕ, ∀ ℓ : Fin n → ℕ,
      ‖aTerm d ℓ‖ * (τ / 2) ^ d ≤ K * (2 * ‖x‖ / τ) ^ (∑ k : Fin n, ℓ k) := by
    intro d ℓ
    dsimp [aTerm]
    have hci : ‖c (Function.update ℓ i (ℓ i + d)) i‖ ≤ K / τ ^ ((∑ k : Fin n, ℓ k) + d) := by
      rw [le_div_iff₀ (pow_pos hτ_pos _)]
      have h1 := hc_bd (Function.update ℓ i (ℓ i + d))
      rw [hsum_upd] at h1
      exact le_trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ i) (pow_nonneg hτ_pos.le _)) h1
    have hprod_le : ‖∏ k : Fin n, x k ^ ℓ k‖ ≤ ‖x‖ ^ (∑ k : Fin n, ℓ k) := by
      rw [norm_prod]
      calc ∏ k : Fin n, ‖x k ^ ℓ k‖
          = ∏ k : Fin n, ‖x k‖ ^ ℓ k := Finset.prod_congr rfl fun k _ => norm_pow _ _
        _ ≤ ∏ k : Fin n, ‖x‖ ^ ℓ k := Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
              (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x k) _)
        _ = ‖x‖ ^ (∑ k : Fin n, ℓ k) := Finset.prod_pow_eq_pow_sum _ _ _
    have hch : ‖(((ℓ i + d).choose d : ℕ) : ℝ)‖ ≤ (2 : ℝ) ^ ((∑ k : Fin n, ℓ k) + d) := by
      rw [Real.norm_natCast]
      have hle1 : (ℓ i + d).choose d ≤ 2 ^ (ℓ i + d) := hchoose_le (ℓ i) d
      have hle2 : ℓ i ≤ ∑ k : Fin n, ℓ k :=
        Finset.single_le_sum (f := ℓ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hle3 : 2 ^ (ℓ i + d) ≤ 2 ^ ((∑ k : Fin n, ℓ k) + d) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast le_trans hle1 hle3
    rw [← Real.norm_eq_abs, norm_mul, norm_mul]
    calc ‖((ℓ i + d).choose d : ℝ)‖ * ‖c (Function.update ℓ i (ℓ i + d)) i‖ * ‖∏ k : Fin n, x k ^ ℓ k‖ * (τ / 2) ^ d
        ≤ (2 : ℝ) ^ ((∑ k : Fin n, ℓ k) + d) * (K / τ ^ ((∑ k : Fin n, ℓ k) + d)) *
            ‖x‖ ^ (∑ k : Fin n, ℓ k) * (τ / 2) ^ d := by
          gcongr
      _ = K * (2 * ‖x‖ / τ) ^ (∑ k : Fin n, ℓ k) := by
          rw [pow_add, pow_add, div_pow, div_pow, mul_pow]
          have hτne : τ ≠ 0 := hτ_pos.ne'
          field_simp
  have hq_lt : 2 * ‖x‖ / τ < 1 := by
    rw [div_lt_one hτ_pos]; linarith
  have hsum_ℓ : Summable (fun ℓ : Fin n → ℕ => K * (2 * ‖x‖ / τ) ^ (∑ k : Fin n, ℓ k)) := by
    have h1 := summable_prod_pow_of_lt_one (n := n) (q := 2 * ‖x‖ / τ) (by positivity) hq_lt
    refine (h1.mul_left K).congr fun ℓ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have haTerm_summ_ℓ : ∀ d : ℕ, Summable (fun ℓ : Fin n → ℕ => ‖aTerm d ℓ‖) := by
    intro d
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => ?_)
      (hsum_ℓ.mul_right ((τ / 2) ^ d)⁻¹)
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (by positivity : 0 < τ / 2) d)]
    exact haTerm_bd d ℓ
  let coeff1d : ℕ → ℝ := fun d => ∑' ℓ : Fin n → ℕ, aTerm d ℓ
  let M_bd : ℝ := ∑' ℓ : Fin n → ℕ, K * (2 * ‖x‖ / τ) ^ (∑ k : Fin n, ℓ k)
  have hcoeff_bd : ∀ d : ℕ, ‖coeff1d d‖ * (τ / 2) ^ d ≤ M_bd := by
    intro d
    have h1 : ‖coeff1d d‖ ≤ ∑' ℓ : Fin n → ℕ, ‖aTerm d ℓ‖ := norm_tsum_le_tsum_norm (haTerm_summ_ℓ d)
    calc ‖coeff1d d‖ * (τ / 2) ^ d
        ≤ (∑' ℓ : Fin n → ℕ, ‖aTerm d ℓ‖) * (τ / 2) ^ d :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (by positivity) d)
      _ = ∑' ℓ : Fin n → ℕ, ‖aTerm d ℓ‖ * (τ / 2) ^ d := tsum_mul_right.symm
      _ ≤ M_bd := Summable.tsum_le_tsum (fun ℓ => haTerm_bd d ℓ) ((haTerm_summ_ℓ d).mul_right _) hsum_ℓ
  have hfun_eq : (fun t : ℝ => u (x + t • axis i) i) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => ∑' d : ℕ, t ^ d • coeff1d d) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < τ / 4)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hxt : ‖x + t • axis i‖ < τ := by
      have haxis : ‖axis (n := n) i‖ ≤ 1 := norm_axisK_le_one ℝ i
      have h1 : ‖x + t • axis i‖ ≤ ‖x‖ + |t| * ‖axis (n := n) i‖ := by
        calc ‖x + t • axis i‖ ≤ ‖x‖ + ‖t • axis i‖ := norm_add_le _ _
          _ = ‖x‖ + |t| * ‖axis (n := n) i‖ := by rw [norm_smul, Real.norm_eq_abs]
      have h2 : |t| * ‖axis (n := n) i‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left haxis (abs_nonneg t)
      linarith
    have hhas_u : HasSum (fun j : Fin n → ℕ => c j i * ∏ k : Fin n, (x + t • axis i) k ^ j k)
        (u (x + t • axis i) i) := by
      have hpi := hasSum_proj (hc_sum (x + t • axis i) hxt) i
      refine hpi.congr_fun fun j => by simp [mul_comm]
    have htd : Summable (fun d : ℕ => (|t| / (τ / 2)) ^ d) :=
      summable_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
    have hdbl_norm : Summable (fun p : ℕ × (Fin n → ℕ) => ‖t ^ p.1 * aTerm p.1 p.2‖) := by
      let f1 : ℕ → ℝ := fun d => (|t| / (τ / 2)) ^ d
      let f2 : (Fin n → ℕ) → ℝ := fun ℓ => K * (2 * ‖x‖ / τ) ^ (∑ k : Fin n, ℓ k)
      have hf1 : Summable (fun d => ‖f1 d‖) := htd.congr fun d => (Real.norm_of_nonneg (by positivity)).symm
      have hf2 : Summable (fun ℓ => ‖f2 ℓ‖) := hsum_ℓ.congr fun ℓ => (Real.norm_of_nonneg (by positivity)).symm
      have hprod : Summable (fun p : ℕ × (Fin n → ℕ) => f1 p.1 * f2 p.2) :=
        summable_mul_of_summable_norm hf1 hf2
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hprod
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      have h1 := haTerm_bd p.1 p.2
      have h2 : ‖aTerm p.1 p.2‖ ≤ f2 p.2 / (τ / 2) ^ p.1 := (le_div_iff₀ (pow_pos (by positivity) _)).mpr h1
      dsimp [f1]
      rw [div_pow, ← Real.norm_eq_abs]
      calc |t| ^ p.1 * ‖aTerm p.1 p.2‖
          ≤ |t| ^ p.1 * (f2 p.2 / (τ / 2) ^ p.1) := mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg _) _)
        _ = |t| ^ p.1 / (τ / 2) ^ p.1 * f2 p.2 := by ring
    have hdbl : Summable (fun p : ℕ × (Fin n → ℕ) => t ^ p.1 * aTerm p.1 p.2) := hdbl_norm.of_norm
    have hfib := hdbl.hasSum.tsum_fiberwise (fun p : ℕ × (Fin n → ℕ) => Function.update p.2 i (p.2 i + p.1))
    have hfib_eq : ∀ j : Fin n → ℕ,
        (∑' (q : (fun p : ℕ × (Fin n → ℕ) => Function.update p.2 i (p.2 i + p.1)) ⁻¹' {j}),
          t ^ q.1.1 * aTerm q.1.1 q.1.2) = c j i * ∏ k : Fin n, (x + t • axis i) k ^ j k := by
      intro j
      let e : (Finset.range (j i + 1)) ≃
          ((fun p : ℕ × (Fin n → ℕ) => Function.update p.2 i (p.2 i + p.1)) ⁻¹' {j}) :=
        { toFun := fun ⟨d, hd⟩ =>
            ⟨(d, Function.update j i (j i - d)), by
              change Function.update (Function.update j i (j i - d)) i (Function.update j i (j i - d) i + d) = j
              have hdle : d ≤ j i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
              rw [Function.update_self, Nat.sub_add_cancel hdle, Function.update_idem, Function.update_eq_self]⟩
          invFun := fun ⟨⟨d, ℓ⟩, hq⟩ =>
            ⟨d, Finset.mem_range.mpr (by
              have hi : ℓ i + d = j i := by
                have := congr_fun hq i
                simpa using this
              omega)⟩
          left_inv := fun ⟨d, _⟩ => rfl
          right_inv := fun ⟨⟨d, ℓ⟩, hq⟩ => by
            ext1
            refine Prod.ext rfl (funext fun k => ?_)
            change Function.update j i (j i - d) k = ℓ k
            by_cases hk : k = i
            · subst hk
              have hi : ℓ k + d = j k := by simpa using congr_fun hq k
              rw [Function.update_self]; omega
            · rw [Function.update_of_ne hk]
              have hk' := congr_fun hq k
              simpa [Function.update_of_ne hk] using hk'.symm }
      have hts := Equiv.tsum_eq e (fun q => t ^ q.1.1 * aTerm q.1.1 q.1.2)
      rw [← hts, tsum_fintype, Finset.univ_eq_attach]
      have hsum_attach : (∑ b ∈ (Finset.range (j i + 1)).attach, t ^ (e b).1.1 * aTerm (e b).1.1 (e b).1.2) =
          ∑ d ∈ Finset.range (j i + 1), t ^ d * aTerm d (Function.update j i (j i - d)) :=
        Finset.sum_attach (Finset.range (j i + 1)) (fun d => t ^ d * aTerm d (Function.update j i (j i - d)))
      rw [hsum_attach]
      have hprod_split : (∏ k : Fin n, (x + t • axis i) k ^ j k) =
          (x i + t) ^ j i * ∏ k ∈ Finset.univ.erase i, x k ^ j k := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp [axis]
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hne : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [axis, hne]
      rw [hprod_split, add_comm (x i) t, add_pow, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdle : d ≤ j i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      dsimp [aTerm]
      rw [Function.update_self, Nat.sub_add_cancel hdle, Function.update_idem, Function.update_eq_self]
      have hprod_upd : (∏ k : Fin n, x k ^ Function.update j i (j i - d) k) =
          x i ^ (j i - d) * ∏ k ∈ Finset.univ.erase i, x k ^ j k := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun k hk => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [hprod_upd]; ring
    have hfib' : HasSum (fun j : Fin n → ℕ => c j i * ∏ k : Fin n, (x + t • axis i) k ^ j k)
        (∑' p : ℕ × (Fin n → ℕ), t ^ p.1 * aTerm p.1 p.2) :=
      hfib.congr_fun fun j => (hfib_eq j).symm
    have htsum_eq : (∑' p : ℕ × (Fin n → ℕ), t ^ p.1 * aTerm p.1 p.2) = u (x + t • axis i) i :=
      hfib'.unique hhas_u
    rw [← htsum_eq, hdbl.tsum_prod' (fun d => (haTerm_summ_ℓ d).of_norm.mul_left (t ^ d))]
    refine tsum_congr fun d => ?_
    dsimp [coeff1d]
    rw [tsum_mul_left]
  have hder1 := iteratedDeriv_tsum_pow (𝕜 := ℝ) (F := ℝ) coeff1d (by positivity : 0 < τ / 2) hcoeff_bd 1
  rw [iteratedDeriv_one, ← hfun_eq.deriv_eq, hderiv_eq] at hder1
  simp only [Nat.factorial_one, Nat.cast_one, one_smul] at hder1
  rw [hder1]
  have hhas1 : HasSum (fun ℓ : Fin n → ℕ => aTerm 1 ℓ) (coeff1d 1) :=
    (haTerm_summ_ℓ 1).of_norm.hasSum
  refine hhas1.congr_fun fun ℓ => ?_
  dsimp [aTerm]
  rw [Nat.choose_one_right]

/-! Section 4b: Global complexification of a globally real-analytic function -/

lemma complexify_local {n : ℕ} {u : V n → V n} {y : V n} (hu : AnalyticAt ℝ u y) :
    ∃ (δ B : ℝ) (ũ : (Fin n → ℂ) → (Fin n → ℂ)),
      0 < δ ∧ 0 ≤ B ∧
      AnalyticOnNhd ℂ ũ (Metric.ball (ofRealV y) δ) ∧
      (∀ x : V n, ‖x - y‖ < δ → ũ (ofRealV x) = ofRealV (u x)) ∧
      (∀ z ∈ Metric.ball (ofRealV y) (δ / 2), ‖ũ z‖ ≤ B) := by
  obtain ⟨p, r, hp⟩ := hu
  obtain ⟨b, τ, K, hτ_pos, hK_nonneg, hb_bd, hb_sum⟩ := mvSeries_of_hasFPowerSeriesOnBall hp
  let bC : (Fin n → ℕ) → (Fin n → ℂ) := fun β => ofRealV (b β)
  have hbC_bd : ∀ β : Fin n → ℕ, ‖bC β‖ * τ ^ (∑ k : Fin n, β k) ≤ K := fun β => by
    simpa [bC, norm_ofRealV] using hb_bd β
  let ũ : (Fin n → ℂ) → (Fin n → ℂ) := fun z =>
    ∑' β : Fin n → ℕ, (∏ k : Fin n, (z k - (y k : ℂ)) ^ β k) • bC β
  have hũ_sum : ∀ h : Fin n → ℂ, ‖h‖ < τ →
      HasSum (fun β : Fin n → ℕ => (∏ k : Fin n, h k ^ β k) • bC β) (ũ (ofRealV y + h)) := by
    intro h hh
    have heq : ũ (ofRealV y + h) = ∑' β : Fin n → ℕ, (∏ k : Fin n, h k ^ β k) • bC β := by
      dsimp [ũ]
      refine tsum_congr fun β => ?_
      congr 1
      refine Finset.prod_congr rfl fun k _ => by simp [ofRealV]
    rw [heq]
    exact (summable_norm_mvSeries bC hτ_pos hK_nonneg hbC_bd hh).of_norm.hasSum
  have hpC := hasFPowerSeriesOnBall_of_mvSeries ℂ bC hτ_pos hK_nonneg hbC_bd hũ_sum
    (τ / 2) (by positivity) (by linarith)
  let B : ℝ := ∑' β : Fin n → ℕ, K * (1 / 2 : ℝ) ^ (∑ k : Fin n, β k)
  have hB_summ : Summable (fun β : Fin n → ℕ => K * (1 / 2 : ℝ) ^ (∑ k : Fin n, β k)) := by
    have h1 := summable_prod_pow_of_lt_one (n := n) (q := 1 / 2) (by norm_num) (by norm_num)
    exact (h1.mul_left K).congr fun β => by rw [Finset.prod_pow_eq_pow_sum]
  have hB_nonneg : 0 ≤ B := tsum_nonneg fun _ => by positivity
  refine ⟨τ / 2, B, ũ, by positivity, hB_nonneg, ?_, ?_, ?_⟩
  · intro z hz
    refine hpC.analyticOnNhd z ?_
    rw [Metric.mem_eball, edist_eq_enorm_sub, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  · intro x hx
    have hx_τ : ‖x - y‖ < τ := by linarith
    have hreal := hb_sum (x - y) hx_τ
    rw [add_sub_cancel] at hreal
    have hcomp := hũ_sum (ofRealV (x - y)) (by rwa [norm_ofRealV])
    have hxy : ofRealV y + ofRealV (x - y) = ofRealV x := by ext k; simp [ofRealV]
    rw [hxy] at hcomp
    ext i
    have hreal_i := hasSum_proj hreal i
    have hcomp_i := hasSum_proj hcomp i
    have hC_i := Complex.ofRealCLM.hasSum hreal_i
    have hcongr : (fun β : Fin n → ℕ => (((∏ k : Fin n, (x k - y k) ^ β k) • b β) i : ℂ)) =
        fun β : Fin n → ℕ => ((∏ k : Fin n, ofRealV (x - y) k ^ β k) • bC β) i := by
      ext β; simp [ofRealV, bC]
    rw [← hcongr] at hcomp_i
    exact hcomp_i.unique hC_i
  · intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hle : ‖z - ofRealV y‖ < τ / 2 := lt_trans hz (by linarith)
    have hsumm := summable_norm_mvSeries bC hτ_pos hK_nonneg hbC_bd (by linarith : ‖z - ofRealV y‖ < τ)
    have hterm_le : ∀ β : Fin n → ℕ,
        ‖(∏ k : Fin n, (z k - (y k : ℂ)) ^ β k) • bC β‖ ≤ K * (1 / 2 : ℝ) ^ (∑ k : Fin n, β k) := by
      intro β
      rw [norm_smul, norm_prod]
      have h1 : (∏ k : Fin n, ‖(z k - (y k : ℂ)) ^ β k‖) ≤ (τ / 2) ^ (∑ k : Fin n, β k) := by
        calc ∏ k : Fin n, ‖(z k - (y k : ℂ)) ^ β k‖
            = ∏ k : Fin n, ‖z k - (y k : ℂ)‖ ^ β k := Finset.prod_congr rfl fun k _ => norm_pow _ _
          _ ≤ ∏ k : Fin n, (τ / 2) ^ β k := Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
                (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (le_trans (norm_le_pi_norm (z - ofRealV y) k) hle.le) _)
          _ = (τ / 2) ^ (∑ k : Fin n, β k) := Finset.prod_pow_eq_pow_sum _ _ _
      have h2 : ‖bC β‖ ≤ K / τ ^ (∑ k : Fin n, β k) := (le_div_iff₀ (pow_pos hτ_pos _)).mpr (hbC_bd β)
      calc (∏ k : Fin n, ‖(z k - (y k : ℂ)) ^ β k‖) * ‖bC β‖
          ≤ (τ / 2) ^ (∑ k : Fin n, β k) * (K / τ ^ (∑ k : Fin n, β k)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = K * (1 / 2 : ℝ) ^ (∑ k : Fin n, β k) := by
            rw [div_pow, one_div_pow]; have hτne : τ ≠ 0 := hτ_pos.ne'; field_simp
    calc ‖ũ z‖ ≤ ∑' β : Fin n → ℕ, ‖(∏ k : Fin n, (z k - (y k : ℂ)) ^ β k) • bC β‖ :=
          norm_tsum_le_tsum_norm hsumm
      _ ≤ B := Summable.tsum_le_tsum hterm_le hsumm hB_summ

lemma complexify_overlap {n : ℕ} {u : V n → V n} {y₁ y₂ : V n} {δ₁ δ₂ : ℝ}
    {ũ₁ ũ₂ : (Fin n → ℂ) → (Fin n → ℂ)}
    (h1_an : AnalyticOnNhd ℂ ũ₁ (Metric.ball (ofRealV y₁) δ₁))
    (h2_an : AnalyticOnNhd ℂ ũ₂ (Metric.ball (ofRealV y₂) δ₂))
    (h1_eq : ∀ x : V n, ‖x - y₁‖ < δ₁ → ũ₁ (ofRealV x) = ofRealV (u x))
    (h2_eq : ∀ x : V n, ‖x - y₂‖ < δ₂ → ũ₂ (ofRealV x) = ofRealV (u x))
    {z : Fin n → ℂ} (hz₁ : z ∈ Metric.ball (ofRealV y₁) δ₁) (hz₂ : z ∈ Metric.ball (ofRealV y₂) δ₂) :
    ũ₁ z = ũ₂ z := by
  rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
  let a : V n := reV z
  have ha₁ : ‖a - y₁‖ < δ₁ := lt_of_le_of_lt (norm_reV_sub_le z y₁) hz₁
  have ha₂ : ‖a - y₂‖ < δ₂ := lt_of_le_of_lt (norm_reV_sub_le z y₂) hz₂
  let γ : ℝ → (Fin n → ℂ) := fun t => ofRealV a + (t : ℂ) • (z - ofRealV a)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ t ∈ Metric.ball (ofRealV y₁) δ₁ ∧ γ t ∈ Metric.ball (ofRealV y₂) δ₂ := by
    intro t ht
    have hnorm_le : ∀ (y : V n), ‖γ t - ofRealV y‖ ≤ ‖z - ofRealV y‖ := by
      intro y
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
      have hcoord : (γ t - ofRealV y) k = (((z k).re - y k : ℝ) : ℂ) + (((t * (z k).im : ℝ) : ℂ) * Complex.I) := by
        dsimp [γ, ofRealV, a, reV]
        apply Complex.ext <;> simp
      have hcoord_z : (z - ofRealV y) k = (((z k).re - y k : ℝ) : ℂ) + (((z k).im : ℂ) * Complex.I) := by
        dsimp [ofRealV]
        apply Complex.ext <;> simp
      have hsq : ‖(γ t - ofRealV y) k‖ ^ 2 ≤ ‖(z - ofRealV y) k‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hcoord, hcoord_z]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        have ht2 : t * t ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [sq_nonneg (z k).im]
      have hle_k : ‖(γ t - ofRealV y) k‖ ≤ ‖(z - ofRealV y) k‖ := by
        nlinarith [norm_nonneg ((γ t - ofRealV y) k), norm_nonneg ((z - ofRealV y) k)]
      exact le_trans hle_k (norm_le_pi_norm (z - ofRealV y) k)
    exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (hnorm_le y₁) hz₁,
           by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (hnorm_le y₂) hz₂⟩
  have hdiff_an : AnalyticAt ℂ (fun w => ũ₁ w - ũ₂ w) (ofRealV a) :=
    (h1_an (ofRealV a) (by rw [Metric.mem_ball, dist_eq_norm, norm_ofRealV_sub]; exact ha₁)).sub
      (h2_an (ofRealV a) (by rw [Metric.mem_ball, dist_eq_norm, norm_ofRealV_sub]; exact ha₂))
  obtain ⟨p, r, hp⟩ := hdiff_an
  obtain ⟨d, τ, K, hτ_pos, _, _, hd_sum⟩ := mvSeries_of_hasFPowerSeriesOnBall hp
  let ε : ℝ := min τ (min (δ₁ - ‖a - y₁‖) (δ₂ - ‖a - y₂‖))
  have hε_pos : 0 < ε := lt_min hτ_pos (lt_min (sub_pos.mpr ha₁) (sub_pos.mpr ha₂))
  have hd_zero : ∀ β : Fin n → ℕ, d β = 0 := by
    intro β
    ext i
    have hzero_x : ∀ x : V n, ‖x‖ < ε →
        HasSum (fun j : Fin n → ℕ => d j i * ∏ k : Fin n, (x k : ℂ) ^ j k) 0 := by
      intro x hx
      have hx_τ : ‖ofRealV x‖ < τ := by
        rw [norm_ofRealV]; exact lt_of_lt_of_le hx (min_le_left _ _)
      have hx1 : ‖a + x - y₁‖ < δ₁ := by
        have h1 : ‖a + x - y₁‖ ≤ ‖a - y₁‖ + ‖x‖ := by
          have : a + x - y₁ = (a - y₁) + x := by abel
          rw [this]; exact norm_add_le _ _
        have h2 : ‖x‖ < δ₁ - ‖a - y₁‖ := lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _))
        linarith
      have hx2 : ‖a + x - y₂‖ < δ₂ := by
        have h1 : ‖a + x - y₂‖ ≤ ‖a - y₂‖ + ‖x‖ := by
          have : a + x - y₂ = (a - y₂) + x := by abel
          rw [this]; exact norm_add_le _ _
        have h2 : ‖x‖ < δ₂ - ‖a - y₂‖ := lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_right _ _))
        linarith
      have hsum_x := hd_sum (ofRealV x) hx_τ
      have hax : ofRealV a + ofRealV x = ofRealV (a + x) := by ext k; simp [ofRealV]
      rw [hax, h1_eq (a + x) hx1, h2_eq (a + x) hx2, sub_self] at hsum_x
      have hpi := hasSum_proj hsum_x i
      refine hpi.congr_fun fun j => by simp [ofRealV, mul_comm]
    exact mvSeries_unique_of_hasSum_nhds (fun j => d j i) hε_pos hzero_x β
  have hev_eq : (fun t : ℝ => ũ₁ (γ t)) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => ũ₂ (γ t)) := by
    have hγ_cont : ContinuousAt γ 0 := by
      dsimp [γ]
      exact continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).smul continuousAt_const)
    have hmem : Metric.ball (ofRealV a) τ ∈ 𝓝 (γ 0) := by
      have hγ0 : γ 0 = ofRealV a := by simp [γ]
      rw [hγ0]; exact Metric.ball_mem_nhds _ hτ_pos
    filter_upwards [hγ_cont.eventually hmem] with t ht
    rw [dist_eq_norm] at ht
    have hsum_t := hd_sum (γ t - ofRealV a) ht
    rw [add_sub_cancel] at hsum_t
    have h0 : HasSum (fun β : Fin n → ℕ => (∏ k : Fin n, (γ t - ofRealV a) k ^ β k) • d β) 0 := by
      have : (fun β : Fin n → ℕ => (∏ k : Fin n, (γ t - ofRealV a) k ^ β k) • d β) = fun _ => 0 := by
        ext β; simp [hd_zero β]
      rw [this]; exact hasSum_zero
    exact sub_eq_zero.mp (hsum_t.unique h0)
  have hγ_an : ∀ t : ℝ, AnalyticAt ℝ γ t := fun t =>
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).smul analyticAt_const)
  have hg1 : AnalyticOnNhd ℝ (fun t : ℝ => ũ₁ (γ t)) (Set.Icc 0 1) := fun t ht =>
    ((h1_an (γ t) (hγ_mem t ht).1).restrictScalars).comp (hγ_an t)
  have hg2 : AnalyticOnNhd ℝ (fun t : ℝ => ũ₂ (γ t)) (Set.Icc 0 1) := fun t ht =>
    ((h2_an (γ t) (hγ_mem t ht).2).restrictScalars).comp (hγ_an t)
  have heqOn := hg1.eqOn_of_preconnected_of_eventuallyEq hg2 isPreconnected_Icc
    (Set.left_mem_Icc.mpr zero_le_one) hev_eq
  have h1 := heqOn (Set.right_mem_Icc.mpr zero_le_one)
  have hγ1 : γ 1 = z := by simp [γ]
  simpa [hγ1] using h1

/-! Section 4c: Forward direction (conformal continuation bounds + coordinate derivatives) -/

lemma summable_poly_mul_geom {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ n * q ^ m) := by
  let r : ℝ := (q + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hq_le_r : q ≤ r := by dsimp [r]; linarith
  let g : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ n * r ^ (m + 1)
  have htend : Filter.Tendsto g Filter.atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one n hr_pos.le hr_lt1
    have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
    refine h2.congr fun m => by dsimp [g]; push_cast; rfl
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
  let C₂ : ℝ := max 1 ((Finset.range (M₁ + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M₁)) g)
  have hC₂ : ∀ m : ℕ, g m ≤ C₂ := by
    intro m
    by_cases hm : m < M₁ + 1
    · exact le_trans (Finset.le_sup' g (Finset.mem_range.mpr hm)) (le_max_right _ _)
    · have hdist := hM₁ m (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [g]; positivity)] at hdist
      exact le_trans hdist.le (le_max_left _ _)
  have hqr_lt : q / r < 1 := (div_lt_one hr_pos).mpr (by dsimp [r]; linarith)
  have hgeom : Summable (fun m : ℕ => (C₂ / r) * (q / r) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hqr_lt).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hgeom
  have hcalc : ((m : ℝ) + 1) ^ n * q ^ m = (g m / r) * (q / r) ^ m := by
    dsimp only [g]
    rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hr_pos.ne', mul_assoc, ← mul_pow,
      mul_div_cancel₀ _ hr_pos.ne']
  rw [hcalc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hC₂ m) hr_pos.le) (by positivity)

lemma complexify_ray_tube {n : ℕ} {u : V n → V n}
    (hu : AnalyticOnNhd ℝ u Set.univ) (x₀ : V n) :
    ∃ (ε δ₀ B₀ : ℝ) (Ω : Set (Fin n → ℂ)) (U_glob : (Fin n → ℂ) → (Fin n → ℂ)),
      0 < ε ∧ 0 < δ₀ ∧ 0 ≤ B₀ ∧
      Metric.ball (ofRealV (0 : V n)) δ₀ ⊆ Ω ∧
      AnalyticOnNhd ℂ U_glob Ω ∧
      (∀ z ∈ Ω, ‖U_glob z‖ ≤ B₀) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : Fin n → ℂ, ‖z - ofRealV (t • x₀)‖ < ε → z ∈ Ω) ∧
      (∀ x : V n, ofRealV x ∈ Ω → U_glob (ofRealV x) = ofRealV (u x)) := by
  classical
  have hloc : ∀ y : V n, ∃ (δ B : ℝ) (ũ : (Fin n → ℂ) → (Fin n → ℂ)),
      0 < δ ∧ 0 ≤ B ∧
      AnalyticOnNhd ℂ ũ (Metric.ball (ofRealV y) δ) ∧
      (∀ x : V n, ‖x - y‖ < δ → ũ (ofRealV x) = ofRealV (u x)) ∧
      (∀ z ∈ Metric.ball (ofRealV y) (δ / 2), ‖ũ z‖ ≤ B) :=
    fun y => complexify_local (hu y (Set.mem_univ y))
  choose δ B ũ hδ_pos hB_nonneg hũ_an hũ_eq hũ_bd using hloc
  let U_t : V n → Set ℝ := fun y => {t : ℝ | ‖t • x₀ - y‖ < δ y / 4}
  have hU_open : ∀ y : V n, IsOpen (U_t y) := fun y => by
    have hcont : Continuous (fun t : ℝ => ‖t • x₀ - y‖) :=
      ((continuous_id.smul continuous_const).sub continuous_const).norm
    exact isOpen_lt hcont continuous_const
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ y : V n, U_t y := fun t _ =>
    Set.mem_iUnion.mpr ⟨t • x₀, by simp [U_t, hδ_pos (t • x₀)]⟩
  obtain ⟨S, hS_cover⟩ := isCompact_Icc.elim_finite_subcover U_t hU_open hcover
  let S' : Finset (V n) := insert 0 S
  have hS'_ne : S'.Nonempty := Finset.insert_nonempty 0 S
  let ε : ℝ := S'.inf' hS'_ne (fun y => δ y / 4)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro y _; exact div_pos (hδ_pos y) (by norm_num)
  let B₀ : ℝ := S'.sup' hS'_ne B
  have hB₀_nonneg : 0 ≤ B₀ := le_trans (hB_nonneg 0) (Finset.le_sup' B (Finset.mem_insert_self 0 S))
  let Ω : Set (Fin n → ℂ) := ⋃ y ∈ S', Metric.ball (ofRealV y) (δ y / 2)
  let U_glob : (Fin n → ℂ) → (Fin n → ℂ) := fun z =>
    if h : ∃ y ∈ S', z ∈ Metric.ball (ofRealV y) (δ y / 2) then ũ h.choose z else 0
  have hU_glob_eq : ∀ y ∈ S', ∀ z ∈ Metric.ball (ofRealV y) (δ y / 2), U_glob z = ũ y z := by
    intro y hy z hz
    have hex : ∃ y' ∈ S', z ∈ Metric.ball (ofRealV y') (δ y' / 2) := ⟨y, hy, hz⟩
    dsimp [U_glob]
    rw [dif_pos hex]
    have hspec := hex.choose_spec
    exact complexify_overlap (hũ_an _) (hũ_an y) (hũ_eq _) (hũ_eq y)
      (Metric.ball_subset_ball (by linarith [hδ_pos hex.choose]) hspec.2)
      (Metric.ball_subset_ball (by linarith [hδ_pos y]) hz)
  have hU_glob_an : AnalyticOnNhd ℂ U_glob Ω := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
    have han_y : AnalyticAt ℂ (ũ y) z :=
      hũ_an y z (Metric.ball_subset_ball (by linarith [hδ_pos y]) hzy)
    refine han_y.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hzy] with w hw
    exact (hU_glob_eq y hy w hw).symm
  have hU_glob_bd : ∀ z ∈ Ω, ‖U_glob z‖ ≤ B₀ := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
    rw [hU_glob_eq y hy z hzy]
    exact le_trans (hũ_bd y z hzy) (Finset.le_sup' B hy)
  have htube : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ z : Fin n → ℂ,
      ‖z - ofRealV (t • x₀)‖ < ε → z ∈ Ω := by
    intro t ht z hz
    obtain ⟨y, hyS, hty⟩ := Set.mem_iUnion₂.mp (hS_cover ht)
    have hyS' : y ∈ S' := Finset.mem_insert_of_mem hyS
    have hε_le : ε ≤ δ y / 4 := Finset.inf'_le (fun y => δ y / 4) hyS'
    refine Set.mem_iUnion₂.mpr ⟨y, hyS', ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖z - ofRealV y‖ ≤ ‖z - ofRealV (t • x₀)‖ + ‖ofRealV (t • x₀) - ofRealV y‖ := by
      have : z - ofRealV y = (z - ofRealV (t • x₀)) + (ofRealV (t • x₀) - ofRealV y) := by abel
      rw [this]; exact norm_add_le _ _
    rw [norm_ofRealV_sub] at h1
    change ‖t • x₀ - y‖ < δ y / 4 at hty
    linarith
  have hball0 : Metric.ball (ofRealV (0 : V n)) (δ 0 / 2) ⊆ Ω := fun z hz =>
    Set.mem_iUnion₂.mpr ⟨0, Finset.mem_insert_self 0 S, hz⟩
  have hU_real : ∀ x : V n, ofRealV x ∈ Ω → U_glob (ofRealV x) = ofRealV (u x) := by
    intro x hmem
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hmem
    rw [hU_glob_eq y hy (ofRealV x) hxy]
    rw [Metric.mem_ball, dist_eq_norm, norm_ofRealV_sub] at hxy
    exact hũ_eq y x (by linarith [hδ_pos y])
  exact ⟨ε, δ 0 / 2, B₀, Ω, U_glob, hε_pos, div_pos (hδ_pos 0) two_pos, hB₀_nonneg,
    hball0, hU_glob_an, hU_glob_bd, htube, hU_real⟩

lemma conformal_match_zero {n : ℕ} {c : Coeff n} {u : V n → V n}
    {δ₀ τ₀ K₀ : ℝ} {Ω : Set (Fin n → ℂ)} {U_glob : (Fin n → ℂ) → (Fin n → ℂ)}
    (hδ₀_pos : 0 < δ₀) (hτ₀_pos : 0 < τ₀) (hK₀_nonneg : 0 ≤ K₀)
    (hball0 : Metric.ball (ofRealV (0 : V n)) δ₀ ⊆ Ω)
    (hU_glob_an : AnalyticOnNhd ℂ U_glob Ω)
    (hU_real : ∀ x : V n, ofRealV x ∈ Ω → U_glob (ofRealV x) = ofRealV (u x))
    (hc_bd : ∀ j : Fin n → ℕ, ‖c j‖ * τ₀ ^ (∑ k : Fin n, j k) ≤ K₀)
    (hc_sum : ∀ x : V n, ‖x‖ < τ₀ → HasSum (fun j : Fin n → ℕ => (∏ k : Fin n, x k ^ j k) • c j) (u x))
    {M : ℕ} (hM_pos : 0 < M) (z : Fin n → ℂ) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      HasSum (fun N : ℕ => w ^ N • contPolyC c M N z)
        (U_glob ((-((M : ℂ)⁻¹) * Complex.log (1 - w)) • z)) := by
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let φ : ℂ → ℂ := fun w => -((M : ℂ)⁻¹) * Complex.log (1 - w)
  let r_loc : ℝ := min δ₀ τ₀
  have hr_loc_pos : 0 < r_loc := lt_min hδ₀_pos hτ₀_pos
  have hsmall_w : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < 1 ∧
      (-Real.log (1 - ‖w‖)) / (M : ℝ) * (‖z‖ + 1) < r_loc / 2 := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have h2 : ContinuousAt (fun w : ℂ => (-Real.log (1 - ‖w‖)) / (M : ℝ) * (‖z‖ + 1)) 0 := by
      have hlog_c : ContinuousAt (fun w : ℂ => Real.log (1 - ‖w‖)) 0 :=
        (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.sub continuous_norm.continuousAt)
      exact ((hlog_c.neg).div_const _).mul continuousAt_const
    have h3 : Set.Iio (r_loc / 2) ∈ 𝓝 ((-Real.log (1 - ‖(0 : ℂ)‖)) / (M : ℝ) * (‖z‖ + 1)) := by
      simp only [norm_zero, sub_zero, Real.log_one, neg_zero, zero_div, zero_mul]
      exact Iio_mem_nhds (by positivity)
    filter_upwards [h1, h2.eventually h3] with w hw1 hw3
    exact ⟨hw1, hw3⟩
  filter_upwards [hsmall_w] with w ⟨hw1, hlog_small⟩
  have hφ_norm : ‖φ w‖ ≤ (-Real.log (1 - ‖w‖)) / (M : ℝ) := by
    have hlog_le : ‖-Complex.log (1 - w)‖ ≤ -Real.log (1 - ‖w‖) := by
      have h1 := Complex.hasSum_taylorSeries_neg_log hw1
      have h2 := summable_norm_neg_log_series hw1
      have h3 : HasSum (fun k : ℕ => ‖w ^ k / (k : ℂ)‖) (-Real.log (1 - ‖w‖)) := by
        have hreal := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖w‖) (by simpa [abs_of_nonneg (norm_nonneg w)] using hw1)
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, norm_zero, sub_zero]
        refine hreal.congr_fun fun k => ?_
        rw [norm_div, norm_pow, Complex.norm_natCast]
        push_cast; rfl
      calc ‖-Complex.log (1 - w)‖ = ‖∑' k : ℕ, w ^ k / (k : ℂ)‖ := by rw [h1.tsum_eq]
        _ ≤ ∑' k : ℕ, ‖w ^ k / (k : ℂ)‖ := norm_tsum_le_tsum_norm h2
        _ = -Real.log (1 - ‖w‖) := h3.tsum_eq
    dsimp [φ]
    have : -((M : ℂ)⁻¹) * Complex.log (1 - w) = ((M : ℂ)⁻¹) * (-Complex.log (1 - w)) := by ring
    rw [this, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hlog_le hM_real.le
  have hφz_half : ‖φ w • z‖ < r_loc / 2 := by
    rw [norm_smul]
    calc ‖φ w‖ * ‖z‖ ≤ ((-Real.log (1 - ‖w‖)) / (M : ℝ)) * (‖z‖ + 1) := by
          refine mul_le_mul hφ_norm (by linarith) (norm_nonneg _) ?_
          have : 0 ≤ -Real.log (1 - ‖w‖) := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [norm_nonneg w]))
          positivity
      _ < r_loc / 2 := hlog_small
  have hφz_lt : ‖φ w • z‖ < r_loc := lt_trans hφz_half (by linarith)
  have hU_origin : U_glob (φ w • z) =
      ∑' j : Fin n → ℕ, (∏ k : Fin n, (φ w * z k) ^ j k) • ofRealV (c j) := by
    have h0_mem : φ w • z ∈ Metric.ball (ofRealV (0 : V n)) δ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h0 : ofRealV (0 : V n) = 0 := by ext k; simp [ofRealV]
      rw [h0, sub_zero]
      exact lt_of_lt_of_le hφz_lt (min_le_left _ _)
    have hU0_an : AnalyticOnNhd ℂ U_glob (Metric.ball (ofRealV (0 : V n)) δ₀) := hU_glob_an.mono hball0
    have hU0_eq : ∀ x : V n, ‖x - 0‖ < δ₀ → U_glob (ofRealV x) = ofRealV (u x) := fun x hx =>
      hU_real x (hball0 (by rw [Metric.mem_ball, dist_eq_norm, norm_ofRealV_sub]; exact hx))
    let v₀ : (Fin n → ℂ) → (Fin n → ℂ) := fun y => ∑' j : Fin n → ℕ, (∏ k : Fin n, y k ^ j k) • ofRealV (c j)
    have hv₀_an : AnalyticOnNhd ℂ v₀ (Metric.ball (ofRealV (0 : V n)) (τ₀ / 2)) := by
      have h0 : ofRealV (0 : V n) = 0 := by ext k; simp [ofRealV]
      have hpv := hasFPowerSeriesOnBall_of_mvSeries ℂ (fun j => ofRealV (c j)) (x₀ := 0) (f := v₀)
        hτ₀_pos hK₀_nonneg (fun j => by simpa [norm_ofRealV] using hc_bd j)
        (fun y hy => by
          simpa [v₀] using (summable_norm_mvSeries (fun j => ofRealV (c j)) hτ₀_pos hK₀_nonneg
            (fun j => by simpa [norm_ofRealV] using hc_bd j) hy).of_norm.hasSum)
        (τ₀ / 2) (by positivity) (by linarith)
      intro y hy
      refine hpv.analyticOnNhd y ?_
      rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      simpa [Metric.mem_ball, dist_eq_norm, h0] using hy
    have hv₀_eq : ∀ x : V n, ‖x - 0‖ < τ₀ / 2 → v₀ (ofRealV x) = ofRealV (u x) := by
      intro x hx
      rw [sub_zero] at hx
      have hreal := hc_sum x (by linarith)
      have hcomp := (summable_norm_mvSeries (fun j => ofRealV (c j)) hτ₀_pos hK₀_nonneg
        (fun j => by simpa [norm_ofRealV] using hc_bd j)
        (by rw [norm_ofRealV]; linarith)).of_norm.hasSum
      ext i
      have h1 := Complex.ofRealCLM.hasSum (hasSum_proj hreal i)
      have h2 := hasSum_proj hcomp i
      exact h2.unique (h1.congr_fun fun j => by simp [ofRealV])
    have hv₀_mem : φ w • z ∈ Metric.ball (ofRealV (0 : V n)) (τ₀ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h0 : ofRealV (0 : V n) = 0 := by ext k; simp [ofRealV]
      rw [h0, sub_zero]
      exact lt_of_lt_of_le hφz_half (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
    exact complexify_overlap hU0_an hv₀_an hU0_eq hv₀_eq h0_mem hv₀_mem
  change HasSum (fun N : ℕ => w ^ N • contPolyC c M N z) (U_glob (φ w • z))
  rw [hU_origin]
  let H : ℕ → (Fin n → ℂ) := fun m =>
    fun i => ∑ j ∈ multiIndicesOfDegree n m, (c j i : ℂ) * ∏ k : Fin n, z k ^ j k
  have hH_sum : HasSum (fun m : ℕ => (φ w) ^ m • H m)
      (∑' j : Fin n → ℕ, (∏ k : Fin n, (φ w * z k) ^ j k) • ofRealV (c j)) := by
    have hsumm_j := (summable_norm_mvSeries (fun j => ofRealV (c j)) hτ₀_pos hK₀_nonneg
      (fun j => by simpa [norm_ofRealV] using hc_bd j)
      (lt_of_lt_of_le hφz_lt (min_le_right _ _))).of_norm
    have hdeg := hasSum_degree_of_hasSum hsumm_j.hasSum
    refine hdeg.congr_fun fun m => ?_
    ext i
    simp only [H, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum, ofRealV]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hprod : (∏ k : Fin n, (φ w * z k) ^ j k) = (φ w) ^ m * ∏ k : Fin n, z k ^ j k := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        mem_multiIndicesOfDegree_iff.mp hj]
    rw [hprod]; ring
  let term : ℕ → ℕ → (Fin n → ℂ) := fun m N =>
    (((logPowCoeff m N / (M : ℝ) ^ m : ℝ) : ℂ) * w ^ N) • H m
  have hH_norm : ∀ m : ℕ, ‖H m‖ ≤ ((m : ℝ) + 1) ^ n * K₀ * (‖z‖ / τ₀) ^ m := by
    intro m
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    dsimp [H]
    calc ‖∑ j ∈ multiIndicesOfDegree n m, (c j i : ℂ) * ∏ k : Fin n, z k ^ j k‖
        ≤ ∑ j ∈ multiIndicesOfDegree n m, ‖(c j i : ℂ) * ∏ k : Fin n, z k ^ j k‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ multiIndicesOfDegree n m, K₀ * (‖z‖ / τ₀) ^ m := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm := mem_multiIndicesOfDegree_iff.mp hj
          rw [norm_mul, Complex.norm_real, norm_prod]
          have hc1 : ‖c j i‖ ≤ K₀ / τ₀ ^ m := by
            rw [le_div_iff₀ (pow_pos hτ₀_pos m)]
            have h1 := hc_bd j; rw [hjm] at h1
            exact le_trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ i) (pow_nonneg hτ₀_pos.le m)) h1
          have hz1 : (∏ k : Fin n, ‖z k ^ j k‖) ≤ ‖z‖ ^ m := by
            calc ∏ k : Fin n, ‖z k ^ j k‖
                = ∏ k : Fin n, ‖z k‖ ^ j k := Finset.prod_congr rfl fun k _ => norm_pow _ _
              _ ≤ ∏ k : Fin n, ‖z‖ ^ j k := Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
                    (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z k) _)
              _ = ‖z‖ ^ m := by rw [Finset.prod_pow_eq_pow_sum, hjm]
          calc ‖c j i‖ * ∏ k : Fin n, ‖z k ^ j k‖
              ≤ (K₀ / τ₀ ^ m) * ‖z‖ ^ m := mul_le_mul hc1 hz1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
            _ = K₀ * (‖z‖ / τ₀) ^ m := by rw [div_pow]; ring
      _ = ((multiIndicesOfDegree n m).card : ℝ) * (K₀ * (‖z‖ / τ₀) ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) + 1) ^ n * (K₀ * (‖z‖ / τ₀) ^ m) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_multiIndicesOfDegree_le n m
      _ = ((m : ℝ) + 1) ^ n * K₀ * (‖z‖ / τ₀) ^ m := by ring
  have hq_small : (-Real.log (1 - ‖w‖)) / (M : ℝ) * (‖z‖ / τ₀) < 1 / 2 := by
    have h1 : (-Real.log (1 - ‖w‖)) / (M : ℝ) * (‖z‖ + 1) < τ₀ / 2 :=
      lt_of_lt_of_le hlog_small (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
    have hlog_nn : 0 ≤ (-Real.log (1 - ‖w‖)) / (M : ℝ) :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [norm_nonneg w]))) hM_real.le
    have h2 : (-Real.log (1 - ‖w‖)) / (M : ℝ) * ‖z‖ < τ₀ / 2 := by nlinarith
    rw [mul_div_assoc', div_lt_iff₀ hτ₀_pos]
    linarith
  have hrow_norm_sum : ∀ m : ℕ, HasSum (fun N : ℕ => ‖term m N‖)
      (((-Real.log (1 - ‖w‖)) / (M : ℝ)) ^ m * ‖H m‖) := by
    intro m
    have hlog_m : HasSum (fun N : ℕ => logPowCoeff m N * ‖w‖ ^ N) ((-Real.log (1 - ‖w‖)) ^ m) := by
      have hw' : ‖(‖w‖ : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hw1
      have hC := hasSum_logPowCoeff hw' m
      have hre := Complex.reCLM.hasSum hC
      simp only [Complex.reCLM_apply] at hre
      have hlog_eq : ((-Complex.log (1 - (‖w‖ : ℂ))) ^ m).re = (-Real.log (1 - ‖w‖)) ^ m := by
        have h1 : (1 - (‖w‖ : ℂ)) = ((1 - ‖w‖ : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, ← Complex.ofReal_log (by linarith : 0 ≤ 1 - ‖w‖)]
        norm_cast
      rw [hlog_eq] at hre
      refine hre.congr_fun fun N => ?_
      norm_cast
    have hscaled := (hlog_m.div_const ((M : ℝ) ^ m)).mul_right ‖H m‖
    rw [← div_pow] at hscaled
    refine hscaled.congr_fun fun N => ?_
    dsimp [term]
    rw [norm_smul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (logPowCoeff_nonneg m N) (pow_nonneg hM_real.le m))]
    ring
  have houter_summ : Summable (fun m : ℕ => ((-Real.log (1 - ‖w‖)) / (M : ℝ)) ^ m * ‖H m‖) := by
    have hpow_summ : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ n * (1 / 2 : ℝ) ^ m) :=
      summable_poly_mul_geom (by norm_num) (by norm_num)
    have hlog_nn : 0 ≤ (-Real.log (1 - ‖w‖)) / (M : ℝ) :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [norm_nonneg w]))) hM_real.le
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg hlog_nn _) (norm_nonneg _))
      (fun m => ?_) (hpow_summ.mul_left K₀)
    calc ((-Real.log (1 - ‖w‖)) / (M : ℝ)) ^ m * ‖H m‖
        ≤ ((-Real.log (1 - ‖w‖)) / (M : ℝ)) ^ m * (((m : ℝ) + 1) ^ n * K₀ * (‖z‖ / τ₀) ^ m) :=
          mul_le_mul_of_nonneg_left (hH_norm m) (pow_nonneg hlog_nn m)
      _ = K₀ * (((m : ℝ) + 1) ^ n * (((-Real.log (1 - ‖w‖)) / (M : ℝ)) * (‖z‖ / τ₀)) ^ m) := by
          rw [mul_pow]; ring
      _ ≤ K₀ * (((m : ℝ) + 1) ^ n * (1 / 2 : ℝ) ^ m) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hlog_nn (div_nonneg (norm_nonneg z) hτ₀_pos.le)) hq_small.le m)
            (by positivity)) hK₀_nonneg
  have hdbl_norm : Summable (fun p : ℕ × ℕ => ‖term p.1 p.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun m => (hrow_norm_sum m).summable, houter_summ.congr fun m => (hrow_norm_sum m).tsum_eq.symm⟩
  have hdbl : Summable (fun p : ℕ × ℕ => term p.1 p.2) := hdbl_norm.of_norm
  have hrow : ∀ m : ℕ, HasSum (fun N : ℕ => term m N) ((φ w) ^ m • H m) := by
    intro m
    have h1 := hasSum_logPowCoeff hw1 m
    have h2 := (h1.div_const ((M : ℂ) ^ m)).smul_const (H m)
    have hφ_pow : (-Complex.log (1 - w)) ^ m / (M : ℂ) ^ m = (φ w) ^ m := by
      dsimp [φ]
      rw [← div_pow]; congr 1; ring
    rw [hφ_pow] at h2
    refine h2.congr_fun fun N => ?_
    dsimp [term]
    congr 1; push_cast; ring
  have hcol : ∀ N : ℕ, HasSum (fun m : ℕ => term m N) (w ^ N • contPolyC c M N z) := by
    intro N
    have hfin : (∑ m ∈ Finset.range (N + 1), term m N) = w ^ N • contPolyC c M N z := by
      ext i
      simp only [term, H, contPolyC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
    have hgt : N < m := by
      simp only [Finset.mem_range, not_lt] at hm; omega
    simp [term, logPowCoeff_eq_zero_of_lt hgt]
  have hfib_N := hdbl.hasSum.tsum_fiberwise Prod.snd
  have hfib_N_eq : ∀ N : ℕ, (∑' (q : Prod.snd ⁻¹' {N}), term q.1.1 q.1.2) = w ^ N • contPolyC c M N z := by
    intro N
    let eN : ℕ ≃ (Prod.snd ⁻¹' ({N} : Set ℕ)) :=
      { toFun := fun m => ⟨(m, N), rfl⟩
        invFun := fun q => q.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨m, N'⟩, hq⟩ => by cases hq; rfl }
    rw [← Equiv.tsum_eq eN]
    exact (hcol N).tsum_eq
  have hhas_N : HasSum (fun N : ℕ => w ^ N • contPolyC c M N z) (∑' p : ℕ × ℕ, term p.1 p.2) :=
    hfib_N.congr_fun fun N => (hfib_N_eq N).symm
  have htsum_eq : (∑' p : ℕ × ℕ, term p.1 p.2) =
      ∑' j : Fin n → ℕ, (∏ k : Fin n, (φ w * z k) ^ j k) • ofRealV (c j) := by
    rw [hdbl.tsum_prod' (fun m => (hrow m).summable)]
    have h1 : (∑' m : ℕ, ∑' N : ℕ, term m N) = ∑' m : ℕ, (φ w) ^ m • H m :=
      tsum_congr fun m => (hrow m).tsum_eq
    rw [h1, hH_sum.tsum_eq]
  rwa [htsum_eq] at hhas_N

lemma forward_conformal_bound_and_derivs {n : ℕ} {c : Coeff n} {u : V n → V n}
    (hu : AnalyticOnNhd ℝ u Set.univ) (hg : germ c u) (x₀ : V n) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ < M →
      ∃ (R ρ B : ℝ), 1 - Real.exp (-(M : ℝ)) < R ∧ 0 < ρ ∧ 0 ≤ B ∧
        (∀ (N : ℕ) (z : Fin n → ℂ), ‖z - ofRealV x₀‖ < ρ → ‖contPolyC c M N z‖ * R ^ N ≤ B) ∧
        (∀ (m : ℕ) (a : Fin m → Fin n),
          HasSum (fun N : ℕ => (1 - Real.exp (-(M : ℝ))) ^ N • contDerivPoly c (countIdx a) M N x₀)
            (iteratedFDeriv ℝ m u x₀ (axis ∘ a))) := by
  obtain ⟨ε, δ₀, B₀, Ω, U_glob, hε_pos, hδ₀_pos, hB₀_nonneg, hball0, hU_glob_an, hU_glob_bd,
    htube, hU_real⟩ := complexify_ray_tube hu x₀
  obtain ⟨τ₀, K₀, hτ₀_pos, hK₀_nonneg, hc_bd, hc_sum⟩ := origin_coeff_eq_of_germ (hu 0 (Set.mem_univ 0)) hg
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((Real.log 2 + Real.pi / 2) * (‖x₀‖ + 1) / (ε / 4))
  refine ⟨M₀, fun M hM_gt => ?_⟩
  have hM_pos : 0 < M := by omega
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_big : (Real.log 2 + Real.pi / 2) / (M : ℝ) * (‖x₀‖ + 1) < ε / 4 := by
    have h1 : (Real.log 2 + Real.pi / 2) * (‖x₀‖ + 1) / (ε / 4) < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast hM_gt.le)
    rw [div_lt_iff₀ (by positivity : 0 < ε / 4)] at h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hM_real]
    linarith
  let η : ℝ := ε / (8 * (‖x₀‖ + 1))
  have hη_pos : 0 < η := by positivity
  let R' : ℝ := 1 - Real.exp (-(M : ℝ) * (1 + η))
  let R : ℝ := 1 - Real.exp (-(M : ℝ) * (1 + η / 2))
  have hR_gt : 1 - Real.exp (-(M : ℝ)) < R := by
    dsimp [R]
    have : Real.exp (-(M : ℝ) * (1 + η / 2)) < Real.exp (-(M : ℝ)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  have hR_lt_R' : R < R' := by
    dsimp [R, R']
    have : Real.exp (-(M : ℝ) * (1 + η)) < Real.exp (-(M : ℝ) * (1 + η / 2)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  have hR'_lt1 : R' < 1 := by
    dsimp [R']; linarith [Real.exp_pos (-(M : ℝ) * (1 + η))]
  have hR_pos : 0 < R := by
    have : 0 < 1 - Real.exp (-(M : ℝ)) := by
      have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM_real); linarith
    linarith
  let ρ : ℝ := min 1 (ε / (4 * (1 + η + Real.pi / 2 + 1)))
  have hρ_pos : 0 < ρ := by positivity
  let φ : ℂ → ℂ := fun w => -((M : ℂ)⁻¹) * Complex.log (1 - w)
  have hφ_maps : ∀ w : ℂ, ‖w‖ < R' → ∀ z : Fin n → ℂ, ‖z - ofRealV x₀‖ < ρ → φ w • z ∈ Ω := by
    intro w hw z hz
    have hw1 : ‖w‖ < 1 := lt_trans hw hR'_lt1
    have hre_pos : 0 < (1 - w).re := by
      have : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have := (abs_le.mp this).2
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hnorm_1w_lo : 1 - R' < ‖1 - w‖ := by
      have h1 : 1 - ‖w‖ ≤ ‖1 - w‖ := by
        have := norm_sub_norm_le (1 : ℂ) w; simpa using this
      linarith
    have hnorm_1w_hi : ‖1 - w‖ < 2 := by
      have h1 : ‖1 - w‖ ≤ 1 + ‖w‖ := by
        calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
          _ = 1 + ‖w‖ := by rw [norm_one]
      linarith
    have hlog_re : (φ w).re = -Real.log ‖1 - w‖ / (M : ℝ) := by
      dsimp [φ]
      rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.log_re]
      simp only [Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast, Complex.inv_im,
        Complex.natCast_im, neg_zero, zero_div, zero_mul, sub_zero]
      field_simp
    have hlog_im : |(φ w).im| < (Real.pi / 2) / (M : ℝ) := by
      have him_eq : (φ w).im = -(1 - w).arg / (M : ℝ) := by
        dsimp [φ]
        rw [neg_mul, Complex.neg_im, Complex.mul_im, Complex.log_im]
        simp only [Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast, Complex.inv_im,
          Complex.natCast_im, neg_zero, zero_div, zero_mul, add_zero]
        field_simp
      rw [him_eq, abs_div, abs_neg, abs_of_pos hM_real]
      have harg : |(1 - w).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
      exact div_lt_div_of_pos_right harg hM_real
    have hre_hi : (φ w).re < 1 + η := by
      rw [hlog_re, div_lt_iff₀ hM_real]
      have h1mr : 1 - R' = Real.exp (-(M : ℝ) * (1 + η)) := by dsimp [R']; ring
      have hlog_gt : -(M : ℝ) * (1 + η) < Real.log ‖1 - w‖ := by
        rw [← Real.log_exp (-(M : ℝ) * (1 + η)), ← h1mr]
        exact Real.log_lt_log (by rw [h1mr]; exact Real.exp_pos _) hnorm_1w_lo
      linarith
    have hre_lo : -(Real.log 2 / (M : ℝ)) < (φ w).re := by
      rw [hlog_re, neg_div, neg_lt_neg_iff]
      have hpos_1w : 0 < ‖1 - w‖ := lt_trans (by dsimp [R']; linarith [Real.exp_pos (-(M : ℝ) * (1 + η))]) hnorm_1w_lo
      exact div_lt_div_of_pos_right (Real.log_lt_log hpos_1w hnorm_1w_hi) hM_real
    let t : ℝ := max 0 (min 1 (φ w).re)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hre_dist : |(φ w).re - t| < max (Real.log 2 / (M : ℝ)) η := by
      dsimp [t]
      by_cases h1 : (φ w).re ≤ 0
      · have : max 0 (min 1 (φ w).re) = 0 := max_eq_left (le_trans (min_le_right _ _) h1)
        rw [this, sub_zero, abs_of_nonpos h1]
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · by_cases h2 : (φ w).re ≤ 1
        · have : max 0 (min 1 (φ w).re) = (φ w).re := by
            rw [min_eq_right h2, max_eq_right (le_of_not_ge h1)]
          rw [this, sub_self, abs_zero]
          exact lt_of_lt_of_le hη_pos (le_max_right _ _)
        · have : max 0 (min 1 (φ w).re) = 1 := by
            rw [min_eq_left (le_of_not_ge h2), max_eq_right zero_le_one]
          rw [this, abs_of_nonneg (by linarith)]
          exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hφ_sub_t : ‖φ w - (t : ℂ)‖ < ε / (2 * (‖x₀‖ + 1)) := by
      have h1 : ‖φ w - (t : ℂ)‖ ≤ |(φ w).re - t| + |(φ w).im| := by
        calc ‖φ w - (t : ℂ)‖ ≤ |(φ w - (t : ℂ)).re| + |(φ w - (t : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |(φ w).re - t| + |(φ w).im| := by simp
      have hlog_bd : Real.log 2 / (M : ℝ) + (Real.pi / 2) / (M : ℝ) < ε / (4 * (‖x₀‖ + 1)) := by
        have h2 := (lt_div_iff₀ (by positivity : 0 < ‖x₀‖ + 1)).mpr hM_big
        have h3 : (Real.log 2 + Real.pi / 2) / (M : ℝ) = Real.log 2 / (M : ℝ) + (Real.pi / 2) / (M : ℝ) := by ring
        have h4 : ε / 4 / (‖x₀‖ + 1) = ε / (4 * (‖x₀‖ + 1)) := by rw [div_div]
        linarith
      have hpi_bd : (Real.pi / 2) / (M : ℝ) < ε / (4 * (‖x₀‖ + 1)) := by
        have : 0 < Real.log 2 / (M : ℝ) := div_pos (Real.log_pos one_lt_two) hM_real
        linarith
      have hden_ne : ‖x₀‖ + 1 ≠ 0 := by positivity
      have hhalf1 : ε / (4 * (‖x₀‖ + 1)) ≤ ε / (2 * (‖x₀‖ + 1)) := by
        have : ε / (2 * (‖x₀‖ + 1)) = 2 * (ε / (4 * (‖x₀‖ + 1))) := by field_simp; ring
        have hpos : 0 < ε / (4 * (‖x₀‖ + 1)) := by positivity
        linarith
      have hhalf2 : η + ε / (4 * (‖x₀‖ + 1)) ≤ ε / (2 * (‖x₀‖ + 1)) := by
        have : ε / (2 * (‖x₀‖ + 1)) = 4 * η := by dsimp [η]; field_simp; ring
        have : ε / (4 * (‖x₀‖ + 1)) = 2 * η := by dsimp [η]; field_simp; ring
        linarith
      have hmax_bd : max (Real.log 2 / (M : ℝ)) η + (Real.pi / 2) / (M : ℝ) ≤ ε / (2 * (‖x₀‖ + 1)) := by
        refine add_le_of_le_sub_right (max_le ?_ ?_)
        · linarith
        · linarith
      linarith
    have hz_norm : ‖z‖ ≤ ‖x₀‖ + 1 := by
      have h1 : ‖z‖ ≤ ‖ofRealV x₀‖ + ‖z - ofRealV x₀‖ := by
        have : z = ofRealV x₀ + (z - ofRealV x₀) := by abel
        calc ‖z‖ = ‖ofRealV x₀ + (z - ofRealV x₀)‖ := congr_arg norm this
          _ ≤ ‖ofRealV x₀‖ + ‖z - ofRealV x₀‖ := norm_add_le _ _
      rw [norm_ofRealV] at h1
      have hρ1 : ρ ≤ 1 := min_le_left _ _
      linarith
    have hdist : ‖φ w • z - ofRealV (t • x₀)‖ < ε := by
      have hsplit : φ w • z - ofRealV (t • x₀) = (φ w - (t : ℂ)) • z + (t : ℂ) • (z - ofRealV x₀) := by
        ext k; simp [ofRealV]; ring
      rw [hsplit]
      have h1 : ‖(φ w - (t : ℂ)) • z‖ < ε / 2 := by
        rw [norm_smul]
        calc ‖φ w - (t : ℂ)‖ * ‖z‖
            ≤ ‖φ w - (t : ℂ)‖ * (‖x₀‖ + 1) := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)
          _ < (ε / (2 * (‖x₀‖ + 1))) * (‖x₀‖ + 1) := mul_lt_mul_of_pos_right hφ_sub_t (by positivity)
          _ = ε / 2 := by field_simp
      have h2 : ‖(t : ℂ) • (z - ofRealV x₀)‖ < ε / 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_mem.1]
        have hρ_le : ρ ≤ ε / 4 := by
          refine le_trans (min_le_right _ _) ?_
          have hden : (1 : ℝ) ≤ 1 + η + Real.pi / 2 + 1 := by linarith [Real.pi_pos]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have h3 : t * ‖z - ofRealV x₀‖ ≤ 1 * ρ := mul_le_mul ht_mem.2 hz.le (norm_nonneg _) zero_le_one
        linarith
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    exact htube t ht_mem (φ w • z) hdist
  have hf_holo : ∀ z : Fin n → ℂ, ‖z - ofRealV x₀‖ < ρ →
      DifferentiableOn ℂ (fun w : ℂ => U_glob (φ w • z)) (Metric.ball 0 R') := by
    intro z hz w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw1 : ‖w‖ < 1 := lt_trans hw hR'_lt1
    have hslit : 1 - w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have := (abs_le.mp (Complex.abs_re_le_norm w)).2
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hφ_diff : DifferentiableAt ℂ φ w :=
      (differentiableAt_const _).mul ((differentiableAt_const 1 |>.sub differentiableAt_id).clog hslit)
    have hsmul_diff : DifferentiableAt ℂ (fun w' : ℂ => φ w' • z) w :=
      hφ_diff.smul (differentiableAt_const z)
    have hU_diff : DifferentiableAt ℂ U_glob (φ w • z) :=
      (hU_glob_an (φ w • z) (hφ_maps w hw z hz)).differentiableAt
    exact (hU_diff.comp w hsmul_diff).differentiableWithinAt
  have hmatch_zero : ∀ z : Fin n → ℂ, ‖z - ofRealV x₀‖ < ρ →
      ∀ᶠ w in 𝓝 (0 : ℂ), HasSum (fun N : ℕ => w ^ N • contPolyC c M N z) (U_glob (φ w • z)) :=
    fun z _ => conformal_match_zero hδ₀_pos hτ₀_pos hK₀_nonneg hball0 hU_glob_an hU_real hc_bd hc_sum hM_pos z
  have hgeom_bound : ∀ (N : ℕ) (z : Fin n → ℂ), ‖z - ofRealV x₀‖ < ρ →
      ‖contPolyC c M N z‖ * R ^ N ≤ B₀ := by
    intro N z hz
    have hdiff_on : DiffContOnCl ℂ (fun w : ℂ => U_glob (φ w • z)) (Metric.ball 0 R) :=
      (hf_holo z hz).diffContOnCl_ball (Metric.closedBall_subset_ball hR_lt_R')
    have hsphere_bd : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖U_glob (φ w • z)‖ ≤ B₀ := by
      intro w hw
      rw [Metric.mem_sphere, dist_zero_right] at hw
      exact hU_glob_bd _ (hφ_maps w (by linarith) z hz)
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le N hR_pos hdiff_on hsphere_bd
    have hiter_eq : iteratedDeriv N (fun w : ℂ => U_glob (φ w • z)) 0 =
        (N.factorial : ℂ) • contPolyC c M N z := by
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (hmatch_zero z hz)
      have htsum_eq : (fun w : ℂ => U_glob (φ w • z)) =ᶠ[𝓝 (0 : ℂ)]
          (fun w : ℂ => ∑' k : ℕ, w ^ k • contPolyC c M k z) := by
        filter_upwards [hmatch_zero z hz] with w hw
        exact hw.tsum_eq.symm
      have hsumm_r1 : Summable (fun k : ℕ => ((r₁ / 2 : ℝ) : ℂ) ^ k • contPolyC c M k z) :=
        (hr₁ (by rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)).summable
      have htend_r1 : Filter.Tendsto (fun k : ℕ => ((r₁ / 2 : ℝ) : ℂ) ^ k • contPolyC c M k z) Filter.atTop (𝓝 0) :=
        hsumm_r1.tendsto_cofinite_zero.comp (Nat.cofinite_eq_atTop ▸ Filter.tendsto_id)
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htend_r1 1 one_pos
      let C₁ : ℝ := max 1 ((Finset.range (K₁ + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K₁))
        (fun k => ‖contPolyC c M k z‖ * (r₁ / 2) ^ k))
      have hbd_r1 : ∀ k : ℕ, ‖contPolyC c M k z‖ * (r₁ / 2) ^ k ≤ C₁ := by
        intro k
        by_cases hk : k < K₁ + 1
        · exact le_trans (Finset.le_sup' (fun k => ‖contPolyC c M k z‖ * (r₁ / 2) ^ k)
            (Finset.mem_range.mpr hk)) (le_max_right _ _)
        · have hdist := hK₁ k (by omega)
          rw [dist_zero_right, norm_smul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ r₁ / 2), mul_comm] at hdist
          exact le_trans hdist.le (le_max_left _ _)
      rw [htsum_eq.iteratedDeriv_eq N]
      exact iteratedDeriv_tsum_pow (𝕜 := ℂ) (fun k => contPolyC c M k z) (by positivity) hbd_r1 N
    rw [hiter_eq, norm_smul, Complex.norm_natCast] at hcauchy
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    rw [le_div_iff₀ (pow_pos hR_pos N)] at hcauchy
    nlinarith
  obtain ⟨hU_hasSum, _, hU_derivs⟩ := poly_geom_limit_analytic c x₀ hM_pos hR_gt hρ_pos hB₀_nonneg hgeom_bound
  have hU_eq_u : ∀ x : V n, ‖x - x₀‖ < ρ →
      (∑' N : ℕ, (1 - Real.exp (-(M : ℝ))) ^ N • contPoly c M N x) = u x := by
    intro x hx
    let wM : ℝ := 1 - Real.exp (-(M : ℝ))
    let w_t : ℝ → ℂ := fun t => ((1 - Real.exp (-(M : ℝ) * t) : ℝ) : ℂ)
    have hwt_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w_t t‖ < R := by
      intro t ht
      dsimp [w_t]
      rw [Complex.norm_real]
      have h1 : 0 ≤ 1 - Real.exp (-(M : ℝ) * t) := by
        have : Real.exp (-(M : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        linarith
      have h2 : 1 - Real.exp (-(M : ℝ) * t) ≤ wM := by
        dsimp [wM]
        have : Real.exp (-(M : ℝ)) ≤ Real.exp (-(M : ℝ) * t) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
        linarith
      rw [Real.norm_of_nonneg h1]
      linarith
    let F_w : ℂ → (Fin n → ℂ) := fun w => ∑' N : ℕ, w ^ N • contPolyC c M N (ofRealV x)
    have hF_an : AnalyticOnNhd ℂ F_w (Metric.ball 0 R) := by
      have hpF := hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) (fun N => contPolyC c M N (ofRealV x))
        hR_pos (fun N => hgeom_bound N (ofRealV x) (by rwa [norm_ofRealV_sub]))
      intro w hw
      refine hpF.analyticOnNhd w ?_
      rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hR_pos]
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hwt_an : ∀ t : ℝ, AnalyticAt ℝ w_t t := fun t =>
      Complex.ofRealCLM.analyticAt _ |>.comp
        (analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).rexp))
    have hg1_an : AnalyticOnNhd ℝ (fun t : ℝ => F_w (w_t t)) (Set.Icc 0 1) := fun t ht =>
      ((hF_an (w_t t) (by rw [Metric.mem_ball, dist_zero_right]; exact hwt_lt t ht)).restrictScalars).comp (hwt_an t)
    have hg2_an : AnalyticOnNhd ℝ (fun t : ℝ => U_glob (φ (w_t t) • ofRealV x)) (Set.Icc 0 1) := fun t ht => by
      have hU_holo : AnalyticAt ℂ (fun w : ℂ => U_glob (φ w • ofRealV x)) (w_t t) :=
        ((hf_holo (ofRealV x) (by rwa [norm_ofRealV_sub])).analyticOnNhd Metric.isOpen_ball) (w_t t)
          (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans (hwt_lt t ht) hR_lt_R')
      exact hU_holo.restrictScalars.comp (hwt_an t)
    have hev_0 : (fun t : ℝ => F_w (w_t t)) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => U_glob (φ (w_t t) • ofRealV x)) := by
      have hcont : ContinuousAt w_t 0 := (hwt_an 0).continuousAt
      have h0 : w_t 0 = 0 := by simp [w_t]
      have hm := hmatch_zero (ofRealV x) (by rwa [norm_ofRealV_sub])
      rw [← h0] at hm
      filter_upwards [hcont.eventually hm] with t ht
      exact ht.tsum_eq
    have heqOn := hg1_an.eqOn_of_preconnected_of_eventuallyEq hg2_an isPreconnected_Icc
      (Set.left_mem_Icc.mpr zero_le_one) hev_0
    have h1 := heqOn (Set.right_mem_Icc.mpr zero_le_one)
    have hφ1 : φ (w_t 1) = 1 := by
      dsimp [φ, w_t]
      have hsub : (1 : ℂ) - ((1 - Real.exp (-(M : ℝ) * 1) : ℝ) : ℂ) = ((Real.exp (-(M : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      push_cast; field_simp
    have hU_x : U_glob (ofRealV x) = ofRealV (u x) := by
      have hmem : ofRealV x ∈ Ω := by
        have h1' := hφ_maps (w_t 1) (lt_trans (hwt_lt 1 (Set.right_mem_Icc.mpr zero_le_one)) hR_lt_R')
          (ofRealV x) (by rwa [norm_ofRealV_sub])
        simpa [hφ1] using h1'
      exact hU_real x hmem
    dsimp only at h1
    rw [hφ1, one_smul, hU_x] at h1
    ext i
    have hre1 := congr_arg (fun v : Fin n → ℂ => (v i).re) h1
    have hrhs : (ofRealV (u x) i).re = u x i := rfl
    rw [hrhs] at hre1
    rw [← hre1]
    have hhasR := hasSum_proj (hU_hasSum x hx) i
    have hhasC := Complex.ofRealCLM.hasSum hhasR
    simp only [Complex.ofRealCLM_apply] at hhasC
    have hFw_has : HasSum (fun N : ℕ => ((w_t 1) ^ N • contPolyC c M N (ofRealV x)) i) (F_w (w_t 1) i) := by
      have hnorm_w : ‖w_t 1‖ < R := hwt_lt 1 (Set.right_mem_Icc.mpr zero_le_one)
      have hpF := hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) (fun N => contPolyC c M N (ofRealV x))
        hR_pos (fun N => hgeom_bound N (ofRealV x) (by rwa [norm_ofRealV_sub]))
      have hhasF : HasSum (fun N : ℕ => (w_t 1) ^ N • contPolyC c M N (ofRealV x)) (F_w (w_t 1)) := by
        have hball : w_t 1 ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR_pos]
          exact hnorm_w
        simpa only [F_w, ContinuousMultilinearMap.mkPiRing_apply, zero_add,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hpF.hasSum hball
      exact hasSum_proj hhasF i
    have hcongr : (fun N : ℕ => (((wM ^ N • contPoly c M N x) i : ℝ) : ℂ)) =
        fun N : ℕ => ((w_t 1) ^ N • contPolyC c M N (ofRealV x)) i := by
      ext N
      simp only [wM, w_t, Pi.smul_apply, smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_pow,
        contPolyC_ofReal]
    rw [hcongr] at hhasC
    have heq_i := hhasC.unique hFw_has
    have hre_i := congr_arg Complex.re heq_i
    simpa only [Complex.ofReal_re] using hre_i
  refine ⟨R, ρ, B₀, hR_gt, hρ_pos, hB₀_nonneg, hgeom_bound, fun m a => ?_⟩
  have hev_u : (fun x : V n => ∑' N : ℕ, (1 - Real.exp (-(M : ℝ))) ^ N • contPoly c M N x) =ᶠ[𝓝 x₀] u := by
    filter_upwards [Metric.ball_mem_nhds x₀ hρ_pos] with x hx
    exact hU_eq_u x (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  rw [← (hev_u.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hU_derivs m a

/-! Section 5: Converse direction (`coeffCriterion c → ∃ u, ...`) -/

lemma iteratedDeriv_conformal_series_zero {n : ℕ} (c : Coeff n) {M : ℕ} (hM : 0 < M)
    {R C : ℝ} (hR : 0 < R) (z : Fin n → ℂ)
    (hbd : ∀ N : ℕ, ‖contPolyC c M N z‖ * R ^ N ≤ C) (k : ℕ) :
    iteratedDeriv k (fun ζ : ℂ =>
      ∑' N : ℕ, (1 - Complex.exp (-(M : ℂ) * ζ)) ^ N • contPolyC c M N z) 0 =
    (k.factorial : ℂ) • (fun i => ∑ j ∈ multiIndicesOfDegree n k, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r) := by
  let w : ℂ → ℂ := fun ζ => 1 - Complex.exp (-(M : ℂ) * ζ)
  have hw_an : AnalyticAt ℂ w 0 :=
    analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).cexp)
  have hw0 : w 0 = 0 := by simp [w]
  let aTail : ℕ → (Fin n → ℂ) := fun j => contPolyC c M (k + 1 + j) z
  have haTail_bd : ∀ j : ℕ, ‖aTail j‖ * R ^ j ≤ C / R ^ (k + 1) := by
    intro j
    rw [le_div_iff₀ (pow_pos hR (k + 1)), mul_assoc, ← pow_add, add_comm j (k + 1)]
    exact hbd (k + 1 + j)
  let tail : ℂ → (Fin n → ℂ) := fun y => ∑' j : ℕ, y ^ j • aTail j
  have htail_an : AnalyticAt ℂ tail 0 :=
    (hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) aTail hR haTail_bd).analyticAt
  have hcomp_an : AnalyticAt ℂ (fun ζ => tail (w ζ)) 0 := by
    rw [← hw0] at htail_an
    exact htail_an.comp hw_an
  have hev : (fun ζ : ℂ => ∑' N : ℕ, w ζ ^ N • contPolyC c M N z) =ᶠ[𝓝 (0 : ℂ)]
      (fun ζ : ℂ => (∑ N ∈ Finset.range (k + 1), w ζ ^ N • contPolyC c M N z) +
        w ζ ^ (k + 1) • tail (w ζ)) := by
    have hmem : Metric.ball (0 : ℂ) R ∈ 𝓝 (w 0) := by rw [hw0]; exact Metric.ball_mem_nhds 0 hR
    filter_upwards [hw_an.continuousAt.eventually hmem] with ζ hζ
    rw [dist_zero_right] at hζ
    have hp := hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) (fun N => contPolyC c M N z) hR hbd
    have hball : w ζ ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR]
      exact hζ
    have hsumm : Summable (fun N : ℕ => w ζ ^ N • contPolyC c M N z) := by
      simpa [ContinuousMultilinearMap.mkPiRing_apply] using (hp.hasSum hball).summable
    rw [← hsumm.sum_add_tsum_nat_add (k + 1)]
    congr 1
    dsimp [tail, aTail]
    rw [← tsum_const_smul'' (w ζ ^ (k + 1))]
    refine tsum_congr fun j => ?_
    rw [smul_smul, add_comm j (k + 1), pow_add]
  have hsum_an : AnalyticAt ℂ (fun ζ : ℂ => (∑ N ∈ Finset.range (k + 1), w ζ ^ N • contPolyC c M N z) +
      w ζ ^ (k + 1) • tail (w ζ)) 0 := by
    refine (Finset.analyticAt_fun_sum _ fun N _ => ?_).add ((hw_an.pow (k + 1)).smul hcomp_an)
    exact (hw_an.pow N).smul analyticAt_const
  change iteratedDeriv k (fun ζ : ℂ => ∑' N : ℕ, w ζ ^ N • contPolyC c M N z) 0 = _
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_pi_apply k _ 0 hsum_an]
  ext i
  have hti : AnalyticAt ℂ (fun ζ => tail (w ζ) i) 0 :=
    AnalyticAt.comp (f := fun ζ => tail (w ζ))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt (tail (w 0))) hcomp_an
  have hcd1 : ContDiffAt ℂ k (fun ζ : ℂ => ∑ N ∈ Finset.range (k + 1), w ζ ^ N * contPolyC c M N z i) 0 := by
    refine ContDiffAt.sum fun N _ => ?_
    exact ((hw_an.pow N).contDiffAt.of_le le_top).mul contDiffAt_const
  have hcd2 : ContDiffAt ℂ k (fun ζ : ℂ => w ζ ^ (k + 1) * tail (w ζ) i) 0 :=
    ((hw_an.pow (k + 1)).mul hti).contDiffAt.of_le le_top
  have htail_i : iteratedDeriv k (fun ζ => w ζ ^ (k + 1) * tail (w ζ) i) 0 = 0 :=
    iteratedDeriv_pow_mul_eq_zero hw_an hw0 hti
  have hsplit_i : (fun ζ => ((∑ N ∈ Finset.range (k + 1), w ζ ^ N • contPolyC c M N z) +
      w ζ ^ (k + 1) • tail (w ζ)) i) =
      fun ζ => (∑ N ∈ Finset.range (k + 1), w ζ ^ N * contPolyC c M N z i) +
        w ζ ^ (k + 1) * tail (w ζ) i := by
    ext ζ; simp [Finset.sum_apply]
  rw [hsplit_i, iteratedDeriv_fun_add hcd1 hcd2, htail_i, add_zero]
  have hswap : (fun ζ : ℂ => ∑ N ∈ Finset.range (k + 1), w ζ ^ N * contPolyC c M N z i) =
      fun ζ => ∑ m ∈ Finset.range (k + 1),
        (((M : ℂ) ^ m)⁻¹ * ∑ j ∈ multiIndicesOfDegree n m, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r) *
          (∑ N ∈ Finset.range (k + 1), (logPowCoeff m N : ℂ) * w ζ ^ N) := by
    ext ζ
    have h1 : ∀ N ∈ Finset.range (k + 1),
        w ζ ^ N * contPolyC c M N z i =
        ∑ m ∈ Finset.range (k + 1),
          (((M : ℂ) ^ m)⁻¹ * ∑ j ∈ multiIndicesOfDegree n m, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r) *
            ((logPowCoeff m N : ℂ) * w ζ ^ N) := by
      intro N hN
      have hNk : N ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
      dsimp [contPolyC]
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNk))]
      · refine Finset.sum_congr rfl fun m _ => ?_
        push_cast; ring
      · intro m _ hnot
        have hgt : N < m := by
          simp only [Finset.mem_range, not_lt] at hnot; omega
        rw [logPowCoeff_eq_zero_of_lt hgt]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap, iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_const_mul_field]
    dsimp only [w]
    simp_rw [iteratedDeriv_logPowCoeff_comp_exp hM]
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl]
      have hMne : (M : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hM.ne')
      change (((M : ℂ) ^ k)⁻¹ * ∑ j ∈ multiIndicesOfDegree n k, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r) *
          ((k.factorial : ℂ) * (M : ℂ) ^ k) =
        (k.factorial : ℂ) * ∑ j ∈ multiIndicesOfDegree n k, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r
      field_simp
    · intro m _ hne; rw [if_neg (Ne.symm hne), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
  · intro m _
    refine contDiffAt_const.mul (ContDiffAt.sum fun N _ => ?_)
    exact contDiffAt_const.mul ((hw_an.pow N).contDiffAt.of_le le_top)

lemma origin_bound_of_complex_bound {n : ℕ} (c : Coeff n) {M : ℕ} {R ρ C : ℝ}
    (hM : 0 < M) (hR : 1 - Real.exp (-(M : ℝ)) < R) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hbd : ∀ (N : ℕ) (z : Fin n → ℂ), ‖z‖ < ρ → ‖contPolyC c M N z‖ * R ^ N ≤ C) :
    ∃ (τ K : ℝ), 0 < τ ∧ 0 ≤ K ∧ ∀ j : Fin n → ℕ, ‖c j‖ * τ ^ (∑ k : Fin n, j k) ≤ K := by
  have hwM_pos : 0 < 1 - Real.exp (-(M : ℝ)) := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr hM)); linarith
  have hR_pos : 0 < R := lt_trans hwM_pos hR
  let w : ℂ → ℂ := fun ζ => 1 - Complex.exp (-(M : ℂ) * ζ)
  have hw_cont : ContinuousAt w 0 :=
    (continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
  have hw0 : w 0 = 0 := by simp [w]
  obtain ⟨r_w, hr_w_pos, hr_w⟩ := Metric.mem_nhds_iff.mp
    (hw_cont.eventually (Metric.ball_mem_nhds (w 0) (by positivity : 0 < R / 2)))
  let δ₀ : ℝ := r_w / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_bd : ∀ ζ : ℂ, ‖ζ‖ ≤ δ₀ → ‖w ζ‖ < R / 2 := by
    intro ζ hζ
    have h1 : ζ ∈ Metric.ball (0 : ℂ) r_w := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [δ₀] at hζ; linarith
    simpa [Metric.mem_ball, dist_zero_right, hw0] using hr_w h1
  let K₀ : ℝ := 2 * C
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  have hhom_bd : ∀ (k : ℕ) (z : Fin n → ℂ) (i : Fin n), ‖z‖ < ρ →
      ‖∑ j ∈ multiIndicesOfDegree n k, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r‖ ≤ K₀ / δ₀ ^ k := by
    intro k z i hz
    let F_w : ℂ → (Fin n → ℂ) := fun y => ∑' N : ℕ, y ^ N • contPolyC c M N z
    have hpF := hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) (fun N => contPolyC c M N z) hR_pos
      (fun N => hbd N z hz)
    have hG_diff : DifferentiableOn ℂ (fun ζ => F_w (w ζ)) (Metric.ball 0 r_w) := by
      intro ζ hζ
      have hwζ : ‖w ζ‖ < R := lt_trans (by simpa [Metric.mem_ball, dist_zero_right, hw0] using hr_w hζ) (by linarith)
      have hF_d : DifferentiableAt ℂ F_w (w ζ) :=
        (hpF.analyticOnNhd (w ζ) (by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR_pos]
          exact hwζ)).differentiableAt
      have hw_d : DifferentiableAt ℂ w ζ :=
        (differentiableAt_const _).sub ((differentiableAt_const _ |>.mul differentiableAt_id).cexp)
      exact (hF_d.comp ζ hw_d).differentiableWithinAt
    have hG_dc : DiffContOnCl ℂ (fun ζ => F_w (w ζ)) (Metric.ball 0 δ₀) :=
      hG_diff.diffContOnCl_ball (Metric.closedBall_subset_ball (by dsimp [δ₀]; linarith))
    have hG_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) δ₀, ‖F_w (w ζ)‖ ≤ K₀ := by
      intro ζ hζ
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      have hwζ : ‖w ζ‖ < R / 2 := hδ₀_bd ζ hζ.le
      have hgeom : Summable (fun N : ℕ => C * (1 / 2 : ℝ) ^ N) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
      have hnorm_le : ∀ N : ℕ, ‖w ζ ^ N • contPolyC c M N z‖ ≤ C * (1 / 2 : ℝ) ^ N := by
        intro N
        rw [norm_smul, norm_pow]
        have h1 : ‖w ζ‖ ^ N ≤ (R / 2) ^ N := pow_le_pow_left₀ (norm_nonneg _) hwζ.le N
        have h2 : ‖contPolyC c M N z‖ ≤ C / R ^ N := (le_div_iff₀ (pow_pos hR_pos N)).mpr (hbd N z hz)
        calc ‖w ζ‖ ^ N * ‖contPolyC c M N z‖
            ≤ (R / 2) ^ N * (C / R ^ N) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = C * (1 / 2 : ℝ) ^ N := by rw [div_pow, one_div_pow]; have hRne := hR_pos.ne'; field_simp
      have hsumm : Summable (fun N : ℕ => ‖w ζ ^ N • contPolyC c M N z‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hgeom
      calc ‖F_w (w ζ)‖ ≤ ∑' N : ℕ, ‖w ζ ^ N • contPolyC c M N z‖ := norm_tsum_le_tsum_norm hsumm
        _ ≤ ∑' N : ℕ, C * (1 / 2 : ℝ) ^ N := Summable.tsum_le_tsum hnorm_le hsumm hgeom
        _ = K₀ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; dsimp [K₀]; ring
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hδ₀_pos hG_dc hG_sphere
    have hiter := iteratedDeriv_conformal_series_zero c hM hR_pos z (fun N => hbd N z hz) k
    rw [hiter, norm_smul, Complex.norm_natCast] at hcauchy
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpi := norm_le_pi_norm (fun i => ∑ j ∈ multiIndicesOfDegree n k, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r) i
    have hle : ‖fun i => ∑ j ∈ multiIndicesOfDegree n k, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r‖ ≤ K₀ / δ₀ ^ k := by
      rw [le_div_iff₀ (pow_pos hδ₀_pos k)] at hcauchy ⊢
      nlinarith
    exact le_trans hpi hle
  refine ⟨δ₀ * (ρ / 2), K₀, by positivity, hK₀_nonneg, fun j => ?_⟩
  let k := ∑ r : Fin n, j r
  have hpi_le : ‖c j‖ ≤ K₀ / (δ₀ * (ρ / 2)) ^ k := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hpoly := norm_coeff_le_of_poly_bound (multiIndicesOfDegree n k) (fun j' => (c j' i : ℂ))
      (by positivity : 0 < ρ / 2) (by positivity : 0 ≤ K₀ / δ₀ ^ k)
      (fun z hz => hhom_bd k z i (by
        have hle : ‖z‖ ≤ ρ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r => (hz r).le
        linarith))
      j (mem_multiIndicesOfDegree_iff.mpr rfl)
    rw [Complex.norm_real] at hpoly
    rw [le_div_iff₀ (pow_pos (by positivity) k), mul_pow]
    have h1 := (le_div_iff₀ (pow_pos hδ₀_pos k)).mp hpoly
    calc ‖c j i‖ * (δ₀ ^ k * (ρ / 2) ^ k) = (‖c j i‖ * (ρ / 2) ^ k) * δ₀ ^ k := by ring
      _ ≤ K₀ := h1
  exact (le_div_iff₀ (pow_pos (by positivity) k)).mp hpi_le

lemma converse_direction {n : ℕ} {c : Coeff n} (hc : coeffCriterion c) :
    ∃ u : V n → V n, AnalyticOnNhd ℝ u Set.univ ∧ germ c u ∧ fieldConditions u := by
  obtain ⟨hdiv_c, hcont_c, hschwartz_c⟩ := hc
  have hcx : ∀ x₀ : V n, ∃ (M : ℕ) (Rc ρc C : ℝ),
      0 < M ∧ 1 - Real.exp (-(M : ℝ)) < Rc ∧ 0 < ρc ∧ 0 ≤ C ∧
      ∀ (N : ℕ) (z : Fin n → ℂ), ‖z - ofRealV x₀‖ < ρc → ‖contPolyC c M N z‖ * Rc ^ N ≤ C := by
    intro x₀
    obtain ⟨M, R, ρ, C, hM, hR, hρ, hbd⟩ := hcont_c x₀
    obtain ⟨Rc, ρc, hRc, hρc, hC, hbdC⟩ := complex_bound_of_real_bound c x₀ hM hR hρ hbd
    exact ⟨M, Rc, ρc, C, hM, hRc, hρc, hC, hbdC⟩
  choose M_of R_of ρ_of C_of hM_pos hR_gt hρ_pos hC_nn hbd_of using hcx
  have hbd_0 : ∀ (N : ℕ) (z : Fin n → ℂ), ‖z‖ < ρ_of 0 → ‖contPolyC c (M_of 0) N z‖ * R_of 0 ^ N ≤ C_of 0 := by
    intro N z hz
    refine hbd_of 0 N z ?_
    have h0 : ofRealV (0 : V n) = 0 := by ext k; simp [ofRealV]
    simpa [h0] using hz
  obtain ⟨τ₀, K₀, hτ₀_pos, hK₀_nn, hc_bd⟩ := origin_bound_of_complex_bound c
    (hM_pos 0) (hR_gt 0) (hρ_pos 0) (hC_nn 0) hbd_0
  let u₀ : (Fin n → ℂ) → (Fin n → ℂ) := fun y => ∑' j : Fin n → ℕ, (∏ k : Fin n, y k ^ j k) • ofRealV (c j)
  have hu₀_an : AnalyticOnNhd ℂ u₀ (Metric.ball 0 (τ₀ / 2)) := by
    have hp0 := hasFPowerSeriesOnBall_of_mvSeries ℂ (fun j => ofRealV (c j)) (x₀ := 0) (f := u₀)
      hτ₀_pos hK₀_nn (fun j => by simpa [norm_ofRealV] using hc_bd j)
      (fun y hy => by
        simpa [u₀] using (summable_norm_mvSeries (fun j => ofRealV (c j)) hτ₀_pos hK₀_nn
          (fun j => by simpa [norm_ofRealV] using hc_bd j) hy).of_norm.hasSum)
      (τ₀ / 2) (by positivity) (by linarith)
    intro y hy
    refine hp0.analyticOnNhd y ?_
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have hmatch_u₀ : ∀ (x₀ : V n) (z : Fin n → ℂ), ‖z - ofRealV x₀‖ < ρ_of x₀ →
      (fun ζ : ℂ => ∑' N : ℕ, (1 - Complex.exp (-(M_of x₀ : ℂ) * ζ)) ^ N • contPolyC c (M_of x₀) N z)
        =ᶠ[𝓝 (0 : ℂ)] (fun ζ : ℂ => u₀ (ζ • z)) := by
    intro x₀ z hz
    have hR_pos : 0 < R_of x₀ := by
      have : 0 < 1 - Real.exp (-(M_of x₀ : ℝ)) := by
        have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr (hM_pos x₀))); linarith
      linarith [hR_gt x₀]
    let g1 : ℂ → (Fin n → ℂ) := fun ζ => ∑' N : ℕ, (1 - Complex.exp (-(M_of x₀ : ℂ) * ζ)) ^ N • contPolyC c (M_of x₀) N z
    let g2 : ℂ → (Fin n → ℂ) := fun ζ => u₀ (ζ • z)
    have hg1_an : AnalyticAt ℂ g1 0 := by
      have hpF := hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) (fun N => contPolyC c (M_of x₀) N z)
        hR_pos (fun N => hbd_of x₀ N z hz)
      have hw_an : AnalyticAt ℂ (fun ζ : ℂ => 1 - Complex.exp (-(M_of x₀ : ℂ) * ζ)) 0 :=
        analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).cexp)
      have hw0 : (1 - Complex.exp (-(M_of x₀ : ℂ) * 0)) = 0 := by simp
      have hF_an : AnalyticAt ℂ (fun w : ℂ => ∑' N : ℕ, w ^ N • contPolyC c (M_of x₀) N z)
          (1 - Complex.exp (-(M_of x₀ : ℂ) * 0)) := by
        rw [hw0]; exact hpF.analyticAt
      exact AnalyticAt.comp (f := fun ζ : ℂ => 1 - Complex.exp (-(M_of x₀ : ℂ) * ζ)) hF_an hw_an
    have hg2_an : AnalyticAt ℂ g2 0 := by
      have hsmul : AnalyticAt ℂ (fun ζ : ℂ => ζ • z) 0 := analyticAt_id.smul analyticAt_const
      have h0 : (0 : ℂ) • z = 0 := zero_smul _ _
      have hu0 : AnalyticAt ℂ u₀ ((0 : ℂ) • z) := by
        rw [h0]; exact hu₀_an 0 (Metric.mem_ball_self (by positivity))
      exact AnalyticAt.comp (f := fun ζ : ℂ => ζ • z) hu0 hsmul
    have hder_eq : ∀ k : ℕ, iteratedDeriv k g1 0 = iteratedDeriv k g2 0 := by
      intro k
      rw [iteratedDeriv_conformal_series_zero c (hM_pos x₀) hR_pos z (fun N => hbd_of x₀ N z hz) k]
      let H : ℕ → (Fin n → ℂ) := fun m => fun i => ∑ j ∈ multiIndicesOfDegree n m, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r
      let r_z : ℝ := τ₀ / (2 * (‖z‖ + 1))
      have hr_z_pos : 0 < r_z := by positivity
      have hg2_eq : g2 =ᶠ[𝓝 (0 : ℂ)] (fun ζ : ℂ => ∑' m : ℕ, ζ ^ m • H m) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_z_pos] with ζ hζ
        rw [Metric.mem_ball, dist_zero_right] at hζ
        have hζz : ‖ζ • z‖ < τ₀ := by
          rw [norm_smul]
          calc ‖ζ‖ * ‖z‖ ≤ ‖ζ‖ * (‖z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            _ < r_z * (‖z‖ + 1) := mul_lt_mul_of_pos_right hζ (by positivity)
            _ = τ₀ / 2 := by dsimp [r_z]; field_simp
            _ < τ₀ := by linarith
        have hsumm_j := (summable_norm_mvSeries (fun j => ofRealV (c j)) hτ₀_pos hK₀_nn
          (fun j => by simpa [norm_ofRealV] using hc_bd j) hζz).of_norm
        have hdeg := hasSum_degree_of_hasSum hsumm_j.hasSum
        have hcongr : (fun m : ℕ => ∑ j ∈ multiIndicesOfDegree n m, (∏ r : Fin n, (ζ • z) r ^ j r) • ofRealV (c j)) =
            fun m => ζ ^ m • H m := by
          ext m i
          simp only [H, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ofRealV]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hprod : (∏ r : Fin n, (ζ * z r) ^ j r) = ζ ^ m * ∏ r : Fin n, z r ^ j r := by
            simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              mem_multiIndicesOfDegree_iff.mp hj]
          rw [hprod]; ring
        rw [hcongr] at hdeg
        exact hdeg.tsum_eq.symm
      have hH_bd : ∃ C_z : ℝ, ∀ m : ℕ, ‖H m‖ * (r_z / 2) ^ m ≤ C_z := by
        let gseq : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ n * (1 / 4 : ℝ) ^ (m + 1)
        have htend : Filter.Tendsto gseq Filter.atTop (𝓝 0) := by
          have h1 := tendsto_pow_const_mul_const_pow_of_lt_one n (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
          exact (h1.comp (Filter.tendsto_add_atTop_nat 1)).congr fun m => by dsimp [gseq]; push_cast; rfl
        obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend 1 one_pos
        let C₁ : ℝ := max 1 ((Finset.range (M₁ + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M₁)) gseq)
        refine ⟨4 * C₁ * K₀, fun m => ?_⟩
        have hH_norm : ‖H m‖ ≤ ((m : ℝ) + 1) ^ n * K₀ * (‖z‖ / τ₀) ^ m := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          dsimp [H]
          calc ‖∑ j ∈ multiIndicesOfDegree n m, (c j i : ℂ) * ∏ r : Fin n, z r ^ j r‖
              ≤ ∑ j ∈ multiIndicesOfDegree n m, ‖(c j i : ℂ) * ∏ r : Fin n, z r ^ j r‖ := norm_sum_le _ _
            _ ≤ ∑ _j ∈ multiIndicesOfDegree n m, K₀ * (‖z‖ / τ₀) ^ m := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjm := mem_multiIndicesOfDegree_iff.mp hj
                rw [norm_mul, Complex.norm_real, norm_prod]
                have hc1 : ‖c j i‖ ≤ K₀ / τ₀ ^ m := by
                  rw [le_div_iff₀ (pow_pos hτ₀_pos m)]
                  have h1 := hc_bd j; rw [hjm] at h1
                  exact le_trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ i) (pow_nonneg hτ₀_pos.le m)) h1
                have hz1 : (∏ r : Fin n, ‖z r ^ j r‖) ≤ ‖z‖ ^ m := by
                  calc ∏ r : Fin n, ‖z r ^ j r‖
                      = ∏ r : Fin n, ‖z r‖ ^ j r := Finset.prod_congr rfl fun r _ => norm_pow _ _
                    _ ≤ ∏ r : Fin n, ‖z‖ ^ j r := Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _)
                          (fun r _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z r) _)
                    _ = ‖z‖ ^ m := by rw [Finset.prod_pow_eq_pow_sum, hjm]
                calc ‖c j i‖ * ∏ r : Fin n, ‖z r ^ j r‖
                    ≤ (K₀ / τ₀ ^ m) * ‖z‖ ^ m := mul_le_mul hc1 hz1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
                  _ = K₀ * (‖z‖ / τ₀) ^ m := by rw [div_pow]; ring
            _ = ((multiIndicesOfDegree n m).card : ℝ) * (K₀ * (‖z‖ / τ₀) ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((m : ℝ) + 1) ^ n * (K₀ * (‖z‖ / τ₀) ^ m) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast card_multiIndicesOfDegree_le n m
            _ = ((m : ℝ) + 1) ^ n * K₀ * (‖z‖ / τ₀) ^ m := by ring
        have hC₁_le : gseq m ≤ C₁ := by
          by_cases hm : m < M₁ + 1
          · exact le_trans (Finset.le_sup' gseq (Finset.mem_range.mpr hm)) (le_max_right _ _)
          · have hdist := hM₁ m (by omega)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [gseq]; positivity)] at hdist
            exact le_trans hdist.le (le_max_left _ _)
        have hprod_le : (‖z‖ / τ₀) * (r_z / 2) ≤ 1 / 4 := by
          dsimp [r_z]
          have h1 : ‖z‖ / (‖z‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          have hτne := hτ₀_pos.ne'
          calc (‖z‖ / τ₀) * (τ₀ / (2 * (‖z‖ + 1)) / 2) = (‖z‖ / (‖z‖ + 1)) * (1 / 4) := by field_simp; ring
            _ ≤ 1 * (1 / 4) := mul_le_mul_of_nonneg_right h1 (by norm_num)
            _ = 1 / 4 := one_mul _
        calc ‖H m‖ * (r_z / 2) ^ m
            ≤ (((m : ℝ) + 1) ^ n * K₀ * (‖z‖ / τ₀) ^ m) * (r_z / 2) ^ m :=
              mul_le_mul_of_nonneg_right hH_norm (by positivity)
          _ = K₀ * (((m : ℝ) + 1) ^ n * ((‖z‖ / τ₀) * (r_z / 2)) ^ m) := by rw [mul_pow]; ring
          _ ≤ K₀ * (((m : ℝ) + 1) ^ n * (1 / 4 : ℝ) ^ m) := by gcongr
          _ = 4 * gseq m * K₀ := by dsimp [gseq]; rw [pow_succ]; ring
          _ ≤ 4 * C₁ * K₀ := by nlinarith
      obtain ⟨C_z, hC_z⟩ := hH_bd
      rw [hg2_eq.iteratedDeriv_eq k, iteratedDeriv_tsum_pow (𝕜 := ℂ) H (by positivity) hC_z k]
    obtain ⟨p1, r1, hp1⟩ := hg1_an
    obtain ⟨p2, r2, hp2⟩ := hg2_an
    have hmem : Metric.eball (0 : ℂ) (min r1 r2) ∈ 𝓝 (0 : ℂ) :=
      Metric.eball_mem_nhds 0 (lt_min hp1.r_pos hp2.r_pos)
    filter_upwards [hmem] with ζ hζ
    have h1 := hp1.hasSum_iteratedFDeriv (Metric.eball_subset_eball (min_le_left r1 r2) hζ)
    have h2 := hp2.hasSum_iteratedFDeriv (Metric.eball_subset_eball (min_le_right r1 r2) hζ)
    rw [zero_add] at h1 h2
    have hsame : (fun m : ℕ => (m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m g1 0 (fun _ => ζ)) =
        fun m : ℕ => (m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m g2 0 (fun _ => ζ) := by
      ext m
      have h1m : iteratedFDeriv ℂ m g1 0 (fun _ => ζ) = ζ ^ m • iteratedDeriv m g1 0 := by
        rw [iteratedDeriv_eq_iteratedFDeriv]
        have : (fun _ : Fin m => ζ) = fun _ : Fin m => ζ • (1 : ℂ) := by ext; simp
        rw [this, (iteratedFDeriv ℂ m g1 0).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h2m : iteratedFDeriv ℂ m g2 0 (fun _ => ζ) = ζ ^ m • iteratedDeriv m g2 0 := by
        rw [iteratedDeriv_eq_iteratedFDeriv]
        have : (fun _ : Fin m => ζ) = fun _ : Fin m => ζ • (1 : ℂ) := by ext; simp
        rw [this, (iteratedFDeriv ℂ m g2 0).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1m, h2m, hder_eq m]
    rw [hsame] at h1
    exact h1.unique h2
  have hoverlap : ∀ (x₀ x₁ x : V n), ‖x - x₀‖ < ρ_of x₀ → ‖x - x₁‖ < ρ_of x₁ →
      (∑' N : ℕ, (1 - Real.exp (-(M_of x₀ : ℝ))) ^ N • contPoly c (M_of x₀) N x) =
      (∑' N : ℕ, (1 - Real.exp (-(M_of x₁ : ℝ))) ^ N • contPoly c (M_of x₁) N x) := by
    intro x₀ x₁ x hx₀ hx₁
    let g : V n → ℝ → (Fin n → ℂ) := fun y t =>
      ∑' N : ℕ, ((1 - Real.exp (-(M_of y : ℝ) * t) : ℝ) : ℂ) ^ N • contPolyC c (M_of y) N (ofRealV x)
    have hg_an : ∀ (y : V n), ‖x - y‖ < ρ_of y → AnalyticOnNhd ℝ (g y) (Set.Icc 0 1) := by
      intro y hxy t ht
      have hMy_pos : (0 : ℝ) < (M_of y : ℝ) := Nat.cast_pos.mpr (hM_pos y)
      have hR_pos : 0 < R_of y := by
        have : 0 < 1 - Real.exp (-(M_of y : ℝ)) := by
          have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hMy_pos); linarith
        linarith [hR_gt y]
      have hpF := hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) (fun N => contPolyC c (M_of y) N (ofRealV x))
        hR_pos (fun N => hbd_of y N (ofRealV x) (by rwa [norm_ofRealV_sub]))
      have hw_lt : ‖((1 - Real.exp (-(M_of y : ℝ) * t) : ℝ) : ℂ)‖ < R_of y := by
        rw [Complex.norm_real]
        have h1 : 0 ≤ 1 - Real.exp (-(M_of y : ℝ) * t) := by
          have hle : -(M_of y : ℝ) * t ≤ 0 := by nlinarith [ht.1]
          linarith [Real.exp_le_one_iff.mpr hle]
        have h2 : 1 - Real.exp (-(M_of y : ℝ) * t) ≤ 1 - Real.exp (-(M_of y : ℝ)) := by
          have hle : -(M_of y : ℝ) ≤ -(M_of y : ℝ) * t := by nlinarith [ht.2]
          linarith [Real.exp_le_exp.mpr hle]
        rw [Real.norm_of_nonneg h1]; linarith [hR_gt y]
      have hF_an : AnalyticAt ℝ (fun w : ℂ => ∑' N : ℕ, w ^ N • contPolyC c (M_of y) N (ofRealV x))
          ((1 - Real.exp (-(M_of y : ℝ) * t) : ℝ) : ℂ) :=
        (hpF.analyticOnNhd _ (by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR_pos]
          exact hw_lt)).restrictScalars
      have hw_an : AnalyticAt ℝ (fun t : ℝ => ((1 - Real.exp (-(M_of y : ℝ) * t) : ℝ) : ℂ)) t :=
        Complex.ofRealCLM.analyticAt _ |>.comp
          (analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).rexp))
      exact AnalyticAt.comp (f := fun t : ℝ => ((1 - Real.exp (-(M_of y : ℝ) * t) : ℝ) : ℂ)) hF_an hw_an
    have hev : g x₀ =ᶠ[𝓝 (0 : ℝ)] g x₁ := by
      have hm0 := hmatch_u₀ x₀ (ofRealV x) (by rwa [norm_ofRealV_sub])
      have hm1 := hmatch_u₀ x₁ (ofRealV x) (by rwa [norm_ofRealV_sub])
      have hofR : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
      filter_upwards [hofR.eventually (hm0.and hm1)] with t ⟨h0, h1⟩
      have hcast : ∀ M : ℕ, 1 - Complex.exp (-(M : ℂ) * (t : ℂ)) = ((1 - Real.exp (-(M : ℝ) * t) : ℝ) : ℂ) := by
        intro M; push_cast; rfl
      dsimp [g]
      rw [← hcast (M_of x₀), ← hcast (M_of x₁)]
      exact h0.trans h1.symm
    have heqOn := (hg_an x₀ hx₀).eqOn_of_preconnected_of_eventuallyEq (hg_an x₁ hx₁) isPreconnected_Icc
      (Set.left_mem_Icc.mpr zero_le_one) hev
    have h1 := heqOn (Set.right_mem_Icc.mpr zero_le_one)
    ext i
    have hre1 := congr_arg (fun v : Fin n → ℂ => (v i).re) h1
    have hre_of : ∀ y : V n, ‖x - y‖ < ρ_of y →
        (g y 1 i).re = (∑' N : ℕ, (1 - Real.exp (-(M_of y : ℝ))) ^ N • contPoly c (M_of y) N x) i := by
      intro y hxy
      obtain ⟨hhas, _, _⟩ := poly_geom_limit_analytic c y (hM_pos y) (hR_gt y) (hρ_pos y) (hC_nn y) (hbd_of y)
      have hhasR := hasSum_proj (hhas x hxy) i
      have hhasC := Complex.ofRealCLM.hasSum hhasR
      simp only [Complex.ofRealCLM_apply] at hhasC
      have hR_pos : 0 < R_of y := by
        have : 0 < 1 - Real.exp (-(M_of y : ℝ)) := by
          have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr (hM_pos y))); linarith
        linarith [hR_gt y]
      have hpF := hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) (fun N => contPolyC c (M_of y) N (ofRealV x))
        hR_pos (fun N => hbd_of y N (ofRealV x) (by rwa [norm_ofRealV_sub]))
      have hw1_lt : ‖((1 - Real.exp (-(M_of y : ℝ) * 1) : ℝ) : ℂ)‖ < R_of y := by
        rw [mul_one, Complex.norm_real]
        have hpos : 0 < 1 - Real.exp (-(M_of y : ℝ)) := by
          have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr (hM_pos y))); linarith
        rw [Real.norm_of_nonneg hpos.le]; exact hR_gt y
      have hhasG : HasSum (fun N : ℕ => (((1 - Real.exp (-(M_of y : ℝ) * 1) : ℝ) : ℂ) ^ N • contPolyC c (M_of y) N (ofRealV x)) i) (g y 1 i) := by
        have hball : ((1 - Real.exp (-(M_of y : ℝ) * 1) : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (R_of y)) := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR_pos]
          exact hw1_lt
        have hg1 : HasSum (fun N : ℕ => ((1 - Real.exp (-(M_of y : ℝ) * 1) : ℝ) : ℂ) ^ N • contPolyC c (M_of y) N (ofRealV x)) (g y 1) := by
          simpa only [g, ContinuousMultilinearMap.mkPiRing_apply, zero_add,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hpF.hasSum hball
        exact hasSum_proj hg1 i
      have hcongr : (fun N : ℕ => ((((1 - Real.exp (-(M_of y : ℝ))) ^ N • contPoly c (M_of y) N x) i : ℝ) : ℂ)) =
          fun N : ℕ => (((1 - Real.exp (-(M_of y : ℝ) * 1) : ℝ) : ℂ) ^ N • contPolyC c (M_of y) N (ofRealV x)) i := by
        ext N
        simp only [Pi.smul_apply, smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_pow, contPolyC_ofReal]
      rw [hcongr] at hhasC
      have heq := hhasC.unique hhasG
      simpa only [Complex.ofReal_re] using (congr_arg Complex.re heq).symm
    rw [← hre_of x₀ hx₀, ← hre_of x₁ hx₁, hre1]
  let u : V n → V n := fun x => ∑' N : ℕ, (1 - Real.exp (-(M_of x : ℝ))) ^ N • contPoly c (M_of x) N x
  have hu_an : AnalyticOnNhd ℝ u Set.univ := by
    intro x₀ _
    obtain ⟨_, hU_an, _⟩ := poly_geom_limit_analytic c x₀ (hM_pos x₀) (hR_gt x₀) (hρ_pos x₀) (hC_nn x₀) (hbd_of x₀)
    refine hU_an.congr ?_
    filter_upwards [Metric.ball_mem_nhds x₀ (hρ_pos x₀)] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact hoverlap x₀ x x hx (by simpa using hρ_pos x)
  have hu_germ : germ c u := by
    filter_upwards [Metric.ball_mem_nhds (0 : V n) (lt_min (hρ_pos 0) (by positivity : 0 < τ₀ / 2))] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx_ρ : ‖x - 0‖ < ρ_of 0 := by simpa using lt_of_lt_of_le hx (min_le_left _ _)
    have hx_τ : ‖x‖ < τ₀ / 2 := lt_of_lt_of_le hx (min_le_right _ _)
    let g1 : ℝ → (Fin n → ℂ) := fun t =>
      ∑' N : ℕ, ((1 - Real.exp (-(M_of 0 : ℝ) * t) : ℝ) : ℂ) ^ N • contPolyC c (M_of 0) N (ofRealV x)
    let g2 : ℝ → (Fin n → ℂ) := fun t => u₀ ((t : ℂ) • ofRealV x)
    have hM0_pos : (0 : ℝ) < (M_of 0 : ℝ) := Nat.cast_pos.mpr (hM_pos 0)
    have hR0_pos : 0 < R_of 0 := by
      have : 0 < 1 - Real.exp (-(M_of 0 : ℝ)) := by
        have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM0_pos); linarith
      linarith [hR_gt 0]
    have hg1_an : AnalyticOnNhd ℝ g1 (Set.Icc 0 1) := by
      intro t ht
      have hpF := hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) (fun N => contPolyC c (M_of 0) N (ofRealV x))
        hR0_pos (fun N => hbd_of 0 N (ofRealV x) (by rwa [norm_ofRealV_sub]))
      have hw_lt : ‖((1 - Real.exp (-(M_of 0 : ℝ) * t) : ℝ) : ℂ)‖ < R_of 0 := by
        rw [Complex.norm_real]
        have h1 : 0 ≤ 1 - Real.exp (-(M_of 0 : ℝ) * t) := by
          have hle : -(M_of 0 : ℝ) * t ≤ 0 := by nlinarith [ht.1]
          linarith [Real.exp_le_one_iff.mpr hle]
        have h2 : 1 - Real.exp (-(M_of 0 : ℝ) * t) ≤ 1 - Real.exp (-(M_of 0 : ℝ)) := by
          have hle : -(M_of 0 : ℝ) ≤ -(M_of 0 : ℝ) * t := by nlinarith [ht.2]
          linarith [Real.exp_le_exp.mpr hle]
        rw [Real.norm_of_nonneg h1]; linarith [hR_gt 0]
      have hF_an : AnalyticAt ℝ (fun w : ℂ => ∑' N : ℕ, w ^ N • contPolyC c (M_of 0) N (ofRealV x))
          ((1 - Real.exp (-(M_of 0 : ℝ) * t) : ℝ) : ℂ) :=
        (hpF.analyticOnNhd _ (by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR0_pos]
          exact hw_lt)).restrictScalars
      have hw_an : AnalyticAt ℝ (fun t : ℝ => ((1 - Real.exp (-(M_of 0 : ℝ) * t) : ℝ) : ℂ)) t :=
        Complex.ofRealCLM.analyticAt _ |>.comp
          (analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).rexp))
      exact AnalyticAt.comp (f := fun t : ℝ => ((1 - Real.exp (-(M_of 0 : ℝ) * t) : ℝ) : ℂ)) hF_an hw_an
    have hg2_an : AnalyticOnNhd ℝ g2 (Set.Icc 0 1) := by
      intro t ht
      have hmem : (t : ℂ) • ofRealV x ∈ Metric.ball (0 : Fin n → ℂ) (τ₀ / 2) := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, norm_ofRealV]
        nlinarith [ht.2, norm_nonneg x]
      have hline : AnalyticAt ℝ (fun s : ℝ => (s : ℂ) • ofRealV x) t := by
        have h1 : (fun s : ℝ => (s : ℂ) • ofRealV x) = fun s : ℝ => s • ofRealV x := by
          ext s k; simp [Complex.real_smul]
        rw [h1]
        exact analyticAt_id.smul analyticAt_const
      exact AnalyticAt.comp (f := fun s : ℝ => (s : ℂ) • ofRealV x)
        ((hu₀_an _ hmem).restrictScalars) hline
    have hev : g1 =ᶠ[𝓝 (0 : ℝ)] g2 := by
      have hm0 := hmatch_u₀ 0 (ofRealV x) (by rwa [norm_ofRealV_sub])
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hm0] with t ht
      have hcast : 1 - Complex.exp (-(M_of 0 : ℂ) * (t : ℂ)) = ((1 - Real.exp (-(M_of 0 : ℝ) * t) : ℝ) : ℂ) := by
        push_cast; rfl
      dsimp [g1, g2]
      rw [← hcast]
      exact ht
    have heq1 := (hg1_an.eqOn_of_preconnected_of_eventuallyEq hg2_an isPreconnected_Icc
      (Set.left_mem_Icc.mpr zero_le_one) hev) (Set.right_mem_Icc.mpr zero_le_one)
    have hu_eq_g1 : ∀ i : Fin n, (g1 1 i).re = u x i := by
      intro i
      have huv : u x = ∑' N : ℕ, (1 - Real.exp (-(M_of 0 : ℝ))) ^ N • contPoly c (M_of 0) N x :=
        hoverlap x 0 x (by simpa using hρ_pos x) hx_ρ
      rw [huv]
      obtain ⟨hhas, _, _⟩ := poly_geom_limit_analytic c 0 (hM_pos 0) (hR_gt 0) (hρ_pos 0) (hC_nn 0) (hbd_of 0)
      have hhasR := hasSum_proj (hhas x hx_ρ) i
      have hhasC := Complex.ofRealCLM.hasSum hhasR
      simp only [Complex.ofRealCLM_apply] at hhasC
      have hpF := hasFPowerSeriesOnBall_tsum_pow (𝕜 := ℂ) (fun N => contPolyC c (M_of 0) N (ofRealV x))
        hR0_pos (fun N => hbd_of 0 N (ofRealV x) (by rwa [norm_ofRealV_sub]))
      have hw1_lt : ‖((1 - Real.exp (-(M_of 0 : ℝ) * 1) : ℝ) : ℂ)‖ < R_of 0 := by
        rw [mul_one, Complex.norm_real]
        have hpos : 0 < 1 - Real.exp (-(M_of 0 : ℝ)) := by
          have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM0_pos); linarith
        rw [Real.norm_of_nonneg hpos.le]; exact hR_gt 0
      have hhasG : HasSum (fun N : ℕ => (((1 - Real.exp (-(M_of 0 : ℝ) * 1) : ℝ) : ℂ) ^ N • contPolyC c (M_of 0) N (ofRealV x)) i) (g1 1 i) := by
        have hball : ((1 - Real.exp (-(M_of 0 : ℝ) * 1) : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (R_of 0)) := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR0_pos]
          exact hw1_lt
        have hg1 : HasSum (fun N : ℕ => ((1 - Real.exp (-(M_of 0 : ℝ) * 1) : ℝ) : ℂ) ^ N • contPolyC c (M_of 0) N (ofRealV x)) (g1 1) := by
          simpa only [g1, ContinuousMultilinearMap.mkPiRing_apply, zero_add,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hpF.hasSum hball
        exact hasSum_proj hg1 i
      have hcongr : (fun N : ℕ => ((((1 - Real.exp (-(M_of 0 : ℝ))) ^ N • contPoly c (M_of 0) N x) i : ℝ) : ℂ)) =
          fun N : ℕ => (((1 - Real.exp (-(M_of 0 : ℝ) * 1) : ℝ) : ℂ) ^ N • contPolyC c (M_of 0) N (ofRealV x)) i := by
        ext N
        simp only [Pi.smul_apply, smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_pow, contPolyC_ofReal]
      rw [hcongr] at hhasC
      simpa only [Complex.ofReal_re] using (congr_arg Complex.re (hhasC.unique hhasG)).symm
    intro i
    have hsumm := (summable_norm_mvSeries (𝕜 := ℝ) c hτ₀_pos hK₀_nn hc_bd (h := x) (by linarith : ‖x‖ < τ₀)).of_norm
    have hhasR_i := hasSum_proj hsumm.hasSum i
    have hre_g2 : (g2 1 i).re = (∑' j : Fin n → ℕ, (∏ k : Fin n, x k ^ j k) • c j) i := by
      have hhasC := Complex.ofRealCLM.hasSum hhasR_i
      simp only [Complex.ofRealCLM_apply] at hhasC
      have hsummC := (summable_norm_mvSeries (fun j => ofRealV (c j)) hτ₀_pos hK₀_nn
        (fun j => by simpa [norm_ofRealV] using hc_bd j) (h := ofRealV x) (by rw [norm_ofRealV]; linarith)).of_norm
      have hhasU0 := hasSum_proj hsummC.hasSum i
      have hg2_val : g2 1 = ∑' j : Fin n → ℕ, (∏ k : Fin n, ofRealV x k ^ j k) • ofRealV (c j) := by
        simp [g2, u₀]
      rw [← hg2_val] at hhasU0
      have hcongr : (fun j : Fin n → ℕ => ((((∏ k : Fin n, x k ^ j k) • c j) i : ℝ) : ℂ)) =
          fun j : Fin n → ℕ => ((∏ k : Fin n, ofRealV x k ^ j k) • ofRealV (c j)) i := by
        ext j; simp [ofRealV]
      rw [hcongr] at hhasC
      simpa only [Complex.ofReal_re] using (congr_arg Complex.re (hhasC.unique hhasU0)).symm
    have hval : (∑' j : Fin n → ℕ, (∏ k : Fin n, x k ^ j k) • c j) i = u x i := by
      rw [← hre_g2, ← hu_eq_g1 i, heq1]
    rw [← hval]
    refine hhasR_i.congr_fun fun j => by simp [mul_comm]
  refine ⟨u, hu_an, hu_germ, ?_, ?_⟩
  · obtain ⟨δ, hδ_pos, hfd⟩ := hasSum_fderiv_axis_of_germ (hu_an 0 (Set.mem_univ 0)) hu_germ
    have hdiv_zero_nhds : (fun x : V n => ∑ i : Fin n, fderiv ℝ u x (axis i) i) =ᶠ[𝓝 (0 : V n)] (fun _ => (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : V n) hδ_pos] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hsum_all := hasSum_sum fun i (_ : i ∈ Finset.univ) => hfd x hx i
      have hzero_term : (fun j : Fin n → ℕ => ∑ i : Fin n,
          ((j i + 1 : ℕ) : ℝ) * c (Function.update j i (j i + 1)) i * ∏ k : Fin n, x k ^ j k) = fun _ => 0 := by
        ext j
        rw [← Finset.sum_mul, hdiv_c j, zero_mul]
      rw [hzero_term] at hsum_all
      exact hsum_all.unique hasSum_zero
    have hdiv_an : AnalyticOnNhd ℝ (fun x : V n => ∑ i : Fin n, fderiv ℝ u x (axis i) i) Set.univ := by
      intro x _
      refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
      have hfd_an : AnalyticAt ℝ (fderiv ℝ u) x := hu_an.fderiv x (Set.mem_univ x)
      have hev_an : AnalyticAt ℝ (fun y => fderiv ℝ u y (axis i)) x :=
        ((ContinuousLinearMap.apply ℝ (V n) (axis i)).analyticAt _).comp hfd_an
      exact ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt _).comp hev_an
    have hconst_an : AnalyticOnNhd ℝ (fun _ : V n => (0 : ℝ)) Set.univ := fun _ _ => analyticAt_const
    intro x
    exact hdiv_an.eqOn_of_preconnected_of_eventuallyEq hconst_an isPreconnected_univ
      (Set.mem_univ 0) hdiv_zero_nhds (Set.mem_univ x)
  · intro m K a
    obtain ⟨C, hC⟩ := hschwartz_c (countIdx a) K
    refine ⟨C, fun x => ?_⟩
    obtain ⟨M₀, hM₀⟩ := hC x
    obtain ⟨M₁, hM₁⟩ := forward_conformal_bound_and_derivs hu_an hu_germ x
    let M := max M₀ M₁ + 1
    obtain ⟨v, hv_sum, hv_bd⟩ := hM₀ M (by omega)
    obtain ⟨_, _, _, _, _, _, _, hder_sum⟩ := hM₁ M (by omega)
    have hveq : v = iteratedFDeriv ℝ m u x (axis ∘ a) := hv_sum.unique (hder_sum m a)
    rwa [← hveq]

lemma forward_direction {n : ℕ} {c : Coeff n} {u : V n → V n}
    (hu : AnalyticOnNhd ℝ u Set.univ) (hg : germ c u) (hf : fieldConditions u) :
    coeffCriterion c := by
  obtain ⟨hdiv, hschwartz⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨δ, hδ_pos, hfd⟩ := hasSum_fderiv_axis_of_germ (hu 0 (Set.mem_univ 0)) hg
    intro j
    have hzero : ∀ x : V n, ‖x‖ < δ →
        HasSum (fun j : Fin n → ℕ =>
          ((∑ i : Fin n, ((j i + 1 : ℕ) : ℝ) * c (Function.update j i (j i + 1)) i : ℝ) : ℂ) *
            ∏ k : Fin n, (x k : ℂ) ^ j k) 0 := by
      intro x hx
      have hsum_all := hasSum_sum fun i (_ : i ∈ Finset.univ) => hfd x hx i
      rw [hdiv x] at hsum_all
      have hC := Complex.ofRealCLM.hasSum hsum_all
      rw [map_zero] at hC
      refine hC.congr_fun fun j' => ?_
      simp [Complex.ofRealCLM_apply, Finset.sum_mul]
    have h0 := mvSeries_unique_of_hasSum_nhds
      (fun j' => ((∑ i : Fin n, ((j' i + 1 : ℕ) : ℝ) * c (Function.update j' i (j' i + 1)) i : ℝ) : ℂ))
      hδ_pos hzero j
    exact Complex.ofReal_eq_zero.mp h0
  · intro x₀
    obtain ⟨M₀, hM₀⟩ := forward_conformal_bound_and_derivs hu hg x₀
    let M := M₀ + 1
    obtain ⟨R, ρ, B, hR, hρ, _, hbd, _⟩ := hM₀ M (Nat.lt_succ_self M₀)
    refine ⟨M, R, ρ, B, Nat.succ_pos M₀, hR, hρ, fun N x hx => ?_⟩
    have h1 := hbd N (ofRealV x) (by rwa [norm_ofRealV_sub])
    have h2 : ‖contPoly c M N x‖ = ‖contPolyC c M N (ofRealV x)‖ := by
      simp only [Pi.norm_def, contPolyC_ofReal, Complex.nnnorm_real]
    rwa [h2]
  · intro α K
    let m := ∑ k : Fin n, α k
    obtain ⟨a, ha⟩ := exists_countIdx_eq α (rfl : ∑ k : Fin n, α k = m)
    obtain ⟨C, hC⟩ := hschwartz m K a
    refine ⟨C, fun x => ?_⟩
    obtain ⟨M₀, hM₀⟩ := forward_conformal_bound_and_derivs hu hg x
    refine ⟨M₀, fun M hM => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, hder⟩ := hM₀ M hM
    refine ⟨iteratedFDeriv ℝ m u x (axis ∘ a), ?_, hC x⟩
    simpa [ha] using hder m a

end OMA.P_mo_368982_c3

open OMA.S_mo_368982_c3 OMA.P_mo_368982_c3

theorem OMA.solution : type_of% @OMA.S_mo_368982_c3.main := by
  intro n _ c
  constructor
  · rintro ⟨u, hu, hg, hf⟩
    exact forward_direction hu hg hf
  · exact converse_direction
