import OMAStatements.S_mo_430375_c3

/-!
Proof of OMA.S_mo_430375_c3.main (High-dimensional uniform distribution under quadratic and cubic
moment constraints, https://mathoverflow.net/questions/430375).

The Gibbs non-integrability lemma (`part1`) is reused from `mo-430375-c2`.
The remaining parts prove:
- `part2`: finite positive Lebesgue volume of the shell for all large `n`, via a Gaussian lower
  bound on a one-outlier product region and an upper bound via Gaussian tilting on the `L^2` ball.
- `part3_n` and `part3_delta`: convergence of `k`-dimensional marginals to i.i.d. `N(0, m₁ + δ)`
  as `n → ∞` (via block permutation invariance and Hoeffding concentration beating the sub-linear
  `O(n^(2/3))` log-volume cost), followed by dominated convergence to `N(0, m₁)` as `δ → 0⁺`.
- `part4`: one-outlier condensation at `cbrtTarget m₂ δ * n^(1/3)` via a truncated cubic Chernoff
  bound and Gaussian tail/independence bounds.
-/

namespace OMA.P_mo_430375_c3

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open OMA.S_mo_430375_c3

/-! Module 1: Gibbs non-integrability (from mo-430375-c2) -/

lemma not_int_of_ge_one {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hv : volume s = ⊤)
    (h1 : ∀ x ∈ s, 1 ≤ f x) (hf : Integrable f) : False := by
  have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) s := by
    refine Integrable.mono' hf.integrableOn aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    simpa only [norm_one] using h1 x hx
  rw [integrableOn_const_iff] at h2
  rcases h2 with h2 | h2
  · simp at h2
  · rw [hv] at h2; exact lt_irrefl _ h2

lemma part1 : ∀ a b : ℝ,
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2 + b * x ^ 3)) ↔ b = 0 ∧ a < 0 := by
  intro a b
  constructor
  · intro hf
    by_contra hne
    have key : ∃ s : Set ℝ, MeasurableSet s ∧ volume s = ⊤ ∧
        ∀ x ∈ s, 1 ≤ Real.exp (a * x ^ 2 + b * x ^ 3) := by
      rcases lt_trichotomy b 0 with hb | hb | hb
      · refine ⟨Iic (min 0 (-a / b)), measurableSet_Iic, Real.volume_Iic, ?_⟩
        intro x hx
        simp only [mem_Iic, le_min_iff] at hx
        rw [Real.one_le_exp_iff]
        have h1 : a + b * x ≥ 0 := by
          have : b * x ≥ b * (-a / b) := by nlinarith [hx.2]
          have e : b * (-a / b) = -a := by field_simp [hb.ne]
          linarith
        nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) h1]
      · subst hb
        have ha : 0 ≤ a := by
          by_contra h; exact hne ⟨rfl, lt_of_not_ge h⟩
        refine ⟨univ, MeasurableSet.univ, Real.volume_univ, ?_⟩
        intro x _
        rw [Real.one_le_exp_iff]
        nlinarith [sq_nonneg x]
      · refine ⟨Ici (max 0 (-a / b)), measurableSet_Ici, Real.volume_Ici, ?_⟩
        intro x hx
        simp only [mem_Ici, max_le_iff] at hx
        rw [Real.one_le_exp_iff]
        have h1 : a + b * x ≥ 0 := by
          have : b * x ≥ b * (-a / b) := by nlinarith [hx.2]
          have e : b * (-a / b) = -a := by field_simp [hb.ne]
          linarith
        nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) h1]
    obtain ⟨s, hs, hv, h1⟩ := key
    exact not_int_of_ge_one hs hv h1 hf
  · rintro ⟨rfl, ha⟩
    have := integrable_exp_neg_mul_sq (b := -a) (by linarith)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    congr 1
    ring

/-! Module 2: Product Gaussian density, moments, Chebyshev, and volume comparison -/

lemma measurableSet_shell (m₁ m₂ δ : ℝ) (n : ℕ) : MeasurableSet (shell m₁ m₂ δ n) := by
  unfold shell
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_Icc.preimage (by fun_prop)
  · exact measurableSet_Icc.preimage (by fun_prop)

lemma gaussianPDF_prod_eq {n : ℕ} {v : ℝ} (hv : 0 < v) (x : Fin n → ℝ) :
    (∏ i : Fin n, gaussianPDF 0 v.toNNReal (x i)) =
      ENNReal.ofReal ((2 * Real.pi * v) ^ (-(n : ℝ) / 2) *
        Real.exp (-(∑ i, x i ^ 2) / (2 * v))) := by
  have hv_nn : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  have hpdf : ∀ i : Fin n, gaussianPDF 0 v.toNNReal (x i) =
      ENNReal.ofReal ((2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x i ^ 2) / (2 * v))) := by
    intro i
    rw [gaussianPDF, gaussianPDFReal, hv_nn]
    congr 1
    simp only [sub_zero, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * v),
      ← Real.sqrt_eq_rpow]
  simp_rw [hpdf]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  · rw [← Finset.sum_div, Finset.sum_neg_distrib]

lemma lintegral_pi_prod_eq {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂volume) =
      ∏ i : Fin n, ∫⁻ y : ℝ, f i y ∂volume := by
  induction n with
  | zero =>
    simp [volume_pi]
  | succ m ih =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hrew : (∫⁻ x : Fin (m + 1) → ℝ, ∏ i : Fin (m + 1), f i (x i) ∂volume) =
        ∫⁻ p : ℝ × (Fin m → ℝ), f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)
          ∂volume := by
      have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measurableEmbedding
        (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))
      rw [← h1]
      congr 1
      ext x
      rw [Fin.prod_univ_succ]
      rfl
    rw [hrew, Measure.volume_eq_prod]
    have hgm : Measurable (fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    have hprod := lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin m → ℝ)))
      (f := f 0) (g := fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j))
      (hf 0).aemeasurable hgm.aemeasurable
    simpa [ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ] using hprod

lemma gaussProd_eq_withDensity (n : ℕ) {v : ℝ} (hv : 0 < v) :
    gaussProd n v = volume.withDensity (fun x : Fin n → ℝ =>
      ENNReal.ofReal ((2 * Real.pi * v) ^ (-(n : ℝ) / 2) *
        Real.exp (-(∑ i, x i ^ 2) / (2 * v)))) := by
  have hv0 : v.toNNReal ≠ 0 := by
    intro h
    have : (v.toNNReal : ℝ) = 0 := by simp [h]
    rw [Real.coe_toNNReal v hv.le] at this
    linarith
  have h1 : gaussProd n v = Measure.pi (fun _ : Fin n =>
      volume.withDensity (gaussianPDF 0 v.toNNReal)) := by
    simp only [gaussProd, gaussianReal_of_var_ne_zero 0 hv0]
  rw [h1]
  haveI : SigmaFinite (volume.withDensity (gaussianPDF 0 v.toNNReal)) := by
    rw [← gaussianReal_of_var_ne_zero 0 hv0]; infer_instance
  have hpi : Measure.pi (fun _ : Fin n => volume.withDensity (gaussianPDF 0 v.toNNReal)) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ∏ i : Fin n, gaussianPDF 0 v.toNNReal (x i)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : ∀ x : Fin n → ℝ,
        (Set.univ.pi s).indicator (fun x => ∏ i, gaussianPDF 0 v.toNNReal (x i)) x =
        ∏ i : Fin n, (s i).indicator (gaussianPDF 0 v.toNNReal) (x i) := by
      intro x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    simp_rw [hind]
    rw [lintegral_pi_prod_eq _ (fun i => (measurable_gaussianPDF 0 v.toNNReal).indicator (hs i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]
  rw [hpi]
  congr 1
  ext x
  exact gaussianPDF_prod_eq hv x

lemma volume_le_mul_gaussProd {n : ℕ} {v R : ℝ} (hv : 0 < v) {E : Set (Fin n → ℝ)}
    (hEm : MeasurableSet E) (hE : ∀ x ∈ E, ∑ i, x i ^ 2 ≤ R) :
    volume E ≤ ENNReal.ofReal ((2 * Real.pi * v) ^ ((n : ℝ) / 2) * Real.exp (R / (2 * v))) *
      gaussProd n v E := by
  rw [gaussProd_eq_withDensity n hv, withDensity_apply _ hEm,
    ← lintegral_const_mul _ (by fun_prop)]
  calc volume E
      = ∫⁻ _ in E, 1 ∂volume := by simp
    _ ≤ ∫⁻ x in E, ENNReal.ofReal ((2 * Real.pi * v) ^ ((n : ℝ) / 2) * Real.exp (R / (2 * v))) *
          ENNReal.ofReal ((2 * Real.pi * v) ^ (-(n : ℝ) / 2) *
            Real.exp (-(∑ i, x i ^ 2) / (2 * v))) ∂volume := by
        refine setLIntegral_mono' hEm fun x hx => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        have hpow : (2 * Real.pi * v) ^ ((n : ℝ) / 2) * (2 * Real.pi * v) ^ (-(n : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by positivity)]
          have : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
          rw [this, Real.rpow_zero]
        have hexp : 1 ≤ Real.exp (R / (2 * v)) * Real.exp (-(∑ i, x i ^ 2) / (2 * v)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have := hE x hx
          have : 0 ≤ (R - ∑ i, x i ^ 2) / (2 * v) := div_nonneg (by linarith) (by linarith)
          linarith [show R / (2 * v) + -(∑ i, x i ^ 2) / (2 * v) = (R - ∑ i, x i ^ 2) / (2 * v) by ring]
        have h1 : (1 : ℝ) ≤ ((2 * Real.pi * v) ^ ((n : ℝ) / 2) * Real.exp (R / (2 * v))) *
            ((2 * Real.pi * v) ^ (-(n : ℝ) / 2) * Real.exp (-(∑ i, x i ^ 2) / (2 * v))) := by
          calc (1 : ℝ) ≤ Real.exp (R / (2 * v)) * Real.exp (-(∑ i, x i ^ 2) / (2 * v)) := hexp
            _ = 1 * (Real.exp (R / (2 * v)) * Real.exp (-(∑ i, x i ^ 2) / (2 * v))) := (one_mul _).symm
            _ = _ := by rw [← hpow]; ring
        simpa using ENNReal.ofReal_le_ofReal h1

lemma volume_ge_mul_gaussProd {n : ℕ} {v L : ℝ} (hv : 0 < v) {E : Set (Fin n → ℝ)}
    (hEm : MeasurableSet E) (hE : ∀ x ∈ E, L ≤ ∑ i, x i ^ 2) :
    ENNReal.ofReal ((2 * Real.pi * v) ^ ((n : ℝ) / 2) * Real.exp (L / (2 * v))) *
      gaussProd n v E ≤ volume E := by
  rw [gaussProd_eq_withDensity n hv, withDensity_apply _ hEm,
    ← lintegral_const_mul _ (by fun_prop)]
  calc ∫⁻ x in E, ENNReal.ofReal ((2 * Real.pi * v) ^ ((n : ℝ) / 2) * Real.exp (L / (2 * v))) *
          ENNReal.ofReal ((2 * Real.pi * v) ^ (-(n : ℝ) / 2) *
            Real.exp (-(∑ i, x i ^ 2) / (2 * v))) ∂volume
      ≤ ∫⁻ _ in E, 1 ∂volume := by
        refine setLIntegral_mono' hEm fun x hx => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        have hpow : (2 * Real.pi * v) ^ ((n : ℝ) / 2) * (2 * Real.pi * v) ^ (-(n : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by positivity)]
          have : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
          rw [this, Real.rpow_zero]
        have hexp : Real.exp (L / (2 * v)) * Real.exp (-(∑ i, x i ^ 2) / (2 * v)) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]
          have := hE x hx
          have : (L - ∑ i, x i ^ 2) / (2 * v) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          linarith [show L / (2 * v) + -(∑ i, x i ^ 2) / (2 * v) = (L - ∑ i, x i ^ 2) / (2 * v) by ring]
        have h1 : ((2 * Real.pi * v) ^ ((n : ℝ) / 2) * Real.exp (L / (2 * v))) *
            ((2 * Real.pi * v) ^ (-(n : ℝ) / 2) * Real.exp (-(∑ i, x i ^ 2) / (2 * v))) ≤ 1 := by
          calc _ = 1 * (Real.exp (L / (2 * v)) * Real.exp (-(∑ i, x i ^ 2) / (2 * v))) := by
                rw [← hpow]; ring
            _ ≤ 1 := by linarith
        simpa using ENNReal.ofReal_le_ofReal h1
    _ = volume E := by simp

lemma gaussian_tail_le {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    (gaussianReal 0 v.toNNReal).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  set P := gaussianReal 0 v.toNNReal
  set s := t / v
  have hs : 0 ≤ s := div_nonneg ht hv.le
  have hint : Integrable (fun x => Real.exp (s * x)) P := integrable_exp_mul_gaussianReal s
  have hmarkov : Real.exp (s * t) * P.real {x | t ≤ x} ≤ ∫ x, Real.exp (s * x) ∂P := by
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun x => (Real.exp_pos (s * x)).le) hint (Real.exp (s * t))
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top P _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs)
  have hmgf : ∫ x, Real.exp (s * x) ∂P = Real.exp (v * s ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v.toNNReal)) s
    simp only [mgf, id, zero_mul, zero_add, Real.coe_toNNReal v hv.le] at h
    exact h
  rw [hmgf] at hmarkov
  have hdiv : P.real {x | t ≤ x} ≤ Real.exp (v * s ^ 2 / 2) / Real.exp (s * t) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  simp only [s]
  field_simp [hv.ne']
  ring

lemma integrable_pow_gaussianReal (k : ℕ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v.toNNReal) := by
  have hv0 : v.toNNReal ≠ 0 := by
    intro h
    have : (v.toNNReal : ℝ) = 0 := by simp [h]
    rw [Real.coe_toNNReal v hv.le] at this; linarith
  rw [gaussianReal_of_var_ne_zero 0 hv0, integrable_withDensity_iff (measurable_gaussianPDF 0 v.toNNReal)
    (ae_of_all _ fun x => gaussianPDF_lt_top)]
  have hdom : Integrable (fun x : ℝ => ((4 * v) ^ k * (k.factorial : ℝ) + 1) *
      (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (4 * v))) volume := by
    have h0 := integrable_exp_neg_mul_sq (b := 1 / (4 * v)) (by positivity)
    refine (h0.const_mul (((4 * v) ^ k * (k.factorial : ℝ) + 1) * (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)))).congr
      (ae_of_all _ fun x => ?_)
    ring_nf
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have hv_nn : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  have hpdf : (gaussianPDF 0 v.toNNReal x).toReal =
      (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (2 * v)) := by
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal, hv_nn]
    simp only [sub_zero, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * v),
      ← Real.sqrt_eq_rpow]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, hpdf, abs_pow]
  have hbound : |x| ^ k ≤ ((4 * v) ^ k * (k.factorial : ℝ) + 1) * Real.exp (x ^ 2 / (4 * v)) := by
    have h1 : |x| ^ k ≤ 1 + (x ^ 2) ^ k := by
      rcases le_or_gt |x| 1 with hx | hx
      · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        linarith [pow_nonneg (sq_nonneg x) k]
      · have : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx.le (by omega)
        have hsq : |x| ^ (2 * k) = (x ^ 2) ^ k := by rw [pow_mul, sq_abs]
        linarith
    have h2 : (x ^ 2 / (4 * v)) ^ k / (k.factorial : ℝ) ≤ Real.exp (x ^ 2 / (4 * v)) :=
      Real.pow_div_factorial_le_exp (x ^ 2 / (4 * v)) (by positivity) k
    have h3 : (x ^ 2) ^ k ≤ (4 * v) ^ k * (k.factorial : ℝ) * Real.exp (x ^ 2 / (4 * v)) := by
      rw [div_pow] at h2
      have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h4v : (0 : ℝ) < (4 * v) ^ k := by positivity
      have := (div_le_iff₀ hkf).mp h2
      have := (div_le_iff₀ h4v).mp this
      linarith
    have hexp1 : 1 ≤ Real.exp (x ^ 2 / (4 * v)) := Real.one_le_exp (by positivity)
    nlinarith
  have hmul : |x| ^ k * ((2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (2 * v))) ≤
      (((4 * v) ^ k * (k.factorial : ℝ) + 1) * Real.exp (x ^ 2 / (4 * v))) *
        ((2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (2 * v))) :=
    mul_le_mul_of_nonneg_right hbound (by positivity)
  refine hmul.trans_eq ?_
  have hexp_comb : Real.exp (x ^ 2 / (4 * v)) * Real.exp (-x ^ 2 / (2 * v)) =
      Real.exp (-x ^ 2 / (4 * v)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ = ((4 * v) ^ k * (k.factorial : ℝ) + 1) * (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (x ^ 2 / (4 * v)) * Real.exp (-x ^ 2 / (2 * v))) := by ring
    _ = _ := by rw [hexp_comb]

lemma gaussianReal_neg_map (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := v) (-1 : ℝ)
  have heq : (fun x : ℝ => (-1 : ℝ) * x) = (fun x : ℝ => -x) := by ext x; ring
  rw [heq] at h
  simpa using h

lemma integral_cube_gaussianReal {v : ℝ} (hv : 0 < v) :
    ∫ x, x ^ 3 ∂(gaussianReal 0 v.toNNReal) = 0 := by
  have h := gaussianReal_neg_map v.toNNReal
  have h1 : ∫ x, x ^ 3 ∂(gaussianReal 0 v.toNNReal) =
      ∫ x, (-x) ^ 3 ∂(gaussianReal 0 v.toNNReal) := by
    conv_lhs => rw [← h]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have h2 : ∫ x, (-x) ^ 3 ∂(gaussianReal 0 v.toNNReal) =
      -(∫ x, x ^ 3 ∂(gaussianReal 0 v.toNNReal)) := by
    rw [← integral_neg]
    congr 1; ext x; ring
  linarith

lemma integral_sq_gaussianReal {v : ℝ} (hv : 0 < v) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 v.toNNReal) = v := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := v.toNNReal)
  rw [variance_eq_integral (by fun_prop)] at hvar
  simp only [id, integral_id_gaussianReal, sub_zero, Real.coe_toNNReal v hv.le] at hvar
  exact hvar

lemma integral_pow_gaussianReal_scale (k : ℕ) {v : ℝ} (hv : 0 < v) :
    ∫ x, x ^ k ∂(gaussianReal 0 v.toNNReal) =
      (Real.sqrt v) ^ k * ∫ x, x ^ k ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v.toNNReal := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v)
    simp only [mul_zero, mul_one] at h
    convert h using 2
    ext
    simp [Real.sq_sqrt hv.le, Real.coe_toNNReal v hv.le]
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul]

instance gaussProd_isProbabilityMeasure (k : ℕ) (v : ℝ) : IsProbabilityMeasure (gaussProd k v) := by
  unfold gaussProd
  infer_instance

lemma chebyshev_gaussProd {m : ℕ} {v : ℝ} (hv : 0 < v) {f : ℝ → ℝ}
    (hfm : Measurable f)
    (hf1 : Integrable f (gaussianReal 0 v.toNNReal))
    (hf2 : Integrable (fun x => f x ^ 2) (gaussianReal 0 v.toNNReal))
    {t : ℝ} (ht : 0 < t) :
    let μf := ∫ x, f x ∂(gaussianReal 0 v.toNNReal)
    let Vf := ∫ x, (f x - μf) ^ 2 ∂(gaussianReal 0 v.toNNReal)
    (gaussProd m v).real {x | t ≤ |∑ i : Fin m, f (x i) - (m : ℝ) * μf|} ≤
      (m : ℝ) * Vf / t ^ 2 := by
  intro μf Vf
  set P := gaussProd m v
  set g : ℝ → ℝ := fun y => f y - μf
  have hg_meas : Measurable g := hfm.sub measurable_const
  have hg_int : Integrable g (gaussianReal 0 v.toNNReal) := hf1.sub (integrable_const μf)
  have hg2_int : Integrable (fun y => g y ^ 2) (gaussianReal 0 v.toNNReal) := by
    have : (fun y => g y ^ 2) = fun y => f y ^ 2 - 2 * μf * f y + μf ^ 2 := by ext y; simp [g]; ring
    rw [this]
    exact (hf2.sub (hf1.const_mul _)).add (integrable_const _)
  have hg_zero : ∫ y, g y ∂(gaussianReal 0 v.toNNReal) = 0 := by
    simp [g, integral_sub hf1 (integrable_const μf), μf]
  have hcoord_mp : ∀ i : Fin m, MeasurePreserving (fun x : Fin m → ℝ => x i) P (gaussianReal 0 v.toNNReal) :=
    fun i => measurePreserving_eval (fun _ : Fin m => gaussianReal 0 v.toNNReal) i
  have hgi_int : ∀ i : Fin m, Integrable (fun x : Fin m → ℝ => g (x i)) P :=
    fun i => (hcoord_mp i).integrable_comp_of_integrable hg_int
  have hgi2_int : ∀ i : Fin m, Integrable (fun x : Fin m → ℝ => g (x i) ^ 2) P :=
    fun i => (hcoord_mp i).integrable_comp_of_integrable hg2_int
  have hindep : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) => g (x i)) P :=
    iIndepFun_pi (fun _ => hg_meas.aemeasurable)
  have hprod_int : ∀ i j : Fin m, Integrable (fun x : Fin m → ℝ => g (x i) * g (x j)) P := by
    intro i j
    by_cases hij : i = j
    · subst hij; simpa [sq] using hgi2_int i
    · exact (hindep.indepFun hij).integrable_mul (hgi_int i) (hgi_int j)
  have hsum2_int : Integrable (fun x : Fin m → ℝ => (∑ i : Fin m, g (x i)) ^ 2) P := by
    have hexp : (fun x : Fin m → ℝ => (∑ i : Fin m, g (x i)) ^ 2) =
        fun x => ∑ i : Fin m, ∑ j : Fin m, g (x i) * g (x j) := by
      ext x; rw [sq, Finset.sum_mul_sum]
    rw [hexp]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j
  have hsum2_val : ∫ x, (∑ i : Fin m, g (x i)) ^ 2 ∂P = (m : ℝ) * Vf := by
    have hexp : (fun x : Fin m → ℝ => (∑ i : Fin m, g (x i)) ^ 2) =
        fun x => ∑ i : Fin m, ∑ j : Fin m, g (x i) * g (x j) := by
      ext x; rw [sq, Finset.sum_mul_sum]
    rw [hexp, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j]
    have hinner : ∀ i : Fin m, ∫ x, ∑ j : Fin m, g (x i) * g (x j) ∂P = Vf := by
      intro i
      rw [integral_finsetSum _ fun j _ => hprod_int i j]
      rw [Finset.sum_eq_single i]
      · have hmp : ∫ x, g (x i) ^ 2 ∂P = ∫ y, g y ^ 2 ∂(gaussianReal 0 v.toNNReal) := by
          have h1 := integral_map (μ := P) (φ := fun x : Fin m → ℝ => x i)
            (measurable_pi_apply i).aemeasurable (hg_meas.pow_const 2).aestronglyMeasurable
          rw [(hcoord_mp i).map_eq] at h1
          exact h1.symm
        simpa [sq, Vf, g] using hmp
      · intro j _ hji
        have hind := hindep.indepFun hji.symm
        rw [hind.integral_fun_mul_eq_mul_integral (hgi_int i).aestronglyMeasurable (hgi_int j).aestronglyMeasurable]
        have hi0 : ∫ x, g (x i) ∂P = 0 := by
          have h1 := integral_map (μ := P) (φ := fun x : Fin m → ℝ => x i)
            (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable
          rw [(hcoord_mp i).map_eq] at h1
          rw [← h1, hg_zero]
        simp [hi0]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hinner]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun x => sq_nonneg (∑ i : Fin m, g (x i))) hsum2_int (t ^ 2)
  rw [hsum2_val] at hmarkov
  have hsub : {x : Fin m → ℝ | t ≤ |∑ i : Fin m, f (x i) - (m : ℝ) * μf|} ⊆
      {x : Fin m → ℝ | t ^ 2 ≤ (∑ i : Fin m, g (x i)) ^ 2} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have hsum : ∑ i : Fin m, g (x i) = ∑ i : Fin m, f (x i) - (m : ℝ) * μf := by
      simp [g, Finset.sum_sub_distrib]
    rw [hsum, ← sq_abs (∑ i : Fin m, f (x i) - (m : ℝ) * μf)]
    exact pow_le_pow_left₀ ht.le hx 2
  have hle : t ^ 2 * P.real {x | t ≤ |∑ i : Fin m, f (x i) - (m : ℝ) * μf|} ≤ (m : ℝ) * Vf :=
    le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) (sq_nonneg t)) hmarkov
  exact (le_div_iff₀' (sq_pos_of_pos ht)).mpr hle

/-! Module 3: Sharp lower bound on shell volume and Part 2 -/

lemma shell_neg (m₁ m₂ δ : ℝ) (n : ℕ) :
    (fun x : Fin n → ℝ => -x) ⁻¹' shell m₁ m₂ δ n = shell m₁ (-(m₂ + δ)) δ n := by
  ext x
  simp only [mem_preimage, shell, mem_setOf_eq, mem_Icc, Pi.neg_apply, even_two.neg_pow]
  have h3 : ∑ i : Fin n, (-x i) ^ 3 = -(∑ i : Fin n, x i ^ 3) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h3, neg_div]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

lemma volume_shell_neg (m₁ m₂ δ : ℝ) (n : ℕ) :
    volume (shell m₁ m₂ δ n) = volume (shell m₁ (-(m₂ + δ)) δ n) := by
  have hmp : MeasurePreserving (fun x : Fin n → ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← shell_neg, hmp.measure_preimage (measurableSet_shell m₁ m₂ δ n).nullMeasurableSet]

lemma gaussProd_neg_preserving (m : ℕ) (v : ℝ) :
    MeasurePreserving (fun x : Fin m → ℝ => -x) (gaussProd m v) (gaussProd m v) := by
  refine ⟨by fun_prop, ?_⟩
  unfold gaussProd
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin m → ℝ => -x) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun y : ℝ => -y) ⁻¹' s i) := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (by fun_prop) (hs i), gaussianReal_neg_map]

lemma log_one_sub_ge {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) :
    -α - 2 * α ^ 2 ≤ Real.log (1 - α) := by
  have hpos : 0 < 1 - α := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have h2 : (1 - α)⁻¹ - 1 ≤ α + 2 * α ^ 2 := by
    have heq : (1 - α)⁻¹ - 1 = α / (1 - α) := by field_simp [hpos.ne']; ring
    rw [heq, div_le_iff₀ hpos]
    nlinarith
  linarith

lemma log_ratio_lower_bound {n m : ℕ} {σ2 τ2 α a₀ η₂ t₀ : ℝ}
    (hσ2 : 0 < σ2) (hτ2_pos : 0 < τ2) (hτ2_ge : σ2 / 2 ≤ τ2)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hτ2_def : τ2 = σ2 * (1 - α))
    (hmn_eq : (m : ℝ) = (n : ℝ) - 1)
    (hτ2_eq : (n : ℝ) * τ2 = (n : ℝ) * σ2 - (t₀ + 1) ^ 2 - (η₂ / 2) * (n : ℝ) ^ (2 / 3 : ℝ))
    (hna : ((n : ℝ) / 2) * α = ((t₀ + 1) ^ 2 + (η₂ / 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))
    (hlog_m : Real.log (1 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2) -
        ((t₀ + 1) ^ 2 + (η₂ / 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) - (n : ℝ) * α ^ 2 -
        η₂ * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2) ≥
      -((a₀ ^ 2 + 2 * η₂) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))
    (hη₂ : 0 < η₂) (hn_pos : 0 < (n : ℝ)) :
    (2 * Real.pi * Real.exp 1 * σ2) ^ ((n : ℝ) / 2) *
      Real.exp (-((a₀ ^ 2 + 2 * η₂) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) ≤
    (1 / 4 : ℝ) * ((2 * Real.pi * τ2) ^ ((m : ℝ) / 2) *
      Real.exp (((n : ℝ) * σ2 - (t₀ + 1) ^ 2 - η₂ * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * τ2))) := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  have hlhs : Real.log ((2 * Real.pi * Real.exp 1 * σ2) ^ ((n : ℝ) / 2) *
      Real.exp (-((a₀ ^ 2 + 2 * η₂) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) =
      ((n : ℝ) / 2) * Real.log (2 * Real.pi * σ2) + (n : ℝ) / 2 -
      ((a₀ ^ 2 + 2 * η₂) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_exp]
    have hre : 2 * Real.pi * Real.exp 1 * σ2 = (2 * Real.pi * σ2) * Real.exp 1 := by ring
    rw [hre, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring
  have hrhs : Real.log ((1 / 4 : ℝ) * ((2 * Real.pi * τ2) ^ ((m : ℝ) / 2) *
      Real.exp (((n : ℝ) * σ2 - (t₀ + 1) ^ 2 - η₂ * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * τ2)))) =
      Real.log (1 / 4 : ℝ) + ((m : ℝ) / 2) * Real.log (2 * Real.pi * σ2) +
      ((m : ℝ) / 2) * Real.log (1 - α) +
      ((n : ℝ) * σ2 - (t₀ + 1) ^ 2 - η₂ * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * τ2) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_exp]
    have hre : 2 * Real.pi * τ2 = (2 * Real.pi * σ2) * (1 - α) := by rw [hτ2_def]; ring
    rw [hre, Real.log_mul (by positivity) (by linarith)]
    ring
  rw [hlhs, hrhs]
  have hlog1 : -((n : ℝ) / 2) * (α + 2 * α ^ 2) ≤ ((m : ℝ) / 2) * Real.log (1 - α) := by
    have h1 := log_one_sub_ge hα_nn hα_le
    have hlog_np : Real.log (1 - α) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hm_le_n : (m : ℝ) / 2 ≤ (n : ℝ) / 2 := by linarith
    calc -((n : ℝ) / 2) * (α + 2 * α ^ 2) = ((n : ℝ) / 2) * (-α - 2 * α ^ 2) := by ring
      _ ≤ ((n : ℝ) / 2) * Real.log (1 - α) := by gcongr
      _ ≤ ((m : ℝ) / 2) * Real.log (1 - α) := by nlinarith
  have hdiv_exp : ((n : ℝ) * σ2 - (t₀ + 1) ^ 2 - η₂ * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * τ2) - (n : ℝ) / 2 ≥
      -(η₂ * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) := by
    have hsub : ((n : ℝ) * σ2 - (t₀ + 1) ^ 2 - η₂ * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * τ2) - (n : ℝ) / 2 =
        -(η₂ / 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * τ2) := by
      field_simp [hτ2_pos.ne']
      linarith
    rw [hsub, neg_div, neg_div]
    have h2τ : σ2 ≤ 2 * τ2 := by linarith
    have hle : (η₂ / 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * τ2) ≤ (η₂ / 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / σ2 := by
      gcongr
    have heq : (η₂ / 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / σ2 = η₂ * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2) := by ring
    linarith
  have hmn : ((m : ℝ) / 2) * Real.log (2 * Real.pi * σ2) =
      ((n : ℝ) / 2) * Real.log (2 * Real.pi * σ2) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2) := by
    rw [hmn_eq]; ring
  rw [hmn]
  have hna2 : -((n : ℝ) / 2) * (α + 2 * α ^ 2) =
      -((t₀ + 1) ^ 2 + (η₂ / 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) - (n : ℝ) * α ^ 2 := by
    calc -((n : ℝ) / 2) * (α + 2 * α ^ 2)
        = -(((n : ℝ) / 2) * α) - (n : ℝ) * α ^ 2 := by ring
      _ = -(((t₀ + 1) ^ 2 + (η₂ / 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) - (n : ℝ) * α ^ 2 := by
          rw [hna]
      _ = _ := by ring
  have hlog1' : -((t₀ + 1) ^ 2 + (η₂ / 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) - (n : ℝ) * α ^ 2 ≤
      ((m : ℝ) / 2) * Real.log (1 - α) := by linarith
  have hneg1 : -((t₀ + 1) ^ 2 + (η₂ / 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) =
      -(((t₀ + 1) ^ 2 + (η₂ / 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := neg_div _ _
  have hneg2 : -(η₂ * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) =
      -(η₂ * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2)) := neg_div _ _
  have hneg3 : -((a₀ ^ 2 + 2 * η₂) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) =
      -(((a₀ ^ 2 + 2 * η₂) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := neg_div _ _
  linarith

lemma rpow_two_thirds_eq_sq {x : ℝ} (hx : 0 < x) :
    x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hx.le]; norm_num

lemma rpow_two_thirds_div {x : ℝ} (hx : 0 < x) :
    x ^ (2 / 3 : ℝ) / x = x ^ (-(1 / 3 : ℝ)) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx]; norm_num

lemma rpow_div_four_thirds {x : ℝ} (hx : 0 < x) :
    x / x ^ (4 / 3 : ℝ) = x ^ (-(1 / 3 : ℝ)) := by
  calc x / x ^ (4 / 3 : ℝ) = x ^ (1 : ℝ) / x ^ (4 / 3 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ ((1 : ℝ) - 4 / 3) := (Real.rpow_sub hx 1 (4 / 3)).symm
    _ = x ^ (-(1 / 3 : ℝ)) := by norm_num

lemma rpow_sq_factor (a₀ : ℝ) {n : ℝ} (hn : 0 < n) :
    (a₀ * n ^ (1 / 3 : ℝ) + 1) ^ 2 = (a₀ + n ^ (-(1 / 3 : ℝ))) ^ 2 * n ^ (2 / 3 : ℝ) := by
  rw [rpow_two_thirds_eq_sq hn, ← mul_pow]
  congr 1
  have h13 : n ^ (-(1 / 3 : ℝ)) * n ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hn]; norm_num
  calc a₀ * n ^ (1 / 3 : ℝ) + 1
      = a₀ * n ^ (1 / 3 : ℝ) + n ^ (-(1 / 3 : ℝ)) * n ^ (1 / 3 : ℝ) := by rw [h13]
    _ = (a₀ + n ^ (-(1 / 3 : ℝ))) * n ^ (1 / 3 : ℝ) := by ring

lemma eventually_log_err {σ2 a₀ η₂ : ℝ} (hσ2 : 0 < σ2) (hη₂ : 0 < η₂) :
    ∀ᶠ m : ℕ in atTop,
      let n : ℝ := ((m + 1 : ℕ) : ℝ)
      let t₀ := a₀ * n ^ (1 / 3 : ℝ)
      let α := ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (n * σ2)
      Real.log (1 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2) -
        ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (2 * σ2) - n * α ^ 2 -
        η₂ * n ^ (2 / 3 : ℝ) / (2 * σ2) ≥
      -((a₀ ^ 2 + 2 * η₂) * n ^ (2 / 3 : ℝ)) / (2 * σ2) := by
  have hn_top : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h_n23 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / 3)).comp hn_top
  have h_nm13 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 3)).comp hn_top
  have hdiv_tendsto : Tendsto (fun m : ℕ =>
      let n : ℝ := ((m + 1 : ℕ) : ℝ)
      let t₀ := a₀ * n ^ (1 / 3 : ℝ)
      let α := ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (n * σ2)
      (Real.log (1 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2)) / n ^ (2 / 3 : ℝ) -
      ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (2 * σ2 * n ^ (2 / 3 : ℝ)) -
      n * α ^ 2 / n ^ (2 / 3 : ℝ) - η₂ / (2 * σ2))
      atTop (nhds (0 - (a₀ ^ 2 + η₂ / 2) / (2 * σ2) - 0 - η₂ / (2 * σ2))) := by
    have hterm1 : Tendsto (fun m : ℕ =>
        (Real.log (1 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2)) /
          ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h_n23
    have hterm2 : Tendsto (fun m : ℕ =>
        let n : ℝ := ((m + 1 : ℕ) : ℝ)
        let t₀ := a₀ * n ^ (1 / 3 : ℝ)
        ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (2 * σ2 * n ^ (2 / 3 : ℝ)))
        atTop (nhds ((a₀ ^ 2 + η₂ / 2) / (2 * σ2))) := by
      have hrew : ∀ᶠ m : ℕ in atTop,
          let n : ℝ := ((m + 1 : ℕ) : ℝ)
          let t₀ := a₀ * n ^ (1 / 3 : ℝ)
          ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (2 * σ2 * n ^ (2 / 3 : ℝ)) =
          ((a₀ + n ^ (-(1 / 3 : ℝ))) ^ 2 + η₂ / 2) / (2 * σ2) := by
        filter_upwards [eventually_ge_atTop 1] with m _
        have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        set n : ℝ := ((m + 1 : ℕ) : ℝ)
        have h23ne : n ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
        dsimp only
        rw [rpow_sq_factor a₀ hn, ← add_mul]
        field_simp [h23ne, hσ2.ne']
      rw [tendsto_congr' hrew]
      have h : Tendsto (fun m : ℕ =>
          ((a₀ + ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 + η₂ / 2) / (2 * σ2))
          atTop (nhds (((a₀ + 0) ^ 2 + η₂ / 2) / (2 * σ2))) :=
        (((tendsto_const_nhds.add h_nm13).pow 2).add tendsto_const_nhds).div_const (2 * σ2)
      simpa using h
    have hterm3 : Tendsto (fun m : ℕ =>
        let n : ℝ := ((m + 1 : ℕ) : ℝ)
        let t₀ := a₀ * n ^ (1 / 3 : ℝ)
        let α := ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (n * σ2)
        n * α ^ 2 / n ^ (2 / 3 : ℝ)) atTop (nhds 0) := by
      have hrew : ∀ᶠ m : ℕ in atTop,
          let n : ℝ := ((m + 1 : ℕ) : ℝ)
          let t₀ := a₀ * n ^ (1 / 3 : ℝ)
          let α := ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (n * σ2)
          n * α ^ 2 / n ^ (2 / 3 : ℝ) =
          (2 * (((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (2 * σ2 * n ^ (2 / 3 : ℝ)))) ^ 2 *
            n ^ (-(1 / 3 : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with m _
        have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        set n : ℝ := ((m + 1 : ℕ) : ℝ)
        have h23ne : n ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
        dsimp only
        rw [← rpow_two_thirds_div hn]
        field_simp [hn.ne', hσ2.ne', h23ne]
      rw [tendsto_congr' hrew]
      have h := ((hterm2.const_mul 2).pow 2).mul h_nm13
      simpa using h
    exact ((hterm1.sub hterm2).sub hterm3).sub tendsto_const_nhds
  have hgt : -((a₀ ^ 2 + 2 * η₂) / (2 * σ2)) <
      0 - (a₀ ^ 2 + η₂ / 2) / (2 * σ2) - 0 - η₂ / (2 * σ2) := by
    have : (0 - (a₀ ^ 2 + η₂ / 2) / (2 * σ2) - 0 - η₂ / (2 * σ2)) -
        (-((a₀ ^ 2 + 2 * η₂) / (2 * σ2))) = η₂ / (4 * σ2) := by ring
    linarith [div_pos hη₂ (by positivity : (0 : ℝ) < 4 * σ2)]
  filter_upwards [hdiv_tendsto.eventually (lt_mem_nhds hgt), eventually_ge_atTop 1] with m hm _
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set n : ℝ := ((m + 1 : ℕ) : ℝ)
  have h23 : 0 < n ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn _
  have hmul := mul_le_mul_of_nonneg_right hm.le h23.le
  have h23ne := h23.ne'
  have hlhs : (-((a₀ ^ 2 + 2 * η₂) / (2 * σ2))) * n ^ (2 / 3 : ℝ) =
      -((a₀ ^ 2 + 2 * η₂) * n ^ (2 / 3 : ℝ)) / (2 * σ2) := by ring
  have hrhs : ((Real.log (1 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2)) / n ^ (2 / 3 : ℝ) -
      ((a₀ * n ^ (1 / 3 : ℝ) + 1) ^ 2 + η₂ / 2 * n ^ (2 / 3 : ℝ)) / (2 * σ2 * n ^ (2 / 3 : ℝ)) -
      n * (((a₀ * n ^ (1 / 3 : ℝ) + 1) ^ 2 + η₂ / 2 * n ^ (2 / 3 : ℝ)) / (n * σ2)) ^ 2 / n ^ (2 / 3 : ℝ) -
      η₂ / (2 * σ2)) * n ^ (2 / 3 : ℝ) =
      Real.log (1 / 4 : ℝ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi * σ2) -
      ((a₀ * n ^ (1 / 3 : ℝ) + 1) ^ 2 + η₂ / 2 * n ^ (2 / 3 : ℝ)) / (2 * σ2) -
      n * (((a₀ * n ^ (1 / 3 : ℝ) + 1) ^ 2 + η₂ / 2 * n ^ (2 / 3 : ℝ)) / (n * σ2)) ^ 2 -
      η₂ * n ^ (2 / 3 : ℝ) / (2 * σ2) := by
    field_simp [h23ne, hσ2.ne']
  linarith

lemma gaussProd_U_ge_quarter {m : ℕ} {σ2 τ2 a₀ η₂ c₃ t₀ : ℝ} (hτ2_pos : 0 < τ2)
    (hτ2_le : τ2 ≤ σ2) (hη₂ : 0 < η₂) (hc₃ : 0 < c₃)
    (hτ2_eq : ((m + 1 : ℕ) : ℝ) * τ2 =
      ((m + 1 : ℕ) : ℝ) * σ2 - (t₀ + 1) ^ 2 - (η₂ / 2) * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))
    (hτ2_small : τ2 ≤ (η₂ / 4) * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))
    (hcsq : ((m : ℝ) * (σ2 ^ 2 * ∫ x, x ^ 4 ∂(gaussianReal 0 1))) /
      ((η₂ / 4 * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 2) ≤ 1 / 4)
    (hccb : ((m : ℝ) * (σ2 ^ 3 * ∫ x, x ^ 6 ∂(gaussianReal 0 1))) /
      ((c₃ * ((m + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 / 4)
    (half : Bool) :
    let n : ℝ := ((m + 1 : ℕ) : ℝ)
    let U : Set (Fin m → ℝ) :=
      {y | (n * σ2 - (t₀ + 1) ^ 2 - η₂ * n ^ (2 / 3 : ℝ) ≤ ∑ i, y i ^ 2 ∧
            ∑ i, y i ^ 2 ≤ n * σ2 - (t₀ + 1) ^ 2) ∧
           (if half then 0 ≤ ∑ i, y i ^ 3 ∧ ∑ i, y i ^ 3 ≤ c₃ * n else |∑ i, y i ^ 3| ≤ c₃ * n)}
    (1 / 4 : ℝ) ≤ (gaussProd m τ2).real U := by
  intro n U
  have hn_pos : 0 < n := by positivity
  set C4 := ∫ x, x ^ 4 ∂(gaussianReal 0 1)
  set C6 := ∫ x, x ^ 6 ∂(gaussianReal 0 1)
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun x => by positivity
  have hC6_nn : 0 ≤ C6 := integral_nonneg fun x => by positivity
  set A : Set (Fin m → ℝ) :=
    {y | n * σ2 - (t₀ + 1) ^ 2 - η₂ * n ^ (2 / 3 : ℝ) ≤ ∑ i, y i ^ 2 ∧
         ∑ i, y i ^ 2 ≤ n * σ2 - (t₀ + 1) ^ 2}
  set B : Set (Fin m → ℝ) := {y | |∑ i, y i ^ 3| ≤ c₃ * n}
  have hAm : MeasurableSet A :=
    (measurableSet_le (f := fun _ : Fin m → ℝ => _) (g := fun y => ∑ i, y i ^ 2)
      measurable_const (by fun_prop)).inter
    (measurableSet_le (f := fun y : Fin m → ℝ => ∑ i, y i ^ 2) (g := fun _ => _)
      (by fun_prop) measurable_const)
  have hBm : MeasurableSet B :=
    measurableSet_le (f := fun y : Fin m → ℝ => |∑ i, y i ^ 3|) (g := fun _ => _)
      (by fun_prop) measurable_const
  have hUm : MeasurableSet U := by
    cases half
    · exact hAm.inter hBm
    · exact hAm.inter
        ((measurableSet_le (f := fun _ : Fin m → ℝ => (0 : ℝ)) (g := fun y => ∑ i, y i ^ 3)
          measurable_const (by fun_prop)).inter
        (measurableSet_le (f := fun y : Fin m → ℝ => ∑ i, y i ^ 3) (g := fun _ => _)
          (by fun_prop) measurable_const))
  set P := gaussProd m τ2
  have hPAc : P.real Aᶜ ≤ 1 / 4 := by
    have hsub : Aᶜ ⊆ {y : Fin m → ℝ | (η₂ / 4) * n ^ (2 / 3 : ℝ) ≤ |∑ i, y i ^ 2 - (m : ℝ) * τ2|} := by
      intro y hy
      simp only [mem_compl_iff, A, mem_ofPred_eq, not_and_or, not_le] at hy
      simp only [mem_ofPred_eq]
      have hmτ : (m : ℝ) * τ2 = n * τ2 - τ2 := by
        have : (m : ℝ) = n - 1 := by simp [n]
        rw [this]; ring
      rw [hmτ, hτ2_eq]
      rcases hy with hlow | hhigh
      · have : ∑ i, y i ^ 2 - (n * σ2 - (t₀ + 1) ^ 2 - η₂ / 2 * n ^ (2 / 3 : ℝ) - τ2) ≤
            -(η₂ / 4 * n ^ (2 / 3 : ℝ)) := by linarith
        linarith [neg_le_abs (∑ i, y i ^ 2 - (n * σ2 - (t₀ + 1) ^ 2 - η₂ / 2 * n ^ (2 / 3 : ℝ) - τ2))]
      · have : (η₂ / 4) * n ^ (2 / 3 : ℝ) ≤
            ∑ i, y i ^ 2 - (n * σ2 - (t₀ + 1) ^ 2 - η₂ / 2 * n ^ (2 / 3 : ℝ) - τ2) := by linarith
        linarith [le_abs_self (∑ i, y i ^ 2 - (n * σ2 - (t₀ + 1) ^ 2 - η₂ / 2 * n ^ (2 / 3 : ℝ) - τ2))]
    have hch := chebyshev_gaussProd (m := m) hτ2_pos (f := fun x => x ^ 2)
      (by fun_prop) (integrable_pow_gaussianReal 2 hτ2_pos)
      (by simpa [← pow_mul] using integrable_pow_gaussianReal 4 hτ2_pos)
      (by positivity : 0 < (η₂ / 4) * n ^ (2 / 3 : ℝ))
    simp only [integral_sq_gaussianReal hτ2_pos] at hch
    have hVf : ∫ x, (x ^ 2 - τ2) ^ 2 ∂(gaussianReal 0 τ2.toNNReal) ≤ σ2 ^ 2 * C4 := by
      have hint2c : Integrable (fun x : ℝ => (2 * τ2) * x ^ 2) (gaussianReal 0 τ2.toNNReal) :=
        (integrable_pow_gaussianReal 2 hτ2_pos).const_mul (2 * τ2)
      have hint_sub : Integrable (fun x : ℝ => x ^ 4 - (2 * τ2) * x ^ 2) (gaussianReal 0 τ2.toNNReal) :=
        (integrable_pow_gaussianReal 4 hτ2_pos).sub hint2c
      have hrew : ∫ x, (x ^ 2 - τ2) ^ 2 ∂(gaussianReal 0 τ2.toNNReal) =
          ∫ x, ((x ^ 4 - (2 * τ2) * x ^ 2) + τ2 ^ 2) ∂(gaussianReal 0 τ2.toNNReal) := by
        congr 1; ext x; ring
      rw [hrew, integral_add hint_sub (integrable_const _),
        integral_sub (integrable_pow_gaussianReal 4 hτ2_pos) hint2c,
        integral_const_mul, integral_sq_gaussianReal hτ2_pos, integral_const,
        probReal_univ, one_smul, integral_pow_gaussianReal_scale 4 hτ2_pos]
      have hsq4 : Real.sqrt τ2 ^ 4 = τ2 ^ 2 := by
        calc Real.sqrt τ2 ^ 4 = (Real.sqrt τ2 ^ 2) ^ 2 := by ring
          _ = τ2 ^ 2 := by rw [Real.sq_sqrt hτ2_pos.le]
      rw [hsq4]
      have : τ2 ^ 2 * C4 ≤ σ2 ^ 2 * C4 := by gcongr
      nlinarith [sq_nonneg τ2]
    calc P.real Aᶜ
        ≤ P.real {y | (η₂ / 4) * n ^ (2 / 3 : ℝ) ≤ |∑ i, y i ^ 2 - (m : ℝ) * τ2|} :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ (m : ℝ) * (∫ x, (x ^ 2 - τ2) ^ 2 ∂gaussianReal 0 τ2.toNNReal) /
            ((η₂ / 4 * n ^ (2 / 3 : ℝ)) ^ 2) := hch
      _ ≤ (m : ℝ) * (σ2 ^ 2 * C4) / ((η₂ / 4 * n ^ (2 / 3 : ℝ)) ^ 2) := by gcongr
      _ ≤ 1 / 4 := hcsq
  have hPBc : P.real Bᶜ ≤ 1 / 4 := by
    have hsub : Bᶜ ⊆ {y : Fin m → ℝ | c₃ * n ≤ |∑ i, y i ^ 3 - (m : ℝ) * 0|} := by
      intro y hy
      simp only [mem_compl_iff, B, mem_ofPred_eq, not_le] at hy
      simp only [mem_ofPred_eq, mul_zero, sub_zero]
      exact hy.le
    have hch := chebyshev_gaussProd (m := m) hτ2_pos (f := fun x => x ^ 3)
      (by fun_prop) (integrable_pow_gaussianReal 3 hτ2_pos)
      (by simpa [← pow_mul] using integrable_pow_gaussianReal 6 hτ2_pos)
      (by positivity : 0 < c₃ * n)
    simp only [integral_cube_gaussianReal hτ2_pos] at hch
    have hVf : ∫ x, (x ^ 3 - 0) ^ 2 ∂(gaussianReal 0 τ2.toNNReal) ≤ σ2 ^ 3 * C6 := by
      have hexp : (fun x : ℝ => (x ^ 3 - 0) ^ 2) = fun x => x ^ 6 := by ext x; ring
      rw [hexp, integral_pow_gaussianReal_scale 6 hτ2_pos]
      have hsq6 : Real.sqrt τ2 ^ 6 = τ2 ^ 3 := by
        calc Real.sqrt τ2 ^ 6 = (Real.sqrt τ2 ^ 2) ^ 3 := by ring
          _ = τ2 ^ 3 := by rw [Real.sq_sqrt hτ2_pos.le]
      rw [hsq6]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ2_pos.le hτ2_le 3) hC6_nn
    calc P.real Bᶜ
        ≤ P.real {y | c₃ * n ≤ |∑ i, y i ^ 3 - (m : ℝ) * 0|} :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ (m : ℝ) * (∫ x, (x ^ 3 - 0) ^ 2 ∂gaussianReal 0 τ2.toNNReal) / ((c₃ * n) ^ 2) := hch
      _ ≤ (m : ℝ) * (σ2 ^ 3 * C6) / ((c₃ * n) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVf (Nat.cast_nonneg m)) (by positivity)
      _ ≤ 1 / 4 := hccb
  have hPAB : (1 / 2 : ℝ) ≤ P.real (A ∩ B) := by
    have hcompl : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
    have hunion : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
      rw [hcompl]; exact measureReal_union_le Aᶜ Bᶜ
    have h1 : P.real (A ∩ B) + P.real (A ∩ B)ᶜ = 1 := by
      rw [← measureReal_union (disjoint_compl_right) (hAm.inter hBm).compl,
        Set.union_compl_self, probReal_univ]
    linarith
  cases half
  · have hUeq : U = A ∩ B := by ext y; simp [U, A, B]
    rw [hUeq]; linarith
  · have hcov : A ∩ B ⊆ U ∪ ((fun y : Fin m → ℝ => -y) ⁻¹' U) := by
      intro y ⟨hyA, hyB⟩
      simp only [B, mem_ofPred_eq, abs_le] at hyB
      rcases le_or_gt 0 (∑ i, y i ^ 3) with hpos | hneg
      · exact Or.inl ⟨hyA, hpos, hyB.2⟩
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · simp only [A, mem_ofPred_eq, Pi.neg_apply, even_two.neg_pow] at hyA ⊢
          exact hyA
        · have h3 : ∑ i : Fin m, (-y i) ^ 3 = -(∑ i, y i ^ 3) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          simp only [Pi.neg_apply, h3]; linarith
        · have h3 : ∑ i : Fin m, (-y i) ^ 3 = -(∑ i, y i ^ 3) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          simp only [Pi.neg_apply, h3]; linarith
    have hneg : P.real ((fun y : Fin m → ℝ => -y) ⁻¹' U) = P.real U := by
      rw [Measure.real, (gaussProd_neg_preserving m τ2).measure_preimage hUm.nullMeasurableSet]
      rfl
    have hle := (measureReal_mono hcov (measure_ne_top P _)).trans (measureReal_union_le U _)
    rw [hneg] at hle
    linarith

lemma volume_shell_lower_bound_core {m₁ m₂ δ a₀ η₂ c₃ : ℝ}
    (hm₁ : 0 < m₁) (hδ : 0 < δ) (ha₀ : 0 ≤ a₀) (hη₂ : 0 < η₂) (hc₃ : 0 < c₃)
    (half : Bool)
    (hinc : ∀ᶠ m : ℕ in atTop,
      ∀ (x₀ : ℝ) (y : Fin m → ℝ),
        x₀ ∈ Set.Icc (a₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) (a₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) + 1) →
        ((m + 1 : ℕ) : ℝ) * (m₁ + δ) - (a₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2 -
          η₂ * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ ∑ i, y i ^ 2 →
        ∑ i, y i ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * (m₁ + δ) - (a₀ * ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2 →
        (if half then 0 ≤ ∑ i, y i ^ 3 ∧ ∑ i, y i ^ 3 ≤ c₃ * ((m + 1 : ℕ) : ℝ)
          else |∑ i, y i ^ 3| ≤ c₃ * ((m + 1 : ℕ) : ℝ)) →
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (x₀, y) ∈
          shell m₁ m₂ δ (m + 1)) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 * Real.pi * Real.exp 1 * (m₁ + δ)) ^ ((n : ℝ) / 2) *
        Real.exp (-((a₀ ^ 2 + 2 * η₂) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * (m₁ + δ)))) ≤
      volume (shell m₁ m₂ δ n) := by
  set σ2 := m₁ + δ
  have hσ2 : 0 < σ2 := by positivity
  set C4 := ∫ x, x ^ 4 ∂(gaussianReal 0 1)
  set C6 := ∫ x, x ^ 6 ∂(gaussianReal 0 1)
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun x => by positivity
  have hC6_nn : 0 ≤ C6 := integral_nonneg fun x => by positivity
  -- Helper asymptotic facts on n = (m + 1 : ℕ)
  have hn_top : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h_n13 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 3)).comp hn_top
  have h_n23 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / 3)).comp hn_top
  have h_nm13 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 3)).comp hn_top
  -- α(m) = ((t₀ + 1)^2 + (η₂ / 2) * n^(2/3)) / (n * σ2) → 0
  have hα_tendsto : Tendsto (fun m : ℕ =>
      let n : ℝ := (m + 1 : ℕ)
      let t₀ := a₀ * n ^ (1 / 3 : ℝ)
      ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (n * σ2)) atTop (nhds 0) := by
    have hrew : ∀ᶠ m : ℕ in atTop,
        let n : ℝ := (m + 1 : ℕ)
        let t₀ := a₀ * n ^ (1 / 3 : ℝ)
        ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (n * σ2) =
        ((a₀ + n ^ (-(1 / 3 : ℝ))) ^ 2 + η₂ / 2) / σ2 * n ^ (-(1 / 3 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      set n : ℝ := ((m + 1 : ℕ) : ℝ)
      have hprod := rpow_two_thirds_div hn
      dsimp only
      rw [rpow_sq_factor a₀ hn, ← add_mul]
      calc ((a₀ + n ^ (-(1 / 3 : ℝ))) ^ 2 + η₂ / 2) * n ^ (2 / 3 : ℝ) / (n * σ2)
          = ((a₀ + n ^ (-(1 / 3 : ℝ))) ^ 2 + η₂ / 2) / σ2 * (n ^ (2 / 3 : ℝ) / n) := by ring
        _ = _ := by rw [hprod]
    rw [tendsto_congr' hrew]
    have hlim : Tendsto (fun m : ℕ =>
        let n : ℝ := (m + 1 : ℕ)
        ((a₀ + n ^ (-(1 / 3 : ℝ))) ^ 2 + η₂ / 2) / σ2 * n ^ (-(1 / 3 : ℝ)))
        atTop (nhds (((a₀ + 0) ^ 2 + η₂ / 2) / σ2 * 0)) := by
      refine Tendsto.mul ?_ h_nm13
      refine Tendsto.div_const ?_ σ2
      refine Tendsto.add ?_ tendsto_const_nhds
      exact (tendsto_const_nhds.add h_nm13).pow 2
    simpa using hlim
  have hlog_err := eventually_log_err (a₀ := a₀) hσ2 hη₂
  -- Chebyshev probabilities → 0
  have hcheb_sq : ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) * (σ2 ^ 2 * C4)) / ((η₂ / 4 * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 2) ≤ 1 / 4 := by
    have hlim : Tendsto (fun m : ℕ =>
        ((m : ℝ) * (σ2 ^ 2 * C4)) / ((η₂ / 4 * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 2))
        atTop (nhds 0) := by
      have hdom : ∀ᶠ m : ℕ in atTop,
          ((m : ℝ) * (σ2 ^ 2 * C4)) / ((η₂ / 4 * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 2) ≤
          (σ2 ^ 2 * C4 / (η₂ / 4) ^ 2) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with m _
        have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        set n : ℝ := ((m + 1 : ℕ) : ℝ)
        have hm_le : (m : ℝ) ≤ n := by simp [n]
        have h43 : (n ^ (2 / 3 : ℝ)) ^ 2 = n ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (n ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hn.le]; norm_num
        have hdiv := rpow_div_four_thirds hn
        rw [mul_pow, h43]
        calc (m : ℝ) * (σ2 ^ 2 * C4) / ((η₂ / 4) ^ 2 * n ^ (4 / 3 : ℝ))
            ≤ n * (σ2 ^ 2 * C4) / ((η₂ / 4) ^ 2 * n ^ (4 / 3 : ℝ)) := by gcongr
          _ = (σ2 ^ 2 * C4 / (η₂ / 4) ^ 2) * (n / n ^ (4 / 3 : ℝ)) := by ring
          _ = _ := by rw [hdiv]
      refine squeeze_zero' (Eventually.of_forall fun m => by positivity) hdom ?_
      simpa using h_nm13.const_mul (σ2 ^ 2 * C4 / (η₂ / 4) ^ 2)
    exact hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hcheb_cb : ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) * (σ2 ^ 3 * C6)) / ((c₃ * ((m + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 / 4 := by
    have hlim : Tendsto (fun m : ℕ =>
        ((m : ℝ) * (σ2 ^ 3 * C6)) / ((c₃ * ((m + 1 : ℕ) : ℝ)) ^ 2)) atTop (nhds 0) := by
      have hdom : ∀ᶠ m : ℕ in atTop,
          ((m : ℝ) * (σ2 ^ 3 * C6)) / ((c₃ * ((m + 1 : ℕ) : ℝ)) ^ 2) ≤
          (σ2 ^ 3 * C6 / c₃ ^ 2) / ((m + 1 : ℕ) : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with m _
        have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        set n : ℝ := ((m + 1 : ℕ) : ℝ)
        have hm_le : (m : ℝ) ≤ n := by simp [n]
        rw [mul_pow]
        calc (m : ℝ) * (σ2 ^ 3 * C6) / (c₃ ^ 2 * n ^ 2)
            ≤ n * (σ2 ^ 3 * C6) / (c₃ ^ 2 * n ^ 2) := by gcongr
          _ = (σ2 ^ 3 * C6 / c₃ ^ 2) / n := by field_simp [hn.ne', hc₃.ne']
      refine squeeze_zero' (Eventually.of_forall fun m => by positivity) hdom ?_
      exact tendsto_const_nhds.div_atTop hn_top
    exact hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  -- Combine all eventually conditions on m, then shift n = m + 1
  have hm_ev : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal ((2 * Real.pi * Real.exp 1 * σ2) ^ (((m + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-((a₀ ^ 2 + 2 * η₂) * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) ≤
      volume (shell m₁ m₂ δ (m + 1)) := by
    filter_upwards [hinc, hα_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h_n23.eventually (eventually_ge_atTop (σ2 / (η₂ / 4))),
      hlog_err, hcheb_sq, hcheb_cb, eventually_ge_atTop 1]
      with m hinc_m hα_le h_n23_ge hlog_m hcsq hccb hm1
    set n : ℝ := ((m + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n := by positivity
    set t₀ := a₀ * n ^ (1 / 3 : ℝ)
    set α := ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (n * σ2)
    have hα_nn : 0 ≤ α := by positivity
    set τ2 := σ2 * (1 - α)
    have hτ2_ge : σ2 / 2 ≤ τ2 := by nlinarith
    have hτ2_pos : 0 < τ2 := by linarith
    have hτ2_le : τ2 ≤ σ2 := by nlinarith
    have hτ2_eq : n * τ2 = n * σ2 - (t₀ + 1) ^ 2 - (η₂ / 2) * n ^ (2 / 3 : ℝ) := by
      simp only [τ2, α]; field_simp [hn_pos.ne', hσ2.ne']; ring
    have hτ2_small : τ2 ≤ (η₂ / 4) * n ^ (2 / 3 : ℝ) := by
      have h1 : σ2 / (η₂ / 4) ≤ n ^ (2 / 3 : ℝ) := by linarith
      have h2 : σ2 ≤ (η₂ / 4) * n ^ (2 / 3 : ℝ) := by
        rwa [div_le_iff₀ (by positivity : (0 : ℝ) < η₂ / 4), mul_comm] at h1
      linarith
    set U : Set (Fin m → ℝ) :=
      {y | (n * σ2 - (t₀ + 1) ^ 2 - η₂ * n ^ (2 / 3 : ℝ) ≤ ∑ i, y i ^ 2 ∧
            ∑ i, y i ^ 2 ≤ n * σ2 - (t₀ + 1) ^ 2) ∧
           (if half then 0 ≤ ∑ i, y i ^ 3 ∧ ∑ i, y i ^ 3 ≤ c₃ * n else |∑ i, y i ^ 3| ≤ c₃ * n)}
    have hAm : MeasurableSet {y : Fin m → ℝ | n * σ2 - (t₀ + 1) ^ 2 - η₂ * n ^ (2 / 3 : ℝ) ≤ ∑ i, y i ^ 2 ∧
        ∑ i, y i ^ 2 ≤ n * σ2 - (t₀ + 1) ^ 2} :=
      (measurableSet_le (f := fun _ : Fin m → ℝ => _) (g := fun y => ∑ i, y i ^ 2)
        measurable_const (by fun_prop)).inter
      (measurableSet_le (f := fun y : Fin m → ℝ => ∑ i, y i ^ 2) (g := fun _ => _)
        (by fun_prop) measurable_const)
    have hUm : MeasurableSet U := by
      cases half
      · exact hAm.inter (measurableSet_le (f := fun y : Fin m → ℝ => |∑ i, y i ^ 3|) (g := fun _ => _)
          (by fun_prop) measurable_const)
      · exact hAm.inter
          ((measurableSet_le (f := fun _ : Fin m → ℝ => (0 : ℝ)) (g := fun y => ∑ i, y i ^ 3)
            measurable_const (by fun_prop)).inter
          (measurableSet_le (f := fun y : Fin m → ℝ => ∑ i, y i ^ 3) (g := fun _ => _)
            (by fun_prop) measurable_const))
    set P := gaussProd m τ2
    have hPU : (1 / 4 : ℝ) ≤ P.real U :=
      gaussProd_U_ge_quarter (m := m) (a₀ := a₀) hτ2_pos hτ2_le hη₂ hc₃ hτ2_eq hτ2_small hcsq hccb half
    -- Volume lower bound via piFinSuccAbove and volume_ge_mul_gaussProd
    have hvol_shell : volume U ≤ volume (shell m₁ m₂ δ (m + 1)) := by
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hsub : e ⁻¹' (Set.Icc t₀ (t₀ + 1) ×ˢ U) ⊆ shell m₁ m₂ δ (m + 1) := by
        intro x hx
        have hmem : e x ∈ Set.Icc t₀ (t₀ + 1) ×ˢ U := hx
        have h1 : (e x).1 ∈ Set.Icc t₀ (t₀ + 1) := hmem.1
        have h2 : (e x).2 ∈ U := hmem.2
        have hres := hinc_m (e x).1 (e x).2 h1 h2.1.1 h2.1.2 (by
          cases half
          · exact h2.2
          · exact h2.2)
        have he : e.symm (e x) = x := e.symm_apply_apply x
        rwa [he] at hres
      calc volume U
          = volume (Set.Icc t₀ (t₀ + 1)) * volume U := by
            rw [Real.volume_Icc]; simp
        _ = (volume.prod volume) (Set.Icc t₀ (t₀ + 1) ×ˢ U) := (Measure.prod_prod _ _).symm
        _ = volume (e ⁻¹' (Set.Icc t₀ (t₀ + 1) ×ˢ U)) :=
            (hmp.measure_preimage (measurableSet_Icc.prod hUm).nullMeasurableSet).symm
        _ ≤ volume (shell m₁ m₂ δ (m + 1)) := measure_mono hsub
    have hvol_U := volume_ge_mul_gaussProd hτ2_pos hUm
      (L := n * σ2 - (t₀ + 1) ^ 2 - η₂ * n ^ (2 / 3 : ℝ)) (fun y hy => hy.1.1)
    have hPU_enn : ENNReal.ofReal (1 / 4 : ℝ) ≤ P U := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P U)]
      exact ENNReal.ofReal_le_ofReal hPU
    have hprod_ge : ENNReal.ofReal ((1 / 4 : ℝ) * ((2 * Real.pi * τ2) ^ ((m : ℝ) / 2) *
          Real.exp ((n * σ2 - (t₀ + 1) ^ 2 - η₂ * n ^ (2 / 3 : ℝ)) / (2 * τ2)))) ≤
        volume U := by
      rw [ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal (1 / 4 : ℝ)) _]
      exact (mul_le_mul' le_rfl hPU_enn).trans hvol_U
    refine le_trans ?_ (hprod_ge.trans hvol_shell)
    refine ENNReal.ofReal_le_ofReal ?_
    have hna : (n / 2) * α = ((t₀ + 1) ^ 2 + (η₂ / 2) * n ^ (2 / 3 : ℝ)) / (2 * σ2) := by
      simp only [α]; field_simp [hn_pos.ne', hσ2.ne']
    have hmn_eq : (m : ℝ) = n - 1 := by simp [n]
    exact log_ratio_lower_bound (n := m + 1) (m := m) hσ2 hτ2_pos hτ2_ge hα_nn hα_le rfl
      hmn_eq hτ2_eq hna hlog_m hη₂ hn_pos
  -- Shift from m to n = m + 1
  rw [eventually_atTop] at hm_ev ⊢
  obtain ⟨M, hM⟩ := hm_ev
  refine ⟨M + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hM m (by omega)

lemma volume_shell_lower_bound_pos {m₁ m₂ δ η : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 * Real.pi * Real.exp 1 * (m₁ + δ)) ^ ((n : ℝ) / 2) *
        Real.exp (-((m₂ ^ (2 / 3 : ℝ) + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * (m₁ + δ)))) ≤
      volume (shell m₁ m₂ δ n) := by
  -- Pick η₁ ∈ (0, δ / 2) with (m₂ + η₁)^(2/3) ≤ m₂^(2/3) + η / 2
  have hcont : ContinuousAt (fun x : ℝ => x ^ (2 / 3 : ℝ)) m₂ :=
    Real.continuousAt_rpow_const m₂ (2 / 3 : ℝ) (Or.inl hm₂.ne')
  have hev := (hcont.tendsto.eventually (gt_mem_nhds (by linarith : m₂ ^ (2 / 3 : ℝ) < m₂ ^ (2 / 3 : ℝ) + η / 2)))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  set η₁ := min (r / 2) (δ / 3)
  have hη₁_pos : 0 < η₁ := lt_min (half_pos hr) (by positivity)
  have hη₁_lt_r : η₁ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hη₁_le_δ : η₁ ≤ δ / 3 := min_le_right _ _
  have ha₀_sq_lt : (m₂ + η₁) ^ (2 / 3 : ℝ) < m₂ ^ (2 / 3 : ℝ) + η / 2 := by
    refine hball ?_
    rw [Real.dist_eq]
    have : m₂ + η₁ - m₂ = η₁ := by ring
    rw [this, abs_of_pos hη₁_pos]
    exact hη₁_lt_r
  set a₀ := (m₂ + η₁) ^ (1 / 3 : ℝ)
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos (by linarith) _
  have ha₀_sq : a₀ ^ 2 = (m₂ + η₁) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have ha₀_cb : a₀ ^ 3 = m₂ + η₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  set η₂ := η / 4
  have hη₂_pos : 0 < η₂ := by positivity
  have hcore := volume_shell_lower_bound_core (m₁ := m₁) (m₂ := m₂) (δ := δ)
    hm₁ hδ ha₀_pos.le hη₂_pos (by positivity : 0 < η₁ / 2) false ?_
  · filter_upwards [hcore] with n hn
    refine le_trans ?_ hn
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hle : a₀ ^ 2 + 2 * η₂ ≤ m₂ ^ (2 / 3 : ℝ) + η := by
      rw [ha₀_sq]; simp only [η₂]; linarith
    have hmul : (a₀ ^ 2 + 2 * η₂) * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        (m₂ ^ (2 / 3 : ℝ) + η) * (n : ℝ) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    exact div_le_div_of_nonneg_right (neg_le_neg hmul) (by positivity)
  · -- Prove inclusion for large m
    have hn_top : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h_nm13 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 3)).comp hn_top
    have h_n13 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 3)).comp hn_top
    have h_small2 : ∀ᶠ m : ℕ in atTop,
        let n : ℝ := ((m + 1 : ℕ) : ℝ)
        let t₀ := a₀ * n ^ (1 / 3 : ℝ)
        (t₀ + 1) ^ 2 + η₂ * n ^ (2 / 3 : ℝ) ≤ δ * n := by
      have hdiv : Tendsto (fun m : ℕ =>
          let n : ℝ := ((m + 1 : ℕ) : ℝ)
          let t₀ := a₀ * n ^ (1 / 3 : ℝ)
          ((t₀ + 1) ^ 2 + η₂ * n ^ (2 / 3 : ℝ)) / n) atTop (nhds 0) := by
        have hrew : ∀ᶠ m : ℕ in atTop,
            let n : ℝ := ((m + 1 : ℕ) : ℝ)
            let t₀ := a₀ * n ^ (1 / 3 : ℝ)
            ((t₀ + 1) ^ 2 + η₂ * n ^ (2 / 3 : ℝ)) / n =
            ((a₀ + n ^ (-(1 / 3 : ℝ))) ^ 2 + η₂) * n ^ (-(1 / 3 : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with m _
          have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          set n : ℝ := ((m + 1 : ℕ) : ℝ)
          have hprod := rpow_two_thirds_div hn
          dsimp only
          rw [rpow_sq_factor a₀ hn, ← add_mul, mul_div_assoc, hprod]
        rw [tendsto_congr' hrew]
        simpa using (((tendsto_const_nhds.add h_nm13).pow 2).add tendsto_const_nhds).mul h_nm13
      filter_upwards [hdiv.eventually (ge_mem_nhds hδ), eventually_ge_atTop 1] with m hm _
      have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact (div_le_iff₀ hn).mp hm
    have h_small3 : ∀ᶠ m : ℕ in atTop,
        let n : ℝ := ((m + 1 : ℕ) : ℝ)
        let t₀ := a₀ * n ^ (1 / 3 : ℝ)
        3 * t₀ ^ 2 + 3 * t₀ + 1 ≤ (η₁ / 2) * n := by
      have hdiv : Tendsto (fun m : ℕ =>
          let n : ℝ := ((m + 1 : ℕ) : ℝ)
          let t₀ := a₀ * n ^ (1 / 3 : ℝ)
          (3 * t₀ ^ 2 + 3 * t₀ + 1) / n) atTop (nhds 0) := by
        have hdom : ∀ᶠ m : ℕ in atTop,
            let n : ℝ := ((m + 1 : ℕ) : ℝ)
            let t₀ := a₀ * n ^ (1 / 3 : ℝ)
            (3 * t₀ ^ 2 + 3 * t₀ + 1) / n ≤ (3 * (a₀ + 1) ^ 2 + 1) * n ^ (-(1 / 3 : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with m _
          have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          set n : ℝ := ((m + 1 : ℕ) : ℝ)
          have hn1 : (1 : ℝ) ≤ n := by simp [n]
          have h13_ge : 1 ≤ n ^ (1 / 3 : ℝ) := Real.one_le_rpow hn1 (by positivity)
          have h23 := rpow_two_thirds_eq_sq hn
          have hprod := rpow_two_thirds_div hn
          have h23_ge : 1 ≤ n ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by positivity)
          have h13_le_23 : n ^ (1 / 3 : ℝ) ≤ n ^ (2 / 3 : ℝ) := by
            rw [h23]; nlinarith
          have hnum : 3 * (a₀ * n ^ (1 / 3 : ℝ)) ^ 2 + 3 * (a₀ * n ^ (1 / 3 : ℝ)) + 1 ≤
              (3 * (a₀ + 1) ^ 2 + 1) * n ^ (2 / 3 : ℝ) := by
            rw [mul_pow, ← h23]
            nlinarith [sq_nonneg a₀]
          calc (3 * (a₀ * n ^ (1 / 3 : ℝ)) ^ 2 + 3 * (a₀ * n ^ (1 / 3 : ℝ)) + 1) / n
              ≤ ((3 * (a₀ + 1) ^ 2 + 1) * n ^ (2 / 3 : ℝ)) / n := by gcongr
            _ = (3 * (a₀ + 1) ^ 2 + 1) * (n ^ (2 / 3 : ℝ) / n) := by ring
            _ = _ := by rw [hprod]
        refine squeeze_zero' (Eventually.of_forall fun m => by positivity) hdom ?_
        simpa using h_nm13.const_mul (3 * (a₀ + 1) ^ 2 + 1)
      filter_upwards [hdiv.eventually (ge_mem_nhds (by positivity : 0 < η₁ / 2)),
        eventually_ge_atTop 1] with m hm _
      have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact (div_le_iff₀ hn).mp hm
    filter_upwards [h_small2, h_small3, eventually_ge_atTop 1] with m hs2 hs3 _
    set n : ℝ := ((m + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n := by positivity
    set t₀ := a₀ * n ^ (1 / 3 : ℝ)
    intro x₀ y hx₀ hy2_lo hy2_hi hy3
    have hy3' : |∑ i : Fin m, y i ^ 3| ≤ η₁ / 2 * n := by simpa using hy3
    rw [abs_le] at hy3'
    simp only [shell, mem_ofPred_eq, mem_Icc]
    have hsum2 : ∑ i : Fin (m + 1),
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (x₀, y) i) ^ 2 =
        x₀ ^ 2 + ∑ i : Fin m, y i ^ 2 := by
      rw [Fin.sum_univ_succ]; simp
    have hsum3 : ∑ i : Fin (m + 1),
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (x₀, y) i) ^ 3 =
        x₀ ^ 3 + ∑ i : Fin m, y i ^ 3 := by
      rw [Fin.sum_univ_succ]; simp
    rw [hsum2, hsum3]
    have ht₀_nn : 0 ≤ t₀ := by positivity
    have hx₀_sq_le : x₀ ^ 2 ≤ (t₀ + 1) ^ 2 := by nlinarith [hx₀.1, hx₀.2]
    have ht₀_cb : t₀ ^ 3 = (m₂ + η₁) * n := by
      simp only [t₀, mul_pow, ha₀_cb]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hx₀_cb_lo : (m₂ + η₁) * n ≤ x₀ ^ 3 := by
      rw [← ht₀_cb]; exact pow_le_pow_left₀ ht₀_nn hx₀.1 3
    have hx₀_cb_hi : x₀ ^ 3 ≤ (m₂ + η₁) * n + (η₁ / 2) * n := by
      have h1 : x₀ ^ 3 ≤ (t₀ + 1) ^ 3 := pow_le_pow_left₀ (by linarith [hx₀.1]) hx₀.2 3
      have h2 : (t₀ + 1) ^ 3 = t₀ ^ 3 + (3 * t₀ ^ 2 + 3 * t₀ + 1) := by ring
      linarith
    constructor
    · constructor
      · rw [le_div_iff₀ hn_pos]; nlinarith [sq_nonneg x₀]
      · rw [div_le_iff₀ hn_pos]; nlinarith
    · constructor
      · rw [le_div_iff₀ hn_pos]; linarith [hx₀_cb_lo, hy3'.1]
      · rw [div_le_iff₀ hn_pos]
        have h2η : 2 * η₁ * n ≤ δ * n := mul_le_mul_of_nonneg_right (by linarith [hη₁_le_δ]) hn_pos.le
        linarith [hx₀_cb_hi, hy3'.2]

lemma volume_shell_lower_bound_zero {m₁ m₂ δ η : ℝ} (hm₁ : 0 < m₁) (hδ : 0 < δ) (hη : 0 < η)
    (hm₂_le : m₂ ≤ 0) (hm₂_ge : 0 ≤ m₂ + δ) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 * Real.pi * Real.exp 1 * (m₁ + δ)) ^ ((n : ℝ) / 2) *
        Real.exp (-(η * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * (m₁ + δ)))) ≤
      volume (shell m₁ m₂ δ n) := by
  -- Reduce by negation symmetry so 0 ≤ m₂ + δ / 2
  suffices hmain : ∀ m₂' : ℝ, m₂' ≤ 0 → 0 ≤ m₂' + δ / 2 →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((2 * Real.pi * Real.exp 1 * (m₁ + δ)) ^ ((n : ℝ) / 2) *
          Real.exp (-(η * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * (m₁ + δ)))) ≤
        volume (shell m₁ m₂' δ n) by
    rcases le_or_gt 0 (m₂ + δ / 2) with hhalf | hhalf
    · exact hmain m₂ hm₂_le hhalf
    · have h := hmain (-(m₂ + δ)) (by linarith) (by linarith)
      filter_upwards [h] with n hn
      rwa [volume_shell_neg m₁ m₂ δ n]
  intro m₂' hm₂'_le hm₂'_half
  have hcore := volume_shell_lower_bound_core (m₁ := m₁) (m₂ := m₂') (δ := δ)
    (a₀ := 0) (η₂ := η / 2) (c₃ := δ / 4) hm₁ hδ le_rfl (by positivity) (by positivity) true ?_
  · filter_upwards [hcore] with n hn
    convert hn using 2; ring
  · have hn_top : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h_nm13 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 3)).comp hn_top
    have h_small2 : ∀ᶠ m : ℕ in atTop,
        let n : ℝ := ((m + 1 : ℕ) : ℝ)
        1 + (η / 2) * n ^ (2 / 3 : ℝ) ≤ δ * n := by
      have hdiv : Tendsto (fun m : ℕ =>
          let n : ℝ := ((m + 1 : ℕ) : ℝ)
          (1 + (η / 2) * n ^ (2 / 3 : ℝ)) / n) atTop (nhds 0) := by
        have hdom : ∀ᶠ m : ℕ in atTop,
            let n : ℝ := ((m + 1 : ℕ) : ℝ)
            (1 + (η / 2) * n ^ (2 / 3 : ℝ)) / n ≤ (1 + η / 2) * n ^ (-(1 / 3 : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with m _
          have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          set n : ℝ := ((m + 1 : ℕ) : ℝ)
          have hn1 : (1 : ℝ) ≤ n := by simp [n]
          have h23_ge : 1 ≤ n ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by positivity)
          have hprod : n ^ (2 / 3 : ℝ) / n = n ^ (-(1 / 3 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn]; norm_num
          calc (1 + (η / 2) * n ^ (2 / 3 : ℝ)) / n
              ≤ ((1 + η / 2) * n ^ (2 / 3 : ℝ)) / n := by gcongr; linarith
            _ = (1 + η / 2) * (n ^ (2 / 3 : ℝ) / n) := by ring
            _ = _ := by rw [hprod]
        refine squeeze_zero' (Eventually.of_forall fun m => by positivity) hdom ?_
        simpa using h_nm13.const_mul (1 + η / 2)
      filter_upwards [hdiv.eventually (ge_mem_nhds hδ), eventually_ge_atTop 1] with m hm _
      have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact (div_le_iff₀ hn).mp hm
    filter_upwards [h_small2, hn_top.eventually (eventually_ge_atTop (4 / δ))] with m hs2 hbig
    set n : ℝ := ((m + 1 : ℕ) : ℝ)
    have hn_pos : 0 < n := by positivity
    intro x₀ y hx₀ hy2_lo hy2_hi hy3
    have hx₀' : x₀ ∈ Set.Icc (0 : ℝ) 1 := by simpa using hx₀
    have hy2_lo' : n * (m₁ + δ) - 1 - η / 2 * n ^ (2 / 3 : ℝ) ≤ ∑ i : Fin m, y i ^ 2 := by
      simpa using hy2_lo
    have hy2_hi' : ∑ i : Fin m, y i ^ 2 ≤ n * (m₁ + δ) - 1 := by simpa using hy2_hi
    have hy3' : 0 ≤ ∑ i : Fin m, y i ^ 3 ∧ ∑ i : Fin m, y i ^ 3 ≤ δ / 4 * n := by simpa using hy3
    simp only [shell, mem_ofPred_eq, mem_Icc]
    have hsum2 : ∑ i : Fin (m + 1),
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (x₀, y) i) ^ 2 =
        x₀ ^ 2 + ∑ i : Fin m, y i ^ 2 := by
      rw [Fin.sum_univ_succ]; simp
    have hsum3 : ∑ i : Fin (m + 1),
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (x₀, y) i) ^ 3 =
        x₀ ^ 3 + ∑ i : Fin m, y i ^ 3 := by
      rw [Fin.sum_univ_succ]; simp
    rw [hsum2, hsum3]
    have hx₀_sq : x₀ ^ 2 ≤ 1 := by nlinarith [hx₀'.1, hx₀'.2]
    have hx₀_cb0 : 0 ≤ x₀ ^ 3 := by positivity [hx₀'.1]
    have hx₀_cb1 : x₀ ^ 3 ≤ 1 := by nlinarith [hx₀'.1, hx₀'.2]
    have h1_le : (1 : ℝ) ≤ (δ / 4) * n := by
      have := (div_le_iff₀ hδ).mp hbig
      linarith
    constructor
    · constructor
      · rw [le_div_iff₀ hn_pos]; nlinarith [sq_nonneg x₀]
      · rw [div_le_iff₀ hn_pos]; linarith
    · constructor
      · rw [le_div_iff₀ hn_pos]; nlinarith [hy3'.1]
      · rw [div_le_iff₀ hn_pos]; nlinarith [hy3'.2]

lemma volume_shell_lower_bound {m₁ m₂ δ η : ℝ} (hm₁ : 0 < m₁) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((2 * Real.pi * Real.exp 1 * (m₁ + δ)) ^ ((n : ℝ) / 2) *
        Real.exp (-((|cbrtTarget m₂ δ| ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * (m₁ + δ)))) ≤
      volume (shell m₁ m₂ δ n) := by
  by_cases hpos : 0 < m₂
  · have hc : |cbrtTarget m₂ δ| ^ 2 = m₂ ^ (2 / 3 : ℝ) := by
      simp only [cbrtTarget, if_pos hpos, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
    rw [hc]
    exact volume_shell_lower_bound_pos hm₁ hpos hδ hη
  · by_cases hneg : m₂ + δ < 0
    · have hm₂' : 0 < -(m₂ + δ) := by linarith
      have hc : |cbrtTarget m₂ δ| ^ 2 = (-(m₂ + δ)) ^ (2 / 3 : ℝ) := by
        simp only [cbrtTarget, if_neg hpos, if_pos hneg, abs_neg,
          abs_of_pos (Real.rpow_pos_of_pos hm₂' _)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm₂'.le]; norm_num
      rw [hc]
      filter_upwards [volume_shell_lower_bound_pos hm₁ hm₂' hδ hη] with n hn
      rwa [volume_shell_neg m₁ m₂ δ n]
    · have hc : |cbrtTarget m₂ δ| ^ 2 = 0 := by
        simp [cbrtTarget, if_neg hpos, if_neg hneg]
      rw [hc, zero_add]
      exact volume_shell_lower_bound_zero hm₁ hδ hη (le_of_not_gt hpos) (le_of_not_gt hneg)

lemma volume_shell_le {m₁ m₂ δ : ℝ} (hm₁ : 0 < m₁) (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    {E : Set (Fin n → ℝ)} (hEm : MeasurableSet E) (hE : E ⊆ shell m₁ m₂ δ n) :
    volume E ≤ ENNReal.ofReal ((2 * Real.pi * Real.exp 1 * (m₁ + δ)) ^ ((n : ℝ) / 2)) *
      gaussProd n (m₁ + δ) E := by
  have hσ2 : 0 < m₁ + δ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbd : ∀ x ∈ E, ∑ i : Fin n, x i ^ 2 ≤ (n : ℝ) * (m₁ + δ) := by
    intro x hx
    have hmem := hE hx
    linarith [(div_le_iff₀ hn_pos).mp hmem.1.2]
  have h := volume_le_mul_gaussProd hσ2 hEm hbd
  refine h.trans_eq ?_
  congr 2
  have heq : (n : ℝ) * (m₁ + δ) / (2 * (m₁ + δ)) = (n : ℝ) / 2 := by field_simp [hσ2.ne']
  rw [heq, ← Real.exp_one_rpow ((n : ℝ) / 2), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1; ring

lemma part2 : ∀ m₁ m₂ δ : ℝ, 0 < m₁ → 0 < δ →
    ∀ᶠ n in atTop, 0 < volume (shell m₁ m₂ δ n) ∧ volume (shell m₁ m₂ δ n) < ⊤ := by
  intro m₁ m₂ δ hm₁ hδ
  filter_upwards [volume_shell_lower_bound (m₂ := m₂) hm₁ hδ zero_lt_one, eventually_ge_atTop 1]
    with n hlo hn
  have hσ2 : 0 < m₁ + δ := by linarith
  constructor
  · exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hlo
  · have hup := volume_shell_le hm₁ hδ hn (measurableSet_shell m₁ m₂ δ n) Subset.rfl
    have hgp : gaussProd n (m₁ + δ) (shell m₁ m₂ δ n) ≤ 1 := prob_le_one
    calc volume (shell m₁ m₂ δ n)
        ≤ ENNReal.ofReal ((2 * Real.pi * Real.exp 1 * (m₁ + δ)) ^ ((n : ℝ) / 2)) * 1 :=
          hup.trans (mul_le_mul' le_rfl hgp)
      _ < ⊤ := by rw [mul_one]; exact ENNReal.ofReal_lt_top

/-! Module 4: Part 3 (Asymptotic i.i.d. Gaussian marginals as n → ∞ and then δ → 0⁺) -/

def splitBlocks (k n : ℕ) :
    (Fin (n / k) × Fin k) ⊕ Fin (n - (n / k) * k) ≃ Fin n :=
  ((finProdFinEquiv).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by have := Nat.div_mul_le_self n k; omega)))

def blockOf (k n : ℕ) (r : Fin (n / k)) (x : Fin n → ℝ) : Fin k → ℝ :=
  fun i => x (splitBlocks k n (Sum.inl (r, i)))

lemma blockOf_zero_eq_projPrefix {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (x : Fin n → ℝ) :
    blockOf k n ⟨0, Nat.div_pos hn hk⟩ x = projPrefix k n x := by
  ext i
  simp only [blockOf, projPrefix, dif_pos (lt_of_lt_of_le i.2 hn)]
  refine congrArg x (Fin.ext ?_)
  simp [splitBlocks, finProdFinEquiv_apply_val]

def swapBlock (k n : ℕ) (hm : 0 < n / k) (r : Fin (n / k)) : Equiv.Perm (Fin n) :=
  (splitBlocks k n).symm.trans
    ((((Equiv.swap (⟨0, hm⟩ : Fin (n / k)) r).prodCongr (Equiv.refl (Fin k))).sumCongr
      (Equiv.refl (Fin (n - (n / k) * k)))).trans (splitBlocks k n))

lemma measurePreserving_uniformShell_perm {m₁ m₂ δ : ℝ} {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ)
      (uniformShell m₁ m₂ δ n) (uniformShell m₁ m₂ δ n) := by
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ
  have hvol : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ
  have hshell : e ⁻¹' shell m₁ m₂ δ n = shell m₁ m₂ δ n := by
    ext x
    simp only [mem_preimage, shell, mem_ofPred_eq, mem_Icc]
    have h2 : ∑ i : Fin n, (e x i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
      have : ∀ i, e x i = x (σ.symm i) := fun i => by simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      simp_rw [this]
      exact Equiv.sum_comp σ.symm (fun i => x i ^ 2)
    have h3 : ∑ i : Fin n, (e x i) ^ 3 = ∑ i : Fin n, (x i) ^ 3 := by
      have : ∀ i, e x i = x (σ.symm i) := fun i => by simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      simp_rw [this]
      exact Equiv.sum_comp σ.symm (fun i => x i ^ 3)
    rw [h2, h3]
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs]
  simp only [uniformShell, cond_apply (measurableSet_shell m₁ m₂ δ n)]
  congr 1
  have hpre : e ⁻¹' (shell m₁ m₂ δ n ∩ s) = shell m₁ m₂ δ n ∩ e ⁻¹' s := by
    rw [preimage_inter, hshell]
  rw [← hpre, hvol.measure_preimage ((measurableSet_shell m₁ m₂ δ n).inter hs).nullMeasurableSet]

lemma integral_blockOf_eq_projPrefix {m₁ m₂ δ : ℝ} {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    (g : (Fin k → ℝ) → ℝ) (hg : Measurable g) (r : Fin (n / k)) :
    ∫ x, g (blockOf k n r x) ∂(uniformShell m₁ m₂ δ n) =
      ∫ x, g (projPrefix k n x) ∂(uniformShell m₁ m₂ δ n) := by
  have hm : 0 < n / k := Nat.div_pos hn hk
  set σ := swapBlock k n hm r
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ
  have hmp := measurePreserving_uniformShell_perm (m₁ := m₁) (m₂ := m₂) (δ := δ) σ
  have hcomp : ∀ x : Fin n → ℝ, projPrefix k n (e x) = blockOf k n r x := by
    intro x
    rw [← blockOf_zero_eq_projPrefix hk hn (e x)]
    ext i
    simp only [blockOf]
    have he : e x (splitBlocks k n (Sum.inl (⟨0, hm⟩, i))) =
        x (σ.symm (splitBlocks k n (Sum.inl (⟨0, hm⟩, i)))) := by
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [he]
    congr 1
    simp [σ, swapBlock]
  have heq : (fun x => g (blockOf k n r x)) = (fun x => g (projPrefix k n (e x))) := by
    ext x; rw [hcomp x]
  rw [heq]
  have hmeas_p : Measurable (projPrefix k n) := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases hi : i.1 < n
    · simp only [projPrefix, dif_pos hi]; exact measurable_pi_apply _
    · simp only [projPrefix, dif_neg hi]; exact measurable_const
  have hmap := integral_map (μ := uniformShell m₁ m₂ δ n) (φ := e)
    e.measurable.aemeasurable (hg.comp hmeas_p).aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  exact hmap.symm

lemma measurePreserving_piCurry_prod (m k : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving
      (MeasurableEquiv.curry (Fin m) (Fin k) ℝ)
      (Measure.pi (fun _ : Fin m × Fin k => μ))
      (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin k => μ))) := by
  set e := MeasurableEquiv.curry (Fin m) (Fin k) ℝ
  have hsymm : MeasurePreserving e.symm
      (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin k => μ)))
      (Measure.pi (fun _ : Fin m × Fin k => μ)) := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht)]
    have hpre : e.symm ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun r : Fin m => Set.univ.pi (fun i : Fin k => t (r, i))) := by
      ext y; simp [e, MeasurableEquiv.curry]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type' (fun r i => μ (t (r, i)))).symm
  exact hsymm.symm e.symm

lemma hoeffding_blocks_gaussProd {k n : ℕ} {v C ε : ℝ} (hk : 1 ≤ k) (hn : k ≤ n)
    (hC : 0 < C) (hε : 0 < ε)
    {g : (Fin k → ℝ) → ℝ} (hg : Measurable g) (hg_bd : ∀ z, |g z| ≤ C) :
    let m := n / k
    let μg := ∫ z, g z ∂(gaussProd k v)
    (gaussProd n v).real {x | ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, (g (blockOf k n r x) - μg)|} ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 2 / (8 * C ^ 2)) := by
  intro m μg
  have hm_pos : 0 < m := Nat.div_pos hn hk
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set μ := gaussianReal 0 v.toNNReal
  set R := Measure.pi (fun _ : Fin m => gaussProd k v)
  -- Pushforward gaussProd n v to R × gaussProd (n - m * k) v
  set e1 := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (splitBlocks k n)).symm
  set e2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m × Fin k) ⊕ Fin (n - m * k) => ℝ)
  set e3 := (MeasurableEquiv.curry (Fin m) (Fin k) ℝ).prodCongr (MeasurableEquiv.refl (Fin (n - m * k) → ℝ))
  set Φ := (e1.trans e2).trans e3
  have hmp1 : MeasurePreserving e1 (gaussProd n v)
      (Measure.pi (fun _ : (Fin m × Fin k) ⊕ Fin (n - m * k) => μ)) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n => μ) (splitBlocks k n)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (splitBlocks k n))
  have hmp2 : MeasurePreserving e2
      (Measure.pi (fun _ : (Fin m × Fin k) ⊕ Fin (n - m * k) => μ))
      ((Measure.pi (fun _ : Fin m × Fin k => μ)).prod (Measure.pi (fun _ : Fin (n - m * k) => μ))) :=
    measurePreserving_sumPiEquivProdPi _
  have hmp3 : MeasurePreserving e3
      ((Measure.pi (fun _ : Fin m × Fin k => μ)).prod (Measure.pi (fun _ : Fin (n - m * k) => μ)))
      (R.prod (gaussProd (n - m * k) v)) :=
    (measurePreserving_piCurry_prod m k μ).prod (MeasurePreserving.id _)
  have hmpΦ : MeasurePreserving Φ (gaussProd n v) (R.prod (gaussProd (n - m * k) v)) :=
    (hmp3.comp hmp2).comp hmp1
  have hΦ_fst : ∀ (x : Fin n → ℝ) (r : Fin m), (Φ x).1 r = blockOf k n r x := fun _ _ => rfl
  set E_R : Set (Fin m → Fin k → ℝ) :=
    {y | (m : ℝ) * ε ≤ |∑ r : Fin m, (g (y r) - μg)|}
  have hE_Rm : MeasurableSet E_R := by
    refine measurableSet_le measurable_const ?_
    refine Measurable.abs (Finset.measurable_sum _ fun r _ => ?_)
    exact (hg.comp (measurable_pi_apply r)).sub measurable_const
  have hpre : {x : Fin n → ℝ | ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, (g (blockOf k n r x) - μg)|} =
      Φ ⁻¹' (E_R ×ˢ Set.univ) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, and_true, E_R, hΦ_fst]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_rpos), one_div, inv_mul_eq_div,
      le_div_iff₀ hm_rpos, mul_comm]
  have hmeas_eq : (gaussProd n v).real
      {x | ε ≤ |(1 / (m : ℝ)) * ∑ r : Fin m, (g (blockOf k n r x) - μg)|} = R.real E_R := by
    rw [hpre, Measure.real, hmpΦ.measure_preimage (hE_Rm.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one]; rfl
  rw [hmeas_eq]
  -- Apply HasSubgaussianMGF on R
  set Y : Fin m → (Fin m → Fin k → ℝ) → ℝ := fun r y => g (y r) - μg
  have hμg_bd : |μg| ≤ C := by
    calc |∫ z, g z ∂(gaussProd k v)|
        ≤ ∫ z, |g z| ∂(gaussProd k v) := abs_integral_le_integral_abs
      _ ≤ ∫ _, C ∂(gaussProd k v) := by
          refine integral_mono ?_ (integrable_const C) hg_bd
          exact (integrable_const C).mono' hg.abs.aestronglyMeasurable (ae_of_all _ fun z => by simpa using hg_bd z)
      _ = C := by simp
  have hY_bd : ∀ r y, Y r y ∈ Set.Icc (-(2 * C)) (2 * C) := by
    intro r y
    have h1 := abs_le.mp (hg_bd (y r))
    have h2 := abs_le.mp hμg_bd
    exact ⟨by linarith, by linarith⟩
  have hY_int0 : ∀ r : Fin m, MeasureTheory.integral R (Y r) = 0 := by
    intro r
    have hev : MeasurePreserving (Function.eval r) R (gaussProd k v) :=
      measurePreserving_eval (fun _ : Fin m => gaussProd k v) r
    have h1 : MeasureTheory.integral R (Y r) = ∫ z, (g z - μg) ∂(gaussProd k v) := by
      have hm := integral_map (μ := R) (φ := Function.eval r) (f := fun z : Fin k → ℝ => g z - μg)
        (measurable_pi_apply r).aemeasurable (hg.sub measurable_const).aestronglyMeasurable
      rw [hev.map_eq] at hm
      exact hm.symm
    rw [h1, integral_sub ((integrable_const C).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa using hg_bd z)) (integrable_const μg)]
    simp [μg]
  have hY_subG : ∀ r : Fin m, HasSubgaussianMGF (Y r) ((‖(2 * C) - (-(2 * C))‖₊ / 2) ^ 2) R := by
    intro r
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((hg.comp (measurable_pi_apply r)).sub measurable_const).aemeasurable
      (ae_of_all R (hY_bd r)) (hY_int0 r)
  have hY_indep : iIndepFun Y R :=
    iIndepFun_pi (fun _ => (hg.sub measurable_const).aemeasurable)
  set c0 : ℝ≥0 := (‖(2 * C) - (-(2 * C))‖₊ / 2) ^ 2
  have hc0_val : (c0 : ℝ) = 4 * C ^ 2 := by
    simp only [c0, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs]
    have : 2 * C - -(2 * C) = 4 * C := by ring
    rw [this, abs_of_pos (by positivity)]; ring
  have hsum_pos : HasSubgaussianMGF (fun y => ∑ r : Fin m, Y r y) (∑ _r : Fin m, c0) R :=
    HasSubgaussianMGF.sum_of_iIndepFun hY_indep (fun r _ => hY_subG r)
  have hsum_neg : HasSubgaussianMGF (fun y => -(∑ r : Fin m, Y r y)) (∑ _r : Fin m, c0) R :=
    hsum_pos.neg
  have htail_pos := hsum_pos.measure_ge_le (ε := (m : ℝ) * ε) (by positivity)
  have htail_neg := hsum_neg.measure_ge_le (ε := (m : ℝ) * ε) (by positivity)
  have hcov : E_R ⊆ {y | (m : ℝ) * ε ≤ ∑ r : Fin m, Y r y} ∪
      {y | (m : ℝ) * ε ≤ -(∑ r : Fin m, Y r y)} := by
    intro y hy
    simp only [E_R, mem_ofPred_eq, le_abs] at hy
    exact hy
  have hsum_c0 : ((∑ _r : Fin m, c0 : ℝ≥0) : ℝ) = (m : ℝ) * (4 * C ^ 2) := by
    simp [hc0_val]
  have hexp_eq : -((m : ℝ) * ε) ^ 2 / (2 * ((∑ _r : Fin m, c0 : ℝ≥0) : ℝ)) =
      -(m : ℝ) * ε ^ 2 / (8 * C ^ 2) := by
    rw [hsum_c0]; field_simp [hm_rpos.ne', hC.ne']; ring
  calc R.real E_R
      ≤ R.real ({y | (m : ℝ) * ε ≤ ∑ r : Fin m, Y r y} ∪
          {y | (m : ℝ) * ε ≤ -(∑ r : Fin m, Y r y)}) :=
        measureReal_mono hcov (measure_ne_top R _)
    _ ≤ R.real {y | (m : ℝ) * ε ≤ ∑ r : Fin m, Y r y} +
          R.real {y | (m : ℝ) * ε ≤ -(∑ r : Fin m, Y r y)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-((m : ℝ) * ε) ^ 2 / (2 * ((∑ _r : Fin m, c0 : ℝ≥0) : ℝ))) +
          Real.exp (-((m : ℝ) * ε) ^ 2 / (2 * ((∑ _r : Fin m, c0 : ℝ≥0) : ℝ))) :=
        add_le_add htail_pos htail_neg
    _ = 2 * Real.exp (-(m : ℝ) * ε ^ 2 / (8 * C ^ 2)) := by rw [hexp_eq]; ring

lemma uniformShell_le_of_gaussProd {m₁ m₂ δ η : ℝ} (hm₁ : 0 < m₁) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {E : Set (Fin n → ℝ)}, MeasurableSet E →
        (uniformShell m₁ m₂ δ n).real E ≤
          Real.exp (((|cbrtTarget m₂ δ| ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * (m₁ + δ))) *
            (gaussProd n (m₁ + δ)).real (shell m₁ m₂ δ n ∩ E) := by
  have hσ2 : 0 < m₁ + δ := by linarith
  filter_upwards [volume_shell_lower_bound (m₂ := m₂) hm₁ hδ hη, eventually_ge_atTop 1]
    with n hlo hn E hEm
  have hvol_pos : 0 < volume (shell m₁ m₂ δ n) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hlo
  have hvol_lt_top : volume (shell m₁ m₂ δ n) < ⊤ := by
    have hup := volume_shell_le hm₁ hδ hn (measurableSet_shell m₁ m₂ δ n) Subset.rfl
    have hgp : gaussProd n (m₁ + δ) (shell m₁ m₂ δ n) ≤ 1 := prob_le_one
    have hle : volume (shell m₁ m₂ δ n) ≤ ENNReal.ofReal ((2 * Real.pi * Real.exp 1 * (m₁ + δ)) ^ ((n : ℝ) / 2)) := by
      simpa using hup.trans (mul_le_mul' le_rfl hgp)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  set A := (2 * Real.pi * Real.exp 1 * (m₁ + δ)) ^ ((n : ℝ) / 2)
  set B := Real.exp (((|cbrtTarget m₂ δ| ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * (m₁ + δ)))
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hlo' : ENNReal.ofReal (A * B⁻¹) ≤ volume (shell m₁ m₂ δ n) := by
    convert hlo using 2
    simp only [B, ← Real.exp_neg]
    congr 1; ring
  have hup := volume_shell_le hm₁ hδ hn ((measurableSet_shell m₁ m₂ δ n).inter hEm) inter_subset_left
  have hcond : uniformShell m₁ m₂ δ n E =
      (volume (shell m₁ m₂ δ n))⁻¹ * volume (shell m₁ m₂ δ n ∩ E) :=
    cond_apply (measurableSet_shell m₁ m₂ δ n) volume E
  have hinv_le : (volume (shell m₁ m₂ δ n))⁻¹ ≤ (ENNReal.ofReal (A * B⁻¹))⁻¹ :=
    ENNReal.inv_le_inv.mpr hlo'
  have henn : uniformShell m₁ m₂ δ n E ≤
      ENNReal.ofReal B * gaussProd n (m₁ + δ) (shell m₁ m₂ δ n ∩ E) := by
    rw [hcond]
    calc (volume (shell m₁ m₂ δ n))⁻¹ * volume (shell m₁ m₂ δ n ∩ E)
        ≤ (ENNReal.ofReal (A * B⁻¹))⁻¹ *
            (ENNReal.ofReal A * gaussProd n (m₁ + δ) (shell m₁ m₂ δ n ∩ E)) :=
          mul_le_mul' hinv_le hup
      _ = ((ENNReal.ofReal (A * B⁻¹))⁻¹ * ENNReal.ofReal A) *
            gaussProd n (m₁ + δ) (shell m₁ m₂ δ n ∩ E) := by rw [mul_assoc]
      _ = ENNReal.ofReal B * gaussProd n (m₁ + δ) (shell m₁ m₂ δ n ∩ E) := by
          congr 1
          rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [hA_pos.ne', hB_pos.ne']
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_pos.le] at hreal
  exact hreal

lemma part3_n {m₁ m₂ δ : ℝ} (hm₁ : 0 < m₁) (hδ : 0 < δ) (k : ℕ)
    (g : (Fin k → ℝ) → ℝ) (hg : Measurable g) (hbd : ∃ C : ℝ, ∀ z, |g z| ≤ C) :
    Tendsto (fun n => ∫ x, g (projPrefix k n x) ∂(uniformShell m₁ m₂ δ n))
      atTop (nhds (∫ z, g z ∂(gaussProd k (m₁ + δ)))) := by
  obtain ⟨C₀, hC₀⟩ := hbd
  set C := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_bd : ∀ z, |g z| ≤ C := fun z => (hC₀ z).trans (le_max_left _ _)
  set σ2 := m₁ + δ
  have hσ2 : 0 < σ2 := by linarith
  set μg := ∫ z, g z ∂(gaussProd k σ2)
  have hμg_bd : |μg| ≤ C := by
    calc |∫ z, g z ∂(gaussProd k σ2)|
        ≤ ∫ z, |g z| ∂(gaussProd k σ2) := abs_integral_le_integral_abs
      _ ≤ ∫ _, C ∂(gaussProd k σ2) := by
          refine integral_mono ?_ (integrable_const C) hg_bd
          exact (integrable_const C).mono' hg.abs.aestronglyMeasurable
            (ae_of_all _ fun z => by simpa using hg_bd z)
      _ = C := by simp
  by_cases hk : k = 0
  · subst hk
    have hconst : ∀ z : Fin 0 → ℝ, g z = g (fun i => i.elim0) := by
      intro z; congr 1; ext i; exact i.elim0
    have hμg_eq : μg = g (fun i => i.elim0) := by
      simp [μg, hconst]
    rw [hμg_eq]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [part2 m₁ m₂ δ hm₁ hδ] with n ⟨hpos, hlt⟩
    haveI : IsProbabilityMeasure (uniformShell m₁ m₂ δ n) :=
      cond_isProbabilityMeasure_of_finite hpos.ne' hlt.ne
    simp [hconst]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ε' := ε / 2
    have hε' : 0 < ε' := half_pos hε
    -- Show exp (K * n^(2/3) - (n / k) * ε'^2 / (8 C^2)) → 0
    set K := (|cbrtTarget m₂ δ| ^ 2 + 1) / (2 * σ2)
    set c := ε' ^ 2 / (8 * C ^ 2)
    have hc : 0 < c := by positivity
    have hdecay : Tendsto (fun n : ℕ =>
        Real.exp (K * (n : ℝ) ^ (2 / 3 : ℝ)) * (2 * Real.exp (-((n / k : ℕ) : ℝ) * c)))
        atTop (nhds 0) := by
      have hdom : ∀ᶠ n : ℕ in atTop,
          Real.exp (K * (n : ℝ) ^ (2 / 3 : ℝ)) * (2 * Real.exp (-((n / k : ℕ) : ℝ) * c)) ≤
          2 * Real.exp (-(c / (4 * (k : ℝ))) * (n : ℝ)) := by
        have h_nm13 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
        have hK_small : ∀ᶠ n : ℕ in atTop,
            K * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (c / (4 * (k : ℝ))) * (n : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hKm : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) := by
            simpa using h_nm13.const_mul K
          filter_upwards [hKm.eventually (ge_mem_nhds (by positivity : 0 < c / (4 * (k : ℝ)))),
            eventually_ge_atTop 1] with n hn_sm hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have h1 : K * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) ≤ c / (4 * (k : ℝ)) := by
            rwa [rpow_two_thirds_div hn_pos]
          have h2 := mul_le_mul_of_nonneg_right h1 hn_pos.le
          have hne := hn_pos.ne'
          calc K * (n : ℝ) ^ (2 / 3 : ℝ) = K * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) * (n : ℝ) := by
                field_simp [hne]
            _ ≤ c / (4 * (k : ℝ)) * (n : ℝ) := h2
        filter_upwards [hK_small, eventually_ge_atTop (2 * k)] with n hKn hn2k
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiv_ge : (n : ℝ) / (2 * (k : ℝ)) ≤ ((n / k : ℕ) : ℝ) := by
          have h1 : n ≤ (n / k + 1) * k := by
            have := Nat.lt_div_mul_add (a := n) (b := k) (by omega)
            linarith
          have h2 : (n : ℝ) ≤ ((n / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by
            exact_mod_cast (by linarith : n ≤ (n / k) * k + k)
          have h3 : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2k
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        rw [mul_comm (Real.exp (K * (n : ℝ) ^ (2 / 3 : ℝ))) _, mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have h4 : -((n / k : ℕ) : ℝ) * c ≤ -(c / (2 * (k : ℝ))) * (n : ℝ) := by
          have : (n : ℝ) / (2 * (k : ℝ)) * c ≤ ((n / k : ℕ) : ℝ) * c :=
            mul_le_mul_of_nonneg_right hdiv_ge hc.le
          linarith [show (n : ℝ) / (2 * (k : ℝ)) * c = (c / (2 * (k : ℝ))) * (n : ℝ) by ring]
        have hcomb : (c / (4 * (k : ℝ))) * (n : ℝ) + -(c / (2 * (k : ℝ))) * (n : ℝ) =
            -(c / (4 * (k : ℝ))) * (n : ℝ) := by ring
        linarith
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) hdom ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlin : Tendsto (fun n : ℕ => -(c / (4 * (k : ℝ))) * (n : ℝ)) atTop atBot :=
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
          tendsto_natCast_atTop_atTop)
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
    have hev : ∀ᶠ n : ℕ in atTop,
        dist (∫ x, g (projPrefix k n x) ∂(uniformShell m₁ m₂ δ n)) μg < ε := by
      filter_upwards [part2 m₁ m₂ δ hm₁ hδ,
        uniformShell_le_of_gaussProd (m₂ := m₂) hm₁ hδ zero_lt_one,
        hdecay.eventually (gt_mem_nhds (by positivity : 0 < ε' / (2 * C))),
        eventually_ge_atTop k]
        with n ⟨hvol_pos, hvol_lt⟩ hule hdec hnk
      haveI : IsProbabilityMeasure (uniformShell m₁ m₂ δ n) :=
        cond_isProbabilityMeasure_of_finite hvol_pos.ne' hvol_lt.ne
      set P := uniformShell m₁ m₂ δ n
      set m := n / k
      have hm_pos : 0 < m := Nat.div_pos hnk hk1
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hmeas_b : ∀ r : Fin m, Measurable (blockOf k n r) := fun r =>
        measurable_pi_lambda _ fun i => measurable_pi_apply _
      have hint_b : ∀ r : Fin m, Integrable (fun x => g (blockOf k n r x) - μg) P := fun r =>
        (integrable_const (2 * C)).mono' ((hg.comp (hmeas_b r)).sub measurable_const).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs]
            have h1 := abs_le.mp (hg_bd (blockOf k n r x))
            have h2 := abs_le.mp hμg_bd
            rw [abs_le]; constructor <;> linarith)
      set F : (Fin n → ℝ) → ℝ := fun x => (1 / (m : ℝ)) * ∑ r : Fin m, (g (blockOf k n r x) - μg)
      have hF_meas : Measurable F :=
        measurable_const.mul (Finset.measurable_sum _ fun r _ => (hg.comp (hmeas_b r)).sub measurable_const)
      have hF_bd : ∀ x, |F x| ≤ 2 * C := by
        intro x
        simp only [F, abs_mul, abs_of_pos (one_div_pos.mpr hm_rpos)]
        calc (1 / (m : ℝ)) * |∑ r : Fin m, (g (blockOf k n r x) - μg)|
            ≤ (1 / (m : ℝ)) * ∑ r : Fin m, |g (blockOf k n r x) - μg| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (1 / (m : ℝ)) * ∑ _r : Fin m, (2 * C) := by
              gcongr with r
              have h1 := abs_le.mp (hg_bd (blockOf k n r x))
              have h2 := abs_le.mp hμg_bd
              rw [abs_le]; constructor <;> linarith
          _ = 2 * C := by simp [hm_rpos.ne']
      have hF_int : Integrable F P :=
        (integrable_const (2 * C)).mono' hF_meas.aestronglyMeasurable
          (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hF_bd x)
      have hF_eq : ∫ x, g (projPrefix k n x) ∂P - μg = ∫ x, F x ∂P := by
        have hsum : ∫ x, F x ∂P = (1 / (m : ℝ)) * ∑ r : Fin m, ∫ x, (g (blockOf k n r x) - μg) ∂P := by
          simp only [F, integral_const_mul]
          congr 1
          exact integral_finsetSum _ fun r _ => hint_b r
        have heach : ∀ r : Fin m, ∫ x, (g (blockOf k n r x) - μg) ∂P =
            ∫ x, g (projPrefix k n x) ∂P - μg := by
          intro r
          have hint_g : Integrable (fun x => g (blockOf k n r x)) P :=
            (integrable_const C).mono' (hg.comp (hmeas_b r)).aestronglyMeasurable
              (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hg_bd (blockOf k n r x))
          rw [integral_sub hint_g (integrable_const μg), integral_const, probReal_univ, one_smul,
            integral_blockOf_eq_projPrefix hk1 hnk g hg r]
        rw [hsum]
        simp_rw [heach]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_rpos.ne']
      set D : Set (Fin n → ℝ) := {x | ε' ≤ |F x|}
      have hDm : MeasurableSet D := measurableSet_le measurable_const hF_meas.abs
      have habs_le : |∫ x, F x ∂P| ≤ ε' + 2 * C * P.real D := by
        have h1 : |∫ x, F x ∂P| ≤ ∫ x, |F x| ∂P := abs_integral_le_integral_abs
        have h2 : ∫ x, |F x| ∂P ≤ ∫ x, (ε' + D.indicator (fun _ => 2 * C) x) ∂P := by
          refine integral_mono hF_int.abs ((integrable_const ε').add ((integrable_const (2 * C)).indicator hDm))
            fun x => ?_
          by_cases hx : x ∈ D
          · rw [Set.indicator_of_mem hx]; linarith [hF_bd x]
          · rw [Set.indicator_of_notMem hx, add_zero]
            simp only [D, mem_ofPred_eq, not_le] at hx
            exact hx.le
        have h3 : ∫ x, (ε' + D.indicator (fun _ => 2 * C) x) ∂P = ε' + 2 * C * P.real D := by
          rw [integral_add (integrable_const ε') ((integrable_const (2 * C)).indicator hDm),
            integral_const, probReal_univ, one_smul, integral_indicator hDm, setIntegral_const,
            smul_eq_mul, mul_comm]
        linarith
      have hPD : P.real D ≤ Real.exp (K * (n : ℝ) ^ (2 / 3 : ℝ)) * (2 * Real.exp (-(m : ℝ) * c)) := by
        have h1 := hule hDm
        have h2 : (gaussProd n σ2).real (shell m₁ m₂ δ n ∩ D) ≤ (gaussProd n σ2).real D :=
          measureReal_mono inter_subset_right (measure_ne_top _ _)
        have h3 := hoeffding_blocks_gaussProd (v := σ2) hk1 hnk hC_pos hε' hg hg_bd
        have h1' : P.real D ≤ Real.exp (K * (n : ℝ) ^ (2 / 3 : ℝ)) * (gaussProd n σ2).real (shell m₁ m₂ δ n ∩ D) := by
          have heq : ((|cbrtTarget m₂ δ| ^ 2 + 1) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) = K * (n : ℝ) ^ (2 / 3 : ℝ) := by
            simp only [K]; ring
          rwa [heq] at h1
        have h3' : (gaussProd n σ2).real D ≤ 2 * Real.exp (-(m : ℝ) * c) := by
          dsimp only at h3
          have heq : -(m : ℝ) * ε' ^ 2 / (8 * C ^ 2) = -(m : ℝ) * c := by simp only [c]; ring
          rwa [heq] at h3
        calc P.real D
            ≤ Real.exp (K * (n : ℝ) ^ (2 / 3 : ℝ)) * (gaussProd n σ2).real (shell m₁ m₂ δ n ∩ D) := h1'
          _ ≤ Real.exp (K * (n : ℝ) ^ (2 / 3 : ℝ)) * (gaussProd n σ2).real D := by gcongr
          _ ≤ Real.exp (K * (n : ℝ) ^ (2 / 3 : ℝ)) * (2 * Real.exp (-(m : ℝ) * c)) := by gcongr
      have h2C : 2 * C * P.real D < ε' := by
        have hmul : 2 * C * (Real.exp (K * (n : ℝ) ^ (2 / 3 : ℝ)) * (2 * Real.exp (-(m : ℝ) * c))) < ε' := by
          have := (lt_div_iff₀' (by positivity : 0 < 2 * C)).mp hdec
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hPD (by positivity : (0 : ℝ) ≤ 2 * C)]
      rw [Real.dist_eq, hF_eq]
      have hε2 : ε' + ε' = ε := by simp only [ε']; ring
      linarith [habs_le, h2C, hε2]
    exact eventually_atTop.mp hev

lemma part3_delta {m₁ : ℝ} (hm₁ : 0 < m₁) (k : ℕ)
    (g : (Fin k → ℝ) → ℝ) (hg : Measurable g) (hbd : ∃ C : ℝ, ∀ z, |g z| ≤ C) :
    Tendsto (fun d => ∫ z, g z ∂(gaussProd k (m₁ + d)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ z, g z ∂(gaussProd k m₁))) := by
  obtain ⟨C₀, hC₀⟩ := hbd
  set C := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_bd : ∀ z, |g z| ≤ C := fun z => (hC₀ z).trans (le_max_left _ _)
  set dens : ℝ → (Fin k → ℝ) → ℝ := fun v z =>
    (2 * Real.pi * v) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i, z i ^ 2) / (2 * v))
  have hint_eq : ∀ v : ℝ, 0 < v →
      ∫ z, g z ∂(gaussProd k v) = ∫ z, dens v z * g z ∂volume := by
    intro v hv
    have hm_w : Measurable (fun x : Fin k → ℝ => ENNReal.ofReal (dens v x)) := by
      simp only [dens]; fun_prop
    rw [gaussProd_eq_withDensity k hv,
      integral_withDensity_eq_integral_toReal_smul hm_w (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1; ext z
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ dens v z)]
  have hrew : ∀ᶠ d in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∫ z, g z ∂(gaussProd k (m₁ + d)) = ∫ z, dens (m₁ + d) z * g z ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    exact hint_eq (m₁ + d) (by linarith)
  rw [tendsto_congr' hrew, hint_eq m₁ hm₁]
  set bound : (Fin k → ℝ) → ℝ := fun z => C * (2 : ℝ) ^ ((k : ℝ) / 2) * dens (2 * m₁) z
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun z : Fin k → ℝ => (1 : ℝ)) (gaussProd k (2 * m₁)) := integrable_const 1
    have hm_w : Measurable (fun x : Fin k → ℝ => ENNReal.ofReal (dens (2 * m₁) x)) := by
      simp only [dens]; fun_prop
    rw [gaussProd_eq_withDensity k (by linarith),
      integrable_withDensity_iff hm_w (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    have hdens_int : Integrable (dens (2 * m₁)) volume := by
      refine h1.congr (ae_of_all _ fun z => ?_)
      simp only [one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ dens (2 * m₁) z)]
    exact hdens_int.const_mul (C * (2 : ℝ) ^ ((k : ℝ) / 2))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with d _
    exact ((by fun_prop : Measurable (dens (m₁ + d))).mul hg).aestronglyMeasurable
  · have hnhds : Set.Ioo (0 : ℝ) m₁ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hm₁)
    filter_upwards [hnhds] with d ⟨hd0, hdm⟩
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ dens (m₁ + d) z)]
    have hdens_le : dens (m₁ + d) z ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * dens (2 * m₁) z := by
      simp only [dens]
      have hpow : (2 * Real.pi * (m₁ + d)) ^ (-(k : ℝ) / 2) ≤
          (2 : ℝ) ^ ((k : ℝ) / 2) * (2 * Real.pi * (2 * m₁)) ^ (-(k : ℝ) / 2) := by
        have heq : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 * Real.pi * (2 * m₁)) ^ (-(k : ℝ) / 2) =
            (2 * Real.pi * m₁) ^ (-(k : ℝ) / 2) := by
          have h1 : 2 * Real.pi * (2 * m₁) = 2 * (2 * Real.pi * m₁) := by ring
          rw [h1, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
            ← Real.rpow_add zero_lt_two]
          have : (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 := by ring
          rw [this, Real.rpow_zero, one_mul]
        rw [heq]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hexp : Real.exp (-(∑ i, z i ^ 2) / (2 * (m₁ + d))) ≤
          Real.exp (-(∑ i, z i ^ 2) / (2 * (2 * m₁))) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div]
        refine neg_le_neg (div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _)
          (by linarith) (by linarith))
      calc (2 * Real.pi * (m₁ + d)) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i, z i ^ 2) / (2 * (m₁ + d)))
          ≤ ((2 : ℝ) ^ ((k : ℝ) / 2) * (2 * Real.pi * (2 * m₁)) ^ (-(k : ℝ) / 2)) *
              Real.exp (-(∑ i, z i ^ 2) / (2 * (2 * m₁))) :=
            mul_le_mul hpow hexp (by positivity) (by positivity)
        _ = _ := by ring
    calc dens (m₁ + d) z * |g z|
        ≤ ((2 : ℝ) ^ ((k : ℝ) / 2) * dens (2 * m₁) z) * C :=
          mul_le_mul hdens_le (hg_bd z) (abs_nonneg _) (by positivity)
      _ = bound z := by ring
  · refine ae_of_all _ fun z => ?_
    have hcont : ContinuousAt (fun d : ℝ => dens (m₁ + d) z * g z) 0 := by
      have h1 : ContinuousAt (fun d : ℝ => 2 * Real.pi * (m₁ + d)) 0 := by fun_prop
      have h2 : ContinuousAt (fun d : ℝ => (2 * Real.pi * (m₁ + d)) ^ (-(k : ℝ) / 2)) 0 :=
        h1.rpow_const (Or.inl (by positivity))
      have h3 : ContinuousAt (fun d : ℝ => Real.exp (-(∑ i, z i ^ 2) / (2 * (m₁ + d)))) 0 := by
        refine Real.continuous_exp.continuousAt.comp ?_
        exact continuousAt_const.div (by fun_prop) (by positivity)
      exact (h2.mul h3).mul continuousAt_const
    simpa [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! Module 5: Truncated Chernoff bound and Part 4 (One-outlier condensation) -/

lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound hu (n := 3) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  simp only [Nat.factorial, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one,
    div_one, zero_add] at hb
  have h1 := (abs_le.mp hb).2
  have h2 : |u| ^ 3 ≤ u ^ 2 := by
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith [abs_nonneg u, sq_nonneg |u|]
  nlinarith

lemma truncated_cubic_mgf_le {v M η L : ℝ} (hv : 0 < v) (hM : 0 < M)
    (hη0 : 0 < η) (hη1 : η < 1) (hL0 : 0 < L) (hLM : L ≤ M)
    (htL : ((1 - η) / (2 * v * M)) * L ^ 3 ≤ 1) :
    let t := (1 - η) / (2 * v * M)
    let P := gaussianReal 0 v.toNNReal
    ∫ x in Iic M, Real.exp (t * x ^ 3) ∂P ≤
      1 + t ^ 2 * (∫ x, x ^ 6 ∂P) +
        (M / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(η * L ^ 2) / (2 * v)) := by
  intro t P
  have ht_pos : 0 < t := by positivity
  -- Integrability on Iic M: bounded by exp (t * M^3)
  have hint_M : IntegrableOn (fun x => Real.exp (t * x ^ 3)) (Iic M) P := by
    refine (integrable_const (Real.exp (t * M ^ 3))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x (hx : x ≤ M)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht_pos.le)
    exact ((by decide : Odd 3).pow_le_pow).mpr hx
  have hsplit1 : Iic M = Iic L ∪ Ioc L M := (Iic_union_Ioc_eq_Iic hLM).symm
  have hsplit2 : Iic L = Iio (-L) ∪ Icc (-L) L := (Iio_union_Icc_eq_Iic (by linarith)).symm
  have hdisj1 : Disjoint (Iic L) (Ioc L M) := Iic_disjoint_Ioc le_rfl
  have hdisj2 : Disjoint (Iio (-L)) (Icc (-L) L) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_le.mpr (mem_Iio.mp hx1) hx2.1
  have hint_L : IntegrableOn (fun x => Real.exp (t * x ^ 3)) (Iic L) P :=
    hint_M.mono_set (Iic_subset_Iic.mpr hLM)
  have hint_S1 : IntegrableOn (fun x => Real.exp (t * x ^ 3)) (Iio (-L)) P :=
    hint_L.mono_set (fun x hx => le_trans (le_of_lt (mem_Iio.mp hx)) (by linarith))
  have hint_S2 : IntegrableOn (fun x => Real.exp (t * x ^ 3)) (Icc (-L) L) P :=
    hint_L.mono_set (fun x hx => hx.2)
  have hint_S3 : IntegrableOn (fun x => Real.exp (t * x ^ 3)) (Ioc L M) P :=
    hint_M.mono_set (fun x hx => hx.2)
  rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ioc hint_L hint_S3,
    hsplit2, setIntegral_union hdisj2 measurableSet_Icc hint_S1 hint_S2]
  -- Bound S1: exp (t * x^3) ≤ 1 on Iio (-L)
  have hS1 : ∫ x in Iio (-L), Real.exp (t * x ^ 3) ∂P ≤ P.real (Iio (-L)) := by
    calc ∫ x in Iio (-L), Real.exp (t * x ^ 3) ∂P
        ≤ ∫ _ in Iio (-L), (1 : ℝ) ∂P := by
          refine setIntegral_mono_on hint_S1 (integrable_const 1).integrableOn measurableSet_Iio ?_
          intro x hx
          rw [Real.exp_le_one_iff]
          have hx0 : x ≤ 0 := by linarith [mem_Iio.mp hx]
          have hx3 : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
          nlinarith
      _ = P.real (Iio (-L)) := by simp [setIntegral_const]
  -- Bound S2: exp (t * x^3) ≤ 1 + t * x^3 + t^2 * x^6 on Icc (-L) L
  have hS2_odd : ∫ x in Icc (-L) L, x ^ 3 ∂P = 0 := by
    have hmap : P.map (fun x : ℝ => -x) = P := gaussianReal_neg_map v.toNNReal
    have hpre : (fun x : ℝ => -x) ⁻¹' Icc (-L) L = Icc (-L) L := by
      ext x; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h1 : ∫ x in Icc (-L) L, x ^ 3 ∂P = ∫ x in Icc (-L) L, (-x) ^ 3 ∂P := by
      conv_lhs => rw [← hmap]
      rw [setIntegral_map measurableSet_Icc (by fun_prop) (by fun_prop), hpre]
    have h2 : ∫ x in Icc (-L) L, (-x) ^ 3 ∂P = -(∫ x in Icc (-L) L, x ^ 3 ∂P) := by
      rw [← integral_neg]; congr 1; ext x; ring
    linarith
  have hS2 : ∫ x in Icc (-L) L, Real.exp (t * x ^ 3) ∂P ≤
      P.real (Icc (-L) L) + t ^ 2 * ∫ x, x ^ 6 ∂P := by
    have hint1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-L) L) P := (integrable_const 1).integrableOn
    have hint3 : IntegrableOn (fun x : ℝ => t * x ^ 3) (Icc (-L) L) P :=
      ((integrable_pow_gaussianReal 3 hv).const_mul t).integrableOn
    have hint13 : IntegrableOn (fun x : ℝ => 1 + t * x ^ 3) (Icc (-L) L) P := hint1.add hint3
    have hint6 : IntegrableOn (fun x : ℝ => t ^ 2 * x ^ 6) (Icc (-L) L) P :=
      ((integrable_pow_gaussianReal 6 hv).const_mul (t ^ 2)).integrableOn
    calc ∫ x in Icc (-L) L, Real.exp (t * x ^ 3) ∂P
        ≤ ∫ x in Icc (-L) L, ((1 + t * x ^ 3) + t ^ 2 * x ^ 6) ∂P := by
          refine setIntegral_mono_on hint_S2 (hint13.add hint6) measurableSet_Icc ?_
          intro x hx
          have hax : |x| ≤ L := abs_le.mpr hx
          have hau : |t * x ^ 3| ≤ 1 := by
            rw [abs_mul, abs_of_pos ht_pos, abs_pow]
            exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hax 3) ht_pos.le) htL
          have h := exp_le_one_add_add_sq hau
          have hsq : (t * x ^ 3) ^ 2 = t ^ 2 * x ^ 6 := by ring
          linarith
      _ = P.real (Icc (-L) L) + t * (∫ x in Icc (-L) L, x ^ 3 ∂P) +
            t ^ 2 * (∫ x in Icc (-L) L, x ^ 6 ∂P) := by
          rw [integral_add hint13 hint6, integral_add hint1 hint3,
            setIntegral_const, smul_eq_mul, mul_one, integral_const_mul, integral_const_mul]
      _ = P.real (Icc (-L) L) + t ^ 2 * (∫ x in Icc (-L) L, x ^ 6 ∂P) := by
          rw [hS2_odd, mul_zero, add_zero]
      _ ≤ P.real (Icc (-L) L) + t ^ 2 * (∫ x, x ^ 6 ∂P) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t))
          exact setIntegral_le_integral (μ := P) (integrable_pow_gaussianReal 6 hv)
            (ae_of_all P fun x => by positivity)
  -- Bound S3: direct density integral on Ioc L M
  have hS3 : ∫ x in Ioc L M, Real.exp (t * x ^ 3) ∂P ≤
      (M / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(η * L ^ 2) / (2 * v)) := by
    have hv0 : v.toNNReal ≠ 0 := by
      intro h; have : (v.toNNReal : ℝ) = 0 := by simp [h]
      rw [Real.coe_toNNReal v hv.le] at this; linarith
    have hv_nn : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
    have hrew : ∫ x in Ioc L M, Real.exp (t * x ^ 3) ∂P =
        ∫ x in Ioc L M, gaussianPDFReal 0 v.toNNReal x * Real.exp (t * x ^ 3) ∂volume := by
      simp only [P, gaussianReal_of_var_ne_zero 0 hv0]
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 v.toNNReal)
        (ae_of_all _ fun _ => gaussianPDF_lt_top) _ measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      simp only [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    rw [hrew]
    set B := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(η * L ^ 2) / (2 * v))
    have hpt : ∀ x ∈ Ioc L M, gaussianPDFReal 0 v.toNNReal x * Real.exp (t * x ^ 3) ≤ B := by
      intro x ⟨hxL, hxM⟩
      have hx0 : 0 < x := lt_trans hL0 hxL
      rw [gaussianPDFReal, hv_nn]
      simp only [sub_zero]
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : t * x ^ 3 ≤ ((1 - η) / (2 * v)) * x ^ 2 := by
        simp only [t]
        have hx3 : x ^ 3 ≤ M * x ^ 2 := by nlinarith [sq_nonneg x]
        calc (1 - η) / (2 * v * M) * x ^ 3
            ≤ (1 - η) / (2 * v * M) * (M * x ^ 2) :=
              mul_le_mul_of_nonneg_left hx3 (by positivity)
          _ = (1 - η) / (2 * v) * x ^ 2 := by field_simp [hM.ne', hv.ne']
      have h2 : -x ^ 2 / (2 * v) + t * x ^ 3 ≤ -(η * x ^ 2) / (2 * v) := by
        have : -x ^ 2 / (2 * v) + (1 - η) / (2 * v) * x ^ 2 = -(η * x ^ 2) / (2 * v) := by ring
        linarith
      have h3 : -(η * x ^ 2) / (2 * v) ≤ -(η * L ^ 2) / (2 * v) := by
        rw [neg_div, neg_div]
        refine neg_le_neg (div_le_div_of_nonneg_right ?_ (by positivity))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hxL.le 2) hη0.le
      linarith
    have hint_lhs : IntegrableOn (fun x => gaussianPDFReal 0 v.toNNReal x * Real.exp (t * x ^ 3))
        (Ioc L M) volume := by
      have hvol_fin : volume (Ioc L M) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      refine (integrableOn_const (C := B) (hs := hvol_fin.ne)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)]
      exact hpt x hx
    calc ∫ x in Ioc L M, gaussianPDFReal 0 v.toNNReal x * Real.exp (t * x ^ 3) ∂volume
        ≤ ∫ _ in Ioc L M, B ∂volume :=
          setIntegral_mono_on hint_lhs
            (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc hpt
      _ = (M - L) * B := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
      _ ≤ M * B := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (M / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(η * L ^ 2) / (2 * v)) := by
          simp only [B]; ring
  have hP12 : P.real (Iio (-L)) + P.real (Icc (-L) L) ≤ 1 := by
    rw [← measureReal_union hdisj2 measurableSet_Icc, ← hsplit2]
    exact (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
  linarith

lemma truncated_cubic_tail_le {n : ℕ} {v M η L S : ℝ} (hv : 0 < v) (hM : 0 < M)
    (hη0 : 0 < η) (hη1 : η < 1) (hL0 : 0 < L) (hLM : L ≤ M)
    (htL : ((1 - η) / (2 * v * M)) * L ^ 3 ≤ 1) :
    let t := (1 - η) / (2 * v * M)
    let K := t ^ 2 * (∫ x, x ^ 6 ∂(gaussianReal 0 v.toNNReal)) +
        (M / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(η * L ^ 2) / (2 * v))
    (gaussProd n v).real {x : Fin n → ℝ | (∀ i, x i ≤ M) ∧ S ≤ ∑ i, x i ^ 3} ≤
      Real.exp (-t * S + (n : ℝ) * K) := by
  intro t K
  have ht_pos : 0 < t := by positivity
  set P := gaussianReal 0 v.toNNReal
  set Pn := gaussProd n v
  set E : Set (Fin n → ℝ) := {x | (∀ i, x i ≤ M) ∧ S ≤ ∑ i, x i ^ 3}
  set φ : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((Iic M).indicator (fun z => Real.exp (t * z ^ 3)) y)
  have hφ_meas : Measurable φ :=
    ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable (fun z : ℝ => Real.exp (t * z ^ 3))).indicator measurableSet_Iic)
  have hindep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => φ (x i)) Pn :=
    iIndepFun_pi (fun _ => hφ_meas.aemeasurable)
  have hprod_eq : (∫⁻ x, ∏ i : Fin n, φ (x i) ∂Pn) = (∫⁻ y, φ y ∂P) ^ n := by
    have hpe := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Pn)
      (Finset.univ : Finset (Fin n)) (fun (i : Fin n) (x : Fin n → ℝ) => φ (x i)) hindep
      (fun i => hφ_meas.comp (measurable_pi_apply i))
    rw [hpe]
    have heach : ∀ i : Fin n, ∫⁻ x, φ (x i) ∂Pn = ∫⁻ y, φ y ∂P := by
      intro i
      have hmp : MeasurePreserving (Function.eval i) Pn P :=
        measurePreserving_eval (fun _ : Fin n => P) i
      have hm := lintegral_map (μ := Pn) (f := φ) (g := Function.eval i) hφ_meas (measurable_pi_apply i)
      rw [hmp.map_eq] at hm
      exact hm.symm
    simp [heach]
  have h1d : ∫⁻ y, φ y ∂P ≤ ENNReal.ofReal (Real.exp K) := by
    have hint_M : IntegrableOn (fun y => Real.exp (t * y ^ 3)) (Iic M) P := by
      refine (integrable_const (Real.exp (t * M ^ 3))).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y (hy : y ≤ M)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht_pos.le)
      exact ((by decide : Odd 3).pow_le_pow).mpr hy
    have heq : ∫⁻ y, φ y ∂P = ENNReal.ofReal (∫ y in Iic M, Real.exp (t * y ^ 3) ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_M.integrable_indicator measurableSet_Iic)
        (ae_of_all P fun y => Set.indicator_nonneg (fun z _ => (Real.exp_pos _).le) y),
        integral_indicator measurableSet_Iic]
    rw [heq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmgf := truncated_cubic_mgf_le hv hM hη0 hη1 hL0 hLM htL
    have hexp := Real.add_one_le_exp K
    linarith
  have hEm : MeasurableSet E := by
    have hEq : E = (⋂ i : Fin n, {x : Fin n → ℝ | x i ≤ M}) ∩ {x | S ≤ ∑ i, x i ^ 3} := by
      ext x; simp [E]
    rw [hEq]
    exact (MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const).inter
      (measurableSet_le measurable_const (by fun_prop))
  have hmarkov : ENNReal.ofReal (Real.exp (t * S)) * Pn E ≤ ∫⁻ x, ∏ i : Fin n, φ (x i) ∂Pn := by
    calc ENNReal.ofReal (Real.exp (t * S)) * Pn E
        = ∫⁻ _ in E, ENNReal.ofReal (Real.exp (t * S)) ∂Pn := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in E, ∏ i : Fin n, φ (x i) ∂Pn := by
          refine setLIntegral_mono' hEm fun x hx => ?_
          have hind : ∀ i : Fin n, φ (x i) = ENNReal.ofReal (Real.exp (t * x i ^ 3)) := fun i => by
            have hmem : x i ∈ Iic M := hx.1 i
            simp only [φ, Set.indicator_of_mem hmem]
          simp_rw [hind]
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hx.2 ht_pos.le
      _ ≤ ∫⁻ x, ∏ i : Fin n, φ (x i) ∂Pn := setLIntegral_le_lintegral _ _
  have hbound_enn : ENNReal.ofReal (Real.exp (t * S)) * Pn E ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * K)) := by
    calc ENNReal.ofReal (Real.exp (t * S)) * Pn E
        ≤ (∫⁻ y, φ y ∂P) ^ n := by rw [← hprod_eq]; exact hmarkov
      _ ≤ (ENNReal.ofReal (Real.exp K)) ^ n := pow_le_pow_left' h1d n
      _ = ENNReal.ofReal ((Real.exp K) ^ n) := (ENNReal.ofReal_pow (Real.exp_pos _).le n).symm
      _ = ENNReal.ofReal (Real.exp ((n : ℝ) * K)) := by rw [← Real.exp_nat_mul]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  have hdiv : Pn.real E ≤ Real.exp ((n : ℝ) * K) / Real.exp (t * S) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr hreal
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]; congr 1; ring

lemma gaussian_abs_tail_le {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    (gaussianReal 0 v.toNNReal).real {x | t ≤ |x|} ≤ 2 * Real.exp (-t ^ 2 / (2 * v)) := by
  set P := gaussianReal 0 v.toNNReal
  have hcov : {x : ℝ | t ≤ |x|} ⊆ {x | t ≤ x} ∪ ((fun x : ℝ => -x) ⁻¹' {x | t ≤ x}) := by
    intro x hx
    simp only [mem_ofPred_eq, le_abs] at hx
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : P.real ((fun x : ℝ => -x) ⁻¹' {x | t ≤ x}) = P.real {x | t ≤ x} := by
    have hm := Measure.map_apply (μ := P) (f := fun x : ℝ => -x) (s := {x : ℝ | t ≤ x})
      measurable_neg (measurableSet_le measurable_const measurable_id)
    rw [gaussianReal_neg_map] at hm
    rw [Measure.real, Measure.real, hm]
  calc P.real {x | t ≤ |x|}
      ≤ P.real ({x | t ≤ x} ∪ ((fun x : ℝ => -x) ⁻¹' {x | t ≤ x})) :=
        measureReal_mono hcov (measure_ne_top P _)
    _ ≤ P.real {x | t ≤ x} + P.real ((fun x : ℝ => -x) ⁻¹' {x | t ≤ x}) :=
        measureReal_union_le _ _
    _ = 2 * P.real {x | t ≤ x} := by rw [hneg]; ring
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * v)) := by gcongr; exact gaussian_tail_le hv ht

lemma tendsto_poly_exp_neg_rpow (p : ℕ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p * Real.exp (-c * (n : ℝ) ^ α)) atTop (nhds 0) := by
  set m : ℕ := Nat.ceil (((p : ℝ) + 1) / α)
  have hm_ge : ((p : ℝ) + 1) / α ≤ (m : ℝ) := Nat.le_ceil _
  have hmα : (p : ℝ) + 1 ≤ (m : ℝ) * α := (div_le_iff₀ hα).mp hm_ge
  have hdom : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ p * Real.exp (-c * (n : ℝ) ^ α) ≤
        ((m.factorial : ℝ) / c ^ m) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_exp : (c * (n : ℝ) ^ α) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * (n : ℝ) ^ α) :=
      Real.pow_div_factorial_le_exp (c * (n : ℝ) ^ α) (by positivity) m
    have hexp_le : Real.exp (-c * (n : ℝ) ^ α) ≤ (m.factorial : ℝ) / (c * (n : ℝ) ^ α) ^ m := by
      have hpos_lhs : 0 < (c * (n : ℝ) ^ α) ^ m / (m.factorial : ℝ) := by positivity
      have h1 : Real.exp (-c * (n : ℝ) ^ α) = (Real.exp (c * (n : ℝ) ^ α))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h1]
      calc (Real.exp (c * (n : ℝ) ^ α))⁻¹
          ≤ ((c * (n : ℝ) ^ α) ^ m / (m.factorial : ℝ))⁻¹ := inv_anti₀ hpos_lhs hpow_exp
        _ = (m.factorial : ℝ) / (c * (n : ℝ) ^ α) ^ m := by rw [inv_div]
    have hrpow_ge : (n : ℝ) ^ ((p : ℝ) + 1) ≤ ((n : ℝ) ^ α) ^ m := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ α) m, ← Real.rpow_mul hn_pos.le, mul_comm α (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hmα
    have hnp1 : (n : ℝ) ^ ((p : ℝ) + 1) = (n : ℝ) ^ p * (n : ℝ) := by
      rw [Real.rpow_add hn_pos, Real.rpow_natCast, Real.rpow_one]
    calc (n : ℝ) ^ p * Real.exp (-c * (n : ℝ) ^ α)
        ≤ (n : ℝ) ^ p * ((m.factorial : ℝ) / (c * (n : ℝ) ^ α) ^ m) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((m.factorial : ℝ) / c ^ m) * ((n : ℝ) ^ p / ((n : ℝ) ^ α) ^ m) := by
          rw [mul_pow]; ring
      _ ≤ ((m.factorial : ℝ) / c ^ m) * ((n : ℝ) ^ p / ((n : ℝ) ^ p * (n : ℝ))) := by
          gcongr; rw [← hnp1]; exact hrpow_ge
      _ = ((m.factorial : ℝ) / c ^ m) / (n : ℝ) := by
          have hnp : (n : ℝ) ^ p ≠ 0 := by positivity
          field_simp [hnp, hn_pos.ne']
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) hdom ?_
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma measurableSet_outlierEvent (m₂ δ ε : ℝ) (n : ℕ) :
    MeasurableSet (outlierEvent m₂ δ ε n) := by
  unfold outlierEvent
  have heq : {x : Fin n → ℝ | ∃ i : Fin n,
      |x i / (n : ℝ) ^ (1 / 3 : ℝ) - cbrtTarget m₂ δ| ≤ ε ∧
      ∀ j : Fin n, j ≠ i → |x j / (n : ℝ) ^ (1 / 3 : ℝ)| ≤ ε} =
      ⋃ i : Fin n, ({x | |x i / (n : ℝ) ^ (1 / 3 : ℝ) - cbrtTarget m₂ δ| ≤ ε} ∩
        ⋂ j : Fin n, if j ≠ i then {x | |x j / (n : ℝ) ^ (1 / 3 : ℝ)| ≤ ε} else Set.univ) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    refine exists_congr fun i => and_congr_right fun _ => forall_congr' fun j => ?_
    by_cases hji : j ≠ i
    · simp [hji]
    · simp [hji]
  rw [heq]
  refine MeasurableSet.iUnion fun i => ?_
  refine (measurableSet_le (by fun_prop) measurable_const).inter ?_
  refine MeasurableSet.iInter fun j => ?_
  by_cases hji : j ≠ i
  · rw [if_pos hji]; exact measurableSet_le (by fun_prop) measurable_const
  · rw [if_neg hji]; exact MeasurableSet.univ

lemma tendsto_one_of_compl_real_zero {m₁ m₂ δ ε : ℝ} (hm₁ : 0 < m₁) (hδ : 0 < δ)
    (hcompl : Tendsto (fun n => (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n)ᶜ)
      atTop (nhds 0)) :
    Tendsto (fun n => uniformShell m₁ m₂ δ n (outlierEvent m₂ δ ε n)) atTop (nhds 1) := by
  have hreal : Tendsto (fun n => (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n))
      atTop (nhds 1) := by
    have hrew : ∀ᶠ n in atTop,
        (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n) =
        1 - (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n)ᶜ := by
      filter_upwards [part2 m₁ m₂ δ hm₁ hδ] with n ⟨hpos, hlt⟩
      haveI : IsProbabilityMeasure (uniformShell m₁ m₂ δ n) :=
        cond_isProbabilityMeasure_of_finite hpos.ne' hlt.ne
      have h1 : (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n) +
          (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n)ᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right (measurableSet_outlierEvent m₂ δ ε n).compl,
          Set.union_compl_self, probReal_univ]
      linarith
    rw [tendsto_congr' hrew]
    simpa using tendsto_const_nhds.sub hcompl
  have henn : Tendsto (fun n => ENNReal.ofReal ((uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n)))
      atTop (nhds (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  rw [ENNReal.ofReal_one] at henn
  refine henn.congr' ?_
  filter_upwards [part2 m₁ m₂ δ hm₁ hδ] with n ⟨hpos, hlt⟩
  haveI : IsProbabilityMeasure (uniformShell m₁ m₂ δ n) :=
    cond_isProbabilityMeasure_of_finite hpos.ne' hlt.ne
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

lemma part4_zero {m₁ m₂ δ ε : ℝ} (hm₁ : 0 < m₁) (hδ : 0 < δ) (hε : 0 < ε)
    (hm₂_le : m₂ ≤ 0) (hm₂_ge : 0 ≤ m₂ + δ) :
    Tendsto (fun n => uniformShell m₁ m₂ δ n (outlierEvent m₂ δ ε n)) atTop (nhds 1) := by
  refine tendsto_one_of_compl_real_zero hm₁ hδ ?_
  set σ2 := m₁ + δ
  have hσ2 : 0 < σ2 := by linarith
  have hct : cbrtTarget m₂ δ = 0 := by
    simp [cbrtTarget, if_neg (not_lt.mpr hm₂_le), if_neg (not_lt.mpr hm₂_ge)]
  set η := ε ^ 2 / 2
  have hη : 0 < η := by positivity
  have hdom : ∀ᶠ n : ℕ in atTop,
      (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n)ᶜ ≤
        2 * ((n : ℝ) ^ 1 * Real.exp (-(ε ^ 2 / (4 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ))) := by
    filter_upwards [uniformShell_le_of_gaussProd (m₂ := m₂) hm₁ hδ hη, eventually_ge_atTop 1]
      with n hule hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn13 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hsub : (outlierEvent m₂ δ ε n)ᶜ ⊆ ⋃ i : Fin n, {x : Fin n → ℝ | ε * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x i|} := by
      intro x hx
      by_contra hnot
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
      apply hx
      refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · rw [hct, sub_zero, abs_div, abs_of_pos hn13, div_le_iff₀ hn13]
        exact (hnot ⟨0, by omega⟩).le
      · intro j _
        rw [abs_div, abs_of_pos hn13, div_le_iff₀ hn13]
        exact (hnot j).le
    have hgp_le : (gaussProd n σ2).real (outlierEvent m₂ δ ε n)ᶜ ≤
        2 * (n : ℝ) * Real.exp (-(ε ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by
      have h1 := measureReal_mono hsub (measure_ne_top (gaussProd n σ2) _)
      have h2 : (gaussProd n σ2).real (⋃ i : Fin n, {x : Fin n → ℝ | ε * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x i|}) ≤
          ∑ i : Fin n, (gaussProd n σ2).real {x : Fin n → ℝ | ε * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x i|} :=
        measureReal_iUnion_fintype_le _
      have heach : ∀ i : Fin n,
          (gaussProd n σ2).real {x : Fin n → ℝ | ε * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x i|} ≤
            2 * Real.exp (-(ε ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by
        intro i
        have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 σ2.toNNReal) i
        have hmeq : (gaussProd n σ2).real {x : Fin n → ℝ | ε * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x i|} =
            (gaussianReal 0 σ2.toNNReal).real {y : ℝ | ε * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |y|} := by
          rw [Measure.real, Measure.real]
          congr 1
          exact (hmp.measure_preimage (measurableSet_le measurable_const measurable_abs).nullMeasurableSet)
        rw [hmeq]
        have htail := gaussian_abs_tail_le hσ2 (by positivity : 0 ≤ ε * (n : ℝ) ^ (1 / 3 : ℝ))
        refine htail.trans_eq ?_
        congr 2
        rw [mul_pow, ← rpow_two_thirds_eq_sq hn_pos]
      calc (gaussProd n σ2).real (outlierEvent m₂ δ ε n)ᶜ
          ≤ ∑ i : Fin n, (gaussProd n σ2).real {x : Fin n → ℝ | ε * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x i|} :=
            h1.trans h2
        _ ≤ ∑ _i : Fin n, (2 * Real.exp (-(ε ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) :=
            Finset.sum_le_sum fun i _ => heach i
        _ = 2 * (n : ℝ) * Real.exp (-(ε ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by simp; ring
    have hu := hule (measurableSet_outlierEvent m₂ δ ε n).compl
    rw [hct, abs_zero, zero_pow two_ne_zero, zero_add] at hu
    have hmon := measureReal_mono (μ := gaussProd n σ2) (inter_subset_right (s := shell m₁ m₂ δ n)
      (t := (outlierEvent m₂ δ ε n)ᶜ)) (measure_ne_top _ _)
    calc (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n)ᶜ
        ≤ Real.exp (η * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2)) *
            (gaussProd n σ2).real (outlierEvent m₂ δ ε n)ᶜ :=
          hu.trans (mul_le_mul_of_nonneg_left hmon (Real.exp_pos _).le)
      _ ≤ Real.exp (η * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2)) *
            (2 * (n : ℝ) * Real.exp (-(ε ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) := by gcongr
      _ = 2 * ((n : ℝ) ^ 1 * Real.exp (-(ε ^ 2 / (4 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ))) := by
          rw [pow_one]
          have : Real.exp (η * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2)) *
              Real.exp (-(ε ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) =
              Real.exp (-(ε ^ 2 / (4 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
            rw [← Real.exp_add]; congr 1; simp only [η]; ring
          calc Real.exp (η * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2)) *
                (2 * (n : ℝ) * Real.exp (-(ε ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)))
              = 2 * (n : ℝ) * (Real.exp (η * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2)) *
                  Real.exp (-(ε ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) := by ring
            _ = _ := by rw [this]; ring
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) hdom ?_
  simpa using (tendsto_poly_exp_neg_rpow 1 (by positivity : 0 < ε ^ 2 / (4 * σ2))
    (by positivity : (0 : ℝ) < 2 / 3)).const_mul 2

lemma bad1_tendsto {σ2 m₂ a ε' η₀ η gap1 : ℝ}
    (hσ2 : 0 < σ2) (ha_pos : 0 < a) (hε'_lt_a : ε' < a)
    (hη₀_pos : 0 < η₀) (hη₀_lt1 : η₀ < 1)
    (hgap1_def : gap1 = (1 - η₀) * m₂ / (a - ε') - a ^ 2)
    (hgap1_pos : 0 < gap1) (hη_le : η ≤ gap1 / 4) :
    Tendsto (fun n : ℕ =>
      Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
      (gaussProd n σ2).real {x : Fin n → ℝ | (∀ i, x i ≤ (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
        (n : ℝ) * m₂ ≤ ∑ i, x i ^ 3}) atTop (nhds 0) := by
  set C6v := ∫ x, x ^ 6 ∂(gaussianReal 0 σ2.toNNReal)
  have hC6v_nn : 0 ≤ C6v := integral_nonneg fun x => by positivity
  have hdom : ∀ᶠ n : ℕ in atTop,
      Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
      (gaussProd n σ2).real {x : Fin n → ℝ | (∀ i, x i ≤ (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
        (n : ℝ) * m₂ ≤ ∑ i, x i ^ 3} ≤
      Real.exp (-(gap1 / (4 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
    have h_nm112 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 12 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 12)).comp tendsto_natCast_atTop_atTop
    have h_nm14 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have h_nm13 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
    have h_n16_exp : Tendsto (fun n : ℕ =>
        (n : ℝ) ^ 2 * Real.exp (-(η₀ / (2 * σ2)) * (n : ℝ) ^ (1 / 6 : ℝ))) atTop (nhds 0) :=
      tendsto_poly_exp_neg_rpow 2 (by positivity) (by positivity)
    have h_LM : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (1 / 12 : ℝ) ≤ (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ) := by
      filter_upwards [h_nm14.eventually (ge_mem_nhds (sub_pos.mpr hε'_lt_a)), eventually_ge_atTop 1]
        with n hn_le hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (n : ℝ) ^ (1 / 12 : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right hn_le (by positivity)
    have h_tL3 : ∀ᶠ n : ℕ in atTop,
        ((1 - η₀) / (2 * σ2 * ((a - ε') * (n : ℝ) ^ (1 / 3 : ℝ)))) * ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 ≤ 1 := by
      have hlim : Tendsto (fun n : ℕ => ((1 - η₀) / (2 * σ2 * (a - ε'))) * (n : ℝ) ^ (-(1 / 12 : ℝ)))
          atTop (nhds 0) := by
        simpa using h_nm112.const_mul ((1 - η₀) / (2 * σ2 * (a - ε')))
      filter_upwards [hlim.eventually (ge_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hn_le hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL3 : ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 = (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 12 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]; norm_num
      have hdiv : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
        rw [← Real.rpow_sub hn_pos]; norm_num
      rw [hL3]
      have haε : a - ε' ≠ 0 := (sub_pos.mpr hε'_lt_a).ne'
      have h13ne : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      calc (1 - η₀) / (2 * σ2 * ((a - ε') * (n : ℝ) ^ (1 / 3 : ℝ))) * (n : ℝ) ^ (1 / 4 : ℝ)
          = (1 - η₀) / (2 * σ2 * (a - ε')) * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) := by
            field_simp [hσ2.ne', haε, h13ne]
        _ = (1 - η₀) / (2 * σ2 * (a - ε')) * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by rw [hdiv]
        _ ≤ 1 := hn_le
    set C_t2 := ((1 - η₀) / (2 * σ2 * (a - ε'))) ^ 2 * C6v
    have h_K1 : ∀ᶠ n : ℕ in atTop,
        C_t2 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (gap1 / (16 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hlim : Tendsto (fun n : ℕ => C_t2 * (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) := by
        simpa using h_nm13.const_mul C_t2
      filter_upwards [hlim.eventually (ge_mem_nhds (by positivity : 0 < gap1 / (16 * σ2))),
        eventually_ge_atTop 1] with n hn_le hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [h1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hn_le (by positivity)
    set C_exp := (a - ε') / Real.sqrt (2 * Real.pi * σ2)
    have h_K2 : ∀ᶠ n : ℕ in atTop,
        C_exp * ((n : ℝ) ^ 2 * Real.exp (-(η₀ / (2 * σ2)) * (n : ℝ) ^ (1 / 6 : ℝ))) ≤
          (gap1 / (16 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hlim : Tendsto (fun n : ℕ =>
          C_exp * ((n : ℝ) ^ 2 * Real.exp (-(η₀ / (2 * σ2)) * (n : ℝ) ^ (1 / 6 : ℝ)))) atTop (nhds 0) := by
        simpa using h_n16_exp.const_mul C_exp
      filter_upwards [hlim.eventually (ge_mem_nhds (by positivity : 0 < gap1 / (16 * σ2))),
        eventually_ge_atTop 1] with n hn_le hn1
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h23_ge : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1' (by positivity)
      calc C_exp * ((n : ℝ) ^ 2 * Real.exp (-(η₀ / (2 * σ2)) * (n : ℝ) ^ (1 / 6 : ℝ)))
          ≤ gap1 / (16 * σ2) := hn_le
        _ ≤ (gap1 / (16 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ) := by nlinarith [show 0 < gap1 / (16 * σ2) by positivity]
    filter_upwards [h_LM, h_tL3, h_K1, h_K2, eventually_ge_atTop 1] with n hLM htL3 hK1 hK2 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    set M := (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ)
    set L := (n : ℝ) ^ (1 / 12 : ℝ)
    have hM_pos : 0 < M := mul_pos (sub_pos.mpr hε'_lt_a) (Real.rpow_pos_of_pos hn_pos _)
    have hL_pos : 0 < L := Real.rpow_pos_of_pos hn_pos _
    have hch := truncated_cubic_tail_le (n := n) (S := (n : ℝ) * m₂) hσ2 hM_pos hη₀_pos hη₀_lt1
      hL_pos hLM htL3
    refine (mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htS : ((1 - η₀) / (2 * σ2 * M)) * ((n : ℝ) * m₂) =
        ((1 - η₀) * m₂ / (a - ε')) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2) := by
      have hdiv : (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
        calc (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) - 1 / 3) := (Real.rpow_sub hn_pos 1 (1 / 3)).symm
          _ = (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num
      simp only [M]
      have haε : a - ε' ≠ 0 := (sub_pos.mpr hε'_lt_a).ne'
      have h13ne : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      calc (1 - η₀) / (2 * σ2 * ((a - ε') * (n : ℝ) ^ (1 / 3 : ℝ))) * ((n : ℝ) * m₂)
          = ((1 - η₀) * m₂ / (a - ε')) * ((n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) / (2 * σ2) := by
            field_simp [hσ2.ne', haε, h13ne]
        _ = _ := by rw [hdiv]
    have hnt2 : (n : ℝ) * (((1 - η₀) / (2 * σ2 * M)) ^ 2 * C6v) = C_t2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hdiv : (n : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← rpow_two_thirds_eq_sq hn_pos]
        calc (n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) - 2 / 3) := (Real.rpow_sub hn_pos 1 (2 / 3)).symm
          _ = (n : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      simp only [M, C_t2]
      have haε : a - ε' ≠ 0 := (sub_pos.mpr hε'_lt_a).ne'
      have h13ne : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      calc (n : ℝ) * (((1 - η₀) / (2 * σ2 * ((a - ε') * (n : ℝ) ^ (1 / 3 : ℝ)))) ^ 2 * C6v)
          = ((1 - η₀) / (2 * σ2 * (a - ε'))) ^ 2 * C6v * ((n : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by
            field_simp [hσ2.ne', haε, h13ne]
        _ = _ := by rw [hdiv]
    have hL2 : L ^ 2 = (n : ℝ) ^ (1 / 6 : ℝ) := by
      simp only [L]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 12 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
    have hnM_le : (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h13_le : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      nlinarith
    have hn_exp_le : (n : ℝ) * ((M / Real.sqrt (2 * Real.pi * σ2)) * Real.exp (-(η₀ * L ^ 2) / (2 * σ2))) ≤
        C_exp * ((n : ℝ) ^ 2 * Real.exp (-(η₀ / (2 * σ2)) * (n : ℝ) ^ (1 / 6 : ℝ))) := by
      rw [hL2]
      have heq_exp : -(η₀ * (n : ℝ) ^ (1 / 6 : ℝ)) / (2 * σ2) = -(η₀ / (2 * σ2)) * (n : ℝ) ^ (1 / 6 : ℝ) := by ring
      rw [heq_exp]
      have hrew : (n : ℝ) * ((M / Real.sqrt (2 * Real.pi * σ2)) * Real.exp (-(η₀ / (2 * σ2)) * (n : ℝ) ^ (1 / 6 : ℝ))) =
          C_exp * (((n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-(η₀ / (2 * σ2)) * (n : ℝ) ^ (1 / 6 : ℝ))) := by
        simp only [M, C_exp]; ring
      rw [hrew]
      gcongr
    have hdiff : ((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) -
        ((1 - η₀) * m₂ / (a - ε')) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2) ≤
        -(3 * gap1 / (8 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : (a ^ 2 + η) - (1 - η₀) * m₂ / (a - ε') = η - gap1 := by rw [hgap1_def]; ring
      have h2 : η - gap1 ≤ -(3 * gap1 / 4) := by linarith
      have h3 : ((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) -
          ((1 - η₀) * m₂ / (a - ε')) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2) =
          (η - gap1) / (2 * σ2) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← h1]; ring
      rw [h3]
      have h4 : (η - gap1) / (2 * σ2) ≤ -(3 * gap1 / (8 * σ2)) := by
        have : -(3 * gap1 / (8 * σ2)) = (-(3 * gap1 / 4)) / (2 * σ2) := by ring
        rw [this]; exact div_le_div_of_nonneg_right h2 (by positivity)
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have hneg_tS : -((1 - η₀) / (2 * σ2 * M)) * ((n : ℝ) * m₂) =
        -(((1 - η₀) * m₂ / (a - ε')) * (n : ℝ) ^ (2 / 3 : ℝ) / (2 * σ2)) := by
      rw [neg_mul, htS]
    rw [hneg_tS, mul_add]
    have hnt2' : (n : ℝ) * (((1 - η₀) / (2 * σ2 * M)) ^ 2 * C6v) ≤ (gap1 / (16 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [hnt2]; exact hK1
    have hcomb : -(3 * gap1 / (8 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ) +
        (gap1 / (16 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ) +
        (gap1 / (16 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ) =
        -(gap1 / (4 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ) := by ring
    linarith [hdiff, hnt2', hn_exp_le, hK2, hcomb]
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) hdom ?_
  simpa using tendsto_poly_exp_neg_rpow 0 (by positivity : 0 < gap1 / (4 * σ2))
    (by positivity : (0 : ℝ) < 2 / 3)

lemma part4_pos {m₁ m₂ δ ε : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hδ : 0 < δ) (hε : 0 < ε) :
    Tendsto (fun n => uniformShell m₁ m₂ δ n (outlierEvent m₂ δ ε n)) atTop (nhds 1) := by
  set σ2 := m₁ + δ
  have hσ2 : 0 < σ2 := by linarith
  set a := m₂ ^ (1 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hm₂ _
  have ha_cb : a ^ 3 = m₂ := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul hm₂.le]; norm_num
  have hct : cbrtTarget m₂ δ = a := by simp [cbrtTarget, if_pos hm₂, a]
  set ε₁ := min ε (a / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε (half_pos ha_pos)
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hε₁_lt_a : ε₁ < a := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha_pos)
  set ε' := min ε₁ (ε₁ ^ 2 / (4 * a))
  have hε'_pos : 0 < ε' := lt_min hε₁_pos (by positivity)
  have hε'_le : ε' ≤ ε₁ := min_le_left _ _
  have hε'_lt_a : ε' < a := lt_of_le_of_lt hε'_le hε₁_lt_a
  have hε'_bd : 2 * a * ε' ≤ ε₁ ^ 2 / 2 := by
    have h1 : ε' ≤ ε₁ ^ 2 / (4 * a) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * a)
    have heq : 2 * a * (ε₁ ^ 2 / (4 * a)) = ε₁ ^ 2 / 2 := by field_simp [ha_pos.ne']; ring
    linarith
  set η₀ := ε' / (2 * a)
  have hη₀_pos : 0 < η₀ := by positivity
  have hη₀_lt1 : η₀ < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hgap1_pos : 0 < ((1 - η₀) * m₂ / (a - ε') - a ^ 2) := by
    have h1 : 1 - η₀ = (a - ε' / 2) / a := by simp only [η₀]; field_simp [ha_pos.ne']
    have h2 : (1 - η₀) * m₂ / (a - ε') - a ^ 2 = (ε' / 2) * a ^ 2 / (a - ε') := by
      rw [h1, ← ha_cb]
      field_simp [ha_pos.ne', (sub_pos.mpr hε'_lt_a).ne']; ring
    rw [h2]; positivity
  set gap1 := (1 - η₀) * m₂ / (a - ε') - a ^ 2
  set η := min (gap1 / 4) (min (a * ε₁) (ε₁ ^ 2 / 4))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine tendsto_one_of_compl_real_zero hm₁ hδ ?_
  have hBad1_tendsto := bad1_tendsto (m₂ := m₂) (η := η) hσ2 ha_pos hε'_lt_a hη₀_pos hη₀_lt1 rfl
    hgap1_pos (min_le_left _ _)
  -- Asymptotic bound for Bad2 (too large coordinate)
  have hBad2_tendsto : Tendsto (fun n : ℕ =>
      Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
      (n : ℝ) * Real.exp (-(((a + ε₁) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) atTop (nhds 0) := by
    have hdom : ∀ᶠ n : ℕ in atTop,
        Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
        (n : ℝ) * Real.exp (-(((a + ε₁) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) ≤
        (n : ℝ) ^ 1 * Real.exp (-(a * ε₁ / (2 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hη_le : η ≤ a * ε₁ := (min_le_right _ _).trans (min_le_left _ _)
      rw [pow_one, mul_comm (Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) _,
        mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : (a ^ 2 + η) - (a + ε₁) ^ 2 ≤ -(a * ε₁) := by nlinarith [sq_nonneg ε₁]
      have h2 : ((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) +
          -(((a + ε₁) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2) =
          ((a ^ 2 + η) - (a + ε₁) ^ 2) / (2 * σ2) * (n : ℝ) ^ (2 / 3 : ℝ) := by ring
      rw [h2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : -(a * ε₁ / (2 * σ2)) = (-(a * ε₁)) / (2 * σ2) := by ring
      rw [this]; exact div_le_div_of_nonneg_right h1 (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) hdom ?_
    exact tendsto_poly_exp_neg_rpow 1 (by positivity : 0 < a * ε₁ / (2 * σ2))
      (by positivity : (0 : ℝ) < 2 / 3)
  -- Asymptotic bound for Bad3 (two large coordinates)
  have hBad3_tendsto : Tendsto (fun n : ℕ =>
      Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
      (2 * (n : ℝ) ^ 2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))))
      atTop (nhds 0) := by
    have hdom : ∀ᶠ n : ℕ in atTop,
        Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
        (2 * (n : ℝ) ^ 2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) ≤
        2 * ((n : ℝ) ^ 2 * Real.exp (-(ε₁ ^ 2 / (8 * σ2)) * (n : ℝ) ^ (2 / 3 : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hη_le : η ≤ ε₁ ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : (a ^ 2 + η) - ((a - ε') ^ 2 + ε₁ ^ 2) ≤ -(ε₁ ^ 2 / 4) := by
        nlinarith [sq_nonneg ε', hε'_bd]
      have hrew : Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
          (2 * (n : ℝ) ^ 2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) =
          2 * ((n : ℝ) ^ 2 * Real.exp (((a ^ 2 + η) - ((a - ε') ^ 2 + ε₁ ^ 2)) / (2 * σ2) * (n : ℝ) ^ (2 / 3 : ℝ))) := by
        have : Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
            Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) =
            Real.exp (((a ^ 2 + η) - ((a - ε') ^ 2 + ε₁ ^ 2)) / (2 * σ2) * (n : ℝ) ^ (2 / 3 : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = 2 * ((n : ℝ) ^ 2 * (Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
              Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)))) := by ring
          _ = _ := by rw [this]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) (by norm_num)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : -(ε₁ ^ 2 / (8 * σ2)) = (-(ε₁ ^ 2 / 4)) / (2 * σ2) := by ring
      rw [this]; exact div_le_div_of_nonneg_right h1 (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) hdom ?_
    simpa using (tendsto_poly_exp_neg_rpow 2 (by positivity : 0 < ε₁ ^ 2 / (8 * σ2))
      (by positivity : (0 : ℝ) < 2 / 3)).const_mul 2
  -- Combine Bad1 + Bad2 + Bad3
  have hdom_all : ∀ᶠ n : ℕ in atTop,
      (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n)ᶜ ≤
      Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
        (gaussProd n σ2).real {x : Fin n → ℝ | (∀ i, x i ≤ (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
          (n : ℝ) * m₂ ≤ ∑ i, x i ^ 3} +
      Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
        (n : ℝ) * Real.exp (-(((a + ε₁) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) +
      Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) *
        (2 * (n : ℝ) ^ 2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) := by
    filter_upwards [uniformShell_le_of_gaussProd (m₂ := m₂) hm₁ hδ hη_pos, eventually_ge_atTop 1]
      with n hule hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn13 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    set Pn := gaussProd n σ2
    set Bad1 : Set (Fin n → ℝ) := {x | (∀ i, x i ≤ (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ)) ∧ (n : ℝ) * m₂ ≤ ∑ i, x i ^ 3}
    set Bad2 : Set (Fin n → ℝ) := ⋃ i : Fin n, {x | (a + ε₁) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i}
    set Bad3 : Set (Fin n → ℝ) := ⋃ i : Fin n, ⋃ j : Fin n,
      if i = j then ∅ else {x | (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i ∧ ε₁ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x j|}
    have hcov : shell m₁ m₂ δ n ∩ (outlierEvent m₂ δ ε n)ᶜ ⊆ Bad1 ∪ Bad2 ∪ Bad3 := by
      intro x ⟨hxs, hxnot⟩
      have hxnot1 : x ∉ outlierEvent m₂ δ ε₁ n := fun h => hxnot (by
        obtain ⟨i, hi, hj⟩ := h; exact ⟨i, hi.trans hε₁_le, fun j hji => (hj j hji).trans hε₁_le⟩)
      by_cases h1 : ∀ i : Fin n, x i ≤ (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ)
      · left; left
        refine ⟨h1, ?_⟩
        have h3 := (le_div_iff₀ hn_pos).mp hxs.2.1
        linarith
      · push_neg at h1
        obtain ⟨i, hi⟩ := h1
        by_cases h2 : (a + ε₁) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i
        · left; right
          exact mem_iUnion.mpr ⟨i, h2⟩
        · push_neg at h2
          by_cases h3 : ∀ j : Fin n, j ≠ i → |x j| ≤ ε₁ * (n : ℝ) ^ (1 / 3 : ℝ)
          · exfalso; apply hxnot1
            refine ⟨i, ?_, ?_⟩
            · rw [hct, abs_le]
              have hlo : (a - ε₁) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i := by nlinarith
              constructor
              · rw [le_sub_iff_add_le, le_div_iff₀ hn13]; linarith
              · rw [sub_le_iff_le_add, div_le_iff₀ hn13]; linarith
            · intro j hji
              rw [abs_div, abs_of_pos hn13, div_le_iff₀ hn13]
              exact h3 j hji
          · push_neg at h3
            obtain ⟨j, hji, hj⟩ := h3
            right
            refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
            rw [if_neg hji.symm]
            exact ⟨hi.le, hj.le⟩
    have hBad2_le : Pn.real Bad2 ≤ (n : ℝ) * Real.exp (-(((a + ε₁) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by
      have h1 : Pn.real Bad2 ≤ ∑ i : Fin n, Pn.real {x | (a + ε₁) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i} :=
        measureReal_iUnion_fintype_le _
      have heach : ∀ i : Fin n, Pn.real {x | (a + ε₁) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i} ≤
          Real.exp (-(((a + ε₁) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by
        intro i
        have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 σ2.toNNReal) i
        have hmeq : Pn.real {x | (a + ε₁) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i} =
            (gaussianReal 0 σ2.toNNReal).real {y : ℝ | (a + ε₁) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ y} := by
          rw [Measure.real, Measure.real]; congr 1
          exact hmp.measure_preimage (measurableSet_le measurable_const measurable_id).nullMeasurableSet
        rw [hmeq]
        refine (gaussian_tail_le hσ2 (by positivity)).trans_eq ?_
        congr 2; rw [mul_pow, ← rpow_two_thirds_eq_sq hn_pos]
      calc Pn.real Bad2
          ≤ ∑ _i : Fin n, Real.exp (-(((a + ε₁) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) :=
            h1.trans (Finset.sum_le_sum fun i _ => heach i)
        _ = (n : ℝ) * Real.exp (-(((a + ε₁) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by simp
    have hBad3_le : Pn.real Bad3 ≤
        2 * (n : ℝ) ^ 2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by
      have hindep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => x i) Pn :=
        iIndepFun_pi (fun _ => aemeasurable_id)
      have h1 : Pn.real Bad3 ≤ ∑ i : Fin n, ∑ j : Fin n, Pn.real (if i = j then ∅ else
          {x | (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i ∧ ε₁ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x j|}) := by
        refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact measureReal_iUnion_fintype_le _
      have heach : ∀ i j : Fin n, Pn.real (if i = j then ∅ else
          {x | (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i ∧ ε₁ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x j|}) ≤
          2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by
        intro i j
        by_cases hij : i = j
        · rw [if_pos hij]; simp; positivity
        · rw [if_neg hij]
          have hind := hindep.indepFun hij
          set Si : Set ℝ := {y | (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ) ≤ y}
          set Sj : Set ℝ := {y | ε₁ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |y|}
          have hSi : MeasurableSet Si := measurableSet_le measurable_const measurable_id
          have hSj : MeasurableSet Sj := measurableSet_le measurable_const measurable_abs
          have hinter : {x : Fin n → ℝ | (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i ∧ ε₁ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x j|} =
              ((fun x : Fin n → ℝ => x i) ⁻¹' Si) ∩ ((fun x : Fin n → ℝ => x j) ⁻¹' Sj) := rfl
          have hmul_enn : Pn (((fun x : Fin n → ℝ => x i) ⁻¹' Si) ∩ ((fun x : Fin n → ℝ => x j) ⁻¹' Sj)) =
              Pn ((fun x : Fin n → ℝ => x i) ⁻¹' Si) * Pn ((fun x : Fin n → ℝ => x j) ⁻¹' Sj) :=
            hind.measure_inter_preimage_eq_mul _ _ hSi hSj
          have hmp_i := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 σ2.toNNReal) i
          have hmp_j := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 σ2.toNNReal) j
          have hmul_real : Pn.real {x : Fin n → ℝ | (a - ε') * (n : ℝ) ^ (1 / 3 : ℝ) ≤ x i ∧ ε₁ * (n : ℝ) ^ (1 / 3 : ℝ) ≤ |x j|} =
              (gaussianReal 0 σ2.toNNReal).real Si * (gaussianReal 0 σ2.toNNReal).real Sj := by
            rw [hinter, Measure.real, hmul_enn, ENNReal.toReal_mul]
            congr 1
            · change ((Measure.pi fun _ : Fin n => gaussianReal 0 σ2.toNNReal) (Function.eval i ⁻¹' Si)).toReal = _
              rw [hmp_i.measure_preimage hSi.nullMeasurableSet]; rfl
            · change ((Measure.pi fun _ : Fin n => gaussianReal 0 σ2.toNNReal) (Function.eval j ⁻¹' Sj)).toReal = _
              rw [hmp_j.measure_preimage hSj.nullMeasurableSet]; rfl
          rw [hmul_real]
          have hti := gaussian_tail_le hσ2 (mul_nonneg (sub_nonneg.mpr hε'_lt_a.le) hn13.le)
          have htj := gaussian_abs_tail_le hσ2 (mul_nonneg hε₁_pos.le hn13.le)
          calc (gaussianReal 0 σ2.toNNReal).real Si * (gaussianReal 0 σ2.toNNReal).real Sj
              ≤ Real.exp (-((a - ε') * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (2 * σ2)) *
                  (2 * Real.exp (-(ε₁ * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / (2 * σ2))) :=
                mul_le_mul hti htj measureReal_nonneg (by positivity)
            _ = 2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by
                rw [mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]
                congr 2
                rw [mul_pow, mul_pow, ← rpow_two_thirds_eq_sq hn_pos]; ring
      calc Pn.real Bad3
          ≤ ∑ _i : Fin n, ∑ _j : Fin n,
              (2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) :=
            h1.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => heach i j)
        _ = 2 * (n : ℝ) ^ 2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) := by
            simp; ring
    have hu := hule (measurableSet_outlierEvent m₂ δ ε n).compl
    rw [hct, abs_of_pos ha_pos] at hu
    have hPn_union : Pn.real (shell m₁ m₂ δ n ∩ (outlierEvent m₂ δ ε n)ᶜ) ≤
        Pn.real Bad1 + Pn.real Bad2 + Pn.real Bad3 := by
      calc Pn.real (shell m₁ m₂ δ n ∩ (outlierEvent m₂ δ ε n)ᶜ)
          ≤ Pn.real (Bad1 ∪ Bad2 ∪ Bad3) := measureReal_mono hcov (measure_ne_top Pn _)
        _ ≤ Pn.real (Bad1 ∪ Bad2) + Pn.real Bad3 := measureReal_union_le _ _
        _ ≤ Pn.real Bad1 + Pn.real Bad2 + Pn.real Bad3 := by linarith [measureReal_union_le (μ := Pn) Bad1 Bad2]
    set Efac := Real.exp (((a ^ 2 + η) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))
    have hEfac : 0 ≤ Efac := (Real.exp_pos _).le
    calc (uniformShell m₁ m₂ δ n).real (outlierEvent m₂ δ ε n)ᶜ
        ≤ Efac * Pn.real (shell m₁ m₂ δ n ∩ (outlierEvent m₂ δ ε n)ᶜ) := hu
      _ ≤ Efac * (Pn.real Bad1 + Pn.real Bad2 + Pn.real Bad3) := mul_le_mul_of_nonneg_left hPn_union hEfac
      _ = Efac * Pn.real Bad1 + Efac * Pn.real Bad2 + Efac * Pn.real Bad3 := by ring
      _ ≤ Efac * Pn.real Bad1 + Efac * (n : ℝ) * Real.exp (-(((a + ε₁) ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2)) +
          Efac * (2 * (n : ℝ) ^ 2 * Real.exp (-(((a - ε') ^ 2 + ε₁ ^ 2) * (n : ℝ) ^ (2 / 3 : ℝ)) / (2 * σ2))) := by
            have h2 := mul_le_mul_of_nonneg_left hBad2_le hEfac
            have h3 := mul_le_mul_of_nonneg_left hBad3_le hEfac
            rw [← mul_assoc] at h2
            linarith
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) hdom_all ?_
  simpa using (hBad1_tendsto.add hBad2_tendsto).add hBad3_tendsto

lemma outlierEvent_neg (m₂ δ ε : ℝ) (n : ℕ) (hneg : m₂ + δ < 0) (hδ : 0 < δ) :
    (fun x : Fin n → ℝ => -x) ⁻¹' outlierEvent m₂ δ ε n =
      outlierEvent (-(m₂ + δ)) δ ε n := by
  have hm₂' : 0 < -(m₂ + δ) := by linarith
  have hm₂_np : ¬(0 < m₂) := by linarith
  have hct1 : cbrtTarget m₂ δ = -(-(m₂ + δ)) ^ (1 / 3 : ℝ) := by
    simp [cbrtTarget, if_neg hm₂_np, if_pos hneg]
  have hct2 : cbrtTarget (-(m₂ + δ)) δ = (-(m₂ + δ)) ^ (1 / 3 : ℝ) := by
    rw [cbrtTarget, if_pos hm₂']
  ext x
  simp only [mem_preimage, outlierEvent, mem_ofPred_eq, Pi.neg_apply, hct1, hct2]
  refine exists_congr fun i => and_congr ?_ (forall_congr' fun j => imp_congr_right fun _ => ?_)
  · rw [show -x i / (n : ℝ) ^ (1 / 3 : ℝ) - -(-(m₂ + δ)) ^ (1 / 3 : ℝ) =
      -(x i / (n : ℝ) ^ (1 / 3 : ℝ) - (-(m₂ + δ)) ^ (1 / 3 : ℝ)) by ring, abs_neg]
  · rw [neg_div, abs_neg]

lemma part4 : ∀ m₁ m₂ δ ε : ℝ, 0 < m₁ → 0 < δ → 0 < ε →
    Tendsto (fun n => uniformShell m₁ m₂ δ n (outlierEvent m₂ δ ε n)) atTop (nhds 1) := by
  intro m₁ m₂ δ ε hm₁ hδ hε
  by_cases hpos : 0 < m₂
  · exact part4_pos hm₁ hpos hδ hε
  · by_cases hneg : m₂ + δ < 0
    · have hm₂' : 0 < -(m₂ + δ) := by linarith
      have heq : ∀ n : ℕ, uniformShell m₁ m₂ δ n (outlierEvent m₂ δ ε n) =
          uniformShell m₁ (-(m₂ + δ)) δ n (outlierEvent (-(m₂ + δ)) δ ε n) := by
        intro n
        simp only [uniformShell, cond_apply (measurableSet_shell m₁ m₂ δ n),
          cond_apply (measurableSet_shell m₁ (-(m₂ + δ)) δ n)]
        rw [volume_shell_neg m₁ m₂ δ n]
        congr 1
        have hmp : MeasurePreserving (fun x : Fin n → ℝ => -x) volume volume :=
          Measure.measurePreserving_neg volume
        have hpre : (fun x : Fin n → ℝ => -x) ⁻¹' (shell m₁ m₂ δ n ∩ outlierEvent m₂ δ ε n) =
            shell m₁ (-(m₂ + δ)) δ n ∩ outlierEvent (-(m₂ + δ)) δ ε n := by
          rw [preimage_inter, shell_neg, outlierEvent_neg m₂ δ ε n hneg hδ]
        rw [← hpre, hmp.measure_preimage
          ((measurableSet_shell m₁ m₂ δ n).inter (measurableSet_outlierEvent m₂ δ ε n)).nullMeasurableSet]
      simp_rw [heq]
      exact part4_pos hm₁ hm₂' hδ hε
    · exact part4_zero hm₁ hδ hε (le_of_not_gt hpos) (le_of_not_gt hneg)

end OMA.P_mo_430375_c3

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_430375_c3 OMA.P_mo_430375_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_430375_c3.main :=
  ⟨part1, part2, fun _ _ _ hm₁ hδ k g hg hbd => ⟨part3_n hm₁ hδ k g hg hbd, part3_delta hm₁ k g hg hbd⟩, part4⟩
