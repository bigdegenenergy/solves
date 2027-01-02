import OMAStatements.S_mo_372469_c3

/-!
Proof of `OMA.S_mo_372469_c3.main` for https://mathoverflow.net/questions/372469.

The characteristic-function reduction from an `n × m` matrix of i.i.d. `N(0, 1/m)` entries
to two independent standard Gaussian vectors in `ℝ^n` is adapted from `mo-372469-c2`.
We then establish:
1. The exact expectation `𝔼[θ_W(x, y)] = θ(x, y)` for all `m, n ≥ 1` and nonzero `x, y`,
   via Grothendieck 2D polar sign probabilities and Tonelli over an independent standard
   Gaussian hyperplane normal.
2. The exact probability law `angleLaw n (theta x y)` for all `m, n ≥ 1` and nonzero `x, y`:
   Dirac atoms for collinear inputs, the explicit two-point law for `n = 1`, and for `n ≥ 2`
   and `θ(x, y) ∈ (0, π)` the explicit Lebesgue density `anglePDF n (theta x y)` derived via
   Householder orthogonal invariance, the inductive `χ_k` norm density, Legendre duplication,
   and two 2D polar coordinate transforms.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.P_mo_372469_c3

open OMA.S_mo_372469_c3

noncomputable def stdGauss (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance instIsProbabilityMeasureRows (n m : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (rows n m v) := by
  unfold rows; infer_instance

instance instIsProbabilityMeasureStdGauss (n : ℕ) : IsProbabilityMeasure (stdGauss n) := by
  unfold stdGauss; infer_instance

noncomputable def eucNorm {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

noncomputable def chiPDF (k : ℕ) (r : ℝ) : ℝ :=
  if 0 < r then
    (2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) *
      r ^ (k - 1) * Real.exp (-(r ^ 2) / 2)
  else 0

lemma measurable_chiPDF (k : ℕ) : Measurable (chiPDF k) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma measurable_ofReal_chiPDF (k : ℕ) : Measurable (fun r => ENNReal.ofReal (chiPDF k r)) :=
  ENNReal.measurable_ofReal.comp (measurable_chiPDF k)

lemma measurable_indicator_one {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable (S.indicator (1 : α → ℝ≥0∞)) :=
  measurable_const.indicator hS

-- Block 0: Basic 1D power-Gaussian and scaling lintegrals
lemma lintegral_rpow_mul_exp_neg_mul_sq_Ioi {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ q * Real.exp (-b * x ^ (2 : ℝ))) =
      ENNReal.ofReal (b ^ (-(q + 1) / 2) * (1 / 2) * Real.Gamma ((q + 1) / 2)) := by
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow hq (by norm_num : (0 : ℝ) < 2) hb
  have hval := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2) hq hb
  rw [← hval, ← ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  positivity

lemma lintegral_pow_mul_exp_neg_mul_sq_Ioi (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ k * Real.exp (-b * x ^ 2)) =
      ENNReal.ofReal (b ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2)) := by
  have hq : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := lintegral_rpow_mul_exp_neg_mul_sq_Ioi hq hb
  refine (setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_).trans h
  rw [Real.rpow_natCast, Real.rpow_two]

lemma lintegral_comp_mul_left_volume {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (c * x) = ENNReal.ofReal c⁻¹ * ∫⁻ y, f y := by
  have hmap : Measure.map (fun x : ℝ => c * x) volume = ENNReal.ofReal c⁻¹ • volume := by
    have h := Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hc.ne'
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] using h
  have h1 : ∫⁻ x, f ((fun x : ℝ => c * x) x) = ∫⁻ y, f y ∂Measure.map (fun x : ℝ => c * x) volume :=
    (lintegral_map hf (by fun_prop)).symm
  rw [h1, hmap, lintegral_smul_measure]
  rfl

lemma lintegral_comp_affine_volume {a c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (a + c * x) = ENNReal.ofReal c⁻¹ * ∫⁻ y, f y := by
  rw [lintegral_comp_mul_left_volume hc (fun y => f (a + y))
    (hf.comp (measurable_const.add measurable_id)), lintegral_add_left_eq_self]

lemma setLIntegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in Set.Ioi (0 : ℝ), f (c * x) = ENNReal.ofReal c⁻¹ * ∫⁻ y in Set.Ioi (0 : ℝ), f y := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have heq : (fun x : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun t => f (c * t)) x) =
      fun x => (Set.Ioi (0 : ℝ)).indicator f (c * x) := by
    funext x
    by_cases hx : 0 < x
    · have hcx : 0 < c * x := mul_pos hc hx
      simp [hx, hcx]
    · have hcx : ¬ 0 < c * x := fun h => hx ((mul_pos_iff_of_pos_left hc).mp h)
      simp [hx, hcx]
  rw [heq, lintegral_comp_mul_left_volume hc _ (hf.indicator measurableSet_Ioi)]

lemma setLIntegral_Ioo_comp_two_mul (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), f (2 * φ) =
      ENNReal.ofReal (2⁻¹ : ℝ) * ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi, f ψ := by
  rw [← lintegral_indicator isOpen_Ioo.measurableSet,
    ← lintegral_indicator isOpen_Ioo.measurableSet]
  have heq : (fun φ : ℝ => (Set.Ioo (0 : ℝ) (Real.pi / 2)).indicator (fun t => f (2 * t)) φ) =
      fun φ => (Set.Ioo (0 : ℝ) Real.pi).indicator f (2 * φ) := by
    funext φ
    have hiff : φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ↔ 2 * φ ∈ Set.Ioo (0 : ℝ) Real.pi := by
      simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  rw [heq, lintegral_comp_mul_left_volume (by norm_num : (0 : ℝ) < 2) _
    (hf.indicator isOpen_Ioo.measurableSet)]

lemma setLIntegral_Ioo_pi_symm (f : ℝ → ℝ≥0∞) (hsym : ∀ ψ, f (Real.pi - ψ) = f ψ) :
    ∫⁻ ψ in Set.Ioo (0 : ℝ) Real.pi, f ψ = 2 * ∫⁻ ψ in Set.Ioo (0 : ℝ) (Real.pi / 2), f ψ := by
  have h0 : volume ({Real.pi / 2} : Set ℝ) = 0 := Real.volume_singleton
  have hae : (Set.Ioo (0 : ℝ) Real.pi : Set ℝ) =ᵐ[volume]
      ((Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi) : Set ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr h0] with ψ hψ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hψ
    rw [eq_iff_iff]
    change ψ ∈ Set.Ioo (0 : ℝ) Real.pi ↔
      ψ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi
    simp only [Set.mem_union, Set.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hψ with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], h2⟩
  rw [setLIntegral_congr hae, lintegral_union isOpen_Ioo.measurableSet]
  · have hright : ∫⁻ ψ in Set.Ioo (Real.pi / 2) Real.pi, f ψ =
        ∫⁻ ψ in Set.Ioo (0 : ℝ) (Real.pi / 2), f ψ := by
      rw [← lintegral_indicator isOpen_Ioo.measurableSet,
        ← lintegral_indicator isOpen_Ioo.measurableSet]
      rw [← lintegral_sub_left_eq_self _ Real.pi]
      congr 1; funext ψ
      have hiff : Real.pi - ψ ∈ Set.Ioo (Real.pi / 2) Real.pi ↔
          ψ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
        simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases h : ψ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)
      · simp [h, hiff.mpr h, hsym]
      · simp [h, mt hiff.mp h]
    rw [hright, two_mul]
  · exact Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => by linarith [h1.2, h2.1]

-- Block 1: Basic theta and 2-coordinate reduction (adapted from mo-372469-c2)
lemma sum_sq_pos {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < ∑ j, x j ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩

lemma eucNorm_pos {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < eucNorm x :=
  Real.sqrt_pos.2 (sum_sq_pos hx)

lemma theta_pos_scale {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (u v : Fin n → ℝ) :
    theta (fun i => p * u i) (fun i => q * v i) = theta u v := by
  unfold theta
  congr 1
  have h1 : ∑ i, (p * u i) * (q * v i) = (p * q) * ∑ i, u i * v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  have h2 : Real.sqrt (∑ i, (p * u i) ^ 2) = p * Real.sqrt (∑ i, u i ^ 2) := by
    have : ∑ i, (p * u i) ^ 2 = p ^ 2 * ∑ i, u i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [this, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
  have h3 : Real.sqrt (∑ i, (q * v i) ^ 2) = q * Real.sqrt (∑ i, v i ^ 2) := by
    have : ∑ i, (q * v i) ^ 2 = q ^ 2 * ∑ i, v i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [this, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]
  rw [h1, h2, h3]
  have h4 : p * Real.sqrt (∑ i, u i ^ 2) * (q * Real.sqrt (∑ i, v i ^ 2)) =
      (p * q) * (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2)) := by ring
  rw [h4, mul_div_mul_left _ _ (mul_pos hp hq).ne']

lemma cos_theta_eq {m : ℕ} {x y : Fin m → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.cos (theta x y) =
      (∑ j, x j * y j) / (Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2)) := by
  unfold theta
  have hxx : 0 < ∑ j, x j ^ 2 := sum_sq_pos hx
  have hyy : 0 < ∑ j, y j ^ 2 := sum_sq_pos hy
  have hden : 0 < Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by positivity
  have hcs : (∑ j, x j * y j) ^ 2 ≤ (Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hxx.le, Real.sq_sqrt hyy.le]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have habs : |(∑ j, x j * y j) / (Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2))| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    exact abs_le_of_sq_le_sq hcs hden.le
  exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2

lemma proj_meas {m : ℕ} (x y : Fin m → ℝ) :
    Measurable (fun w : Fin m → ℝ => (∑ j, w j * x j, ∑ j, w j * y j)) := by
  fun_prop

lemma cf_proj {m : ℕ} (x y : Fin m → ℝ) (v : ℝ≥0) (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((Measure.pi (fun _ : Fin m => gaussianReal 0 v)).map
      (fun w : Fin m → ℝ => (∑ j, w j * x j, ∑ j, w j * y j))) L =
      Complex.exp (-((v : ℝ) * (∑ j, (x j * L (1, 0) + y j * L (0, 1)) ^ 2) : ℝ) / 2) := by
  let t := fun j => x j * L (1, 0) + y j * L (0, 1)
  have h (w : Fin m → ℝ) : L (∑ j, w j * x j, ∑ j, w j * y j) = ∑ j, t j * w j := by
    rw [show ((∑ j, w j * x j, ∑ j, w j * y j) : ℝ × ℝ) =
        (∑ j, w j * x j) • ((1, 0) : ℝ × ℝ) +
        (∑ j, w j * y j) • ((0, 1) : ℝ × ℝ) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _; unfold t; ring
  rw [charFunDual_apply, integral_map (proj_meas x y).aemeasurable (by fun_prop)]
  simp_rw [h, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun j (z : ℝ) => Complex.exp (↑(t j * z) * Complex.I))]
  have e (j : Fin m) : (∫ z : ℝ, Complex.exp (↑(t j * z) * Complex.I) ∂gaussianReal 0 v) =
      Complex.exp (-(v : ℂ) * (t j : ℂ) ^ 2 / 2) := by
    simpa [charFun_apply_real, sub_eq_add_neg, neg_div, neg_mul] using
      (charFun_gaussianReal (μ := 0) (v := v) (t j))
  simp_rw [e]
  rw [← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
  simp [t, neg_mul]

lemma map_rows_two_eq_prod (n : ℕ) :
    (rows n 2 1).map (fun Z : Fin n → Fin 2 → ℝ => (fun i => Z i 0, fun i => Z i 1)) =
      (stdGauss n).prod (stdGauss n) := by
  apply Measure.ext_of_charFunDual
  funext L
  let a : Fin n → ℝ := fun i => L (Pi.single i 1, 0)
  let b : Fin n → ℝ := fun i => L (0, Pi.single i 1)
  have hL (u v : Fin n → ℝ) : L (u, v) = ∑ i, a i * u i + ∑ i, b i * v i := by
    have hdecomp : (u, v) = (∑ i, u i • (Pi.single i 1, (0 : Fin n → ℝ))) +
        (∑ i, v i • ((0 : Fin n → ℝ), Pi.single i 1)) := by
      ext i
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply, smul_zero,
          Finset.sum_const_zero, add_zero]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply, smul_zero,
          Finset.sum_const_zero, zero_add]
    rw [hdecomp, map_add, map_sum, map_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; rw [map_smul, smul_eq_mul, mul_comm]
    · apply Finset.sum_congr rfl; intro i _; rw [map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_apply, charFunDual_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have hrhs : (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
      Complex.exp (↑(L p) * Complex.I) ∂(stdGauss n).prod (stdGauss n)) =
      (∏ i : Fin n, Complex.exp (-(a i : ℂ) ^ 2 / 2)) *
      (∏ i : Fin n, Complex.exp (-(b i : ℂ) ^ 2 / 2)) := by
    rw [integral_prod _ (by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => ?_)
      simp [Complex.norm_exp])]
    simp_rw [hL, Complex.ofReal_add, add_mul, Complex.exp_add]
    simp_rw [integral_const_mul, integral_mul_const]
    have hf (c : Fin n → ℝ) : (∫ u : Fin n → ℝ,
        Complex.exp (↑(∑ i, c i * u i) * Complex.I) ∂stdGauss n) =
        ∏ i : Fin n, Complex.exp (-(c i : ℂ) ^ 2 / 2) := by
      simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      rw [show stdGauss n = Measure.pi fun _ : Fin n => gaussianReal 0 1 from rfl]
      rw [integral_fintype_prod_eq_prod (fun i (z : ℝ) => Complex.exp (↑(c i * z) * Complex.I))]
      apply Finset.prod_congr rfl
      intro i _
      simpa [charFun_apply_real, sub_eq_add_neg, neg_div, neg_mul] using
        (charFun_gaussianReal (μ := 0) (v := 1) (c i))
    rw [hf a, hf b]
  have hlhs : (∫ Z : Fin n → Fin 2 → ℝ,
      Complex.exp (↑(L (fun i => Z i 0, fun i => Z i 1)) * Complex.I) ∂rows n 2 1) =
      ∏ i : Fin n, (Complex.exp (-(a i : ℂ) ^ 2 / 2) * Complex.exp (-(b i : ℂ) ^ 2 / 2)) := by
    simp_rw [hL, ← Finset.sum_add_distrib, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [show rows n 2 1 = Measure.pi fun _ : Fin n =>
        Measure.pi fun _ : Fin 2 => gaussianReal 0 1 from rfl]
    rw [integral_fintype_prod_eq_prod
      (fun i (z : Fin 2 → ℝ) => Complex.exp (↑(a i * z 0 + b i * z 1) * Complex.I))]
    apply Finset.prod_congr rfl
    intro i _
    have h2 : ∀ z : Fin 2 → ℝ,
        Complex.exp (↑(a i * z 0 + b i * z 1) * Complex.I) =
        ∏ j : Fin 2, Complex.exp (↑((![a i, b i] j) * z j) * Complex.I) := by
      intro z
      simp [Fin.prod_univ_two, add_mul, Complex.exp_add]
    simp_rw [h2]
    rw [integral_fintype_prod_eq_prod
      (fun j (z : ℝ) => Complex.exp (↑((![a i, b i] j) * z) * Complex.I))]
    rw [Fin.prod_univ_two]
    congr 1 <;>
    · simpa [charFun_apply_real, sub_eq_add_neg, neg_div, neg_mul] using
        (charFun_gaussianReal (μ := 0) (v := 1) _)
  rw [hlhs, hrhs, Finset.prod_mul_distrib]

lemma reduce_to_stdGauss (m n : ℕ) (hm : 0 < m) (x y : Fin m → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let v : ℝ≥0 := (m : ℝ≥0)⁻¹
    let α := theta x y
    (rows n m v).map (fun W =>
      theta (fun i => ∑ j, W i j * x j) (fun i => ∑ j, W i j * y j)) =
    ((stdGauss n).prod (stdGauss n)).map (fun p =>
      theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i)) := by
  intro v α
  have hv : 0 < (v : ℝ) := by unfold v; positivity
  have hxx : 0 < ∑ j, x j ^ 2 := sum_sq_pos hx
  have hyy : 0 < ∑ j, y j ^ 2 := sum_sq_pos hy
  let rx := Real.sqrt ((v : ℝ) * ∑ j, x j ^ 2)
  let ry := Real.sqrt ((v : ℝ) * ∑ j, y j ^ 2)
  have hrx : 0 < rx := Real.sqrt_pos.2 (mul_pos hv hxx)
  have hry : 0 < ry := Real.sqrt_pos.2 (mul_pos hv hyy)
  have hcos : Real.cos α =
      (∑ j, x j * y j) / (Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2)) :=
    cos_theta_eq hx hy
  have hr : (Measure.pi (fun _ : Fin m => gaussianReal 0 v)).map
        (fun w : Fin m → ℝ => (∑ j, w j * x j, ∑ j, w j * y j)) =
      (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map
        (fun w : Fin 2 → ℝ =>
          (∑ j, w j * ![rx, 0] j, ∑ j, w j * ![ry * Real.cos α, ry * Real.sin α] j)) := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [cf_proj, cf_proj]
    congr 1; congr 1; congr 1; congr 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      zero_add, NNReal.coe_one, one_mul]
    have hrx2 : rx ^ 2 = (v : ℝ) * ∑ j, x j ^ 2 := Real.sq_sqrt (mul_pos hv hxx).le
    have hry2 : ry ^ 2 = (v : ℝ) * ∑ j, y j ^ 2 := Real.sq_sqrt (mul_pos hv hyy).le
    have hrxy : rx * (ry * Real.cos α) = (v : ℝ) * ∑ j, x j * y j := by
      rw [hcos]
      have h1 : rx * ry = (v : ℝ) * (Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2)) := by
        dsimp [rx, ry]
        rw [Real.sqrt_mul hv.le, Real.sqrt_mul hv.le]
        have hsqv : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) := Real.mul_self_sqrt hv.le
        calc Real.sqrt (v : ℝ) * Real.sqrt (∑ j, x j ^ 2) *
              (Real.sqrt (v : ℝ) * Real.sqrt (∑ j, y j ^ 2))
            = (Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ)) *
              (Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2)) := by ring
          _ = _ := by rw [hsqv]
      have hden : Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2) ≠ 0 := by positivity
      calc rx * (ry * ((∑ j, x j * y j) /
              (Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2))))
          = (rx * ry) * ((∑ j, x j * y j) /
              (Real.sqrt (∑ j, x j ^ 2) * Real.sqrt (∑ j, y j ^ 2))) := by ring
        _ = (v : ℝ) * ∑ j, x j * y j := by rw [h1]; field_simp
    have hquad : ∀ j : Fin m, (x j * L (1, 0) + y j * L (0, 1)) ^ 2 =
        x j ^ 2 * (L (1, 0)) ^ 2 + x j * y j * (2 * L (1, 0) * L (0, 1)) +
        y j ^ 2 * (L (0, 1)) ^ 2 := fun j => by ring
    simp_rw [hquad, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    calc (v : ℝ) * ((∑ j, x j ^ 2) * L (1, 0) ^ 2 +
            (∑ j, x j * y j) * (2 * L (1, 0) * L (0, 1)) +
            (∑ j, y j ^ 2) * L (0, 1) ^ 2)
        = ((v : ℝ) * ∑ j, x j ^ 2) * L (1, 0) ^ 2 +
          ((v : ℝ) * ∑ j, x j * y j) * (2 * L (1, 0) * L (0, 1)) +
          ((v : ℝ) * ∑ j, y j ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) * L (0, 1) ^ 2 := by
            rw [hsc]; ring
      _ = rx ^ 2 * L (1, 0) ^ 2 +
          (rx * (ry * Real.cos α)) * (2 * L (1, 0) * L (0, 1)) +
          ry ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) * L (0, 1) ^ 2 := by
            rw [hrx2, hry2, hrxy]
      _ = (rx * L (1, 0) + ry * Real.cos α * L (0, 1)) ^ 2 +
          (ry * Real.sin α * L (0, 1)) ^ 2 := by ring
  have hpi : ∀ (k : ℕ) (u v' : Fin k → ℝ) (v₀ : ℝ≥0),
      (rows n k v₀).map (fun W =>
        theta (fun i => ∑ j, W i j * u j) (fun i => ∑ j, W i j * v' j)) =
      (Measure.pi fun _ : Fin n =>
        (Measure.pi (fun _ : Fin k => gaussianReal 0 v₀)).map
          (fun w : Fin k → ℝ => (∑ j, w j * u j, ∑ j, w j * v' j))).map
        (fun p => theta (fun i => (p i).1) (fun i => (p i).2)) := by
    intro k u v' v₀
    rw [← Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi fun _ : Fin k => gaussianReal 0 v₀)
      (f := fun _ w => (∑ j, w j * u j, ∑ j, w j * v' j)) (fun _ => (proj_meas u v').aemeasurable)]
    rw [Measure.map_map (by unfold theta; fun_prop) (by fun_prop)]
    rfl
  rw [hpi m x y v, hr, ← hpi 2 ![rx, 0] ![ry * Real.cos α, ry * Real.sin α] 1]
  rw [← map_rows_two_eq_prod n, Measure.map_map (by unfold theta; fun_prop) (by fun_prop)]
  congr 1
  funext Z
  simp only [Function.comp_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero]
  have h1 : (fun i => Z i 0 * rx) = (fun i => rx * Z i 0) := by funext i; ring
  have h2 : (fun i => Z i 0 * (ry * Real.cos α) + Z i 1 * (ry * Real.sin α)) =
      (fun i => ry * (Real.cos α * Z i 0 + Real.sin α * Z i 1)) := by funext i; ring
  rw [h1, h2, theta_pos_scale hrx hry]

-- Block 2: 2D Polar Grothendieck identity and Expectation
lemma lintegral_gauss2_eq_polar (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫⁻ q in polarCoord.target,
        ENNReal.ofReal (q.1 * (2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2) / 2)) *
          f (polarCoord.symm q) := by
  have hg : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [lintegral_prod _ hf.aemeasurable]
  simp_rw [hg]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
    (Measurable.lintegral_prod_right' (ν := volume.withDensity (gaussianPDF 0 1)) hf)]
  have hinner : ∀ x : ℝ, (∫⁻ y, f (x, y) ∂volume.withDensity (gaussianPDF 0 1)) =
      ∫⁻ y, gaussianPDF 0 1 y * f (x, y) := fun x =>
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (hf.comp (measurable_const.prodMk measurable_id))
  have hpull : ∀ x : ℝ, gaussianPDF 0 1 x * ∫⁻ y, gaussianPDF 0 1 y * f (x, y) =
      ∫⁻ y, gaussianPDF 0 1 x * (gaussianPDF 0 1 y * f (x, y)) := fun x =>
    (lintegral_const_mul _
      ((measurable_gaussianPDF 0 1).mul (hf.comp (measurable_const.prodMk measurable_id)))).symm
  simp only [Pi.mul_apply]
  simp_rw [hinner, hpull]
  rw [← lintegral_prod (fun p : ℝ × ℝ => gaussianPDF 0 1 p.1 * (gaussianPDF 0 1 p.2 * f p))
    (by fun_prop)]
  rw [← Measure.volume_eq_prod]
  rw [← lintegral_comp_polarCoord_symm]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq => ?_
  have hr : 0 < q.1 := hq.1
  simp only [smul_eq_mul, polarCoord_symm_apply, gaussianPDF, gaussianPDFReal, sub_zero,
    NNReal.coe_one, mul_one]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have htr : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
    calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
        = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
      _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
  calc q.1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((q.1 * Real.cos q.2) ^ 2) / 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((q.1 * Real.sin q.2) ^ 2) / 2))
      = q.1 * ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-((q.1 * Real.cos q.2) ^ 2) / 2) *
          Real.exp (-((q.1 * Real.sin q.2) ^ 2) / 2))) := by
            rw [mul_inv]; ring
    _ = q.1 * (2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2) / 2) := by
          rw [hsq, ← Real.exp_add]
          have hexp : -((q.1 * Real.cos q.2) ^ 2) / 2 + -((q.1 * Real.sin q.2) ^ 2) / 2 =
              -(q.1 ^ 2) / 2 := by linarith [htr]
          rw [hexp]; ring

lemma lintegral_r_exp_Ioi :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) = 1 := by
  have h := lintegral_pow_mul_exp_neg_mul_sq_Ioi 1 (by norm_num : (0 : ℝ) < 1 / 2)
  have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 1 * Real.exp (-(1 / 2) * r ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    congr 1; ring_nf
  rw [hcongr, h]
  norm_num [Real.Gamma_one]

lemma cos_sign_neg_volume (α : ℝ) (hα0 : 0 < α) (hαπ : α < Real.pi) :
    volume ({θ : ℝ | Real.cos θ * Real.cos (θ - α) < 0} ∩ Set.Ioo (-Real.pi) Real.pi) =
      ENNReal.ofReal (2 * α) := by
  have cos_neg_of_Ioo_neg : ∀ x, x ∈ Set.Ioo (-3 * Real.pi / 2) (-Real.pi / 2) → Real.cos x < 0 := by
    intro x ⟨h1, h2⟩
    have h := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -x) (by linarith) (by linarith)
    simpa [Real.cos_neg] using h
  have cos_pos_of_Ioo_neg2 : ∀ x, x ∈ Set.Ioo (-2 * Real.pi) (-3 * Real.pi / 2) → 0 < Real.cos x := by
    intro x ⟨h1, h2⟩
    have h := Real.cos_pos_of_mem_Ioo (x := x + 2 * Real.pi) ⟨by linarith, by linarith⟩
    simpa [Real.cos_add_two_pi] using h
  have cos_neg_of_Ioo_pos : ∀ x, x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) → Real.cos x < 0 := by
    intro x ⟨h1, h2⟩
    exact Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
  by_cases hhalf : α ≤ Real.pi / 2
  · have hset : {θ : ℝ | Real.cos θ * Real.cos (θ - α) < 0} ∩ Set.Ioo (-Real.pi) Real.pi =
        Set.Ioo (-Real.pi / 2) (α - Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) (α + Real.pi / 2) := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union]
      constructor
      · intro ⟨hprod, hlo, hhi⟩
        have hcos_ne : Real.cos θ ≠ 0 := left_ne_zero_of_mul hprod.ne
        have hcos2_ne : Real.cos (θ - α) ≠ 0 := right_ne_zero_of_mul hprod.ne
        by_cases h1 : θ < -Real.pi / 2
        · exfalso
          have c1 : Real.cos θ < 0 := cos_neg_of_Ioo_neg θ ⟨by linarith [Real.pi_pos], h1⟩
          have c2 : Real.cos (θ - α) < 0 := cos_neg_of_Ioo_neg (θ - α) ⟨by linarith, by linarith⟩
          linarith [mul_pos_of_neg_of_neg c1 c2]
        · by_cases h2 : θ = -Real.pi / 2
          · exfalso; exact hcos_ne (by rw [h2, neg_div, Real.cos_neg, Real.cos_pi_div_two])
          · by_cases h3 : θ < α - Real.pi / 2
            · exact Or.inl ⟨lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), h3⟩
            · by_cases h4 : θ = α - Real.pi / 2
              · exfalso
                have : θ - α = -(Real.pi / 2) := by linarith
                exact hcos2_ne (by rw [this, Real.cos_neg, Real.cos_pi_div_two])
              · by_cases h5 : θ < Real.pi / 2
                · exfalso
                  have hgt1 : -Real.pi / 2 < θ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
                  have c1 : 0 < Real.cos θ :=
                    Real.cos_pos_of_mem_Ioo ⟨by linarith, h5⟩
                  have c2 : 0 < Real.cos (θ - α) :=
                    Real.cos_pos_of_mem_Ioo ⟨by linarith [lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)], by linarith⟩
                  linarith [mul_pos c1 c2]
                · by_cases h6 : θ = Real.pi / 2
                  · exfalso; exact hcos_ne (by rw [h6, Real.cos_pi_div_two])
                  · by_cases h7 : θ < α + Real.pi / 2
                    · exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp h5) (Ne.symm h6), h7⟩
                    · by_cases h8 : θ = α + Real.pi / 2
                      · exfalso
                        have : θ - α = Real.pi / 2 := by linarith
                        exact hcos2_ne (by rw [this, Real.cos_pi_div_two])
                      · exfalso
                        have c1 : Real.cos θ < 0 :=
                          cos_neg_of_Ioo_pos θ ⟨lt_of_le_of_ne (not_lt.mp h5) (Ne.symm h6), by linarith [Real.pi_pos]⟩
                        have c2 : Real.cos (θ - α) < 0 :=
                          cos_neg_of_Ioo_pos (θ - α) ⟨by linarith [lt_of_le_of_ne (not_lt.mp h7) (Ne.symm h8)], by linarith [Real.pi_pos]⟩
                        linarith [mul_pos_of_neg_of_neg c1 c2]
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨mul_neg_of_pos_of_neg ?_ ?_, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          · exact cos_neg_of_Ioo_neg (θ - α) ⟨by linarith, by linarith⟩
        · refine ⟨mul_neg_of_neg_of_pos ?_ ?_, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          · exact cos_neg_of_Ioo_pos θ ⟨h1, by linarith [Real.pi_pos]⟩
          · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [hset, measure_union]
    · rw [Real.volume_Ioo, Real.volume_Ioo]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    · exact Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => by linarith [h1.2, h2.1]
    · exact isOpen_Ioo.measurableSet
  · have hhalf' : Real.pi / 2 < α := lt_of_not_ge hhalf
    have hset : {θ : ℝ | Real.cos θ * Real.cos (θ - α) < 0} ∩ Set.Ioo (-Real.pi) Real.pi =
        (Set.Ioo (-Real.pi) (α - 3 * Real.pi / 2) ∪ Set.Ioo (-Real.pi / 2) (α - Real.pi / 2)) ∪
          Set.Ioo (Real.pi / 2) Real.pi := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union]
      constructor
      · intro ⟨hprod, hlo, hhi⟩
        have hcos_ne : Real.cos θ ≠ 0 := left_ne_zero_of_mul hprod.ne
        have hcos2_ne : Real.cos (θ - α) ≠ 0 := right_ne_zero_of_mul hprod.ne
        by_cases h1 : θ < α - 3 * Real.pi / 2
        · exact Or.inl (Or.inl ⟨hlo, h1⟩)
        · by_cases h2 : θ = α - 3 * Real.pi / 2
          · exfalso
            have : θ - α + 2 * Real.pi = Real.pi / 2 := by linarith
            have hc : Real.cos (θ - α) = 0 := by
              rw [← Real.cos_add_two_pi, this, Real.cos_pi_div_two]
            exact hcos2_ne hc
          · by_cases h3 : θ < -Real.pi / 2
            · exfalso
              have c1 : Real.cos θ < 0 := cos_neg_of_Ioo_neg θ ⟨by linarith [Real.pi_pos], h3⟩
              have c2 : Real.cos (θ - α) < 0 :=
                cos_neg_of_Ioo_neg (θ - α) ⟨by linarith [lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)], by linarith⟩
              linarith [mul_pos_of_neg_of_neg c1 c2]
            · by_cases h4 : θ = -Real.pi / 2
              · exfalso; exact hcos_ne (by rw [h4, neg_div, Real.cos_neg, Real.cos_pi_div_two])
              · by_cases h5 : θ < α - Real.pi / 2
                · exact Or.inl (Or.inr ⟨lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4), h5⟩)
                · by_cases h6 : θ = α - Real.pi / 2
                  · exfalso
                    have : θ - α = -(Real.pi / 2) := by linarith
                    exact hcos2_ne (by rw [this, Real.cos_neg, Real.cos_pi_div_two])
                  · by_cases h7 : θ < Real.pi / 2
                    · exfalso
                      have hgt3 : -Real.pi / 2 < θ := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
                      have c1 : 0 < Real.cos θ :=
                        Real.cos_pos_of_mem_Ioo ⟨by linarith, h7⟩
                      have c2 : 0 < Real.cos (θ - α) :=
                        Real.cos_pos_of_mem_Ioo ⟨by linarith [lt_of_le_of_ne (not_lt.mp h5) (Ne.symm h6)], by linarith⟩
                      linarith [mul_pos c1 c2]
                    · by_cases h8 : θ = Real.pi / 2
                      · exfalso; exact hcos_ne (by rw [h8, Real.cos_pi_div_two])
                      · exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp h7) (Ne.symm h8), hhi⟩
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · refine ⟨mul_neg_of_neg_of_pos ?_ ?_, h1, by linarith [Real.pi_pos]⟩
          · exact cos_neg_of_Ioo_neg θ ⟨by linarith [Real.pi_pos], by linarith⟩
          · exact cos_pos_of_Ioo_neg2 (θ - α) ⟨by linarith, by linarith⟩
        · refine ⟨mul_neg_of_pos_of_neg ?_ ?_, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          · exact cos_neg_of_Ioo_neg (θ - α) ⟨by linarith, by linarith⟩
        · refine ⟨mul_neg_of_neg_of_pos ?_ ?_, by linarith [Real.pi_pos], h2⟩
          · exact cos_neg_of_Ioo_pos θ ⟨h1, by linarith [Real.pi_pos]⟩
          · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [hset, measure_union, measure_union]
    · rw [Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    · exact Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => by linarith [h1.2, h2.1]
    · exact isOpen_Ioo.measurableSet
    · exact Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => by
        rcases h1 with h1 | h1 <;> linarith [h1.2, h2.1]
    · exact isOpen_Ioo.measurableSet

lemma gauss2_sign_neg_measure (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | p.1 * (Real.cos α * p.1 + Real.sin α * p.2) < 0} =
    ENNReal.ofReal (α / Real.pi) := by
  let S : Set (ℝ × ℝ) := {p | p.1 * (Real.cos α * p.1 + Real.sin α * p.2) < 0}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  rw [← lintegral_indicator_one hS, lintegral_gauss2_eq_polar _ (measurable_indicator_one hS)]
  have hcongr : ∫⁻ q in polarCoord.target,
      ENNReal.ofReal (q.1 * (2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2) / 2)) *
        S.indicator 1 (polarCoord.symm q) =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (q.1 * Real.exp (-(q.1 ^ 2) / 2)) *
          (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            {θ : ℝ | Real.cos θ * Real.cos (θ - α) < 0}.indicator 1 q.2) := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq => ?_
    have hr : 0 < q.1 := hq.1
    have hval : (polarCoord.symm q).1 * (Real.cos α * (polarCoord.symm q).1 +
        Real.sin α * (polarCoord.symm q).2) =
        q.1 ^ 2 * (Real.cos q.2 * Real.cos (q.2 - α)) := by
      simp only [polarCoord_symm_apply, Real.cos_sub]
      ring
    have hiff : polarCoord.symm q ∈ S ↔ Real.cos q.2 * Real.cos (q.2 - α) < 0 := by
      change (polarCoord.symm q).1 * (Real.cos α * (polarCoord.symm q).1 +
        Real.sin α * (polarCoord.symm q).2) < 0 ↔ Real.cos q.2 * Real.cos (q.2 - α) < 0
      rw [hval, mul_neg_iff]
      have hr2 : 0 < q.1 ^ 2 := sq_pos_of_pos hr
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; linarith
      · intro h; exact Or.inl ⟨hr2, h⟩
    have hprod : ENNReal.ofReal (q.1 * (2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2) / 2)) =
        ENNReal.ofReal (q.1 * Real.exp (-(q.1 ^ 2) / 2)) * ENNReal.ofReal (2 * Real.pi)⁻¹ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_nonneg _))]
      congr 1; ring
    rw [hprod]
    by_cases h : Real.cos q.2 * Real.cos (q.2 - α) < 0
    · rw [Set.indicator_of_mem (hiff.mpr h),
        Set.indicator_of_mem (show q.2 ∈ {θ : ℝ | Real.cos θ * Real.cos (θ - α) < 0} from h)]
      simp [mul_assoc]
    · rw [Set.indicator_of_notMem (mt hiff.mp h),
        Set.indicator_of_notMem (show q.2 ∉ {θ : ℝ | Real.cos θ * Real.cos (θ - α) < 0} from h)]
      simp
  rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hA : MeasurableSet {θ : ℝ | Real.cos θ * Real.cos (θ - α) < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)))
    (g := fun θ : ℝ => ENNReal.ofReal (2 * Real.pi)⁻¹ *
      {θ : ℝ | Real.cos θ * Real.cos (θ - α) < 0}.indicator 1 θ)
    (by fun_prop) (measurable_const.mul (measurable_indicator_one hA)).aemeasurable,
    lintegral_r_exp_Ioi, one_mul]
  rw [lintegral_const_mul _ (measurable_indicator_one hA), lintegral_indicator_one hA,
    Measure.restrict_apply hA]
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hemp : {θ : ℝ | Real.cos θ * Real.cos (θ - 0) < 0} ∩ Set.Ioo (-Real.pi) Real.pi = ∅ := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sub_zero, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h; linarith [mul_self_nonneg (Real.cos θ)]
    rw [hemp]; simp
  · rcases eq_or_lt_of_le hαπ with rfl | hα_lt
    · have hae : ({θ : ℝ | Real.cos θ * Real.cos (θ - Real.pi) < 0} ∩ Set.Ioo (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume]
          (Set.Ioo (-Real.pi) Real.pi : Set ℝ) := by
        have hfin : volume ({-Real.pi / 2, Real.pi / 2} : Set ℝ) = 0 :=
          (Set.toFinite _).measure_zero volume
        filter_upwards [compl_mem_ae_iff.mpr hfin] with θ hθ
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hθ
        rw [eq_iff_iff]
        change θ ∈ {θ : ℝ | Real.cos θ * Real.cos (θ - Real.pi) < 0} ∩ Set.Ioo (-Real.pi) Real.pi ↔
          θ ∈ Set.Ioo (-Real.pi) Real.pi
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Real.cos_sub_pi, mul_neg,
          neg_lt_zero, and_iff_right_iff_imp]
        intro hmem
        have hne : Real.cos θ ≠ 0 := by
          intro hc
          rcases lt_or_gt_of_ne hθ.1 with h1 | h1
          · have : Real.cos θ < 0 := by
              have h := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -θ) (by linarith) (by linarith [hmem.1])
              simpa [Real.cos_neg] using h
            linarith
          · rcases lt_or_gt_of_ne hθ.2 with h2 | h2
            · linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩]
            · linarith [Real.cos_neg_of_pi_div_two_lt_of_lt h2 (by linarith [hmem.2, Real.pi_pos])]
        exact mul_self_pos.mpr hne
      rw [measure_congr hae, Real.volume_Ioo]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]; ring
    · rw [cos_sign_neg_volume α hα_pos hα_lt, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]

lemma gaussianReal_singleton_zero : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
  simp [Measure.restrict_zero_set Real.volume_singleton]

lemma stdGauss_singleton_zero {n : ℕ} (hn : 0 < n) : stdGauss n ({0} : Set (Fin n → ℝ)) = 0 := by
  have hsub : ({0} : Set (Fin n → ℝ)) ⊆ (fun u : Fin n → ℝ => u ⟨0, hn⟩) ⁻¹' {0} := by
    intro u hu; simp [Set.mem_singleton_iff.mp hu]
  have hmp : MeasurePreserving (fun u : Fin n → ℝ => u ⟨0, hn⟩) (stdGauss n) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) ⟨0, hn⟩
  exact measure_mono_null hsub (by
    rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    exact gaussianReal_singleton_zero)

lemma gauss2_lincomb_zero (α : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | Real.cos α * p.1 + Real.sin α * p.2 = 0} = 0 := by
  let S : Set (ℝ × ℝ) := {p | Real.cos α * p.1 + Real.sin α * p.2 = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  rw [← lintegral_indicator_one hS, lintegral_gauss2_eq_polar _ (measurable_indicator_one hS)]
  have hcongr : ∫⁻ q in polarCoord.target,
      ENNReal.ofReal (q.1 * (2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2) / 2)) *
        S.indicator 1 (polarCoord.symm q) =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (q.1 * Real.exp (-(q.1 ^ 2) / 2)) *
          (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            {θ : ℝ | Real.cos (θ - α) = 0}.indicator 1 q.2) := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq => ?_
    have hr : 0 < q.1 := hq.1
    have hval : Real.cos α * (polarCoord.symm q).1 + Real.sin α * (polarCoord.symm q).2 =
        q.1 * Real.cos (q.2 - α) := by
      simp only [polarCoord_symm_apply, Real.cos_sub]; ring
    have hiff : polarCoord.symm q ∈ S ↔ Real.cos (q.2 - α) = 0 := by
      change Real.cos α * (polarCoord.symm q).1 + Real.sin α * (polarCoord.symm q).2 = 0 ↔
        Real.cos (q.2 - α) = 0
      rw [hval, mul_eq_zero, or_iff_right hr.ne']
    have hprod : ENNReal.ofReal (q.1 * (2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2) / 2)) =
        ENNReal.ofReal (q.1 * Real.exp (-(q.1 ^ 2) / 2)) * ENNReal.ofReal (2 * Real.pi)⁻¹ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_nonneg _))]
      congr 1; ring
    rw [hprod]
    by_cases h : Real.cos (q.2 - α) = 0
    · rw [Set.indicator_of_mem (hiff.mpr h),
        Set.indicator_of_mem (show q.2 ∈ {θ : ℝ | Real.cos (θ - α) = 0} from h)]
      simp [mul_assoc]
    · rw [Set.indicator_of_notMem (mt hiff.mp h),
        Set.indicator_of_notMem (show q.2 ∉ {θ : ℝ | Real.cos (θ - α) = 0} from h)]
      simp
  rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hA : MeasurableSet {θ : ℝ | Real.cos (θ - α) = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)))
    (g := fun θ : ℝ => ENNReal.ofReal (2 * Real.pi)⁻¹ *
      {θ : ℝ | Real.cos (θ - α) = 0}.indicator 1 θ)
    (by fun_prop) (measurable_const.mul (measurable_indicator_one hA)).aemeasurable,
    lintegral_r_exp_Ioi, one_mul]
  rw [lintegral_const_mul _ (measurable_indicator_one hA), lintegral_indicator_one hA,
    Measure.restrict_apply hA]
  have hzero : volume ({θ : ℝ | Real.cos (θ - α) = 0} ∩ Set.Ioo (-Real.pi) Real.pi) = 0 := by
    have hsub : {θ : ℝ | Real.cos (θ - α) = 0} ⊆
        ⋃ k : ℤ, {α + ((2 * (k : ℝ) + 1) * Real.pi / 2)} := by
      intro θ hθ
      rw [Set.mem_ofPred_eq, Real.cos_eq_zero_iff] at hθ
      rcases hθ with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, by simp only [Set.mem_singleton_iff]; linarith⟩
    have hmeas0 : volume (⋃ k : ℤ, ({α + ((2 * (k : ℝ) + 1) * Real.pi / 2)} : Set ℝ)) = 0 :=
      measure_iUnion_null fun k => Real.volume_singleton
    exact measure_mono_null (Set.inter_subset_left.trans hsub) hmeas0
  rw [hzero, mul_zero]

lemma stdGauss_prod_ae_ne_zero {n : ℕ} (hn : 0 < n) (α : ℝ) :
    ∀ᵐ p ∂((stdGauss n).prod (stdGauss n)),
      p.1 ≠ 0 ∧ (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i) ≠ 0 := by
  have h1 : ∀ᵐ p ∂((stdGauss n).prod (stdGauss n)), p.1 ≠ 0 := by
    have hmp := MeasureTheory.measurePreserving_fst (μ := stdGauss n) (ν := stdGauss n)
    have h0 : ((stdGauss n).prod (stdGauss n)) {p | p.1 = 0} = 0 := by
      have : {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 = 0} = Prod.fst ⁻¹' {0} := rfl
      rw [this, hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
      exact stdGauss_singleton_zero hn
    exact compl_mem_ae_iff.mpr h0
  have h2 : ∀ᵐ p ∂((stdGauss n).prod (stdGauss n)),
      (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i) ≠ 0 := by
    let ev : (Fin n → ℝ) × (Fin n → ℝ) → ℝ × ℝ := fun p => (p.1 ⟨0, hn⟩, p.2 ⟨0, hn⟩)
    have hmp : MeasurePreserving ev ((stdGauss n).prod (stdGauss n))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) ⟨0, hn⟩).prod
        (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) ⟨0, hn⟩)
    have hsub : {p : (Fin n → ℝ) × (Fin n → ℝ) |
        (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i) = 0} ⊆
        ev ⁻¹' {q : ℝ × ℝ | Real.cos α * q.1 + Real.sin α * q.2 = 0} := by
      intro p hp
      have := congr_fun hp ⟨0, hn⟩
      simpa [ev] using this
    have hS : MeasurableSet {q : ℝ × ℝ | Real.cos α * q.1 + Real.sin α * q.2 = 0} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have h0 : ((stdGauss n).prod (stdGauss n))
        {p | (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i) = 0} = 0 :=
      measure_mono_null hsub (by
        rw [hmp.measure_preimage hS.nullMeasurableSet]
        exact gauss2_lincomb_zero α)
    exact compl_mem_ae_iff.mpr h0
  exact h1.and h2

lemma stdGauss_sign_neg_eq_theta {n : ℕ} (u v : Fin n → ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (stdGauss n) {g : Fin n → ℝ | (∑ i, g i * u i) * (∑ i, g i * v i) < 0} =
      ENNReal.ofReal (theta u v / Real.pi) := by
  let α := theta u v
  let ru := eucNorm u
  let rv := eucNorm v
  have hru : 0 < ru := eucNorm_pos hu
  have hrv : 0 < rv := eucNorm_pos hv
  have hcos : Real.cos α = (∑ i, u i * v i) / (ru * rv) := cos_theta_eq hu hv
  have hmap : (stdGauss n).map (fun g : Fin n → ℝ => (∑ i, g i * u i, ∑ i, g i * v i)) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ => (ru * q.1, rv * (Real.cos α * q.1 + Real.sin α * q.2))) := by
    apply Measure.ext_of_charFunDual
    funext L
    have hlhs := cf_proj u v 1 L
    change charFunDual ((Measure.pi fun _ : Fin n => gaussianReal 0 1).map _) L = _
    rw [hlhs]
    rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
    let t1 := ru * L (1, 0) + rv * Real.cos α * L (0, 1)
    let t2 := rv * Real.sin α * L (0, 1)
    have hL (q : ℝ × ℝ) : L (ru * q.1, rv * (Real.cos α * q.1 + Real.sin α * q.2)) =
        t1 * q.1 + t2 * q.2 := by
      rw [show (ru * q.1, rv * (Real.cos α * q.1 + Real.sin α * q.2)) =
          (ru * q.1) • ((1, 0) : ℝ × ℝ) +
          (rv * (Real.cos α * q.1 + Real.sin α * q.2)) • ((0, 1) : ℝ × ℝ) by ext <;> simp]
      simp only [map_add, map_smul, smul_eq_mul, t1, t2]; ring
    simp_rw [hL, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [integral_prod _ (by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun q => ?_)
      rw [← Complex.exp_add]; simp [Complex.norm_exp])]
    simp_rw [integral_const_mul, integral_mul_const]
    have e (c : ℝ) : (∫ z : ℝ, Complex.exp (↑(c * z) * Complex.I) ∂gaussianReal 0 1) =
        Complex.exp (-(c : ℂ) ^ 2 / 2) := by
      simpa [charFun_apply_real, sub_eq_add_neg, neg_div, neg_mul] using
        (charFun_gaussianReal (μ := 0) (v := 1) c)
    rw [e t1, e t2, ← Complex.exp_add]
    congr 1
    have hquad : (∑ i, (u i * L (1, 0) + v i * L (0, 1)) ^ 2) = t1 ^ 2 + t2 ^ 2 := by
      have hterm : ∀ i, (u i * L (1, 0) + v i * L (0, 1)) ^ 2 =
          u i ^ 2 * L (1, 0) ^ 2 + u i * v i * (2 * L (1, 0) * L (0, 1)) +
          v i ^ 2 * L (0, 1) ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hru2 : ru ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt (sum_sq_pos hu).le
      have hrv2 : rv ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt (sum_sq_pos hv).le
      have hruv : ru * rv * Real.cos α = ∑ i, u i * v i := by
        rw [hcos]; field_simp [hru.ne', hrv.ne']
      have hsc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      dsimp [t1, t2]
      calc (∑ i, u i ^ 2) * L (1, 0) ^ 2 + (∑ i, u i * v i) * (2 * L (1, 0) * L (0, 1)) +
            (∑ i, v i ^ 2) * L (0, 1) ^ 2
          = ru ^ 2 * L (1, 0) ^ 2 + (ru * rv * Real.cos α) * (2 * L (1, 0) * L (0, 1)) +
            rv ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) * L (0, 1) ^ 2 := by
              rw [hru2, hrv2, hruv, hsc]; ring
        _ = _ := by ring
    simp only [NNReal.coe_one, one_mul, hquad]
    push_cast; ring
  let S : Set (ℝ × ℝ) := {p | p.1 * p.2 < 0}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have h1 : (stdGauss n) {g | (∑ i, g i * u i) * (∑ i, g i * v i) < 0} =
      ((stdGauss n).map (fun g : Fin n → ℝ => (∑ i, g i * u i, ∑ i, g i * v i))) S := by
    rw [Measure.map_apply (proj_meas u v) hS]; rfl
  rw [h1, hmap, Measure.map_apply (by fun_prop) hS]
  have hpre : (fun q : ℝ × ℝ => (ru * q.1, rv * (Real.cos α * q.1 + Real.sin α * q.2))) ⁻¹' S =
      {q : ℝ × ℝ | q.1 * (Real.cos α * q.1 + Real.sin α * q.2) < 0} := by
    ext q
    simp only [Set.mem_preimage, S, Set.mem_setOf_eq]
    have hmul : ru * q.1 * (rv * (Real.cos α * q.1 + Real.sin α * q.2)) =
        (ru * rv) * (q.1 * (Real.cos α * q.1 + Real.sin α * q.2)) := by ring
    rw [hmul, mul_neg_iff]
    have hpos : 0 < ru * rv := mul_pos hru hrv
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; linarith
    · intro h; exact Or.inl ⟨hpos, h⟩
  rw [hpre]
  exact gauss2_sign_neg_measure α (Real.arccos_nonneg _) (Real.arccos_le_pi _)

lemma stdGauss_map_dot {n : ℕ} (g : Fin n → ℝ) :
    (stdGauss n).map (fun u : Fin n → ℝ => ∑ i, g i * u i) =
      (gaussianReal 0 1).map (fun z : ℝ => eucNorm g * z) := by
  apply Measure.ext_of_charFun
  funext t
  have hprod_exp : ∀ u : Fin n → ℝ,
      Complex.exp (↑(t * ∑ i, g i * u i) * Complex.I) =
      ∏ i : Fin n, Complex.exp (↑(t * (g i * u i)) * Complex.I) := by
    intro u
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (by fun_prop : Measurable (fun u : Fin n → ℝ => ∑ i, g i * u i)).aemeasurable (by fun_prop),
    integral_map (by fun_prop : Measurable (fun z : ℝ => eucNorm g * z)).aemeasurable (by fun_prop)]
  have hlhs_rw : (∫ u : Fin n → ℝ, Complex.exp (↑t * ↑(∑ i, g i * u i) * Complex.I) ∂stdGauss n) =
      ∫ u : Fin n → ℝ, ∏ i : Fin n, Complex.exp (↑(t * (g i * u i)) * Complex.I) ∂stdGauss n := by
    congr 1; funext u
    rw [← Complex.ofReal_mul, hprod_exp]
  have hrhs_rw : (∫ z : ℝ, Complex.exp (↑t * ↑(eucNorm g * z) * Complex.I) ∂gaussianReal 0 1) =
      ∫ z : ℝ, Complex.exp (↑(t * (eucNorm g * z)) * Complex.I) ∂gaussianReal 0 1 := by
    congr 1; funext z; rw [← Complex.ofReal_mul]
  rw [hlhs_rw, hrhs_rw]
  rw [show stdGauss n = Measure.pi fun _ : Fin n => gaussianReal 0 1 from rfl]
  rw [integral_fintype_prod_eq_prod
    (fun i (z : ℝ) => Complex.exp (↑(t * (g i * z)) * Complex.I))]
  have e (c : ℝ) : (∫ z : ℝ, Complex.exp (↑(c * z) * Complex.I) ∂gaussianReal 0 1) =
      Complex.exp (-(c : ℂ) ^ 2 / 2) := by
    simpa [charFun_apply_real, sub_eq_add_neg, neg_div, neg_mul] using
      (charFun_gaussianReal (μ := 0) (v := 1) c)
  have h1 : ∀ i : Fin n, (∫ z : ℝ, Complex.exp (↑(t * (g i * z)) * Complex.I) ∂gaussianReal 0 1) =
      Complex.exp (-((t * g i : ℝ) : ℂ) ^ 2 / 2) := by
    intro i
    simpa [mul_assoc] using e (t * g i)
  simp_rw [h1]
  have h2 : (∫ z : ℝ, Complex.exp (↑(t * (eucNorm g * z)) * Complex.I) ∂gaussianReal 0 1) =
      Complex.exp (-((t * eucNorm g : ℝ) : ℂ) ^ 2 / 2) := by
    simpa [mul_assoc] using e (t * eucNorm g)
  rw [h2, ← Complex.exp_sum, ← Finset.sum_div]
  congr 1
  have hnorm : ∑ i, (t * g i) ^ 2 = (t * eucNorm g) ^ 2 := by
    have : ∀ i, (t * g i) ^ 2 = t ^ 2 * g i ^ 2 := fun i => by ring
    simp_rw [this, ← Finset.mul_sum]
    unfold eucNorm
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (g i))]
  have hnormC : ∑ i : Fin n, -((t * g i : ℝ) : ℂ) ^ 2 = -((t * eucNorm g : ℝ) : ℂ) ^ 2 := by
    rw [Finset.sum_neg_distrib]
    norm_cast
    rw [hnorm]
  rw [hnormC]

lemma stdGauss_prod_sign_neg_fixed_g {n : ℕ} (g : Fin n → ℝ) (hg : g ≠ 0)
    (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    ((stdGauss n).prod (stdGauss n))
      {p | (∑ i, g i * p.1 i) * (∑ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i)) < 0} =
      ENNReal.ofReal (α / Real.pi) := by
  let L : (Fin n → ℝ) → ℝ := fun u => ∑ i, g i * u i
  have hL_meas : Measurable L := by unfold L; fun_prop
  have hmap : ((stdGauss n).prod (stdGauss n)).map (Prod.map L L) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (Prod.map (fun z : ℝ => eucNorm g * z) (fun z : ℝ => eucNorm g * z)) := by
    rw [← Measure.map_prod_map _ _ hL_meas hL_meas,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      stdGauss_map_dot g]
  let S : Set (ℝ × ℝ) := {q | q.1 * (Real.cos α * q.1 + Real.sin α * q.2) < 0}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hpre1 : {p : (Fin n → ℝ) × (Fin n → ℝ) |
      (∑ i, g i * p.1 i) * (∑ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i)) < 0} =
      Prod.map L L ⁻¹' S := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.map, S, L]
    have hlin : ∑ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i) =
        Real.cos α * (∑ i, g i * p.1 i) + Real.sin α * (∑ i, g i * p.2 i) := by
      have : ∀ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i) =
          Real.cos α * (g i * p.1 i) + Real.sin α * (g i * p.2 i) := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlin]
  rw [hpre1, ← Measure.map_apply (hL_meas.prodMap hL_meas) hS, hmap,
    Measure.map_apply (by fun_prop) hS]
  have hr : 0 < eucNorm g := eucNorm_pos hg
  have hpre2 : Prod.map (fun z : ℝ => eucNorm g * z) (fun z : ℝ => eucNorm g * z) ⁻¹' S = S := by
    ext q
    simp only [Set.mem_preimage, Prod.map, S, Set.mem_ofPred_eq]
    have hmul : eucNorm g * q.1 * (Real.cos α * (eucNorm g * q.1) + Real.sin α * (eucNorm g * q.2)) =
        eucNorm g ^ 2 * (q.1 * (Real.cos α * q.1 + Real.sin α * q.2)) := by ring
    rw [hmul, mul_neg_iff]
    have hr2 : 0 < eucNorm g ^ 2 := sq_pos_of_pos hr
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; linarith
    · intro h; exact Or.inl ⟨hr2, h⟩
  rw [hpre2]
  exact gauss2_sign_neg_measure α hα0 hαπ

lemma expectation_stdGauss_prod {n : ℕ} (hn : 0 < n) (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    ∫ p, theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i)
      ∂((stdGauss n).prod (stdGauss n)) = α := by
  let ν := (stdGauss n).prod (stdGauss n)
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun p => theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i)
  let E : Set ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) :=
    {x | (∑ i, x.1 i * x.2.1 i) * (∑ i, x.1 i * (Real.cos α * x.2.1 i + Real.sin α * x.2.2 i)) < 0}
  have hE : MeasurableSet E := measurableSet_lt (by fun_prop) measurable_const
  have hmeas_ind : Measurable (E.indicator (1 : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) → ℝ≥0∞)) :=
    measurable_indicator_one hE
  have htonelli := lintegral_lintegral_swap
    (f := fun (g : Fin n → ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) =>
      E.indicator (1 : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) → ℝ≥0∞) (g, p))
    (μ := stdGauss n) (ν := ν) hmeas_ind.aemeasurable
  have hlhs : ∫⁻ p, (∫⁻ g, E.indicator (1 : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) → ℝ≥0∞)
        (g, p) ∂stdGauss n) ∂ν =
      ∫⁻ p, ENNReal.ofReal (Φ p / Real.pi) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [stdGauss_prod_ae_ne_zero hn α] with p ⟨hp1, hp2⟩
    have hset : (fun g : Fin n → ℝ =>
        E.indicator (1 : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) → ℝ≥0∞) (g, p)) =
        {g : Fin n → ℝ | (∑ i, g i * p.1 i) *
          (∑ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i)) < 0}.indicator 1 := by
      funext g
      by_cases h : (g, p) ∈ E
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show g ∈ {g : Fin n → ℝ |
          (∑ i, g i * p.1 i) * (∑ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i)) < 0} from h)]
        rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show g ∉ {g : Fin n → ℝ |
          (∑ i, g i * p.1 i) * (∑ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i)) < 0} from h)]
    rw [hset, lintegral_indicator_one (measurableSet_lt (by fun_prop) measurable_const)]
    exact stdGauss_sign_neg_eq_theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i) hp1 hp2
  have hrhs : ∫⁻ g, (∫⁻ p, E.indicator (1 : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) → ℝ≥0∞)
        (g, p) ∂ν) ∂stdGauss n =
      ENNReal.ofReal (α / Real.pi) := by
    have hae : ∀ᵐ g ∂stdGauss n,
        (∫⁻ p, E.indicator (1 : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) → ℝ≥0∞) (g, p) ∂ν) =
        ENNReal.ofReal (α / Real.pi) := by
      filter_upwards [compl_mem_ae_iff.mpr (stdGauss_singleton_zero hn)] with g hg
      have hgne : g ≠ 0 := by simpa using hg
      have hset : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          E.indicator (1 : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) → ℝ≥0∞) (g, p)) =
          {p : (Fin n → ℝ) × (Fin n → ℝ) | (∑ i, g i * p.1 i) *
            (∑ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i)) < 0}.indicator 1 := by
        funext p
        by_cases h : (g, p) ∈ E
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show p ∈ {p : (Fin n → ℝ) × (Fin n → ℝ) |
            (∑ i, g i * p.1 i) * (∑ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i)) < 0} from h)]
          rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show p ∉ {p : (Fin n → ℝ) × (Fin n → ℝ) |
            (∑ i, g i * p.1 i) * (∑ i, g i * (Real.cos α * p.1 i + Real.sin α * p.2 i)) < 0} from h)]
      rw [hset, lintegral_indicator_one (measurableSet_lt (by fun_prop) measurable_const)]
      exact stdGauss_prod_sign_neg_fixed_g g hgne α hα0 hαπ
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have heq : ∫⁻ p, ENNReal.ofReal (Φ p / Real.pi) ∂ν = ENNReal.ofReal (α / Real.pi) :=
    hlhs.symm.trans (htonelli.symm.trans hrhs)
  have hnn : 0 ≤ᵐ[ν] fun p => Φ p / Real.pi :=
    ae_of_all _ fun p => div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  have hmeas_div : AEStronglyMeasurable (fun p => Φ p / Real.pi) ν :=
    (by unfold Φ theta; fun_prop : Measurable (fun p => Φ p / Real.pi)).aestronglyMeasurable
  have hint_div : ∫ p, Φ p / Real.pi ∂ν = α / Real.pi := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas_div, heq,
      ENNReal.toReal_ofReal (div_nonneg hα0 Real.pi_pos.le)]
  rw [integral_div] at hint_div
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  exact (div_left_inj' hpi).mp hint_div

-- Block 2d: Degenerate cases alpha = 0, alpha = pi, and n = 1
lemma law_stdGauss_prod_zero {n : ℕ} (hn : 0 < n) :
    ((stdGauss n).prod (stdGauss n)).map
      (fun p => theta p.1 (fun i => Real.cos 0 * p.1 i + Real.sin 0 * p.2 i)) =
    Measure.dirac 0 := by
  have hae : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      theta p.1 (fun i => Real.cos 0 * p.1 i + Real.sin 0 * p.2 i)) =ᵐ[(stdGauss n).prod (stdGauss n)]
      fun _ => (0 : ℝ) := by
    filter_upwards [stdGauss_prod_ae_ne_zero hn 0] with p ⟨hp1, _⟩
    have hss : 0 < ∑ i, p.1 i ^ 2 := sum_sq_pos hp1
    simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero, theta]
    have hsq : Real.sqrt (∑ i, p.1 i ^ 2) * Real.sqrt (∑ i, p.1 i ^ 2) = ∑ i, p.1 i ^ 2 :=
      Real.mul_self_sqrt hss.le
    have hnum : ∑ i, p.1 i * p.1 i = ∑ i, p.1 i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hnum, hsq, div_self hss.ne', Real.arccos_one]
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

lemma law_stdGauss_prod_pi {n : ℕ} (hn : 0 < n) :
    ((stdGauss n).prod (stdGauss n)).map
      (fun p => theta p.1 (fun i => Real.cos Real.pi * p.1 i + Real.sin Real.pi * p.2 i)) =
    Measure.dirac Real.pi := by
  have hae : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      theta p.1 (fun i => Real.cos Real.pi * p.1 i + Real.sin Real.pi * p.2 i)) =ᵐ[(stdGauss n).prod (stdGauss n)]
      fun _ => Real.pi := by
    filter_upwards [stdGauss_prod_ae_ne_zero hn Real.pi] with p ⟨hp1, _⟩
    have hss : 0 < ∑ i, p.1 i ^ 2 := sum_sq_pos hp1
    simp only [Real.cos_pi, neg_mul, one_mul, Real.sin_pi, zero_mul, add_zero, theta]
    have hsq2 : ∑ i, (-p.1 i) ^ 2 = ∑ i, p.1 i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; ring
    have hsq : Real.sqrt (∑ i, p.1 i ^ 2) * Real.sqrt (∑ i, (-p.1 i) ^ 2) = ∑ i, p.1 i ^ 2 := by
      rw [hsq2]; exact Real.mul_self_sqrt hss.le
    have hnum : ∑ i, p.1 i * (-p.1 i) = -(∑ i, p.1 i ^ 2) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hnum, hsq, neg_div, div_self hss.ne', Real.arccos_neg_one]
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

lemma law_stdGauss_prod_one {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    ((stdGauss 1).prod (stdGauss 1)).map
      (fun p => theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i)) =
    ENNReal.ofReal (1 - α / Real.pi) • Measure.dirac 0 +
      ENNReal.ofReal (α / Real.pi) • Measure.dirac Real.pi := by
  classical
  let ev : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ × ℝ := fun p => (p.1 0, p.2 0)
  have hmp : MeasurePreserving ev ((stdGauss 1).prod (stdGauss 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) (0 : Fin 1)).prod
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) (0 : Fin 1))
  let g : ℝ × ℝ → ℝ := fun q =>
    Real.arccos ((q.1 * (Real.cos α * q.1 + Real.sin α * q.2)) /
      (|q.1| * |Real.cos α * q.1 + Real.sin α * q.2|))
  have hcomp : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
      theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i)) = g ∘ ev := by
    funext p
    simp [theta, g, ev, Real.sqrt_sq_eq_abs]
  rw [hcomp, ← Measure.map_map (by unfold g; fun_prop) (by unfold ev; fun_prop), hmp.map_eq]
  let γ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let Sneg : Set (ℝ × ℝ) := {q | q.1 * (Real.cos α * q.1 + Real.sin α * q.2) < 0}
  let Spos : Set (ℝ × ℝ) := {q | 0 < q.1 * (Real.cos α * q.1 + Real.sin α * q.2)}
  let Szero : Set (ℝ × ℝ) := {q | q.1 * (Real.cos α * q.1 + Real.sin α * q.2) = 0}
  have hSneg_meas : MeasurableSet Sneg := measurableSet_lt (by fun_prop) measurable_const
  have hSpos_meas : MeasurableSet Spos := measurableSet_lt measurable_const (by fun_prop)
  have hSzero_null : γ Szero = 0 := by
    have hsub : Szero ⊆ (Prod.fst ⁻¹' {0}) ∪ {q : ℝ × ℝ | Real.cos α * q.1 + Real.sin α * q.2 = 0} := by
      intro q hq
      rcases mul_eq_zero.mp hq with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    refine measure_mono_null hsub (measure_union_null ?_ (gauss2_lincomb_zero α))
    rw [(MeasureTheory.measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).measure_preimage
      (measurableSet_singleton 0).nullMeasurableSet]
    exact gaussianReal_singleton_zero
  have hneg_val : γ Sneg = ENNReal.ofReal (α / Real.pi) :=
    gauss2_sign_neg_measure α hα0.le hαπ.le
  have hpos_val : γ Spos = ENNReal.ofReal (1 - α / Real.pi) := by
    have huniv : γ Spos + γ Sneg = 1 := by
      have hae : ((Spos ∪ Sneg) : Set (ℝ × ℝ)) =ᵐ[γ] (Set.univ : Set (ℝ × ℝ)) := by
        filter_upwards [compl_mem_ae_iff.mpr hSzero_null] with q hq
        simp only [Set.mem_compl_iff, Szero, Set.mem_ofPred_eq] at hq
        rw [eq_iff_iff]
        change q ∈ Spos ∪ Sneg ↔ q ∈ Set.univ
        simp only [Set.mem_union, Spos, Sneg, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (lt_or_gt_of_ne hq).symm
      rw [← measure_union (Set.disjoint_iff.mpr fun q ⟨h1, h2⟩ =>
        lt_asymm (Set.mem_ofPred_eq.mp h1) (Set.mem_ofPred_eq.mp h2)) hSneg_meas,
        measure_congr hae, measure_univ]
    have hle : α / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hαπ.le
    have hnn : 0 ≤ α / Real.pi := div_nonneg hα0.le Real.pi_pos.le
    rw [hneg_val] at huniv
    have hadd : ENNReal.ofReal (1 - α / Real.pi) + ENNReal.ofReal (α / Real.pi) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hnn]
      norm_num
    have hfin : ENNReal.ofReal (α / Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.add_left_inj hfin).mp (huniv.trans hadd.symm)
  ext S hS
  rw [Measure.map_apply (by unfold g; fun_prop) hS]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  have hae : (g ⁻¹' S : Set (ℝ × ℝ)) =ᵐ[γ] (((g ⁻¹' S) ∩ Spos) ∪ ((g ⁻¹' S) ∩ Sneg) : Set (ℝ × ℝ)) := by
    filter_upwards [compl_mem_ae_iff.mpr hSzero_null] with q hq
    simp only [Set.mem_compl_iff, Szero, Set.mem_ofPred_eq] at hq
    rw [eq_iff_iff]
    change q ∈ g ⁻¹' S ↔ q ∈ (g ⁻¹' S ∩ Spos) ∪ (g ⁻¹' S ∩ Sneg)
    simp only [Set.mem_union, Set.mem_inter_iff, Spos, Sneg, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [hgt, not_lt.mpr hgt.le]
  rw [measure_congr hae, measure_union]
  · have h1 : (g ⁻¹' S) ∩ Spos = if (0 : ℝ) ∈ S then Spos else ∅ := by
      ext q
      by_cases h0 : (0 : ℝ) ∈ S
      · simp only [if_pos h0, Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
        intro hq
        have hgq : g q = 0 := by
          dsimp [g]
          rw [← abs_mul, abs_of_pos hq, div_self hq.ne', Real.arccos_one]
        rwa [hgq]
      · simp only [if_neg h0, Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hmem hq
        have hgq : g q = 0 := by
          dsimp [g]
          rw [← abs_mul, abs_of_pos hq, div_self hq.ne', Real.arccos_one]
        rw [hgq] at hmem
        exact h0 hmem
    have h2 : (g ⁻¹' S) ∩ Sneg = if Real.pi ∈ S then Sneg else ∅ := by
      ext q
      by_cases hpi : Real.pi ∈ S
      · simp only [if_pos hpi, Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
        intro hq
        have hgq : g q = Real.pi := by
          dsimp [g]
          rw [← abs_mul, abs_of_neg hq, div_neg, div_self hq.ne, Real.arccos_neg_one]
        rwa [hgq]
      · simp only [if_neg hpi, Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hmem hq
        have hgq : g q = Real.pi := by
          dsimp [g]
          rw [← abs_mul, abs_of_neg hq, div_neg, div_self hq.ne, Real.arccos_neg_one]
        rw [hgq] at hmem
        exact hpi hmem
    rw [h1, h2]
    by_cases h0 : (0 : ℝ) ∈ S <;> by_cases hpi : Real.pi ∈ S <;>
      simp [h0, hpi, hpos_val, hneg_val]
  · exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (Set.disjoint_iff.mpr fun q ⟨h1, h2⟩ =>
        lt_asymm (Set.mem_ofPred_eq.mp h1) (Set.mem_ofPred_eq.mp h2))
  · exact (hS.preimage (by unfold g; fun_prop)).inter hSneg_meas

-- Block 3: Householder orthogonal invariance of stdGauss n
lemma charFunDual_stdGauss (n : ℕ) (L : StrongDual ℝ (Fin n → ℝ)) :
    charFunDual (stdGauss n) L =
      Complex.exp (-(∑ i, (L (Pi.single i 1)) ^ 2 : ℝ) / 2) := by
  have hL (w : Fin n → ℝ) : L w = ∑ i, L (Pi.single i 1) * w i := by
    have hw : w = ∑ i, w i • Pi.single i (1 : ℝ) := by
      ext i; rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hw]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _; rw [map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_apply]
  have hexp_L : ∀ w : Fin n → ℝ,
      Complex.exp (↑(L w) * Complex.I) =
      ∏ i : Fin n, Complex.exp (↑(L (Pi.single i 1) * w i) * Complex.I) := by
    intro w
    rw [hL w, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp_L]
  rw [show stdGauss n = Measure.pi fun _ : Fin n => gaussianReal 0 1 from rfl]
  rw [integral_fintype_prod_eq_prod
    (fun i (z : ℝ) => Complex.exp (↑(L (Pi.single i 1) * z) * Complex.I))]
  have e (i : Fin n) : (∫ z : ℝ, Complex.exp (↑(L (Pi.single i 1) * z) * Complex.I)
      ∂gaussianReal 0 1) = Complex.exp (-(L (Pi.single i 1) : ℂ) ^ 2 / 2) := by
    simpa [charFun_apply_real, sub_eq_add_neg, neg_div, neg_mul] using
      (charFun_gaussianReal (μ := 0) (v := 1) (L (Pi.single i 1)))
  simp_rw [e]
  rw [← Complex.exp_sum, ← Finset.sum_div]
  simp [neg_div]

noncomputable def householder {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  let r := eucNorm u
  let e0 : Fin n → ℝ := fun i => if i = ⟨0, hn⟩ then 1 else 0
  let v : Fin n → ℝ := fun i => u i - r * e0 i
  let d := ∑ i, v i ^ 2
  if d = 0 then w
  else fun i => w i - (2 * (∑ j, v j * w j) / d) * v i

lemma householder_inner {n : ℕ} (hn : 0 < n) (u x y : Fin n → ℝ) :
    ∑ i, householder hn u x i * householder hn u y i = ∑ i, x i * y i := by
  unfold householder
  dsimp only
  split_ifs with hd
  · rfl
  · set r := eucNorm u
    set e0 : Fin n → ℝ := fun i => if i = ⟨0, hn⟩ then 1 else 0
    set v : Fin n → ℝ := fun i => u i - r * e0 i
    set d := ∑ i, v i ^ 2
    set vx := ∑ j, v j * x j
    set vy := ∑ j, v j * y j
    have hterm : ∀ i, (x i - 2 * vx / d * v i) * (y i - 2 * vy / d * v i) =
        x i * y i - (2 * vy / d) * (v i * x i) - (2 * vx / d) * (v i * y i) +
        (4 * vx * vy / d ^ 2) * v i ^ 2 := fun i => by ring
    change ∑ i, (x i - 2 * vx / d * v i) * (y i - 2 * vy / d * v i) = ∑ i, x i * y i
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i, x i * y i) - 2 * vy / d * vx - 2 * vx / d * vy + 4 * vx * vy / d ^ 2 * d =
      ∑ i, x i * y i
    field_simp [hd]
    ring

lemma householder_theta {n : ℕ} (hn : 0 < n) (u x y : Fin n → ℝ) :
    theta (householder hn u x) (householder hn u y) = theta x y := by
  unfold theta
  have h1 := householder_inner hn u x y
  have h2 : ∑ i, householder hn u x i ^ 2 = ∑ i, x i ^ 2 := by
    simpa [sq] using householder_inner hn u x x
  have h3 : ∑ i, householder hn u y i ^ 2 = ∑ i, y i ^ 2 := by
    simpa [sq] using householder_inner hn u y y
  rw [h1, h2, h3]

lemma householder_add_smul {n : ℕ} (hn : 0 < n) (u x y : Fin n → ℝ) (a b : ℝ) :
    householder hn u (fun i => a * x i + b * y i) =
      fun i => a * householder hn u x i + b * householder hn u y i := by
  unfold householder
  dsimp only
  split_ifs with hd
  · rfl
  · funext i
    set r := eucNorm u
    set e0 : Fin n → ℝ := fun j => if j = ⟨0, hn⟩ then 1 else 0
    set v : Fin n → ℝ := fun j => u j - r * e0 j
    set d := ∑ j, v j ^ 2
    have hsum : ∑ j, v j * (a * x j + b * y j) =
        a * (∑ j, v j * x j) + b * (∑ j, v j * y j) := by
      have : ∀ j, v j * (a * x j + b * y j) = a * (v j * x j) + b * (v j * y j) :=
        fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]; ring

lemma householder_self {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) :
    householder hn u u = fun i => if i = ⟨0, hn⟩ then eucNorm u else 0 := by
  unfold householder
  dsimp only
  set r := eucNorm u
  set e0 : Fin n → ℝ := fun i => if i = ⟨0, hn⟩ then 1 else 0
  set v : Fin n → ℝ := fun i => u i - r * e0 i
  set d := ∑ i, v i ^ 2
  split_ifs with hd
  · funext i
    have hvi : v i = 0 := by
      have hle : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      have h0 : v i ^ 2 = 0 := le_antisymm (hd ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    have hui : u i = r * e0 i := sub_eq_zero.mp hvi
    rw [hui]; simp [e0]
  · have hr2 : r ^ 2 = ∑ i, u i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
    have he0_sq : ∑ i, e0 i ^ 2 = 1 := by simp [e0]
    have he0_u : ∑ i, e0 i * u i = u ⟨0, hn⟩ := by simp [e0]
    have hvu : ∑ i, v i * u i = r ^ 2 - r * u ⟨0, hn⟩ := by
      have : ∀ i, v i * u i = u i ^ 2 - r * (e0 i * u i) := fun i => by dsimp [v]; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, he0_u, hr2]
    have hd_eq : d = 2 * (r ^ 2 - r * u ⟨0, hn⟩) := by
      have : ∀ i, v i ^ 2 = u i ^ 2 - 2 * r * (e0 i * u i) + r ^ 2 * e0 i ^ 2 :=
        fun i => by dsimp [v]; ring
      dsimp [d]
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        he0_u, he0_sq, ← hr2]
      ring
    have hcoeff : 2 * (∑ j, v j * u j) / d = 1 := by
      rw [hvu, ← hd_eq, div_self hd]
    funext i
    rw [hcoeff, one_mul]
    change u i - (u i - r * (if i = ⟨0, hn⟩ then 1 else 0)) = _
    split_ifs <;> ring

lemma householder_meas {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) :
    Measurable (householder hn u) := by
  unfold householder
  dsimp only
  split_ifs
  · fun_prop
  · fun_prop

lemma stdGauss_map_householder {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) :
    (stdGauss n).map (householder hn u) = stdGauss n := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_stdGauss]
  rw [charFunDual_apply, integral_map (householder_meas hn u).aemeasurable (by fun_prop)]
  let c : Fin n → ℝ := fun i => L (Pi.single i 1)
  have hLw (w : Fin n → ℝ) : L (householder hn u w) = ∑ i, householder hn u c i * w i := by
    have h1 : L (householder hn u w) = ∑ i, c i * householder hn u w i := by
      have hw : householder hn u w = ∑ i, householder hn u w i • Pi.single i (1 : ℝ) := by
        ext i; rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hw]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _; rw [map_smul, smul_eq_mul, mul_comm]
    rw [h1]
    unfold householder
    dsimp only
    split_ifs with hd
    · rfl
    · set r := eucNorm u
      set e0 : Fin n → ℝ := fun i => if i = ⟨0, hn⟩ then 1 else 0
      set v : Fin n → ℝ := fun i => u i - r * e0 i
      set d := ∑ i, v i ^ 2
      have lhs_eq : ∑ i, c i * (w i - 2 * (∑ j, v j * w j) / d * v i) =
          (∑ i, c i * w i) - 2 / d * (∑ j, v j * w j) * (∑ i, c i * v i) := by
        have : ∀ i, c i * (w i - 2 * (∑ j, v j * w j) / d * v i) =
            c i * w i - (2 / d * (∑ j, v j * w j)) * (c i * v i) := fun i => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have rhs_eq : ∑ i, (c i - 2 * (∑ j, v j * c j) / d * v i) * w i =
          (∑ i, c i * w i) - 2 / d * (∑ j, v j * c j) * (∑ i, v i * w i) := by
        have : ∀ i, (c i - 2 * (∑ j, v j * c j) / d * v i) * w i =
            c i * w i - (2 / d * (∑ j, v j * c j)) * (v i * w i) := fun i => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [lhs_eq, rhs_eq]
      have hcomm : ∑ i, c i * v i = ∑ j, v j * c j := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hcomm]; ring
  simp_rw [hLw, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [show stdGauss n = Measure.pi fun _ : Fin n => gaussianReal 0 1 from rfl]
  rw [integral_fintype_prod_eq_prod
    (fun i (z : ℝ) => Complex.exp (↑(householder hn u c i * z) * Complex.I))]
  have e (i : Fin n) : (∫ z : ℝ, Complex.exp (↑(householder hn u c i * z) * Complex.I)
      ∂gaussianReal 0 1) = Complex.exp (-(householder hn u c i : ℂ) ^ 2 / 2) := by
    simpa [charFun_apply_real, sub_eq_add_neg, neg_div, neg_mul] using
      (charFun_gaussianReal (μ := 0) (v := 1) (householder hn u c i))
  simp_rw [e]
  rw [← Complex.exp_sum, ← Finset.sum_div]
  have hnorm : ∑ i, householder hn u c i ^ 2 = ∑ i, c i ^ 2 := by
    simpa [sq] using householder_inner hn u c c
  have hnormC : ∑ i : Fin n, -(householder hn u c i : ℂ) ^ 2 =
      -((∑ i : Fin n, c i ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_neg_distrib, ← hnorm]
    push_cast
    rfl
  rw [hnormC]
  simp [c, neg_div]

-- Block 4: chi_k norm density by induction
lemma lintegral_chi_base (k : ℕ) (hk : 0 < k) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (k - 1) * Real.exp (-(r ^ 2) / 2)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2 - 1) * Real.Gamma ((k : ℝ) / 2)) := by
  have h := lintegral_pow_mul_exp_neg_mul_sq_Ioi (k - 1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (k - 1) * Real.exp (-(r ^ 2) / 2)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (k - 1) * Real.exp (-(1 / 2) * r ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    congr 1; ring_nf
  rw [hcongr, h]
  congr 1
  have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]; ring
  rw [hk1]
  have h2 : ((1 / 2 : ℝ) ^ (-(k : ℝ) / 2)) * (1 / 2) = (2 : ℝ) ^ ((k : ℝ) / 2 - 1) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num),
      neg_div, neg_neg, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
  rw [← h2]

lemma stdGauss_map_eucNorm : ∀ k : ℕ, 0 < k →
    (stdGauss k).map eucNorm = volume.withDensity (fun r => ENNReal.ofReal (chiPDF k r)) := by
  intro k hk
  induction k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · ext s hs
      rw [Measure.map_apply (by unfold eucNorm; fun_prop) hs,
        withDensity_apply _ hs]
      have heq : (stdGauss 1) (eucNorm ⁻¹' s) = (gaussianReal 0 1) (abs ⁻¹' s) := by
        have hmp : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (stdGauss 1) (gaussianReal 0 1) := by
          simpa [stdGauss] using (MeasureTheory.measurePreserving_eval
            (μ := fun _ : Fin 1 => gaussianReal 0 1) (0 : Fin 1))
        rw [← hmp.measure_preimage (hs.preimage measurable_abs).nullMeasurableSet]
        congr 1; ext x
        simp [eucNorm, Real.sqrt_sq_eq_abs]
      rw [heq, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (hs.preimage measurable_abs)]
      have hsplit : (∫⁻ x in abs ⁻¹' s, gaussianPDF 0 1 x) =
          (∫⁻ x in (abs ⁻¹' s) ∩ Set.Ioi 0, gaussianPDF 0 1 x) +
          (∫⁻ x in (abs ⁻¹' s) ∩ Set.Iio 0, gaussianPDF 0 1 x) := by
        have h0 : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
        have h1 : (abs ⁻¹' s : Set ℝ) =ᵐ[volume]
            (((abs ⁻¹' s) ∩ Set.Ioi 0) ∪ ((abs ⁻¹' s) ∩ Set.Iio 0) : Set ℝ) := by
          filter_upwards [compl_mem_ae_iff.mpr h0] with x hx
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
          rw [eq_iff_iff]
          change x ∈ abs ⁻¹' s ↔ x ∈ ((abs ⁻¹' s) ∩ Set.Ioi 0) ∪ ((abs ⁻¹' s) ∩ Set.Iio 0)
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio]
          rcases lt_or_gt_of_ne hx with hlt | hgt
          · simp [hlt, not_lt.mpr hlt.le]
          · simp [hgt, not_lt.mpr hgt.le]
        rw [setLIntegral_congr h1, lintegral_union ((hs.preimage measurable_abs).inter measurableSet_Iio)]
        exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right
          (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => lt_asymm (Set.mem_Ioi.mp h1) (Set.mem_Iio.mp h2))
      have hneg : (∫⁻ x in (abs ⁻¹' s) ∩ Set.Iio 0, gaussianPDF 0 1 x) =
          (∫⁻ x in (abs ⁻¹' s) ∩ Set.Ioi 0, gaussianPDF 0 1 x) := by
        rw [← lintegral_indicator ((hs.preimage measurable_abs).inter measurableSet_Iio),
          ← lintegral_indicator ((hs.preimage measurable_abs).inter measurableSet_Ioi)]
        rw [← lintegral_neg_eq_self]
        congr 1; funext x
        have hmem : -x ∈ (abs ⁻¹' s) ∩ Set.Iio 0 ↔ x ∈ (abs ⁻¹' s) ∩ Set.Ioi 0 := by
          simp [abs_neg]
        by_cases hx : x ∈ (abs ⁻¹' s) ∩ Set.Ioi 0
        · simp [hmem.mpr hx, hx, gaussianPDF, gaussianPDFReal]
        · simp [show -x ∉ (abs ⁻¹' s) ∩ Set.Iio 0 by rwa [hmem], hx]
      rw [hsplit, hneg, ← two_mul]
      rw [← lintegral_indicator hs, ← lintegral_indicator ((hs.preimage measurable_abs).inter measurableSet_Ioi),
        ← lintegral_const_mul _ ((measurable_gaussianPDF 0 1).indicator
          ((hs.preimage measurable_abs).inter measurableSet_Ioi))]
      congr 1; funext r
      by_cases hr : 0 < r
      · have hmem : r ∈ (abs ⁻¹' s) ∩ Set.Ioi 0 ↔ r ∈ s := by simp [abs_of_pos hr, hr]
        by_cases hrs : r ∈ s
        · simp only [Set.indicator_of_mem (hmem.mpr hrs), Set.indicator_of_mem hrs,
            chiPDF, if_pos hr, Nat.sub_self, pow_zero, mul_one, gaussianPDF, gaussianPDFReal,
            sub_zero, NNReal.coe_one]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          rw [Nat.cast_one, Real.Gamma_one_half_eq]
          have h2 : (2 : ℝ) ^ (1 - (1 : ℝ) / 2) = Real.sqrt 2 := by
            rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.sqrt_eq_rpow]
          rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
          have hsq2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
          field_simp [hsq2ne, hsqp]
          linarith [hsq2]
        · simp [show r ∉ (abs ⁻¹' s) ∩ Set.Ioi 0 by rwa [hmem], hrs]
      · have hnot : r ∉ (abs ⁻¹' s) ∩ Set.Ioi 0 := fun h => hr h.2
        by_cases hrs : r ∈ s <;> simp [hnot, hrs, chiPDF, hr]
    · specialize ih hkpos
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (0 : Fin (k + 1))
      have hmp : MeasurePreserving e (stdGauss (k + 1)) ((gaussianReal 0 1).prod (stdGauss k)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
      have hnorm_e : ∀ w : Fin (k + 1) → ℝ,
          eucNorm w = Real.sqrt ((eucNorm (e w).2) ^ 2 + (e w).1 ^ 2) := by
        intro w
        unfold eucNorm
        congr 1
        rw [Fin.sum_univ_succ, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), add_comm]
        rfl
      have hstep : ∀ s : Set ℝ, MeasurableSet s →
          (stdGauss (k + 1)).map eucNorm s =
            (∫⁻ φ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
              ENNReal.ofReal ((2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) *
                (Real.sqrt (2 * Real.pi))⁻¹ * (Real.cos φ) ^ (k - 1))) *
            (∫⁻ ρ in Set.Ioi (0 : ℝ), s.indicator
              (fun ρ => ENNReal.ofReal (ρ ^ k * Real.exp (-(ρ ^ 2) / 2))) ρ) := by
        intro s hs
        rw [Measure.map_apply (by unfold eucNorm; fun_prop) hs]
        have hpre : eucNorm ⁻¹' s = e ⁻¹' ((fun p : ℝ × (Fin k → ℝ) =>
            Real.sqrt (eucNorm p.2 ^ 2 + p.1 ^ 2)) ⁻¹' s) := by
          ext w; simp [hnorm_e]
        rw [hpre, hmp.measure_preimage
          ((hs.preimage (by unfold eucNorm; fun_prop)).nullMeasurableSet)]
        let g : ℝ × (Fin k → ℝ) → ℝ × ℝ := fun p => (eucNorm p.2, p.1)
        have hmap_g : ((gaussianReal 0 1).prod (stdGauss k)).map g =
            (volume.withDensity (fun r => ENNReal.ofReal (chiPDF k r))).prod
              (volume.withDensity (gaussianPDF 0 1)) := by
          rw [← ih, ← gaussianReal_of_var_ne_zero 0 one_ne_zero]
          have hswap : g = Prod.map eucNorm id ∘ Prod.swap := rfl
          rw [hswap, ← Measure.map_map ((by unfold eucNorm; fun_prop : Measurable eucNorm).prodMap measurable_id)
            measurable_swap, Measure.prod_swap,
            ← Measure.map_prod_map _ _ (by unfold eucNorm; fun_prop) measurable_id,
            Measure.map_id]
        have hpre2 : ((fun p : ℝ × (Fin k → ℝ) => Real.sqrt (eucNorm p.2 ^ 2 + p.1 ^ 2)) ⁻¹' s) =
            g ⁻¹' ((fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s) := rfl
        have hs_pre : MeasurableSet ((fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s) :=
          hs.preimage (by fun_prop)
        rw [hpre2, ← Measure.map_apply (by unfold g eucNorm; fun_prop) hs_pre, hmap_g]
        rw [← lintegral_indicator_one hs_pre]
        rw [lintegral_prod _ (measurable_indicator_one hs_pre).aemeasurable]
        have hmeas_chi : Measurable (fun r => ENNReal.ofReal (chiPDF k r)) :=
          ENNReal.measurable_ofReal.comp (measurable_chiPDF k)
        rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_chi
          (Measurable.lintegral_prod_right' (measurable_indicator_one hs_pre))]
        have hinner : ∀ r : ℝ,
            (∫⁻ y, ((fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s).indicator 1 (r, y)
              ∂volume.withDensity (gaussianPDF 0 1)) =
            ∫⁻ y, gaussianPDF 0 1 y *
              ((fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s).indicator 1 (r, y) := fun r =>
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
            ((measurable_indicator_one hs_pre).comp (measurable_const.prodMk measurable_id))
        have hpull : ∀ r : ℝ, ENNReal.ofReal (chiPDF k r) *
            ∫⁻ y, gaussianPDF 0 1 y *
              ((fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s).indicator 1 (r, y) =
            ∫⁻ y, ENNReal.ofReal (chiPDF k r) * (gaussianPDF 0 1 y *
              ((fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s).indicator 1 (r, y)) := fun r =>
          (lintegral_const_mul _
            ((measurable_gaussianPDF 0 1).mul
              ((measurable_indicator_one hs_pre).comp (measurable_const.prodMk measurable_id)))).symm
        simp only [Pi.mul_apply]
        simp_rw [hinner, hpull]
        rw [← lintegral_prod (fun q : ℝ × ℝ =>
            ENNReal.ofReal (chiPDF k q.1) * (gaussianPDF 0 1 q.2 *
              ((fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s).indicator 1 q))
          (((hmeas_chi.comp measurable_fst).mul ((measurable_gaussianPDF 0 1).comp measurable_snd |>.mul
            (measurable_indicator_one hs_pre))).aemeasurable)]
        rw [← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm]
        have hcongr : ∫⁻ q in polarCoord.target,
            ENNReal.ofReal q.1 •
              (ENNReal.ofReal (chiPDF k (polarCoord.symm q).1) *
                (gaussianPDF 0 1 (polarCoord.symm q).2 *
                  ((fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s).indicator 1
                    (polarCoord.symm q))) =
            ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
              s.indicator (fun ρ => ENNReal.ofReal (ρ ^ k * Real.exp (-(ρ ^ 2) / 2))) q.1 *
              (Set.Ioo (-Real.pi / 2) (Real.pi / 2)).indicator
                (fun φ => ENNReal.ofReal ((2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) *
                  (Real.sqrt (2 * Real.pi))⁻¹ * (Real.cos φ) ^ (k - 1))) q.2 := by
          refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq => ?_
          have hr : 0 < q.1 := hq.1
          have hφ : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
          have hnorm_eq : Real.sqrt ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) = q.1 := by
            have : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
              calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
                  = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
                _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
            rw [this, Real.sqrt_sq hr.le]
          have hcos_iff : 0 < q.1 * Real.cos q.2 ↔ q.2 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
            rw [mul_pos_iff_of_pos_left hr]
            constructor
            · intro hc
              refine ⟨?_, ?_⟩
              · by_contra hle; push Not at hle
                have : Real.cos q.2 ≤ 0 := by
                  rw [← Real.cos_neg]
                  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hφ.1])
                linarith
              · by_contra hle; push Not at hle
                have : Real.cos q.2 ≤ 0 :=
                  Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hφ.2])
                linarith
            · intro hmem
              exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], hmem.2⟩
          by_cases hmem : q.2 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)
          · have hpos : 0 < q.1 * Real.cos q.2 := hcos_iff.mpr hmem
            have hcospos : 0 < Real.cos q.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], hmem.2⟩
            by_cases hqs : q.1 ∈ s
            · simp only [smul_eq_mul, polarCoord_symm_apply, chiPDF, if_pos hpos,
                gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one,
                Set.indicator_of_mem hqs, Set.indicator_of_mem hmem]
              have hmem_s : (q.1 * Real.cos q.2, q.1 * Real.sin q.2) ∈
                  (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s := by
                simp only [Set.mem_preimage, hnorm_eq]; exact hqs
              rw [Set.indicator_of_mem hmem_s, Pi.one_apply, mul_one]
              rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hexp : Real.exp (-((q.1 * Real.cos q.2) ^ 2) / 2) *
                  Real.exp (-((q.1 * Real.sin q.2) ^ 2) / 2) = Real.exp (-(q.1 ^ 2) / 2) := by
                rw [← Real.exp_add]
                congr 1
                have : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
                  calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
                      = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
                    _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
                linarith
              have hpow : q.1 * (q.1 * Real.cos q.2) ^ (k - 1) = q.1 ^ k * Real.cos q.2 ^ (k - 1) := by
                rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hkpos]
              calc q.1 * ((2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) *
                    (q.1 * Real.cos q.2) ^ (k - 1) * Real.exp (-((q.1 * Real.cos q.2) ^ 2) / 2)) *
                    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((q.1 * Real.sin q.2) ^ 2) / 2))
                  = (2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) *
                    (Real.sqrt (2 * Real.pi))⁻¹ * (q.1 * (q.1 * Real.cos q.2) ^ (k - 1)) *
                    (Real.exp (-((q.1 * Real.cos q.2) ^ 2) / 2) *
                      Real.exp (-((q.1 * Real.sin q.2) ^ 2) / 2)) := by ring
                _ = q.1 ^ k * Real.exp (-(q.1 ^ 2) / 2) *
                    ((2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) *
                      (Real.sqrt (2 * Real.pi))⁻¹ * Real.cos q.2 ^ (k - 1)) := by
                        rw [hpow, hexp]; ring
            · have hnot_s : (q.1 * Real.cos q.2, q.1 * Real.sin q.2) ∉
                  (fun q : ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ⁻¹' s := by
                simp only [Set.mem_preimage, hnorm_eq]; exact hqs
              simp only [smul_eq_mul, polarCoord_symm_apply]
              rw [Set.indicator_of_notMem hnot_s, Set.indicator_of_notMem hqs]
              simp
          · have hnpos : ¬ 0 < q.1 * Real.cos q.2 := mt hcos_iff.mp hmem
            simp [polarCoord_symm_apply, chiPDF, hnpos, hmem]
        rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_mul (Measurable.indicator (by fun_prop) hs).aemeasurable
            (Measurable.indicator (by fun_prop) isOpen_Ioo.measurableSet).aemeasurable, mul_comm]
        congr 1
        rw [lintegral_indicator isOpen_Ioo.measurableSet, Measure.restrict_restrict isOpen_Ioo.measurableSet]
        have hsub : Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∩ Set.Ioo (-Real.pi) Real.pi =
            Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
          ext φ; simp only [Set.mem_inter_iff, Set.mem_Ioo]
          constructor
          · exact fun h => h.1
          · intro h; exact ⟨h, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        rw [hsub]
      let K : ℝ≥0∞ := ∫⁻ φ in Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        ENNReal.ofReal ((2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) *
          (Real.sqrt (2 * Real.pi))⁻¹ * (Real.cos φ) ^ (k - 1))
      have huniv : (1 : ℝ≥0∞) = K * ∫⁻ ρ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ k * Real.exp (-(ρ ^ 2) / 2)) := by
        have h1 := hstep Set.univ MeasurableSet.univ
        simp only [Set.indicator_univ] at h1
        have hprob : (stdGauss (k + 1)).map eucNorm Set.univ = 1 := by
          rw [Measure.map_apply (by unfold eucNorm; fun_prop) MeasurableSet.univ, Set.preimage_univ,
            measure_univ]
        rw [hprob] at h1
        exact h1
      have hI : ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ k * Real.exp (-(ρ ^ 2) / 2)) =
          ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2 - 1) *
            Real.Gamma (((k + 1 : ℕ) : ℝ) / 2)) := by
        simpa using lintegral_chi_base (k + 1) (Nat.succ_pos k)
      set C : ℝ := (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2 - 1) * Real.Gamma (((k + 1 : ℕ) : ℝ) / 2)
      have hCpos : 0 < C := by
        dsimp [C]
        exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.Gamma_pos_of_pos (by positivity))
      have hK : K = ENNReal.ofReal C⁻¹ := by
        rw [hI] at huniv
        have hne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hCpos).ne'
        have hnetop : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [ENNReal.ofReal_inv_of_pos hCpos]
        calc K = K * (ENNReal.ofReal C * (ENNReal.ofReal C)⁻¹) := by
                rw [ENNReal.mul_inv_cancel hne0 hnetop, mul_one]
          _ = (K * ENNReal.ofReal C) * (ENNReal.ofReal C)⁻¹ := by rw [mul_assoc]
          _ = (ENNReal.ofReal C)⁻¹ := by rw [← huniv, one_mul]
      ext s hs
      rw [hstep s hs, withDensity_apply _ hs]
      change K * (∫⁻ ρ in Set.Ioi (0 : ℝ), s.indicator
        (fun ρ => ENNReal.ofReal (ρ ^ k * Real.exp (-(ρ ^ 2) / 2))) ρ) =
        ∫⁻ ρ in s, ENNReal.ofReal (chiPDF (k + 1) ρ)
      rw [hK, ← lintegral_const_mul _ (Measurable.indicator (by fun_prop) hs)]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hs]
      congr 1; funext ρ
      by_cases hρ : 0 < ρ
      · by_cases hρs : ρ ∈ s
        · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hρ), Set.indicator_of_mem hρs,
            chiPDF, if_pos hρ, Nat.add_sub_cancel]
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hCpos.le)]
          congr 1
          dsimp [C]
          have h2 : ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2 - 1))⁻¹ =
              (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ) / 2) := by
            rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          rw [mul_inv, h2]; ring
        · simp [hρ, hρs]
      · by_cases hρs : ρ ∈ s <;> simp [chiPDF, hρ, hρs]

-- Block 5: Exact density for n = k + 1 >= 2 and alpha in (0, pi)
lemma abs_cos_lt_one_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) Real.pi) : |Real.cos x| < 1 := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hsq : Real.cos x ^ 2 < 1 := by
    have := Real.cos_sq_add_sin_sq x
    nlinarith [sq_pos_of_pos hsin]
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (Real.cos x)]

lemma C_prod_eq (k : ℕ) (hk : 0 < k) :
    (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) *
      (Real.sqrt (2 * Real.pi))⁻¹ *
      ((2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2)) =
    (Real.pi * Real.Gamma (k : ℝ))⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdup := Real.Gamma_mul_Gamma_add_half ((k : ℝ) / 2)
  have hs1 : (k : ℝ) / 2 + 1 / 2 = ((k + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
  have hs2 : 2 * ((k : ℝ) / 2) = (k : ℝ) := by ring
  rw [hs1, hs2] at hdup
  have h2pow : (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (1 - (k : ℝ) / 2) =
      Real.sqrt 2 * (2 : ℝ) ^ (1 - (k : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi
  have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hg1 : Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma ((k : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgk : Real.Gamma (k : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos hkpos).ne'
  have h2ne : (2 : ℝ) ^ (1 - (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  calc (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) *
        (Real.sqrt (2 * Real.pi))⁻¹ *
        ((2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2))
      = ((2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (1 - (k : ℝ) / 2)) /
        (Real.sqrt (2 * Real.pi) *
          (Real.Gamma ((k : ℝ) / 2) * Real.Gamma (((k + 1 : ℕ) : ℝ) / 2))) := by
            field_simp [hg1, hg2, hsqrt2pi, hsq2, hsqp]
    _ = (Real.sqrt 2 * (2 : ℝ) ^ (1 - (k : ℝ))) /
        ((Real.sqrt 2 * Real.sqrt Real.pi) *
          (Real.Gamma (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ)) * Real.sqrt Real.pi)) := by
            rw [h2pow, hsqrt2pi, hdup]
    _ = (Real.pi * Real.Gamma (k : ℝ))⁻¹ := by
          have hden : (Real.sqrt 2 * Real.sqrt Real.pi) *
              (Real.Gamma (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ)) * Real.sqrt Real.pi) =
              (Real.sqrt 2 * (2 : ℝ) ^ (1 - (k : ℝ))) * (Real.pi * Real.Gamma (k : ℝ)) := by
            calc (Real.sqrt 2 * Real.sqrt Real.pi) *
                  (Real.Gamma (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ)) * Real.sqrt Real.pi)
                = (Real.sqrt 2 * (2 : ℝ) ^ (1 - (k : ℝ))) *
                  ((Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.Gamma (k : ℝ)) := by ring
              _ = _ := by rw [hsqpi]
          rw [hden, div_mul_eq_div_div, div_self (mul_ne_zero hsq2 h2ne), one_div]

lemma inner_J_eq (k : ℕ) (hk : 0 < k) {α θ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (p.1 ^ k * p.2 ^ k *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2 - 2 * p.1 * p.2 * Real.cos α * Real.cos θ) /
          (2 * Real.sin α ^ 2))) =
    ENNReal.ofReal ((Real.sin α) ^ (2 * (k + 1)) * Real.Gamma ((k + 1 : ℕ) : ℝ) *
      ∫ ψ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        (Real.sin ψ) ^ k / (1 - Real.cos α * Real.cos θ * Real.sin ψ) ^ (k + 1)) := by
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hc_lt : |Real.cos α * Real.cos θ| < 1 := by
    rw [abs_mul]
    have h1 := abs_cos_lt_one_of_Ioo hα
    have h2 := abs_cos_lt_one_of_Ioo hθ
    nlinarith [abs_nonneg (Real.cos α), abs_nonneg (Real.cos θ)]
  let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
      (fun p => ENNReal.ofReal (p.1 ^ k * p.2 ^ k *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2 - 2 * p.1 * p.2 * Real.cos α * Real.cos θ) /
          (2 * Real.sin α ^ 2)))) p
  rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
    ← lintegral_comp_polarCoord_symm]
  have hcongr : ∫⁻ q in polarCoord.target,
      ENNReal.ofReal q.1 • F (polarCoord.symm q) =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioo (0 : ℝ) (Real.pi / 2)).indicator
          (fun φ => ENNReal.ofReal ((Real.sin (2 * φ)) ^ k / 2 ^ k *
            (q.1 ^ (2 * k + 1) *
              Real.exp (-((1 - Real.cos α * Real.cos θ * Real.sin (2 * φ)) /
                (2 * Real.sin α ^ 2)) * q.1 ^ 2)))) q.2 := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq => ?_
    have ht : 0 < q.1 := hq.1
    have hφ : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
    have hiff : polarCoord.symm q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ↔
        q.2 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      simp only [polarCoord_symm_apply, Set.mem_prod, Set.mem_Ioi,
        mul_pos_iff_of_pos_left ht]
      constructor
      · rintro ⟨hc, hs⟩
        refine ⟨?_, ?_⟩
        · by_contra hle; push Not at hle
          have : Real.sin q.2 ≤ 0 := by
            rw [← neg_nonneg, ← Real.sin_neg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ.1])
          linarith
        · by_contra hle; push Not at hle
          have : Real.cos q.2 ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hφ.2])
          linarith
      · intro ⟨h1, h2⟩
        exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩,
          Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])⟩
    by_cases hmem : q.2 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)
    · dsimp only [F]
      rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
      simp only [smul_eq_mul, polarCoord_symm_apply]
      rw [← ENNReal.ofReal_mul ht.le]
      congr 1
      have hsin2 : Real.sin (2 * q.2) = 2 * Real.sin q.2 * Real.cos q.2 := Real.sin_two_mul q.2
      have hcs : Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq q.2
      have hexp : -((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 -
            2 * (q.1 * Real.cos q.2) * (q.1 * Real.sin q.2) * Real.cos α * Real.cos θ) /
            (2 * Real.sin α ^ 2) =
          -((1 - Real.cos α * Real.cos θ * Real.sin (2 * q.2)) /
            (2 * Real.sin α ^ 2)) * q.1 ^ 2 := by
        rw [hsin2]
        have h1 : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
          calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
              = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
            _ = q.1 ^ 2 := by rw [hcs]; ring
        rw [h1]; ring
      rw [hexp]
      have hpow : q.1 * ((q.1 * Real.cos q.2) ^ k * (q.1 * Real.sin q.2) ^ k) =
          (Real.sin (2 * q.2)) ^ k / 2 ^ k * q.1 ^ (2 * k + 1) := by
        rw [hsin2]
        have h1 : (2 * Real.sin q.2 * Real.cos q.2) ^ k / 2 ^ k =
            (Real.cos q.2 * Real.sin q.2) ^ k := by
          rw [show 2 * Real.sin q.2 * Real.cos q.2 = 2 * (Real.cos q.2 * Real.sin q.2) by ring,
            mul_pow, mul_div_cancel_left₀ _ (by positivity)]
        rw [h1, mul_pow, mul_pow, mul_pow, pow_add, pow_one, pow_mul]
        ring
      calc q.1 * ((q.1 * Real.cos q.2) ^ k * (q.1 * Real.sin q.2) ^ k *
            Real.exp (-((1 - Real.cos α * Real.cos θ * Real.sin (2 * q.2)) /
              (2 * Real.sin α ^ 2)) * q.1 ^ 2))
          = (q.1 * ((q.1 * Real.cos q.2) ^ k * (q.1 * Real.sin q.2) ^ k)) *
            Real.exp (-((1 - Real.cos α * Real.cos θ * Real.sin (2 * q.2)) /
              (2 * Real.sin α ^ 2)) * q.1 ^ 2) := by ring
        _ = _ := by rw [hpow]; ring
    · simp only [F, Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem,
        smul_eq_mul, mul_zero]
  have hcongr' : ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      (Set.Ioo (0 : ℝ) (Real.pi / 2)).indicator
        (fun φ => ENNReal.ofReal ((Real.sin (2 * φ)) ^ k / 2 ^ k *
          (q.1 ^ (2 * k + 1) *
            Real.exp (-((1 - Real.cos α * Real.cos θ * Real.sin (2 * φ)) /
              (2 * Real.sin α ^ 2)) * q.1 ^ 2)))) q.2 =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)).indicator
          (fun q : ℝ × ℝ => ENNReal.ofReal ((Real.sin (2 * q.2)) ^ k / 2 ^ k *
            (q.1 ^ (2 * k + 1) *
              Real.exp (-((1 - Real.cos α * Real.cos θ * Real.sin (2 * q.2)) /
                (2 * Real.sin α ^ 2)) * q.1 ^ 2)))) q := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod isOpen_Ioo.measurableSet) fun q _ => ?_
    by_cases hm : q.2 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) <;> simp [hm]
  rw [hcongr, hcongr', Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_J : Measurable (fun q : ℝ × ℝ =>
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)).indicator
        (fun q : ℝ × ℝ => ENNReal.ofReal ((Real.sin (2 * q.2)) ^ k / 2 ^ k *
          (q.1 ^ (2 * k + 1) *
            Real.exp (-((1 - Real.cos α * Real.cos θ * Real.sin (2 * q.2)) /
              (2 * Real.sin α ^ 2)) * q.1 ^ 2)))) q) :=
    Measurable.indicator (by fun_prop) (MeasurableSet.univ.prod isOpen_Ioo.measurableSet)
  rw [lintegral_prod_symm _ hmeas_J.aemeasurable]
  have hsub_J : ∀ φ : ℝ,
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)).indicator
          (fun q : ℝ × ℝ => ENNReal.ofReal ((Real.sin (2 * q.2)) ^ k / 2 ^ k *
            (q.1 ^ (2 * k + 1) *
              Real.exp (-((1 - Real.cos α * Real.cos θ * Real.sin (2 * q.2)) /
                (2 * Real.sin α ^ 2)) * q.1 ^ 2)))) (t, φ) =
      (Set.Ioo (0 : ℝ) (Real.pi / 2)).indicator
        (fun φ => ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.sin (2 * φ)) ^ k / 2 ^ k *
            (t ^ (2 * k + 1) *
              Real.exp (-((1 - Real.cos α * Real.cos θ * Real.sin (2 * φ)) /
                (2 * Real.sin α ^ 2)) * t ^ 2)))) φ := by
    intro φ
    by_cases hm : φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)
    · simp [hm]
    · simp [hm]
  simp_rw [hsub_J]
  rw [lintegral_indicator isOpen_Ioo.measurableSet, Measure.restrict_restrict isOpen_Ioo.measurableSet]
  have hsub : Set.Ioo (0 : ℝ) (Real.pi / 2) ∩ Set.Ioo (-Real.pi) Real.pi =
      Set.Ioo (0 : ℝ) (Real.pi / 2) := by
    ext φ; simp only [Set.mem_inter_iff, Set.mem_Ioo]
    exact ⟨fun h => h.1, fun h => ⟨h, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  rw [hsub]
  have hinner : ∀ φ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.sin (2 * φ)) ^ k / 2 ^ k *
          (t ^ (2 * k + 1) *
            Real.exp (-((1 - Real.cos α * Real.cos θ * Real.sin (2 * φ)) /
              (2 * Real.sin α ^ 2)) * t ^ 2))) =
      ENNReal.ofReal ((Real.sin α) ^ (2 * (k + 1)) * Real.Gamma ((k + 1 : ℕ) : ℝ)) *
        ENNReal.ofReal ((Real.sin (2 * φ)) ^ k /
          (1 - Real.cos α * Real.cos θ * Real.sin (2 * φ)) ^ (k + 1)) := by
    intro φ hφ
    have hsin2_pos : 0 < Real.sin (2 * φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
    have hsin2_le : Real.sin (2 * φ) ≤ 1 := Real.sin_le_one _
    have hden_pos : 0 < 1 - Real.cos α * Real.cos θ * Real.sin (2 * φ) := by
      have h1 : Real.cos α * Real.cos θ * Real.sin (2 * φ) ≤ |Real.cos α * Real.cos θ| * 1 := by
        calc Real.cos α * Real.cos θ * Real.sin (2 * φ)
            ≤ |Real.cos α * Real.cos θ| * Real.sin (2 * φ) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hsin2_pos.le
          _ ≤ |Real.cos α * Real.cos θ| * 1 :=
              mul_le_mul_of_nonneg_left hsin2_le (abs_nonneg _)
      linarith
    set A := (1 - Real.cos α * Real.cos θ * Real.sin (2 * φ)) / (2 * Real.sin α ^ 2)
    have hA : 0 < A := by dsimp [A]; positivity
    have hfactor : ∀ t ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.sin (2 * φ)) ^ k / 2 ^ k *
          (t ^ (2 * k + 1) * Real.exp (-A * t ^ 2))) =
        ENNReal.ofReal ((Real.sin (2 * φ)) ^ k / 2 ^ k) *
          ENNReal.ofReal (t ^ (2 * k + 1) * Real.exp (-A * t ^ 2)) := by
      intro t _; exact ENNReal.ofReal_mul (by positivity)
    rw [setLIntegral_congr_fun measurableSet_Ioi hfactor,
      lintegral_const_mul _ (by fun_prop),
      lintegral_pow_mul_exp_neg_mul_sq_Ioi (2 * k + 1) hA]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
      exact mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)]
    congr 1
    have hexp1 : (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hexp2 : -(((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp1, hexp2, Real.rpow_neg hA.le, Real.rpow_natCast]
    have hA_inv : (A ^ (k + 1))⁻¹ =
        (2 * Real.sin α ^ 2) ^ (k + 1) /
          (1 - Real.cos α * Real.cos θ * Real.sin (2 * φ)) ^ (k + 1) := by
      dsimp [A]; rw [div_pow, inv_div]
    rw [hA_inv, mul_pow, ← pow_mul, show 2 * (k + 1) = 2 * (k + 1) from rfl]
    have h2 : (2 : ℝ) ^ (k + 1) / 2 ^ k * (1 / 2) = 1 := by
      rw [pow_succ]; field_simp
    calc (Real.sin (2 * φ)) ^ k / 2 ^ k *
          ((2 ^ (k + 1) * Real.sin α ^ (2 * (k + 1)) /
            (1 - Real.cos α * Real.cos θ * Real.sin (2 * φ)) ^ (k + 1)) *
            (1 / 2) * Real.Gamma ((k + 1 : ℕ) : ℝ))
        = (2 ^ (k + 1) / 2 ^ k * (1 / 2)) *
          (Real.sin α ^ (2 * (k + 1)) * Real.Gamma ((k + 1 : ℕ) : ℝ) *
            ((Real.sin (2 * φ)) ^ k /
              (1 - Real.cos α * Real.cos θ * Real.sin (2 * φ)) ^ (k + 1))) := by ring
      _ = _ := by rw [h2, one_mul]
  rw [setLIntegral_congr_fun isOpen_Ioo.measurableSet hinner,
    lintegral_const_mul _ (by fun_prop)]
  let g : ℝ → ℝ := fun ψ => (Real.sin ψ) ^ k / (1 - Real.cos α * Real.cos θ * Real.sin ψ) ^ (k + 1)
  have hcomp : ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (g (2 * φ)) =
      ∫⁻ ψ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (g ψ) := by
    rw [setLIntegral_Ioo_comp_two_mul (fun ψ => ENNReal.ofReal (g ψ)) (by unfold g; fun_prop),
      setLIntegral_Ioo_pi_symm (fun ψ => ENNReal.ofReal (g ψ)) (fun ψ => by simp [g, Real.sin_pi_sub])]
    rw [← mul_assoc, show ENNReal.ofReal (2⁻¹ : ℝ) * 2 = 1 by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num, one_mul]
  change ENNReal.ofReal _ * ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (g (2 * φ)) = _
  rw [hcomp]
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    unfold g
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro ψ hψ
    have hs0 : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
    have hs1 : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
    have hden : 0 < 1 - Real.cos α * Real.cos θ * Real.sin ψ := by
      have h1 : Real.cos α * Real.cos θ * Real.sin ψ ≤ |Real.cos α * Real.cos θ| * 1 := by
        calc Real.cos α * Real.cos θ * Real.sin ψ
            ≤ |Real.cos α * Real.cos θ| * Real.sin ψ :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hs0
          _ ≤ |Real.cos α * Real.cos θ| * 1 :=
              mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
      linarith
    exact pow_ne_zero _ hden.ne'
  have hint : IntegrableOn g (Set.Ioo (0 : ℝ) (Real.pi / 2)) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn : ∀ᵐ ψ ∂volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2)), 0 ≤ g ψ := by
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with ψ hψ
    have hs0 : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
    have hs1 : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
    have hden : 0 < 1 - Real.cos α * Real.cos θ * Real.sin ψ := by
      have h1 : Real.cos α * Real.cos θ * Real.sin ψ ≤ |Real.cos α * Real.cos θ| * 1 := by
        calc Real.cos α * Real.cos θ * Real.sin ψ
            ≤ |Real.cos α * Real.cos θ| * Real.sin ψ :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hs0.le
          _ ≤ |Real.cos α * Real.cos θ| * 1 :=
              mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
      linarith
    dsimp [g]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)]

lemma theta_e0_eq {k : ℕ} {r : ℝ} (hr : 0 < r) (α h0 : ℝ) (htail : Fin k → ℝ) :
    let u' : Fin (k + 1) → ℝ := fun i => if i = 0 then r else 0
    let h : Fin (k + 1) → ℝ := Fin.cons h0 htail
    theta u' (fun i => Real.cos α * u' i + Real.sin α * h i) =
      Real.arccos ((r * Real.cos α + Real.sin α * h0) /
        Real.sqrt ((r * Real.cos α + Real.sin α * h0) ^ 2 +
          (Real.sin α * eucNorm htail) ^ 2)) := by
  intro u' h
  unfold theta
  congr 1
  have hnum : ∑ i : Fin (k + 1), u' i * (Real.cos α * u' i + Real.sin α * h i) =
      r * (r * Real.cos α + Real.sin α * h0) := by
    rw [Fin.sum_univ_succ]
    simp only [u', h, ↓reduceIte, Fin.cons_zero, Fin.succ_ne_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
    ring
  have hnu : Real.sqrt (∑ i : Fin (k + 1), u' i ^ 2) = r := by
    rw [Fin.sum_univ_succ]
    simp [u', Fin.succ_ne_zero, Real.sqrt_sq hr.le]
  have hnv : ∑ i : Fin (k + 1), (Real.cos α * u' i + Real.sin α * h i) ^ 2 =
      (r * Real.cos α + Real.sin α * h0) ^ 2 + (Real.sin α * eucNorm htail) ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [u', h, ↓reduceIte, Fin.cons_zero, Fin.succ_ne_zero, mul_zero, zero_add,
      Fin.cons_succ]
    congr 1
    · ring
    · unfold eucNorm
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
  rw [hnum, hnu, hnv, mul_div_mul_left _ _ hr.ne']

lemma law_stdGauss_prod_ge_two (k : ℕ) (hk : 0 < k) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ((stdGauss (k + 1)).prod (stdGauss (k + 1))).map
      (fun p => theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i)) =
    volume.withDensity (fun θ => ENNReal.ofReal (anglePDF (k + 1) α θ)) := by
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  ext S hS
  rw [Measure.map_apply (by unfold theta; fun_prop) hS,
    withDensity_apply _ hS]
  rw [← lintegral_indicator_one (hS.preimage (by unfold theta; fun_prop))]
  rw [lintegral_prod _ (measurable_indicator_one (hS.preimage (by unfold theta; fun_prop))).aemeasurable]
  let φ_ang : ℝ → ℝ → ℝ := fun u1 v1 => Real.arccos (u1 / Real.sqrt (u1 ^ 2 + v1 ^ 2))
  have hφ_meas : Measurable (Function.uncurry φ_ang) := by unfold Function.uncurry φ_ang; fun_prop
  -- Step 5a: Orthogonal invariance via Householder reflection for u ≠ 0
  have h5a : ∫⁻ u, (∫⁻ h,
      ((fun p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) =>
        theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i)) ⁻¹' S).indicator 1 (u, h)
      ∂stdGauss (k + 1)) ∂stdGauss (k + 1) =
      ∫⁻ u, (∫⁻ h, S.indicator 1
        (φ_ang (eucNorm u * Real.cos α + Real.sin α * h 0)
          (Real.sin α * eucNorm (fun j : Fin k => h j.succ)))
      ∂stdGauss (k + 1)) ∂stdGauss (k + 1) := by
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (stdGauss_singleton_zero (Nat.succ_pos k))] with u hu
    have hune : u ≠ 0 := by simpa using hu
    have hru : 0 < eucNorm u := eucNorm_pos hune
    let Q := householder (Nat.succ_pos k) u
    have hstep1 : (∫⁻ h,
        ((fun p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) =>
          theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i)) ⁻¹' S).indicator 1 (u, h)
        ∂stdGauss (k + 1)) =
        ∫⁻ h, S.indicator 1
          (theta (Q u) (fun i => Real.cos α * Q u i + Real.sin α * Q h i))
        ∂stdGauss (k + 1) := by
      congr 1; funext h
      have hth : theta u (fun i => Real.cos α * u i + Real.sin α * h i) =
          theta (Q u) (fun i => Real.cos α * Q u i + Real.sin α * Q h i) := by
        rw [← householder_theta (Nat.succ_pos k) u, householder_add_smul]
      by_cases hm : theta u (fun i => Real.cos α * u i + Real.sin α * h i) ∈ S
      · simp [hm, ← hth]
      · simp [hm, ← hth]
    rw [hstep1]
    have hstep2 : (∫⁻ h, S.indicator 1
          (theta (Q u) (fun i => Real.cos α * Q u i + Real.sin α * Q h i))
        ∂stdGauss (k + 1)) =
        ∫⁻ h, S.indicator 1
          (theta (Q u) (fun i => Real.cos α * Q u i + Real.sin α * h i))
        ∂stdGauss (k + 1) := by
      have hm : Measurable (fun w : Fin (k + 1) → ℝ =>
          S.indicator (1 : ℝ → ℝ≥0∞)
            (theta (Q u) (fun i => Real.cos α * Q u i + Real.sin α * w i))) :=
        (measurable_indicator_one hS).comp (by unfold theta; fun_prop)
      conv_rhs => rw [← stdGauss_map_householder (Nat.succ_pos k) u]
      rw [lintegral_map hm (householder_meas (Nat.succ_pos k) u)]
    rw [hstep2]
    congr 1; funext h
    have hQself : Q u = fun i : Fin (k + 1) => if i = 0 then eucNorm u else 0 :=
      householder_self (Nat.succ_pos k) u
    have hcons : h = Fin.cons (h 0) (fun j : Fin k => h j.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    conv_lhs => rw [hQself, hcons]
    rw [theta_e0_eq hru α (h 0) (fun j : Fin k => h j.succ)]
  rw [h5a]
  -- Step 5b: Push forward u ↦ eucNorm u, h ↦ (h 0, eucNorm h_tail)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (0 : Fin (k + 1))
  have hmp_e : MeasurePreserving e (stdGauss (k + 1)) ((gaussianReal 0 1).prod (stdGauss k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
  have hinner_push : ∀ r : ℝ,
      (∫⁻ h, S.indicator 1
        (φ_ang (r * Real.cos α + Real.sin α * h 0)
          (Real.sin α * eucNorm (fun j : Fin k => h j.succ)))
      ∂stdGauss (k + 1)) =
      ∫⁻ z, gaussianPDF 0 1 z *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
          S.indicator 1 (φ_ang (r * Real.cos α + Real.sin α * z) (Real.sin α * s)) := by
    intro r
    let ψ_r : ℝ × (Fin k → ℝ) → ℝ≥0∞ := fun p =>
      S.indicator (1 : ℝ → ℝ≥0∞)
        (φ_ang (r * Real.cos α + Real.sin α * p.1) (Real.sin α * eucNorm p.2))
    have hψ_meas : Measurable ψ_r :=
      (measurable_indicator_one hS).comp (by unfold φ_ang eucNorm; fun_prop)
    have h1 : (∫⁻ h, S.indicator 1
        (φ_ang (r * Real.cos α + Real.sin α * h 0)
          (Real.sin α * eucNorm (fun j : Fin k => h j.succ)))
      ∂stdGauss (k + 1)) = ∫⁻ p, ψ_r p ∂((stdGauss (k + 1)).map e) :=
      (lintegral_map hψ_meas e.measurable).symm
    rw [h1, hmp_e.map_eq, lintegral_prod _ hψ_meas.aemeasurable]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
        (Measurable.lintegral_prod_right' hψ_meas)]
    congr 1; funext z
    simp only [Pi.mul_apply, ψ_r]
    congr 1
    have hm_s : Measurable (fun s : ℝ =>
        S.indicator (1 : ℝ → ℝ≥0∞) (φ_ang (r * Real.cos α + Real.sin α * z) (Real.sin α * s))) :=
      (measurable_indicator_one hS).comp (by unfold φ_ang; fun_prop)
    have h2 : (∫⁻ x, S.indicator 1
        (φ_ang (r * Real.cos α + Real.sin α * z) (Real.sin α * eucNorm x)) ∂stdGauss k) =
        ∫⁻ s, S.indicator 1
          (φ_ang (r * Real.cos α + Real.sin α * z) (Real.sin α * s)) ∂((stdGauss k).map eucNorm) :=
      (lintegral_map hm_s (by unfold eucNorm; fun_prop)).symm
    rw [h2, stdGauss_map_eucNorm k hk]
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_chiPDF k) hm_s]
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; funext s
    by_cases hs : 0 < s
    · simp [hs]
    · simp [chiPDF, hs]
  have h5b : ∫⁻ u, (∫⁻ h, S.indicator 1
        (φ_ang (eucNorm u * Real.cos α + Real.sin α * h 0)
          (Real.sin α * eucNorm (fun j : Fin k => h j.succ)))
      ∂stdGauss (k + 1)) ∂stdGauss (k + 1) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF (k + 1) r) *
        ∫⁻ z, gaussianPDF 0 1 z *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
            S.indicator 1 (φ_ang (r * Real.cos α + Real.sin α * z) (Real.sin α * s)) := by
    simp_rw [hinner_push]
    have hmeas_outer : Measurable (fun r : ℝ =>
        ∫⁻ z, gaussianPDF 0 1 z *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
            S.indicator (1 : ℝ → ℝ≥0∞)
              (φ_ang (r * Real.cos α + Real.sin α * z) (Real.sin α * s))) := by
      refine Measurable.lintegral_prod_right' (α := ℝ) (β := ℝ) (ν := volume)
        (f := fun p : ℝ × ℝ => gaussianPDF 0 1 p.2 *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
            S.indicator (1 : ℝ → ℝ≥0∞)
              (φ_ang (p.1 * Real.cos α + Real.sin α * p.2) (Real.sin α * s))) ?_
      refine ((measurable_gaussianPDF 0 1).comp measurable_snd).mul ?_
      refine Measurable.lintegral_prod_right' (α := ℝ × ℝ) (β := ℝ)
        (ν := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
        (f := fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (chiPDF k q.2) *
          S.indicator (1 : ℝ → ℝ≥0∞)
            (φ_ang (q.1.1 * Real.cos α + Real.sin α * q.1.2) (Real.sin α * q.2))) ?_
      refine ((measurable_ofReal_chiPDF k).comp measurable_snd).mul ?_
      exact (measurable_indicator_one hS).comp (by unfold φ_ang; fun_prop)
    have h3 : (∫⁻ u, (∫⁻ z, gaussianPDF 0 1 z *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
            S.indicator 1 (φ_ang (eucNorm u * Real.cos α + Real.sin α * z) (Real.sin α * s)))
        ∂stdGauss (k + 1)) =
        ∫⁻ r, (∫⁻ z, gaussianPDF 0 1 z *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
            S.indicator 1 (φ_ang (r * Real.cos α + Real.sin α * z) (Real.sin α * s)))
        ∂((stdGauss (k + 1)).map eucNorm) :=
      (lintegral_map hmeas_outer (by unfold eucNorm; fun_prop)).symm
    rw [h3, stdGauss_map_eucNorm (k + 1) (Nat.succ_pos k),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_chiPDF (k + 1)) hmeas_outer,
      ← lintegral_indicator measurableSet_Ioi]
    congr 1; funext r
    by_cases hr : 0 < r
    · simp [hr]
    · simp [chiPDF, hr]
  rw [h5b]
  -- Step 5c: Affine change (z, s) ↦ (u1, v1) and first polar change (u1, v1) = (ρ cos θ, ρ sin θ)
  have h5c : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (chiPDF (k + 1) r) *
        ∫⁻ z, gaussianPDF 0 1 z *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
            S.indicator 1 (φ_ang (r * Real.cos α + Real.sin α * z) (Real.sin α * s)) =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        S.indicator 1 θ *
          ENNReal.ofReal ((Real.pi * Real.Gamma (k : ℝ))⁻¹ *
            ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin θ) ^ (k - 1)) *
          ENNReal.ofReal (r ^ k * ρ ^ k *
            Real.exp (-(r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos α * Real.cos θ) /
              (2 * Real.sin α ^ 2))) := by
    intro r hr
    have hrpos : 0 < r := hr
    -- Rewrite z integral via u1 = r * cos α + sin α * z
    have hz_eq : ∫⁻ z, gaussianPDF 0 1 z *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
            S.indicator 1 (φ_ang (r * Real.cos α + Real.sin α * z) (Real.sin α * s)) =
        ENNReal.ofReal (Real.sin α)⁻¹ *
          ∫⁻ u1, gaussianPDF 0 1 ((u1 - r * Real.cos α) / Real.sin α) *
            ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
              S.indicator 1 (φ_ang u1 (Real.sin α * s)) := by
      have hmeas_u1 : Measurable (fun u1 : ℝ =>
          gaussianPDF 0 1 ((u1 - r * Real.cos α) / Real.sin α) *
            ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
              S.indicator (1 : ℝ → ℝ≥0∞) (φ_ang u1 (Real.sin α * s))) := by
        refine ((measurable_gaussianPDF 0 1).comp (by fun_prop)).mul ?_
        refine Measurable.lintegral_prod_right' (α := ℝ) (β := ℝ)
          (ν := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
          (f := fun q : ℝ × ℝ => ENNReal.ofReal (chiPDF k q.2) *
            S.indicator (1 : ℝ → ℝ≥0∞) (φ_ang q.1 (Real.sin α * q.2))) ?_
        refine ((measurable_ofReal_chiPDF k).comp measurable_snd).mul ?_
        exact (measurable_indicator_one hS).comp (by unfold φ_ang; fun_prop)
      rw [← lintegral_comp_affine_volume (a := r * Real.cos α) hsinα _ hmeas_u1]
      congr 1; funext z
      have hz : (r * Real.cos α + Real.sin α * z - r * Real.cos α) / Real.sin α = z := by
        field_simp [hsinα.ne']; ring
      rw [hz]
    rw [hz_eq]
    -- Rewrite s integral via v1 = sin α * s
    have hs_eq : ∀ u1 : ℝ,
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k s) *
          S.indicator 1 (φ_ang u1 (Real.sin α * s)) =
        ENNReal.ofReal (Real.sin α)⁻¹ *
          ∫⁻ v1 in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k (v1 / Real.sin α)) *
            S.indicator 1 (φ_ang u1 v1) := by
      intro u1
      have hmeas_v1 : Measurable (fun v1 : ℝ =>
          ENNReal.ofReal (chiPDF k (v1 / Real.sin α)) *
            S.indicator (1 : ℝ → ℝ≥0∞) (φ_ang u1 v1)) :=
        ((ENNReal.measurable_ofReal.comp (measurable_chiPDF k)).comp (by fun_prop)).mul
          ((measurable_indicator_one hS).comp (by unfold φ_ang; fun_prop))
      rw [← setLIntegral_Ioi_comp_mul_left hsinα _ hmeas_v1]
      congr 1; funext s
      rw [mul_div_cancel_left₀ _ hsinα.ne']
    simp_rw [hs_eq]
    -- Pull constants inside and combine into 2D integral over ℝ × ℝ
    have hcombine : ENNReal.ofReal (chiPDF (k + 1) r) *
        (ENNReal.ofReal (Real.sin α)⁻¹ *
          ∫⁻ u1, gaussianPDF 0 1 ((u1 - r * Real.cos α) / Real.sin α) *
            (ENNReal.ofReal (Real.sin α)⁻¹ *
              ∫⁻ v1 in Set.Ioi (0 : ℝ), ENNReal.ofReal (chiPDF k (v1 / Real.sin α)) *
                S.indicator 1 (φ_ang u1 v1))) =
        ∫⁻ p : ℝ × ℝ,
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
            (fun p : ℝ × ℝ =>
              ENNReal.ofReal (chiPDF (k + 1) r) * ENNReal.ofReal (Real.sin α)⁻¹ *
                ENNReal.ofReal (Real.sin α)⁻¹ *
                gaussianPDF 0 1 ((p.1 - r * Real.cos α) / Real.sin α) *
                ENNReal.ofReal (chiPDF k (p.2 / Real.sin α)) *
                S.indicator 1 (φ_ang p.1 p.2)) p ∂volume := by
      have hmeas_2d : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (chiPDF (k + 1) r) * ENNReal.ofReal (Real.sin α)⁻¹ *
            ENNReal.ofReal (Real.sin α)⁻¹ *
            gaussianPDF 0 1 ((p.1 - r * Real.cos α) / Real.sin α) *
            ENNReal.ofReal (chiPDF k (p.2 / Real.sin α)) *
            S.indicator (1 : ℝ → ℝ≥0∞) (φ_ang p.1 p.2)) := by
        refine (((((measurable_const.mul ((measurable_gaussianPDF 0 1).comp (by fun_prop))).mul
          ((ENNReal.measurable_ofReal.comp (measurable_chiPDF k)).comp (by fun_prop)))).mul
          ((measurable_indicator_one hS).comp (by unfold φ_ang; fun_prop))))
      rw [Measure.volume_eq_prod, lintegral_prod _
        (hmeas_2d.indicator (MeasurableSet.univ.prod measurableSet_Ioi)).aemeasurable]
      rw [← mul_assoc, ← lintegral_const_mul _ (by
        refine ((measurable_gaussianPDF 0 1).comp (by fun_prop)).mul ?_
        refine measurable_const.mul ?_
        refine Measurable.lintegral_prod_right' (α := ℝ) (β := ℝ)
          (ν := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
          (f := fun q : ℝ × ℝ => ENNReal.ofReal (chiPDF k (q.2 / Real.sin α)) *
            S.indicator (1 : ℝ → ℝ≥0∞) (φ_ang q.1 q.2)) ?_
        refine ((measurable_ofReal_chiPDF k).comp (measurable_snd.div_const _)).mul ?_
        exact (measurable_indicator_one hS).comp (by unfold φ_ang; fun_prop))]
      congr 1; funext u1
      have hm_v : Measurable (fun v1 : ℝ =>
          (Set.Ioi (0 : ℝ)).indicator (fun v1 =>
            ENNReal.ofReal (chiPDF k (v1 / Real.sin α)) *
              S.indicator (1 : ℝ → ℝ≥0∞) (φ_ang u1 v1)) v1) :=
        (((measurable_ofReal_chiPDF k).comp (by fun_prop)).mul
          ((measurable_indicator_one hS).comp (by unfold φ_ang; fun_prop))).indicator
            measurableSet_Ioi
      rw [← lintegral_indicator measurableSet_Ioi,
        ← mul_assoc, ← mul_assoc,
        ← lintegral_const_mul _ hm_v]
      congr 1; funext v1
      by_cases hv : 0 < v1
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv),
          Set.indicator_of_mem (show (u1, v1) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) from ⟨trivial, hv⟩)]
        ring
      · simp [hv]
    rw [hcombine, ← lintegral_comp_polarCoord_symm]
    -- Evaluate on polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π
    have hpol : ∫⁻ q in polarCoord.target,
        ENNReal.ofReal q.1 •
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
            (fun p : ℝ × ℝ =>
              ENNReal.ofReal (chiPDF (k + 1) r) * ENNReal.ofReal (Real.sin α)⁻¹ *
                ENNReal.ofReal (Real.sin α)⁻¹ *
                gaussianPDF 0 1 ((p.1 - r * Real.cos α) / Real.sin α) *
                ENNReal.ofReal (chiPDF k (p.2 / Real.sin α)) *
                S.indicator 1 (φ_ang p.1 p.2)) (polarCoord.symm q) =
        ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (Set.Ioo (0 : ℝ) Real.pi).indicator
            (fun θ => S.indicator 1 θ *
              ENNReal.ofReal ((Real.pi * Real.Gamma (k : ℝ))⁻¹ *
                ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin θ) ^ (k - 1)) *
              ENNReal.ofReal (r ^ k * q.1 ^ k *
                Real.exp (-(r ^ 2 + q.1 ^ 2 - 2 * r * q.1 * Real.cos α * Real.cos θ) /
                  (2 * Real.sin α ^ 2)))) q.2 := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun q hq => ?_
      have hρ : 0 < q.1 := hq.1
      have hθ_range : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
      have hiff : polarCoord.symm q ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) ↔
          q.2 ∈ Set.Ioo (0 : ℝ) Real.pi := by
        simp only [polarCoord_symm_apply, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and,
          mul_pos_iff_of_pos_left hρ]
        constructor
        · intro hs
          refine ⟨?_, hθ_range.2⟩
          by_contra hle; push Not at hle
          have : Real.sin q.2 ≤ 0 := by
            rw [← neg_nonneg, ← Real.sin_neg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ_range.1])
          linarith
        · intro hmem
          exact Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
      by_cases hmem : q.2 ∈ Set.Ioo (0 : ℝ) Real.pi
      · have hsinθ : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
        have hpos_v : 0 < q.1 * Real.sin q.2 / Real.sin α := by positivity
        have hang : φ_ang (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) = q.2 := by
          dsimp [φ_ang]
          have hnorm : Real.sqrt ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) = q.1 := by
            have : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
              calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
                  = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
                _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
            rw [this, Real.sqrt_sq hρ.le]
          rw [hnorm, mul_div_cancel_left₀ _ hρ.ne', Real.arccos_cos hmem.1.le hmem.2.le]
        rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
        simp only [smul_eq_mul, polarCoord_symm_apply, hang]
        rw [show ENNReal.ofReal q.1 * (ENNReal.ofReal (chiPDF (k + 1) r) *
              ENNReal.ofReal (Real.sin α)⁻¹ * ENNReal.ofReal (Real.sin α)⁻¹ *
              gaussianPDF 0 1 ((q.1 * Real.cos q.2 - r * Real.cos α) / Real.sin α) *
              ENNReal.ofReal (chiPDF k (q.1 * Real.sin q.2 / Real.sin α)) *
              S.indicator 1 q.2) =
            S.indicator 1 q.2 * (ENNReal.ofReal q.1 * ENNReal.ofReal (chiPDF (k + 1) r) *
              ENNReal.ofReal (Real.sin α)⁻¹ * ENNReal.ofReal (Real.sin α)⁻¹ *
              gaussianPDF 0 1 ((q.1 * Real.cos q.2 - r * Real.cos α) / Real.sin α) *
              ENNReal.ofReal (chiPDF k (q.1 * Real.sin q.2 / Real.sin α))) by ring]
        conv_rhs => rw [mul_assoc]
        congr 1
        simp only [chiPDF, if_pos hrpos, if_pos hpos_v, Nat.add_sub_cancel,
          gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
        have hgk1 : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
        have hgk : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
        have hgkk : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hk)
        rw [← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : Real.exp (-(r ^ 2) / 2) *
            Real.exp (-(((q.1 * Real.cos q.2 - r * Real.cos α) / Real.sin α) ^ 2) / 2) *
            Real.exp (-((q.1 * Real.sin q.2 / Real.sin α) ^ 2) / 2) =
            Real.exp (-(r ^ 2 + q.1 ^ 2 - 2 * r * q.1 * Real.cos α * Real.cos q.2) /
              (2 * Real.sin α ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          have hsc1 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
          have hsc2 : Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq q.2
          field_simp [hsinα.ne']
          nlinarith [hsc1, hsc2,
            sq_nonneg (r * Real.sin α), sq_nonneg (q.1 * Real.cos q.2)]
        have hpow_sinα : (Real.sin α)⁻¹ * (Real.sin α)⁻¹ * ((Real.sin α) ^ (k - 1))⁻¹ =
            ((Real.sin α) ^ (k + 1))⁻¹ := by
          rw [← mul_inv, ← mul_inv, mul_assoc, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hk]
        have hpow_ρ : q.1 * q.1 ^ (k - 1) = q.1 ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        have hdivpow : (q.1 * Real.sin q.2 / Real.sin α) ^ (k - 1) =
            q.1 ^ (k - 1) * (Real.sin q.2) ^ (k - 1) * ((Real.sin α) ^ (k - 1))⁻¹ := by
          rw [div_pow, mul_pow, div_eq_mul_inv]
        have hC := C_prod_eq k hk
        calc q.1 * ((2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) *
              r ^ k * Real.exp (-(r ^ 2) / 2)) *
              (Real.sin α)⁻¹ * (Real.sin α)⁻¹ *
              ((Real.sqrt (2 * Real.pi))⁻¹ *
                Real.exp (-(((q.1 * Real.cos q.2 - r * Real.cos α) / Real.sin α) ^ 2) / 2)) *
              ((2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) *
                (q.1 * Real.sin q.2 / Real.sin α) ^ (k - 1) *
                Real.exp (-((q.1 * Real.sin q.2 / Real.sin α) ^ 2) / 2))
            = ((2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) *
                (Real.sqrt (2 * Real.pi))⁻¹ *
                ((2 : ℝ) ^ (1 - (k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2))) *
              ((Real.sin α)⁻¹ * (Real.sin α)⁻¹ * ((Real.sin α) ^ (k - 1))⁻¹) *
              (Real.sin q.2) ^ (k - 1) *
              (r ^ k * (q.1 * q.1 ^ (k - 1)) *
                (Real.exp (-(r ^ 2) / 2) *
                  Real.exp (-(((q.1 * Real.cos q.2 - r * Real.cos α) / Real.sin α) ^ 2) / 2) *
                  Real.exp (-((q.1 * Real.sin q.2 / Real.sin α) ^ 2) / 2))) := by
                rw [hdivpow]; ring
          _ = _ := by rw [hC, hpow_sinα, hpow_ρ, hexp]
      · simp only [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem,
          smul_eq_mul, mul_zero]
    have hpol' : ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioo (0 : ℝ) Real.pi).indicator
          (fun θ => S.indicator 1 θ *
            ENNReal.ofReal ((Real.pi * Real.Gamma (k : ℝ))⁻¹ *
              ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin θ) ^ (k - 1)) *
            ENNReal.ofReal (r ^ k * q.1 ^ k *
              Real.exp (-(r ^ 2 + q.1 ^ 2 - 2 * r * q.1 * Real.cos α * Real.cos θ) /
                (2 * Real.sin α ^ 2)))) q.2 =
        ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi).indicator
            (fun q : ℝ × ℝ => S.indicator 1 q.2 *
              ENNReal.ofReal ((Real.pi * Real.Gamma (k : ℝ))⁻¹ *
                ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin q.2) ^ (k - 1)) *
              ENNReal.ofReal (r ^ k * q.1 ^ k *
                Real.exp (-(r ^ 2 + q.1 ^ 2 - 2 * r * q.1 * Real.cos α * Real.cos q.2) /
                  (2 * Real.sin α ^ 2)))) q := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod isOpen_Ioo.measurableSet) fun q _ => ?_
      by_cases hm : q.2 ∈ Set.Ioo (0 : ℝ) Real.pi
      · simp [hm]
      · simp [hm]
    rw [hpol, hpol', Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas_q : Measurable (fun q : ℝ × ℝ =>
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi).indicator
          (fun q : ℝ × ℝ => S.indicator (1 : ℝ → ℝ≥0∞) q.2 *
            ENNReal.ofReal ((Real.pi * Real.Gamma (k : ℝ))⁻¹ *
              ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin q.2) ^ (k - 1)) *
            ENNReal.ofReal (r ^ k * q.1 ^ k *
              Real.exp (-(r ^ 2 + q.1 ^ 2 - 2 * r * q.1 * Real.cos α * Real.cos q.2) /
                (2 * Real.sin α ^ 2)))) q) := by
      refine Measurable.indicator ?_ (MeasurableSet.univ.prod isOpen_Ioo.measurableSet)
      refine (((measurable_indicator_one hS).comp measurable_snd).mul ?_).mul ?_
      · fun_prop
      · fun_prop
    rw [lintegral_prod _ hmeas_q.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
    have hsub_ind : (fun θ : ℝ =>
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) Real.pi).indicator
          (fun q : ℝ × ℝ => S.indicator (1 : ℝ → ℝ≥0∞) q.2 *
            ENNReal.ofReal ((Real.pi * Real.Gamma (k : ℝ))⁻¹ *
              ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin q.2) ^ (k - 1)) *
            ENNReal.ofReal (r ^ k * q.1 ^ k *
              Real.exp (-(r ^ 2 + q.1 ^ 2 - 2 * r * q.1 * Real.cos α * Real.cos q.2) /
                (2 * Real.sin α ^ 2)))) (ρ, θ)) =
        (Set.Ioo (0 : ℝ) Real.pi).indicator
          (fun θ : ℝ => S.indicator (1 : ℝ → ℝ≥0∞) θ *
            ENNReal.ofReal ((Real.pi * Real.Gamma (k : ℝ))⁻¹ *
              ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin θ) ^ (k - 1)) *
            ENNReal.ofReal (r ^ k * ρ ^ k *
              Real.exp (-(r ^ 2 + ρ ^ 2 - 2 * r * ρ * Real.cos α * Real.cos θ) /
                (2 * Real.sin α ^ 2)))) := by
      funext θ; by_cases hm : θ ∈ Set.Ioo (0 : ℝ) Real.pi <;> simp [hm]
    rw [hsub_ind, lintegral_indicator isOpen_Ioo.measurableSet,
      Measure.restrict_restrict isOpen_Ioo.measurableSet]
    have hinter : Set.Ioo (0 : ℝ) Real.pi ∩ Set.Ioo (-Real.pi) Real.pi = Set.Ioo (0 : ℝ) Real.pi := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun h => h.1, fun h => ⟨h, by linarith [Real.pi_pos], h.2⟩⟩
    rw [hinter]
  -- Step 5d: Swap θ outside and apply inner_J_eq
  rw [setLIntegral_congr_fun measurableSet_Ioi h5c]
  let G : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun x =>
    S.indicator (1 : ℝ → ℝ≥0∞) x.2 *
      ENNReal.ofReal ((Real.pi * Real.Gamma (k : ℝ))⁻¹ *
        ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin x.2) ^ (k - 1)) *
      ENNReal.ofReal (x.1.1 ^ k * x.1.2 ^ k *
        Real.exp (-(x.1.1 ^ 2 + x.1.2 ^ 2 - 2 * x.1.1 * x.1.2 * Real.cos α * Real.cos x.2) /
          (2 * Real.sin α ^ 2)))
  have hG_meas : Measurable G := by
    unfold G
    refine (((measurable_const.indicator hS).comp measurable_snd).mul ?_).mul ?_
    · fun_prop
    · fun_prop
  have hgroup : (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      G ((r, ρ), θ)) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, G (p, θ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (lintegral_prod (fun p : ℝ × ℝ => ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, G (p, θ))
      (Measurable.lintegral_prod_right' hG_meas).aemeasurable).symm
  change (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      G ((r, ρ), θ)) = _
  rw [hgroup, lintegral_lintegral_swap hG_meas.aemeasurable]
  have h5d : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), G (p, θ)) =
        S.indicator 1 θ * ENNReal.ofReal (anglePDF (k + 1) α θ) := by
    intro θ hθ
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hgk : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hk)
    dsimp only [G]
    rw [lintegral_const_mul _ (by fun_prop), inner_J_eq k hk hα hθ, mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold anglePDF
    rw [if_pos hθ]
    have hgam : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k : ℝ) * Real.Gamma (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Real.Gamma_add_one (Nat.cast_ne_zero.mpr hk.ne')
    have hsub1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    have hsub2 : k + 1 - 2 = k - 1 := by omega
    have hsub3 : k + 1 - 1 = k := by omega
    rw [hgam, hsub1, hsub2, hsub3]
    have hpow_sin : ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin α) ^ (2 * (k + 1)) =
        (Real.sin α) ^ (k + 1) := by
      rw [show (Real.sin α) ^ (2 * (k + 1)) = (Real.sin α) ^ (k + 1) * (Real.sin α) ^ (k + 1) by
        rw [← pow_add, two_mul], inv_mul_cancel_left₀ (pow_ne_zero _ hsinα.ne')]
    have hgk_ne : Real.Gamma (k : ℝ) ≠ 0 := hgk.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc (Real.pi * Real.Gamma (k : ℝ))⁻¹ * ((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin θ) ^ (k - 1) *
          ((Real.sin α) ^ (2 * (k + 1)) * ((k : ℝ) * Real.Gamma (k : ℝ)) *
            ∫ ψ in Set.Ioo (0 : ℝ) (Real.pi / 2),
              (Real.sin ψ) ^ k / (1 - Real.cos α * Real.cos θ * Real.sin ψ) ^ (k + 1))
        = ((Real.pi * Real.Gamma (k : ℝ))⁻¹ * ((k : ℝ) * Real.Gamma (k : ℝ))) *
          (((Real.sin α) ^ (k + 1))⁻¹ * (Real.sin α) ^ (2 * (k + 1))) *
          (Real.sin θ) ^ (k - 1) *
          ∫ ψ in Set.Ioo (0 : ℝ) (Real.pi / 2),
            (Real.sin ψ) ^ k / (1 - Real.cos α * Real.cos θ * Real.sin ψ) ^ (k + 1) := by ring
      _ = (k : ℝ) / Real.pi * (Real.sin α) ^ (k + 1) * (Real.sin θ) ^ (k - 1) *
          ∫ ψ in Set.Ioo (0 : ℝ) (Real.pi / 2),
            (Real.sin ψ) ^ k / (1 - Real.cos α * Real.cos θ * Real.sin ψ) ^ (k + 1) := by
              rw [hpow_sin]; field_simp [hgk_ne, hpi_ne]
  rw [setLIntegral_congr_fun isOpen_Ioo.measurableSet h5d]
  rw [← lintegral_indicator isOpen_Ioo.measurableSet, ← lintegral_indicator hS]
  congr 1; funext θ
  by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi
  · by_cases hθS : θ ∈ S <;> simp [hθ, hθS]
  · by_cases hθS : θ ∈ S
    · rw [Set.indicator_of_notMem hθ, Set.indicator_of_mem hθS]; unfold anglePDF; rw [if_neg hθ, ENNReal.ofReal_zero]
    · simp [hθ, hθS]

lemma law_stdGauss_prod {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    ((stdGauss n).prod (stdGauss n)).map
      (fun p => theta p.1 (fun i => Real.cos α * p.1 i + Real.sin α * p.2 i)) =
    angleLaw n α := by
  unfold angleLaw
  split_ifs with h0 hpi h1
  · subst h0; exact law_stdGauss_prod_zero hn
  · subst hpi; exact law_stdGauss_prod_pi hn
  · subst h1
    exact law_stdGauss_prod_one (lt_of_le_of_ne hα0 (Ne.symm h0)) (lt_of_le_of_ne hαπ hpi)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : 0 < k := by omega
    exact law_stdGauss_prod_ge_two k hk
      ⟨lt_of_le_of_ne hα0 (Ne.symm h0), lt_of_le_of_ne hαπ hpi⟩

theorem full_main : ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (x y : Fin m → ℝ), x ≠ 0 → y ≠ 0 →
    let v : ℝ≥0 := (m : ℝ≥0)⁻¹
    let μ := rows n m v
    let θW : (Fin n → Fin m → ℝ) → ℝ := fun W =>
      theta (fun i => ∑ j, W i j * x j) (fun i => ∑ j, W i j * y j)
    μ.map θW = angleLaw n (theta x y) ∧
    ∫ W, θW W ∂μ = theta x y := by
  intro m n hm hn x y hx hy v μ θW
  have hred : μ.map θW = ((stdGauss n).prod (stdGauss n)).map
      (fun p => theta p.1 (fun i => Real.cos (theta x y) * p.1 i + Real.sin (theta x y) * p.2 i)) :=
    reduce_to_stdGauss m n hm x y hx hy
  have hα0 : 0 ≤ theta x y := Real.arccos_nonneg _
  have hαπ : theta x y ≤ Real.pi := Real.arccos_le_pi _
  refine ⟨hred.trans (law_stdGauss_prod hn hα0 hαπ), ?_⟩
  have hmeas1 : Measurable θW := by unfold θW theta; fun_prop
  have hmeas2 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      theta p.1 (fun i => Real.cos (theta x y) * p.1 i + Real.sin (theta x y) * p.2 i)) := by
    unfold theta; fun_prop
  have hint : ∫ W, θW W ∂μ = ∫ θ, θ ∂(μ.map θW) :=
    (integral_map hmeas1.aemeasurable measurable_id.aestronglyMeasurable).symm
  have hint2 : ∫ p, theta p.1 (fun i => Real.cos (theta x y) * p.1 i + Real.sin (theta x y) * p.2 i)
      ∂((stdGauss n).prod (stdGauss n)) =
      ∫ θ, θ ∂(((stdGauss n).prod (stdGauss n)).map
        (fun p => theta p.1 (fun i => Real.cos (theta x y) * p.1 i + Real.sin (theta x y) * p.2 i))) :=
    (integral_map hmeas2.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hint, hred, ← hint2]
  exact expectation_stdGauss_prod hn (theta x y) hα0 hαπ

end OMA.P_mo_372469_c3

theorem OMA.solution : type_of% @OMA.S_mo_372469_c3.main :=
  OMA.P_mo_372469_c3.full_main
