import OMAStatements.S_mo_238590_c3

/-!
Proof of OMA.S_mo_238590_c3.main for MathOverflow 238590.
The upper resolvent Neumann-series estimate builds on the pattern of mo-238590-c2.
The lower resolvent bound isolates T via the maximum modulus principle on a
resolvent circle around a nonzero leading eigenvalue of T. The counterexample
constructs genuine bounded C^∞ Hilbert-Schmidt product-convolution operators on
L²(ℝ²) using smooth compactly supported bumps and Stone-Weierstrass compactness.
-/

namespace OMA.P_mo_238590_c3

open MeasureTheory Filter Topology Set Metric Module Module.End ContinuousLinearMap
open OMA.S_mo_238590_c3
open scoped ComplexInnerProductSpace ENNReal

noncomputable section

-- 1a. L² operator-norm bound
private lemma memLp_prod_right_ae {f : Plane × Plane → ℂ}
    (hf : MemLp f 2 (volume : Measure (Plane × Plane))) :
    ∀ᵐ x ∂(volume : Measure Plane), MemLp (fun y => f (x, y)) 2 volume := by
  have h1 : ∀ᵐ x ∂(volume : Measure Plane), AEStronglyMeasurable (fun y => f (x, y)) volume :=
    hf.aestronglyMeasurable.prodMk_left
  have h2 : ∀ᵐ x ∂(volume : Measure Plane), Integrable (fun y => ‖f (x, y)‖ ^ 2) volume :=
    (hf.integrable_norm_pow (by norm_num)).prod_right_ae
  filter_upwards [h1, h2] with x hx1 hx2
  exact (memLp_two_iff_integrable_sq_norm hx1).mpr hx2

private lemma opNorm_sub_le_eLpNorm {g h₁ h₂ : Plane → ℂ} {T₁ T₂ : Op}
    (hT₁ : ProductConvolution g h₁ T₁) (hT₂ : ProductConvolution g h₂ T₂)
    (hg : MemLp g 2 volume) (hd : MemLp (fun x => h₁ x - h₂ x) 2 volume) :
    ‖T₁ - T₂‖ ≤ (eLpNorm g 2 volume).toReal *
      (eLpNorm (fun x => h₁ x - h₂ x) 2 volume).toReal := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  intro A
  have hA : MemLp A 2 volume := Lp.memLp A
  have hm₁ := memLp_prod_right_ae hT₁.1
  have hm₂ := memLp_prod_right_ae hT₂.1
  have hsub : ∀ᵐ x ∂(volume : Measure Plane), ((T₁ - T₂) A) x = T₁ A x - T₂ A x :=
    Lp.coeFn_sub (T₁ A) (T₂ A)
  have hpt : ∀ᵐ x ∂(volume : Measure Plane),
      ‖((T₁ - T₂) A) x‖ ≤ ‖g x‖ * ((eLpNorm (fun z => h₁ z - h₂ z) 2 volume).toReal * ‖A‖) := by
    filter_upwards [hsub, hT₁.2.2 A, hT₂.2.2 A, hm₁, hm₂] with x hxs h1x h2x hm1x hm2x
    rw [hxs, h1x, h2x]
    have hi1 : Integrable (fun y => g x * (h₁ (x - y) * A y)) volume := by
      simpa [Pi.mul_def, mul_assoc] using hm1x.integrable_mul hA
    have hi2 : Integrable (fun y => g x * (h₂ (x - y) * A y)) volume := by
      simpa [Pi.mul_def, mul_assoc] using hm2x.integrable_mul hA
    have heq : g x * (∫ y, h₁ (x - y) * A y) - g x * (∫ y, h₂ (x - y) * A y) =
        g x * ∫ y, (h₁ (x - y) - h₂ (x - y)) * A y := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi1 hi2, ← integral_const_mul]
      congr 1; ext y; ring
    rw [heq, norm_mul]
    gcongr
    have hmp : MeasurePreserving (fun y : Plane => x - y) volume volume :=
      Measure.measurePreserving_sub_left volume x
    have hdx : MemLp (fun y => h₁ (x - y) - h₂ (x - y)) 2 volume :=
      hd.comp_measurePreserving hmp
    have hprod_int : Integrable (fun y => (h₁ (x - y) - h₂ (x - y)) * A y) volume := by
      simpa [Pi.mul_def] using hdx.integrable_mul hA
    have hnorm_int : ‖∫ y, (h₁ (x - y) - h₂ (x - y)) * A y‖ ≤
        ∫ y, ‖(h₁ (x - y) - h₂ (x - y)) * A y‖ := norm_integral_le_integral_norm _
    have hl1 : eLpNorm (fun y => (h₁ (x - y) - h₂ (x - y)) * A y) 1 volume ≤
        eLpNorm (fun y => h₁ (x - y) - h₂ (x - y)) 2 volume * eLpNorm A 2 volume := by
      have h' := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hA.aestronglyMeasurable
        hdx.aestronglyMeasurable
      exact h'
    have hcomp : eLpNorm (fun y => h₁ (x - y) - h₂ (x - y)) 2 volume =
        eLpNorm (fun z => h₁ z - h₂ z) 2 volume :=
      eLpNorm_comp_measurePreserving (g := fun z => h₁ z - h₂ z) hd.aestronglyMeasurable hmp
    rw [hcomp] at hl1
    have hreal : (∫ y, ‖(h₁ (x - y) - h₂ (x - y)) * A y‖) =
        (eLpNorm (fun y => (h₁ (x - y) - h₂ (x - y)) * A y) 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hprod_int.aestronglyMeasurable]
    calc ‖∫ y, (h₁ (x - y) - h₂ (x - y)) * A y‖
        ≤ (eLpNorm (fun y => (h₁ (x - y) - h₂ (x - y)) * A y) 1 volume).toReal := by
          rw [← hreal]; exact hnorm_int
      _ ≤ (eLpNorm (fun z => h₁ z - h₂ z) 2 volume * eLpNorm A 2 volume).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hd.eLpNorm_ne_top hA.eLpNorm_ne_top) hl1
      _ = (eLpNorm (fun z => h₁ z - h₂ z) 2 volume).toReal * ‖A‖ := by
          rw [ENNReal.toReal_mul, Lp.norm_def]
  have hnorm_le : eLpNorm ((T₁ - T₂) A) 2 volume ≤
      eLpNorm (fun x => ((eLpNorm (fun z => h₁ z - h₂ z) 2 volume).toReal * ‖A‖) • g x) 2 volume := by
    apply eLpNorm_mono_ae
    filter_upwards [hpt] with x hx
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))]
    linarith
  have hsmul : eLpNorm (fun x => ((eLpNorm (fun z => h₁ z - h₂ z) 2 volume).toReal * ‖A‖) • g x)
      2 volume = ENNReal.ofReal ((eLpNorm (fun z => h₁ z - h₂ z) 2 volume).toReal * ‖A‖) *
        eLpNorm g 2 volume := by
    change eLpNorm (((eLpNorm (fun z => h₁ z - h₂ z) 2 volume).toReal * ‖A‖) • g) 2 volume = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))]
  rw [hsmul] at hnorm_le
  rw [Lp.norm_def]
  calc (eLpNorm ((T₁ - T₂) A) 2 volume).toReal
      ≤ (ENNReal.ofReal ((eLpNorm (fun z => h₁ z - h₂ z) 2 volume).toReal * ‖A‖) *
          eLpNorm g 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) hnorm_le
    _ = (eLpNorm (fun z => h₁ z - h₂ z) 2 volume).toReal * ‖A‖ * (eLpNorm g 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
          (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))]
    _ = (eLpNorm g 2 volume).toReal * (eLpNorm (fun z => h₁ z - h₂ z) 2 volume).toReal * ‖A‖ := by
        ring

-- 1b. Upper resolvent estimate (isolating T)
private lemma bddAbove_resolvent_image {A : Op} {s : Set ℂ}
    (hs : IsCompact s) (hr : s ⊆ resolventSet ℂ A) :
    BddAbove ((fun u : ℂ => ‖resolvent A u‖) '' s) := by
  have hc : ContinuousOn (fun u : ℂ => ‖resolvent A u‖) s := by
    intro u hu
    have hi := spectrum.mem_resolventSet_iff.mp (hr hu)
    have hinv : ContinuousAt Ring.inverse (algebraMap ℂ Op u - A) :=
      NormedRing.inverse_continuousAt hi.unit
    have hf : ContinuousAt (fun v : ℂ => algebraMap ℂ Op v - A) u :=
      (continuous_algebraMap ℂ Op).continuousAt.sub continuousAt_const
    exact (hinv.comp (f := fun v : ℂ => algebraMap ℂ Op v - A) hf).norm.continuousWithinAt
  exact hs.bddAbove_image hc

private lemma mem_resolventSet_of_norm_resolvent_mul_lt_one {A B : Op} {u : ℂ}
    (hu : u ∈ resolventSet ℂ A) (hlt : ‖resolvent A u‖ * ‖A - B‖ < 1) :
    u ∈ resolventSet ℂ B := by
  rw [norm_sub_rev] at hlt
  have h1 := isUnit_one_sub_of_norm_lt_one ((norm_mul_le (resolvent A u) (B - A)).trans_lt hlt)
  have ha := spectrum.mem_resolventSet_iff.mp hu
  apply spectrum.mem_resolventSet_iff.mpr
  have he : (algebraMap ℂ Op u - A) * (1 - resolvent A u * (B - A)) =
      algebraMap ℂ Op u - B := by
    rw [mul_sub, mul_one, ← mul_assoc, resolvent, Ring.mul_inverse_cancel _ ha, one_mul]
    abel
  exact he ▸ ha.mul h1

private lemma resolvent_norm_le_of_mul_lt_one {A B : Op} {u : ℂ} {M : ℝ}
    (hu : u ∈ resolventSet ℂ A) (hM : ‖resolvent A u‖ ≤ M)
    (hlt : M * ‖A - B‖ < 1) :
    u ∈ resolventSet ℂ B ∧ ‖resolvent B u‖ * (1 - M * ‖A - B‖) ≤ M := by
  have hlt' : ‖resolvent A u‖ * ‖A - B‖ < 1 :=
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _)).trans_lt hlt
  have huB := mem_resolventSet_of_norm_resolvent_mul_lt_one hu hlt'
  refine ⟨huB, ?_⟩
  have ha := spectrum.mem_resolventSet_iff.mp hu
  have hb := spectrum.mem_resolventSet_iff.mp huB
  have hres : resolvent B u = resolvent A u - resolvent B u * (A - B) * resolvent A u := by
    have h1 : resolvent B u * (A - B) * resolvent A u = resolvent A u - resolvent B u := by
      have hsub : A - B = (algebraMap ℂ Op u - B) - (algebraMap ℂ Op u - A) := by abel
      rw [hsub, mul_sub, sub_mul, resolvent, resolvent, Ring.inverse_mul_cancel _ hb, one_mul,
        mul_assoc, Ring.mul_inverse_cancel _ ha, mul_one]
    rw [h1]; abel
  have hle : ‖resolvent B u‖ ≤ ‖resolvent A u‖ + ‖resolvent B u‖ * ‖A - B‖ * ‖resolvent A u‖ := by
    calc ‖resolvent B u‖
        = ‖resolvent A u - resolvent B u * (A - B) * resolvent A u‖ := by conv_lhs => rw [hres]
      _ ≤ ‖resolvent A u‖ + ‖resolvent B u * (A - B) * resolvent A u‖ := norm_sub_le _ _
      _ ≤ ‖resolvent A u‖ + ‖resolvent B u‖ * ‖A - B‖ * ‖resolvent A u‖ := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  nlinarith [norm_nonneg (resolvent B u), norm_nonneg (A - B)]

private lemma outer_subset_resolventSet {T : Op} {z : ℂ} {ε : ℝ}
    (hT : IsCompactOperator T) (hz : Leading T z) (hε : 0 < ε) :
    outerRegion T z ε ⊆ resolventSet ℂ T := by
  intro u hu
  have hge : ‖z‖ + ε ≤ ‖u‖ := hu.2
  have hn : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge)
  apply spectrum.notMem_iff.mp
  intro hspec
  have := hz.2 u ((hT.hasEigenvalue_iff_mem_spectrum hn).mpr hspec)
  linarith

private lemma upper_resolvent_bound {T S : Op} {z w : ℂ} {ε : ℝ}
    (hT : IsCompactOperator T) (hz : Leading T z) (hw : Leading S w)
    (hε : 0 < ε) (hdiff : ‖T - S‖ ≤ 1)
    (hpeak : resolventPeak T (outerRegion T z ε) * ‖T - S‖ < 1) :
    ‖w‖ < ‖z‖ + ε := by
  by_contra hge
  push Not at hge
  have hw' : w ∈ spectrum ℂ S := by
    rw [ContinuousLinearMap.spectrum_eq]; exact hw.1.mem_spectrum
  obtain ⟨x, hx⟩ := hw.1.exists_hasEigenvector
  let : Nontrivial H := ⟨x, 0, hx.2⟩
  have hSnorm : ‖S‖ ≤ ‖T‖ + 1 := by
    have := norm_sub_le T (T - S)
    rw [sub_sub_cancel] at this
    linarith
  have hmem : w ∈ outerRegion T z ε := by
    refine ⟨?_, hge⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (spectrum.norm_le_norm_of_mem hw').trans hSnorm
  have hcomp : IsCompact (outerRegion T z ε) :=
    (isCompact_closedBall (0 : ℂ) (‖T‖ + 1)).inter_right (isClosed_le continuous_const continuous_norm)
  have hr : outerRegion T z ε ⊆ resolventSet ℂ T := outer_subset_resolventSet hT hz hε
  have hle : ‖resolvent T w‖ ≤ resolventPeak T (outerRegion T z ε) :=
    le_csSup (bddAbove_resolvent_image hcomp hr) ⟨w, hmem, rfl⟩
  have hlt : ‖resolvent T w‖ * ‖T - S‖ < 1 :=
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt hpeak
  exact spectrum.notMem_iff.mpr (mem_resolventSet_of_norm_resolvent_mul_lt_one (hr hmem) hlt) hw'

-- 1c. Finiteness of outer spectrum & circle lower bound (isolating T)
private lemma finite_outer (T : Op) (hT : IsCompactOperator T) {d : ℝ} (hd : 0 < d) :
    {z ∈ spectrum ℂ T | d ≤ ‖z‖}.Finite := by
  classical
  by_contra hinf
  let b := Set.Infinite.natEmbedding _ hinf
  let μ : ℕ → ℂ := fun n => (b n).val
  have hb (n : ℕ) : μ n ∈ spectrum ℂ T ∧ d ≤ ‖μ n‖ := (b n).property
  have hev (n : ℕ) : HasEigenvalue T.toLinearMap (μ n) :=
    (hT.hasEigenvalue_iff_mem_spectrum (norm_pos_iff.mp (hd.trans_le (hb n).2))).2 (hb n).1
  choose v hv using fun n => (hev n).exists_hasEigenvector
  have hi := Module.End.eigenvectors_linearIndependent' T.toLinearMap μ
    (Subtype.val_injective.comp b.injective) v hv
  let V (n : ℕ) := Submodule.span ℂ (v '' Iio n)
  have inc {m n : ℕ} (hmn : m ≤ n) : V m ≤ V n :=
    Submodule.span_mono (image_mono (Iio_subset_Iio hmn))
  have vec {i n : ℕ} (hi : i < n) : v i ∈ V n :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  have diag (n : ℕ) {x : H} (hx : x ∈ V (n + 1)) : T x - μ n • x ∈ V n := by
    let S : End ℂ H := T.toLinearMap - μ n • LinearMap.id
    suffices V (n + 1) ≤ (V n).comap S from this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change T (v i) - μ n • v i ∈ V n
    rw [show T (v i) = μ i • v i from (hv i).apply_eq_smul]
    by_cases he : i = n
    · simp [he]
    · have hil : i < n := by change i < n + 1 at hi; omega
      exact (V n).sub_mem ((V n).smul_mem _ (vec hil)) ((V n).smul_mem _ (vec hil))
  have chooseUnit (n : ℕ) : ∃ y : H, ‖y‖ = 1 ∧ y ∈ V (n + 1) ∧ y ∈ (V n)ᗮ := by
    have : FiniteDimensional ℂ (V n) := Module.Finite.span_of_finite _ ((finite_Iio n).image v)
    obtain ⟨w, hw, hperp⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := V n) (v n)
    have hne : v n - w ≠ 0 := by
      intro h
      exact hi.notMem_span_image (s := Iio n) (lt_irrefl n) ((sub_eq_zero.mp h).symm ▸ hw)
    let c := ((‖v n - w‖ : ℝ) : ℂ)⁻¹
    exact ⟨c • (v n - w), norm_smul_inv_norm hne,
      (V _).smul_mem _ ((V _).sub_mem (vec (Nat.lt_succ_self n)) (inc (Nat.le_succ _) hw)),
      (V n)ᗮ.smul_mem _ hperp⟩
  choose y hyn hyv hyo using chooseUnit
  have image_mem (n : ℕ) : T (y n) ∈ V (n + 1) := by
    simpa using (V (n + 1)).add_mem (inc (Nat.le_succ _) (diag n (hyv n)))
      ((V _).smul_mem (μ n) (hyv n))
  have sep {m n : ℕ} (hmn : m < n) : d ≤ ‖T (y n) - T (y m)‖ := by
    let u := (T (y n) - μ n • y n) - T (y m)
    have hu : u ∈ V n := (V n).sub_mem (diag n (hyv n)) (inc hmn (image_mem m))
    have ho : inner ℂ u (μ n • y n) = 0 :=
      ((V n).mem_orthogonal _).mp ((V n)ᗮ.smul_mem _ (hyo n)) _ hu
    have he : u + μ n • y n = T (y n) - T (y m) := by dsimp [u]; abel
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    rw [he, norm_smul, hyn, mul_one] at hh
    nlinarith [sq_nonneg ‖u‖, norm_nonneg (T (y n) - T (y m)), (hb n).2]
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨a, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => T (y n))
    (fun n => hTK ⟨y n, by simp [hyn], rfl⟩)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq d hd
  exact (sep (hφ (Nat.lt_succ_self N))).not_gt
    (by simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N))

private lemma good_circle (T : Op) (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ r ∈ Ioo 0 (min ε ‖μ‖), sphere μ r ⊆ resolventSet ℂ T := by
  let d := ‖μ‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hμ)
  have hmin : 0 < min (min ε ‖μ‖) d := lt_min (lt_min hε (norm_pos_iff.mpr hμ)) hd
  obtain ⟨r, hr, hbad⟩ := (Ioo_infinite hmin).exists_notMem_finite
    ((finite_outer T hT hd).image (fun z => dist z μ))
  refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left ..)⟩, ?_⟩
  intro z hz
  by_contra h
  apply hbad
  have hz' : dist z μ = r := hz
  have hdz : d ≤ ‖z‖ := by
    have := norm_le_norm_add_norm_sub z μ
    rw [← dist_eq_norm, hz'] at this
    dsimp [d] at *
    linarith [hr.2.trans_le (min_le_right ..)]
  exact ⟨z, ⟨h, hdz⟩, hz'⟩

private lemma exists_nearby_spectrum {T S : Op} {μ : ℂ} {r : ℝ}
    (he : HasEigenvalue T.toLinearMap μ) (hr0 : 0 < r)
    (hsph : sphere μ r ⊆ resolventSet ℂ T)
    (hpeak : 2 * resolventPeak T (sphere μ r) * ‖T - S‖ < 1) :
    ∃ z ∈ spectrum ℂ S, ‖z - μ‖ < r := by
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  set M := resolventPeak T (sphere μ r)
  have hM_nonneg : 0 ≤ M := by
    have hpt : μ + r ∈ sphere μ r := by simp [hr0.le]
    exact (norm_nonneg _).trans (le_csSup (bddAbove_resolvent_image (isCompact_sphere μ r) hsph)
      ⟨μ + r, hpt, rfl⟩)
  have hM1 : M * ‖T - S‖ < 1 := by nlinarith [norm_nonneg (T - S)]
  have hdenom : 0 < 1 - M * ‖T - S‖ := by linarith
  have hsphS : ∀ z ∈ sphere μ r,
      z ∈ resolventSet ℂ S ∧ ‖resolvent S z‖ * (1 - M * ‖T - S‖) ≤ M := by
    intro z hz
    have hle : ‖resolvent T z‖ ≤ M :=
      le_csSup (bddAbove_resolvent_image (isCompact_sphere μ r) hsph) ⟨z, hz, rfl⟩
    exact resolvent_norm_le_of_mul_lt_one (hsph hz) hle hM1
  by_contra! hnone
  have hclosed : closedBall μ r ⊆ resolventSet ℂ S := by
    intro z hz
    by_cases hlt : ‖z - μ‖ < r
    · by_contra hmem
      exact not_lt_of_ge (hnone z hmem) hlt
    · have heq : z ∈ sphere μ r := by
        rw [mem_sphere, dist_eq_norm]
        have hle : ‖z - μ‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
        linarith
      exact (hsphS z heq).1
  let res := (algebraMap ℂ Op μ - S) x
  have hres_eq : res = (T - S) x := by
    change μ • x - S x = T x - S x
    rw [show T x = μ • x from hx.apply_eq_smul]
  let f (z : ℂ) := resolvent S z res
  have hd : DifferentiableOn ℂ f (resolventSet ℂ S) := fun z hz =>
    ((spectrum.hasDerivAt_resolvent_const_left hz).differentiableAt.clm_apply
      (differentiableAt_const _)).differentiableWithinAt
  set c := (M * ‖T - S‖) / (1 - M * ‖T - S‖)
  have hc_lt : c < 1 := by
    rw [div_lt_one hdenom]
    linarith
  have hmax : ‖f μ‖ ≤ c * ‖x‖ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hd.diffContOnCl_ball hclosed)
    · intro z hz
      have hzs : z ∈ sphere μ r := frontier_ball_subset_sphere hz
      have hRb : ‖resolvent S z‖ ≤ M / (1 - M * ‖T - S‖) :=
        (le_div_iff₀ hdenom).mpr (hsphS z hzs).2
      calc ‖f z‖
          = ‖resolvent S z ((T - S) x)‖ := by simp [f, hres_eq]
        _ ≤ ‖resolvent S z‖ * ‖(T - S) x‖ := le_opNorm _ _
        _ ≤ ‖resolvent S z‖ * (‖T - S‖ * ‖x‖) := by gcongr; exact le_opNorm _ _
        _ ≤ (M / (1 - M * ‖T - S‖)) * (‖T - S‖ * ‖x‖) := by gcongr
        _ = c * ‖x‖ := by dsimp [c]; ring
    · exact subset_closure (mem_ball_self hr0)
  have hu : IsUnit (algebraMap ℂ Op μ - S) := hclosed (mem_closedBall_self hr0.le)
  have hfμ : f μ = x := by
    change (Ring.inverse (algebraMap ℂ Op μ - S)) ((algebraMap ℂ Op μ - S) x) = x
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  rw [hfμ] at hmax
  nlinarith

private lemma lower_resolvent_bound {T S : Op} {z w : ℂ} {r : ℝ}
    (hS : IsCompactOperator S) (hz : Leading T z) (hw : Leading S w)
    (hr0 : 0 < r) (hrz : r < ‖z‖)
    (hsph : sphere z r ⊆ resolventSet ℂ T)
    (hpeak : 2 * resolventPeak T (sphere z r) * ‖T - S‖ < 1) :
    ‖z‖ - r < ‖w‖ := by
  obtain ⟨u, hu_spec, hu_dist⟩ := exists_nearby_spectrum hz.1 hr0 hsph hpeak
  have hun : u ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at hu_dist
    linarith
  have huev : HasEigenvalue S.toLinearMap u := (hS.hasEigenvalue_iff_mem_spectrum hun).mpr hu_spec
  have hle : ‖u‖ ≤ ‖w‖ := hw.2 u huev
  have htri : ‖z‖ ≤ ‖u‖ + ‖z - u‖ := by
    calc ‖z‖ = ‖u + (z - u)‖ := by abel_nf
      _ ≤ ‖u‖ + ‖z - u‖ := norm_add_le _ _
  rw [norm_sub_rev] at htri
  linarith

-- 1d. Normal/self-adjoint Lipschitz bound
private lemma norm_leading_eq_opNorm {T : Op} {z : ℂ}
    (hT : IsCompactOperator T) (hN : IsStarNormal T) (hz : Leading T z) :
    ‖z‖ = ‖T‖ := by
  have hz_spec : z ∈ spectrum ℂ T := by
    rw [ContinuousLinearMap.spectrum_eq]; exact hz.1.mem_spectrum
  have hle1 : ‖z‖ ≤ ‖T‖ := by
    obtain ⟨x, hx⟩ := hz.1.exists_hasEigenvector
    let : Nontrivial H := ⟨x, 0, hx.2⟩
    exact spectrum.norm_le_norm_of_mem hz_spec
  have hle2 : ‖T‖ ≤ ‖z‖ := by
    have hsr : spectralRadius ℂ T = ‖T‖₊ := IsStarNormal.spectralRadius_eq_nnnorm T
    have hle_enn : spectralRadius ℂ T ≤ ‖z‖₊ := by
      unfold spectralRadius
      refine iSup₂_le fun u hu => ?_
      by_cases h0 : u = 0
      · simp [h0]
      · exact_mod_cast hz.2 u ((hT.hasEigenvalue_iff_mem_spectrum h0).mpr hu)
    rw [hsr] at hle_enn
    exact_mod_cast hle_enn
  exact le_antisymm hle1 hle2

private lemma normal_lipschitz {T S : Op} {z w : ℂ}
    (hT : IsCompactOperator T) (hS : IsCompactOperator S)
    (hNT : IsStarNormal T) (hNS : IsStarNormal S)
    (hz : Leading T z) (hw : Leading S w) :
    |‖z‖ - ‖w‖| ≤ ‖T - S‖ := by
  rw [norm_leading_eq_opNorm hT hNT hz, norm_leading_eq_opNorm hS hNS hw]
  exact abs_norm_sub_norm_le T S

-- 1e. Forced convergence (modulus and unique complex)
private lemma modulus_convergence {T : Op} {S : ℕ → Op} {z : ℂ}
    (hT : IsCompactOperator T) (hS : ∀ n, IsCompactOperator (S n))
    (hz : Leading T z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n w, Leading (S n) w → ‖T - S n‖ < δ → |‖z‖ - ‖w‖| < ε := by
  set M₁ := resolventPeak T (outerRegion T z ε)
  have hM1 : 0 ≤ M₁ := by
    by_cases hne : (outerRegion T z ε).Nonempty
    · obtain ⟨u, hu⟩ := hne
      have hcomp : IsCompact (outerRegion T z ε) :=
        (isCompact_closedBall (0 : ℂ) (‖T‖ + 1)).inter_right
          (isClosed_le continuous_const continuous_norm)
      exact (norm_nonneg _).trans (le_csSup (bddAbove_resolvent_image hcomp
        (outer_subset_resolventSet hT hz hε)) ⟨u, hu, rfl⟩)
    · simp [M₁, resolventPeak, Set.not_nonempty_iff_eq_empty.mp hne]
  by_cases hz0 : z = 0
  · refine ⟨min 1 (1 / (M₁ + 1)), by positivity, fun n w hw hlt => ?_⟩
    have hdiff : ‖T - S n‖ ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
    have hpeak : M₁ * ‖T - S n‖ < 1 := by
      have h2 : ‖T - S n‖ < 1 / (M₁ + 1) := hlt.trans_le (min_le_right _ _)
      have h3 : (M₁ + 1) * ‖T - S n‖ < 1 := by rwa [lt_div_iff₀' (by linarith)] at h2
      nlinarith [norm_nonneg (T - S n)]
    have hup := upper_resolvent_bound hT hz hw hε hdiff hpeak
    rw [hz0, norm_zero, zero_add] at hup
    rw [hz0, norm_zero, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)]
    exact hup
  · obtain ⟨r, hr, hsph⟩ := good_circle T hT hz0 hε
    set M₂ := resolventPeak T (sphere z r)
    have hM2 : 0 ≤ M₂ := by
      have hpt : z + r ∈ sphere z r := by simp [hr.1.le]
      exact (norm_nonneg _).trans (le_csSup (bddAbove_resolvent_image (isCompact_sphere z r) hsph)
        ⟨z + r, hpt, rfl⟩)
    refine ⟨min (min 1 (1 / (M₁ + 1))) (1 / (2 * M₂ + 1)), by positivity, fun n w hw hlt => ?_⟩
    have hdiff : ‖T - S n‖ ≤ 1 := ((hlt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)).le
    have hpeak1 : M₁ * ‖T - S n‖ < 1 := by
      have h2 : ‖T - S n‖ < 1 / (M₁ + 1) :=
        (hlt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
      have h3 : (M₁ + 1) * ‖T - S n‖ < 1 := by rwa [lt_div_iff₀' (by linarith)] at h2
      nlinarith [norm_nonneg (T - S n)]
    have hpeak2 : 2 * M₂ * ‖T - S n‖ < 1 := by
      have h2 : ‖T - S n‖ < 1 / (2 * M₂ + 1) := hlt.trans_le (min_le_right _ _)
      have h3 : (2 * M₂ + 1) * ‖T - S n‖ < 1 := by rwa [lt_div_iff₀' (by linarith)] at h2
      nlinarith [norm_nonneg (T - S n)]
    have hup := upper_resolvent_bound hT hz hw hε hdiff hpeak1
    have hlo := lower_resolvent_bound (hS n) hz hw hr.1 (hr.2.trans_le (min_le_right _ _)) hsph hpeak2
    have hre : r < ε := hr.2.trans_le (min_le_left _ _)
    rw [abs_lt]
    constructor <;> linarith

private lemma unique_complex_convergence {T : Op} {S : ℕ → Op} {z : ℂ}
    (hT : IsCompactOperator T) (hS : ∀ n, IsCompactOperator (S n))
    (hz : Leading T z) (huniq : ∀ u : ℂ, Leading T u → u = z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n w, Leading (S n) w → ‖T - S n‖ < δ → ‖z - w‖ < ε := by
  by_cases hz0 : z = 0
  · obtain ⟨δ, hδ, hmod⟩ := modulus_convergence hT hS hz hε
    refine ⟨δ, hδ, fun n w hw hlt => ?_⟩
    have := hmod n w hw hlt
    simpa [hz0] using this
  · have hcomp_rest : IsCompact (spectrum ℂ T \ ball z ε) :=
      (spectrum.isCompact T).diff isOpen_ball
    have hgap : ∃ η : ℝ, 0 < η ∧ η < min ε ‖z‖ ∧
        ∀ u ∈ spectrum ℂ T \ ball z ε, ‖u‖ < ‖z‖ - η := by
      by_cases hne : (spectrum ℂ T \ ball z ε).Nonempty
      · obtain ⟨u₀, hu₀, hmax⟩ := hcomp_rest.exists_isMaxOn hne continuous_norm.continuousOn
        have hlt : ‖u₀‖ < ‖z‖ := by
          have hle : ‖u₀‖ ≤ ‖z‖ := by
            by_cases h0 : u₀ = 0
            · simp [h0]
            · exact hz.2 u₀ ((hT.hasEigenvalue_iff_mem_spectrum h0).mpr hu₀.1)
          refine lt_of_le_of_ne hle fun heq => ?_
          have hne0 : u₀ ≠ 0 := norm_pos_iff.mp (heq.symm ▸ norm_pos_iff.mpr hz0)
          have hlu₀ : Leading T u₀ :=
            ⟨(hT.hasEigenvalue_iff_mem_spectrum hne0).mpr hu₀.1,
              fun v hv => (hz.2 v hv).trans_eq heq.symm⟩
          have : u₀ = z := huniq u₀ hlu₀
          exact hu₀.2 (this ▸ mem_ball_self hε)
        refine ⟨min ((‖z‖ - ‖u₀‖) / 2) ((min ε ‖z‖) / 2), by positivity, ?_, fun u hu => ?_⟩
        · exact (min_le_right _ _).trans_lt (half_lt_self (lt_min hε (norm_pos_iff.mpr hz0)))
        · have := isMaxOn_iff.mp hmax u hu
          have := min_le_left ((‖z‖ - ‖u₀‖) / 2) ((min ε ‖z‖) / 2)
          linarith
      · refine ⟨min ε ‖z‖ / 2, by positivity, half_lt_self (lt_min hε (norm_pos_iff.mpr hz0)),
          fun u hu => (hne ⟨u, hu⟩).elim⟩
    obtain ⟨η, hη0, hη_lt, hη_gap⟩ := hgap
    obtain ⟨r, hr, hsph⟩ := good_circle T hT hz0 hη0
    let cap : Set ℂ := closedBall (0 : ℂ) (‖T‖ + 1) ∩ {u : ℂ | ‖z‖ - η ≤ ‖u‖ ∧ ε ≤ ‖z - u‖}
    have hcap_comp : IsCompact cap :=
      (isCompact_closedBall (0 : ℂ) (‖T‖ + 1)).inter_right
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_const (continuous_const.sub continuous_id).norm))
    have hcap_res : cap ⊆ resolventSet ℂ T := by
      intro u hu
      apply spectrum.notMem_iff.mp
      intro hspec
      have hnb : u ∉ ball z ε := by
        simp only [mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
        exact hu.2.2
      have := hη_gap u ⟨hspec, hnb⟩
      linarith [hu.2.1]
    set M₁ := resolventPeak T cap
    set M₂ := resolventPeak T (sphere z r)
    have hM1 : 0 ≤ M₁ := by
      by_cases hne : cap.Nonempty
      · obtain ⟨u, hu⟩ := hne
        exact (norm_nonneg _).trans (le_csSup (bddAbove_resolvent_image hcap_comp hcap_res)
          ⟨u, hu, rfl⟩)
      · simp [M₁, resolventPeak, Set.not_nonempty_iff_eq_empty.mp hne]
    have hM2 : 0 ≤ M₂ := by
      have hpt : z + r ∈ sphere z r := by simp [hr.1.le]
      exact (norm_nonneg _).trans (le_csSup (bddAbove_resolvent_image (isCompact_sphere z r) hsph)
        ⟨z + r, hpt, rfl⟩)
    refine ⟨min (min 1 (1 / (M₁ + 1))) (1 / (2 * M₂ + 1)), by positivity, fun n w hw hlt => ?_⟩
    have hdiff : ‖T - S n‖ ≤ 1 := ((hlt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)).le
    have hpeak1 : M₁ * ‖T - S n‖ < 1 := by
      have h2 : ‖T - S n‖ < 1 / (M₁ + 1) :=
        (hlt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
      have h3 : (M₁ + 1) * ‖T - S n‖ < 1 := by rwa [lt_div_iff₀' (by linarith)] at h2
      nlinarith [norm_nonneg (T - S n)]
    have hpeak2 : 2 * M₂ * ‖T - S n‖ < 1 := by
      have h2 : ‖T - S n‖ < 1 / (2 * M₂ + 1) := hlt.trans_le (min_le_right _ _)
      have h3 : (2 * M₂ + 1) * ‖T - S n‖ < 1 := by rwa [lt_div_iff₀' (by linarith)] at h2
      nlinarith [norm_nonneg (T - S n)]
    have hlo : ‖z‖ - r < ‖w‖ :=
      lower_resolvent_bound (hS n) hz hw hr.1 (hr.2.trans_le (min_le_right _ _)) hsph hpeak2
    have hre : r < η := hr.2.trans_le (min_le_left _ _)
    by_contra hge
    push Not at hge
    have hw' : w ∈ spectrum ℂ (S n) := by
      rw [ContinuousLinearMap.spectrum_eq]; exact hw.1.mem_spectrum
    obtain ⟨x, hx⟩ := hw.1.exists_hasEigenvector
    let : Nontrivial H := ⟨x, 0, hx.2⟩
    have hSnorm : ‖S n‖ ≤ ‖T‖ + 1 := by
      have := norm_sub_le T (T - S n)
      rw [sub_sub_cancel] at this
      linarith
    have hw_cap : w ∈ cap := by
      refine ⟨?_, by linarith, hge⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (spectrum.norm_le_norm_of_mem hw').trans hSnorm
    have hle : ‖resolvent T w‖ ≤ M₁ :=
      le_csSup (bddAbove_resolvent_image hcap_comp hcap_res) ⟨w, hw_cap, rfl⟩
    have hlt' : ‖resolvent T w‖ * ‖T - S n‖ < 1 :=
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt hpeak1
    exact spectrum.notMem_iff.mpr (mem_resolventSet_of_norm_resolvent_mul_lt_one (hcap_res hw_cap) hlt') hw'

-- Box integral operators and compactness via Stone-Weierstrass
private lemma indicator_one_memLp {Q : Set Plane} (hQm : MeasurableSet Q)
    (hQv : volume Q ≠ ⊤) : MemLp (Q.indicator (fun _ => (1 : ℂ))) 2 volume :=
  memLp_indicator_const 2 hQm (1 : ℂ) (Or.inr hQv)

private lemma box_eLpNorm_le {Q₁ Q₂ : Set Plane}
    (hQ₁m : MeasurableSet Q₁) (hQ₂m : MeasurableSet Q₂)
    (hQ₁v : volume Q₁ ≠ ⊤) (hQ₂v : volume Q₂ ≠ ⊤)
    {K : Plane → Plane → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hKm : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hKsupp : ∀ x y, x ∉ Q₁ ∨ y ∉ Q₂ → K x y = 0)
    (hKbound : ∀ x y, ‖K x y‖ ≤ M) (A : H) :
    (∀ᵐ x ∂(volume : Measure Plane), Integrable (fun y => K x y * A y) volume) ∧
    MemLp (fun x => ∫ y, K x y * A y) 2 volume ∧
    (eLpNorm (fun x => ∫ y, K x y * A y) 2 volume).toReal ≤
      M * (eLpNorm (Q₁.indicator (fun _ => (1 : ℂ))) 2 volume).toReal *
        (eLpNorm (Q₂.indicator (fun _ => (1 : ℂ))) 2 volume).toReal * ‖A‖ := by
  have hA : MemLp A 2 volume := Lp.memLp A
  have hI₁ : MemLp (Q₁.indicator (fun _ => (1 : ℂ))) 2 volume := indicator_one_memLp hQ₁m hQ₁v
  have hI₂ : MemLp (Q₂.indicator (fun _ => (1 : ℂ))) 2 volume := indicator_one_memLp hQ₂m hQ₂v
  have hK_ae : ∀ᵐ x ∂(volume : Measure Plane), AEStronglyMeasurable (fun y => K x y) volume :=
    hKm.prodMk_left
  have hK_mem : ∀ᵐ x ∂(volume : Measure Plane), MemLp (fun y => K x y) 2 volume := by
    filter_upwards [hK_ae] with x hxm
    refine (hI₂.const_smul (M : ℂ)).mono hxm (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Q₂
    · simp only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hy, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hM]
      exact hKbound x y
    · simp [hKsupp x y (Or.inr hy), Set.indicator_of_notMem hy]
  have hint : ∀ᵐ x ∂(volume : Measure Plane), Integrable (fun y => K x y * A y) volume := by
    filter_upwards [hK_mem] with x hxm
    simpa [Pi.mul_def] using hxm.integrable_mul hA
  have hprod_meas : AEStronglyMeasurable (fun p : Plane × Plane => K p.1 p.2 * A p.2)
      (volume.prod volume) :=
    hKm.mul (hA.aestronglyMeasurable.comp_snd)
  have hF_meas : AEStronglyMeasurable (fun x => ∫ y, K x y * A y) volume :=
    hprod_meas.integral_prod_right'
  set C₂ := (eLpNorm (Q₂.indicator (fun _ => (1 : ℂ))) 2 volume).toReal
  have hpt : ∀ᵐ x ∂(volume : Measure Plane),
      ‖∫ y, K x y * A y‖ ≤ ‖(M * C₂ * ‖A‖ : ℝ) • Q₁.indicator (fun _ => (1 : ℂ)) x‖ := by
    filter_upwards [hK_mem, hint] with x hxm hix
    by_cases hx : x ∈ Q₁
    · simp only [Set.indicator_of_mem hx, norm_smul, norm_one, mul_one]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM ENNReal.toReal_nonneg) (norm_nonneg _))]
      have hKx_le : eLpNorm (fun y => K x y) 2 volume ≤
          ENNReal.ofReal M * eLpNorm (Q₂.indicator (fun _ => (1 : ℂ))) 2 volume := by
        have h1 : eLpNorm (fun y => K x y) 2 volume ≤
            eLpNorm (M • Q₂.indicator (fun _ => (1 : ℂ))) 2 volume := by
          apply eLpNorm_mono
          intro y
          by_cases hy : y ∈ Q₂
          · simp only [Pi.smul_apply, Set.indicator_of_mem hy, norm_smul, norm_one, mul_one,
              Real.norm_of_nonneg hM]
            exact hKbound x y
          · simp [hKsupp x y (Or.inr hy), Set.indicator_of_notMem hy]
        simpa [eLpNorm_const_smul, Real.enorm_eq_ofReal hM] using h1
      have hl1 : eLpNorm (fun y => K x y * A y) 1 volume ≤
          eLpNorm (fun y => K x y) 2 volume * eLpNorm A 2 volume := by
        change eLpNorm ((fun y => K x y) • (A : Plane → ℂ)) 1 volume ≤ _
        exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hA.aestronglyMeasurable
          hxm.aestronglyMeasurable
      have hreal : ∫ y, ‖K x y * A y‖ = (eLpNorm (fun y => K x y * A y) 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hix.aestronglyMeasurable]
      calc ‖∫ y, K x y * A y‖
          ≤ ∫ y, ‖K x y * A y‖ := norm_integral_le_integral_norm _
        _ = (eLpNorm (fun y => K x y * A y) 1 volume).toReal := hreal
        _ ≤ (ENNReal.ofReal M * eLpNorm (Q₂.indicator (fun _ => (1 : ℂ))) 2 volume *
              eLpNorm A 2 volume).toReal := by
            apply ENNReal.toReal_mono
            · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₂.eLpNorm_ne_top)
                hA.eLpNorm_ne_top
            · exact hl1.trans (by gcongr)
        _ = M * C₂ * ‖A‖ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, Lp.norm_def]
    · have h0 : (fun y => K x y * A y) = 0 := by
        ext y; simp [hKsupp x y (Or.inl hx)]
      simp [h0, Set.indicator_of_notMem hx]
  have hmem : MemLp (fun x => ∫ y, K x y * A y) 2 volume :=
    (hI₁.const_smul (M * C₂ * ‖A‖ : ℝ)).mono hF_meas hpt
  refine ⟨hint, hmem, ?_⟩
  have hle : eLpNorm (fun x => ∫ y, K x y * A y) 2 volume ≤
      ENNReal.ofReal (M * C₂ * ‖A‖) * eLpNorm (Q₁.indicator (fun _ => (1 : ℂ))) 2 volume := by
    have h1 : eLpNorm (fun x => ∫ y, K x y * A y) 2 volume ≤
        eLpNorm ((M * C₂ * ‖A‖ : ℝ) • Q₁.indicator (fun _ => (1 : ℂ))) 2 volume :=
      eLpNorm_mono_ae hpt
    rw [eLpNorm_const_smul,
      Real.enorm_eq_ofReal (mul_nonneg (mul_nonneg hM ENNReal.toReal_nonneg) (norm_nonneg _))] at h1
    exact h1
  calc (eLpNorm (fun x => ∫ y, K x y * A y) 2 volume).toReal
      ≤ (ENNReal.ofReal (M * C₂ * ‖A‖) *
          eLpNorm (Q₁.indicator (fun _ => (1 : ℂ))) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₁.eLpNorm_ne_top) hle
    _ = M * C₂ * ‖A‖ * (eLpNorm (Q₁.indicator (fun _ => (1 : ℂ))) 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
          (mul_nonneg (mul_nonneg hM ENNReal.toReal_nonneg) (norm_nonneg _))]
    _ = M * (eLpNorm (Q₁.indicator (fun _ => (1 : ℂ))) 2 volume).toReal * C₂ * ‖A‖ := by ring

private def mkBoxOp {Q₁ Q₂ : Set Plane}
    (hQ₁m : MeasurableSet Q₁) (hQ₂m : MeasurableSet Q₂)
    (hQ₁v : volume Q₁ ≠ ⊤) (hQ₂v : volume Q₂ ≠ ⊤)
    (K : Plane → Plane → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hKm : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hKsupp : ∀ x y, x ∉ Q₁ ∨ y ∉ Q₂ → K x y = 0)
    (hKbound : ∀ x y, ‖K x y‖ ≤ M) : Op :=
  LinearMap.mkContinuous
    { toFun := fun A => (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).2.1.toLp _
      map_add' := fun A B => by
        apply Lp.ext_iff.mpr
        have hAB := Lp.coeFn_add A B
        have h1 := (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).1
        have h2 := (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound B).1
        have hA := (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).2.1.coeFn_toLp
        have hB := (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound B).2.1.coeFn_toLp
        have hC := (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound (A + B)).2.1.coeFn_toLp
        have hD := Lp.coeFn_add
          ((box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).2.1.toLp _)
          ((box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound B).2.1.toLp _)
        filter_upwards [h1, h2, hA, hB, hC, hD] with x h1x h2x hAx hBx hCx hDx
        rw [hCx, hDx, Pi.add_apply, hAx, hBx]
        have hcongr : (fun y => K x y * (A + B) y) =ᵐ[volume]
            (fun y => K x y * A y + K x y * B y) := by
          filter_upwards [hAB] with y hy
          rw [hy, Pi.add_apply, mul_add]
        rw [integral_congr_ae hcongr, integral_add h1x h2x]
      map_smul' := fun c A => by
        apply Lp.ext_iff.mpr
        have hcA := Lp.coeFn_smul c A
        have hA := (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).2.1.coeFn_toLp
        have hC := (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound (c • A)).2.1.coeFn_toLp
        have hD := Lp.coeFn_smul c
          ((box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).2.1.toLp _)
        filter_upwards [hA, hC, hD] with x hAx hCx hDx
        rw [hCx, RingHom.id_apply, hDx, Pi.smul_apply, hAx, smul_eq_mul, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hcA] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    (M * (eLpNorm (Q₁.indicator (fun _ => (1 : ℂ))) 2 volume).toReal *
      (eLpNorm (Q₂.indicator (fun _ => (1 : ℂ))) 2 volume).toReal)
    (fun A => by
      change ‖(box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).2.1.toLp _‖ ≤ _
      rw [Lp.norm_def, eLpNorm_congr_ae
        (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).2.1.coeFn_toLp]
      exact (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).2.2)

private lemma mkBoxOp_apply_ae {Q₁ Q₂ : Set Plane}
    (hQ₁m : MeasurableSet Q₁) (hQ₂m : MeasurableSet Q₂)
    (hQ₁v : volume Q₁ ≠ ⊤) (hQ₂v : volume Q₂ ≠ ⊤)
    (K : Plane → Plane → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hKm : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hKsupp : ∀ x y, x ∉ Q₁ ∨ y ∉ Q₂ → K x y = 0)
    (hKbound : ∀ x y, ‖K x y‖ ≤ M) (A : H) :
    ∀ᵐ x ∂(volume : Measure Plane),
      mkBoxOp hQ₁m hQ₂m hQ₁v hQ₂v K M hM hKm hKsupp hKbound A x = ∫ y, K x y * A y :=
  (box_eLpNorm_le hQ₁m hQ₂m hQ₁v hQ₂v hM hKm hKsupp hKbound A).2.1.coeFn_toLp

-- Rank-1 operator on L²(Plane)
private def intFunctional (v : Plane → ℂ) (hv : MemLp v 2 volume) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => ∫ y, v y * A y
      map_add' := fun A B => by
        have hA : Integrable (fun y => v y * A y) volume := by
          simpa [Pi.mul_def] using hv.integrable_mul (Lp.memLp A)
        have hB : Integrable (fun y => v y * B y) volume := by
          simpa [Pi.mul_def] using hv.integrable_mul (Lp.memLp B)
        have hcongr : (fun y => v y * (A + B) y) =ᵐ[volume] (fun y => v y * A y + v y * B y) := by
          filter_upwards [Lp.coeFn_add A B] with y hy
          rw [hy, Pi.add_apply, mul_add]
        rw [integral_congr_ae hcongr, integral_add hA hB]
      map_smul' := fun c A => by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c A] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    (eLpNorm v 2 volume).toReal
    (fun A => by
      have hA := Lp.memLp A
      have hint : Integrable (fun y => v y * A y) volume := by
        simpa [Pi.mul_def] using hv.integrable_mul hA
      have hl1 : eLpNorm (fun y => v y * A y) 1 volume ≤ eLpNorm v 2 volume * eLpNorm A 2 volume := by
        change eLpNorm (v • (A : Plane → ℂ)) 1 volume ≤ _
        exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hA.aestronglyMeasurable
          hv.aestronglyMeasurable
      have hreal : ∫ y, ‖v y * A y‖ = (eLpNorm (fun y => v y * A y) 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hint.aestronglyMeasurable]
      calc ‖∫ y, v y * A y‖
          ≤ ∫ y, ‖v y * A y‖ := norm_integral_le_integral_norm _
        _ = (eLpNorm (fun y => v y * A y) 1 volume).toReal := hreal
        _ ≤ (eLpNorm v 2 volume * eLpNorm A 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hv.eLpNorm_ne_top hA.eLpNorm_ne_top) hl1
        _ = (eLpNorm v 2 volume).toReal * ‖A‖ := by rw [ENNReal.toReal_mul, Lp.norm_def])

private def rankOneOp (u v : Plane → ℂ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) : Op :=
  (ContinuousLinearMap.toSpanSingleton ℂ (hu.toLp u)).comp (intFunctional v hv)

private lemma rankOneOp_compact (u v : Plane → ℂ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    IsCompactOperator (rankOneOp u v hu hv) :=
  (isCompactOperator_of_locallyCompactSpace_dom (intFunctional v hv)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (hu.toLp u))

private lemma rankOneOp_apply_ae (u v : Plane → ℂ) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (A : H) :
    ∀ᵐ x ∂(volume : Measure Plane), rankOneOp u v hu hv A x = ∫ y, (u x * v y) * A y := by
  have h1 : rankOneOp u v hu hv A = (∫ y, v y * A y) • hu.toLp u := rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul (∫ y, v y * A y) (hu.toLp u), hu.coeFn_toLp] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, mul_comm, ← integral_const_mul]
  congr 1; ext y; ring

-- Extend a continuous function on a compact set Q by 0 outside Q
private def extZero {Q : Set Plane} (f : C(Q, ℂ)) (x : Plane) : ℂ :=
  by classical exact if h : x ∈ Q then f ⟨x, h⟩ else 0

private lemma extZero_memLp {Q : Set Plane} (hQc : IsCompact Q) (f : C(Q, ℂ)) :
    MemLp (extZero f) 2 volume := by
  classical
  have hQm : MeasurableSet Q := hQc.measurableSet
  have hQv : volume Q ≠ ⊤ := hQc.measure_lt_top.ne
  have hmeas : Measurable (extZero f) := by
    intro s hs
    have himg : MeasurableSet (Subtype.val '' (f ⁻¹' s) : Set Plane) :=
      (MeasurableEmbedding.subtype_coe hQm).measurableSet_image.mpr (f.continuous.measurable hs)
    by_cases h0 : (0 : ℂ) ∈ s
    · have heq : extZero f ⁻¹' s = (Subtype.val '' (f ⁻¹' s)) ∪ Qᶜ := by
        ext x
        by_cases hx : x ∈ Q
        · constructor
          · intro hx'; exact Or.inl ⟨⟨x, hx⟩, by simpa [extZero, dif_pos hx] using hx', rfl⟩
          · rintro (⟨⟨y, hy⟩, hfy, rfl⟩ | hnx)
            · simpa [extZero, dif_pos hx] using hfy
            · exact (hnx hx).elim
        · constructor
          · intro _; exact Or.inr hx
          · intro _; simpa [extZero, dif_neg hx] using h0
      rw [heq]
      exact himg.union hQm.compl
    · have heq : extZero f ⁻¹' s = Subtype.val '' (f ⁻¹' s) := by
        ext x
        by_cases hx : x ∈ Q
        · constructor
          · intro hx'; exact ⟨⟨x, hx⟩, by simpa [extZero, dif_pos hx] using hx', rfl⟩
          · rintro ⟨⟨y, hy⟩, hfy, rfl⟩; simpa [extZero, dif_pos hx] using hfy
        · constructor
          · intro hx'; exact (h0 (by simpa [extZero, dif_neg hx] using hx')).elim
          · rintro ⟨⟨y, hy⟩, _, rfl⟩; exact (hx hy).elim
      rw [heq]
      exact himg
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p : Q, ‖f p‖ ≤ C := by
    by_cases hne : Q.Nonempty
    · have : Nonempty Q := ⟨⟨hne.some, hne.some_mem⟩⟩
      have : CompactSpace Q := isCompact_iff_compactSpace.mp hQc
      obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        f.continuous.norm.continuousOn
      exact ⟨‖f p₀‖, fun p => hp₀ (Set.mem_univ p)⟩
    · exact ⟨0, fun p => (hne ⟨p.1, p.2⟩).elim⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ((indicator_one_memLp hQm hQv).const_smul (max C 0 : ℝ)).mono
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Q
  · simp only [extZero, dif_pos hx, Pi.smul_apply, Set.indicator_of_mem hx, norm_smul, norm_one,
      mul_one, Real.norm_of_nonneg hC0]
    exact (hC ⟨x, hx⟩).trans (le_max_left _ _)
  · simp [extZero, dif_neg hx, Set.indicator_of_notMem hx]

-- Stone-Weierstrass StarSubalgebra of separable kernels on Q₁ × Q₂
private def sepKernelSubalgebra (Q₁ Q₂ : Set Plane) : StarSubalgebra ℂ C(Q₁ × Q₂, ℂ) where
  carrier := { f | ∃ l : List (C(Q₁, ℂ) × C(Q₂, ℂ)),
    ∀ p : Q₁ × Q₂, f p = (l.map (fun uv => uv.1 p.1 * uv.2 p.2)).sum }
  mul_mem' := by
    rintro f g ⟨l₁, hf⟩ ⟨l₂, hg⟩
    refine ⟨l₁.flatMap (fun uv₁ => l₂.map (fun uv₂ => (uv₁.1 * uv₂.1, uv₁.2 * uv₂.2))), fun p => ?_⟩
    rw [ContinuousMap.mul_apply, hf p, hg p]
    clear hf hg
    induction l₁ with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
        add_mul, ih]
      congr 1
      clear ih
      induction l₂ with
      | nil => simp
      | cons b s ih₂ =>
        simp only [List.map_cons, List.sum_cons, ContinuousMap.mul_apply, mul_add]
        rw [ih₂]; ring
  add_mem' := by
    rintro f g ⟨l₁, hf⟩ ⟨l₂, hg⟩
    refine ⟨l₁ ++ l₂, fun p => ?_⟩
    simp [hf p, hg p]
  algebraMap_mem' c := by
    refine ⟨[(ContinuousMap.const _ c, 1)], fun p => ?_⟩
    simp
  star_mem' := by
    rintro f ⟨l, hf⟩
    refine ⟨l.map (fun uv => (star uv.1, star uv.2)), fun p => ?_⟩
    rw [ContinuousMap.star_apply, hf p]
    clear hf
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, star_add, star_mul', ContinuousMap.star_apply, ih]

private lemma sepKernelSubalgebra_separates (Q₁ Q₂ : Set Plane) :
    (sepKernelSubalgebra Q₁ Q₂).SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 ≠ q.1
  · let u : C(Q₁, ℂ) := ⟨fun x => ((dist x.1 p.1.1 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp ((continuous_subtype_val.dist continuous_const))⟩
    let f : C(Q₁ × Q₂, ℂ) := ⟨fun r => u r.1, u.continuous.comp continuous_fst⟩
    refine ⟨f, ⟨f, ⟨[(u, 1)], fun r => by simp [f]⟩, rfl⟩, ?_⟩
    change ((dist p.1.1 p.1.1 : ℝ) : ℂ) ≠ ((dist q.1.1 p.1.1 : ℝ) : ℂ)
    simp only [dist_self, Complex.ofReal_zero, ne_eq]
    exact fun h => h1 (Subtype.ext (dist_eq_zero.mp (Complex.ofReal_eq_zero.mp h.symm)).symm)
  · push Not at h1
    have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    let v : C(Q₂, ℂ) := ⟨fun y => ((dist y.1 p.2.1 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp ((continuous_subtype_val.dist continuous_const))⟩
    let f : C(Q₁ × Q₂, ℂ) := ⟨fun r => v r.2, v.continuous.comp continuous_snd⟩
    refine ⟨f, ⟨f, ⟨[(1, v)], fun r => by simp [f]⟩, rfl⟩, ?_⟩
    change ((dist p.2.1 p.2.1 : ℝ) : ℂ) ≠ ((dist q.2.1 p.2.1 : ℝ) : ℂ)
    simp only [dist_self, Complex.ofReal_zero, ne_eq]
    exact fun h => h2 (Subtype.ext (dist_eq_zero.mp (Complex.ofReal_eq_zero.mp h.symm)).symm)

private def listRankOp {Q₁ Q₂ : Set Plane} (hQ₁c : IsCompact Q₁) (hQ₂c : IsCompact Q₂) :
    List (C(Q₁, ℂ) × C(Q₂, ℂ)) → Op
  | [] => 0
  | uv :: t => rankOneOp (extZero uv.1) (extZero uv.2) (extZero_memLp hQ₁c uv.1)
      (extZero_memLp hQ₂c uv.2) + listRankOp hQ₁c hQ₂c t

private lemma listRankOp_compact {Q₁ Q₂ : Set Plane} (hQ₁c : IsCompact Q₁) (hQ₂c : IsCompact Q₂)
    (l : List (C(Q₁, ℂ) × C(Q₂, ℂ))) : IsCompactOperator (listRankOp hQ₁c hQ₂c l) := by
  induction l with
  | nil => exact isCompactOperator_zero
  | cons uv t ih => exact (rankOneOp_compact _ _ _ _).add ih

private lemma listRankOp_apply_ae {Q₁ Q₂ : Set Plane} (hQ₁c : IsCompact Q₁) (hQ₂c : IsCompact Q₂)
    (l : List (C(Q₁, ℂ) × C(Q₂, ℂ))) (A : H) :
    ∀ᵐ x ∂(volume : Measure Plane), listRankOp hQ₁c hQ₂c l A x =
      ∫ y, (l.map (fun uv => extZero uv.1 x * extZero uv.2 y)).sum * A y := by
  induction l with
  | nil =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
    change ((0 : H) : Plane → ℂ) x = _
    simp [hx]
  | cons uv t ih =>
    have h1 := rankOneOp_apply_ae (extZero uv.1) (extZero uv.2)
      (extZero_memLp hQ₁c uv.1) (extZero_memLp hQ₂c uv.2) A
    have hadd := Lp.coeFn_add (rankOneOp (extZero uv.1) (extZero uv.2)
      (extZero_memLp hQ₁c uv.1) (extZero_memLp hQ₂c uv.2) A) (listRankOp hQ₁c hQ₂c t A)
    have hint1 : ∀ x, Integrable (fun y => (extZero uv.1 x * extZero uv.2 y) * A y) volume := by
      intro x
      have := (extZero_memLp hQ₂c uv.2).integrable_mul (Lp.memLp A)
      have := this.const_mul (extZero uv.1 x)
      convert this using 1; ext y; simp; ring
    have hint2 : ∀ x, Integrable
        (fun y => (t.map (fun p => extZero p.1 x * extZero p.2 y)).sum * A y) volume := by
      intro x
      clear h1 hadd ih
      induction t with
      | nil => simp
      | cons uv' t' iht =>
        have hhead : Integrable (fun y => (extZero uv'.1 x * extZero uv'.2 y) * A y) volume := by
          have := ((extZero_memLp hQ₂c uv'.2).integrable_mul (Lp.memLp A)).const_mul (extZero uv'.1 x)
          convert this using 1; ext y; simp; ring
        have hEq : (fun y => ((uv' :: t').map (fun p => extZero p.1 x * extZero p.2 y)).sum * A y) =
            (fun y => (extZero uv'.1 x * extZero uv'.2 y) * A y +
              (t'.map (fun p => extZero p.1 x * extZero p.2 y)).sum * A y) := by
          ext y; simp [add_mul]
        rw [hEq]
        exact hhead.add iht
    filter_upwards [hadd, h1, ih] with x hxadd hx1 hx2
    change (rankOneOp _ _ _ _ A + listRankOp hQ₁c hQ₂c t A) x = _
    rw [hxadd, Pi.add_apply, hx1, hx2, ← integral_add (hint1 x) (hint2 x)]
    congr 1; ext y; simp [add_mul]

private lemma mkBoxOp_compact_of_continuous {Q₁ Q₂ : Set Plane}
    (hQ₁c : IsCompact Q₁) (hQ₂c : IsCompact Q₂)
    (K : Plane → Plane → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hKc : Continuous (Function.uncurry K))
    (hKsupp : ∀ x y, x ∉ Q₁ ∨ y ∉ Q₂ → K x y = 0)
    (hKbound : ∀ x y, ‖K x y‖ ≤ M) :
    IsCompactOperator (mkBoxOp hQ₁c.measurableSet hQ₂c.measurableSet
      hQ₁c.measure_lt_top.ne hQ₂c.measure_lt_top.ne K M hM
      hKc.aestronglyMeasurable hKsupp hKbound) := by
  classical
  set T := mkBoxOp hQ₁c.measurableSet hQ₂c.measurableSet
    hQ₁c.measure_lt_top.ne hQ₂c.measure_lt_top.ne K M hM
    hKc.aestronglyMeasurable hKsupp hKbound
  have : CompactSpace Q₁ := isCompact_iff_compactSpace.mp hQ₁c
  have : CompactSpace Q₂ := isCompact_iff_compactSpace.mp hQ₂c
  let K_res : C(Q₁ × Q₂, ℂ) :=
    ⟨fun p => K p.1.1 p.2.1, hKc.comp (continuous_subtype_val.prodMap continuous_subtype_val)⟩
  have hdense : (sepKernelSubalgebra Q₁ Q₂).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (sepKernelSubalgebra Q₁ Q₂) (sepKernelSubalgebra_separates Q₁ Q₂)
  have happrox : ∀ n : ℕ, ∃ l : List (C(Q₁, ℂ) × C(Q₂, ℂ)),
      ∀ p : Q₁ × Q₂, ‖K p.1.1 p.2.1 - (l.map (fun uv => uv.1 p.1 * uv.2 p.2)).sum‖ ≤
        1 / ((n : ℝ) + 1) := by
    intro n
    have hmem : K_res ∈ closure ((sepKernelSubalgebra Q₁ Q₂) : Set C(Q₁ × Q₂, ℂ)) := by
      change K_res ∈ (sepKernelSubalgebra Q₁ Q₂).topologicalClosure
      rw [hdense]; trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨f, ⟨l, hf⟩, hdist⟩ := hmem (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨l, fun p => ?_⟩
    have hpt := ContinuousMap.dist_apply_le_dist p (f := K_res) (g := f)
    have hle : dist (K_res p) (f p) ≤ 1 / ((n : ℝ) + 1) := hpt.trans hdist.le
    rw [dist_eq_norm, hf p] at hle
    exact hle
  choose l hl using happrox
  set C₁ := (eLpNorm (Q₁.indicator (fun _ => (1 : ℂ))) 2 volume).toReal
  set C₂ := (eLpNorm (Q₂.indicator (fun _ => (1 : ℂ))) 2 volume).toReal
  have htend : Tendsto (fun n => listRankOp hQ₁c hQ₂c (l n)) atTop (𝓝 T) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hC : 0 ≤ C₁ * C₂ := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    obtain ⟨N, hN⟩ := exists_nat_gt (C₁ * C₂ / ε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    let D : Plane → Plane → ℂ :=
      fun x y => K x y - ((l n).map (fun uv => extZero uv.1 x * extZero uv.2 y)).sum
    have hDsupp : ∀ x y, x ∉ Q₁ ∨ y ∉ Q₂ → D x y = 0 := by
      intro x y hxy
      dsimp [D]
      rw [hKsupp x y hxy, zero_sub, neg_eq_zero]
      have h0 : ∀ uv ∈ l n, extZero uv.1 x * extZero uv.2 y = 0 := by
        intro uv _
        rcases hxy with hx | hy
        · simp [extZero, dif_neg hx]
        · simp [extZero, dif_neg hy]
      exact List.sum_eq_zero fun z hz => by
        obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hz
        exact h0 uv huv
    have hDbound : ∀ x y, ‖D x y‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro x y
      by_cases hxy : x ∈ Q₁ ∧ y ∈ Q₂
      · have heq : ((l n).map (fun uv => extZero uv.1 x * extZero uv.2 y)).sum =
            ((l n).map (fun uv => uv.1 ⟨x, hxy.1⟩ * uv.2 ⟨y, hxy.2⟩)).sum := by
          congr 1; apply List.map_congr_left
          intro uv _; simp [extZero, dif_pos hxy.1, dif_pos hxy.2]
        dsimp [D]; rw [heq]
        exact hl n (⟨x, hxy.1⟩, ⟨y, hxy.2⟩)
      · have : x ∉ Q₁ ∨ y ∉ Q₂ := not_and_or.mp hxy
        rw [hDsupp x y this, norm_zero]
        positivity
    have hDmeas : AEStronglyMeasurable (Function.uncurry D) (volume.prod volume) := by
      have hlist : ∀ t : List (C(Q₁, ℂ) × C(Q₂, ℂ)),
          AEStronglyMeasurable (fun p : Plane × Plane =>
            (t.map (fun uv => extZero uv.1 p.1 * extZero uv.2 p.2)).sum) (volume.prod volume) := by
        intro t
        induction t with
        | nil => simp; exact aestronglyMeasurable_const
        | cons uv t' iht =>
          simp only [List.map_cons, List.sum_cons]
          exact (((extZero_memLp hQ₁c uv.1).aestronglyMeasurable.comp_fst).mul
            ((extZero_memLp hQ₂c uv.2).aestronglyMeasurable.comp_snd)).add iht
      exact hKc.aestronglyMeasurable.sub (hlist (l n))
    have hnorm : ‖T - listRankOp hQ₁c hQ₂c (l n)‖ ≤ (1 / ((n : ℝ) + 1)) * C₁ * C₂ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro A
      have hsub := Lp.coeFn_sub (T A) (listRankOp hQ₁c hQ₂c (l n) A)
      have hTA := mkBoxOp_apply_ae hQ₁c.measurableSet hQ₂c.measurableSet
        hQ₁c.measure_lt_top.ne hQ₂c.measure_lt_top.ne K M hM
        hKc.aestronglyMeasurable hKsupp hKbound A
      have hLA := listRankOp_apply_ae hQ₁c hQ₂c (l n) A
      have hbox := box_eLpNorm_le hQ₁c.measurableSet hQ₂c.measurableSet
        hQ₁c.measure_lt_top.ne hQ₂c.measure_lt_top.ne (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))
        hDmeas hDsupp hDbound A
      have hintT := (box_eLpNorm_le hQ₁c.measurableSet hQ₂c.measurableSet
        hQ₁c.measure_lt_top.ne hQ₂c.measure_lt_top.ne hM
        hKc.aestronglyMeasurable hKsupp hKbound A).1
      have hintL : ∀ x, Integrable
          (fun y => ((l n).map (fun uv => extZero uv.1 x * extZero uv.2 y)).sum * A y) volume := by
        intro x
        induction l n with
        | nil => simp
        | cons uv' t' iht =>
          have hhead : Integrable (fun y => (extZero uv'.1 x * extZero uv'.2 y) * A y) volume := by
            have := ((extZero_memLp hQ₂c uv'.2).integrable_mul (Lp.memLp A)).const_mul (extZero uv'.1 x)
            convert this using 1; ext y; simp; ring
          have hEq : (fun y => ((uv' :: t').map (fun p => extZero p.1 x * extZero p.2 y)).sum * A y) =
              (fun y => (extZero uv'.1 x * extZero uv'.2 y) * A y +
                (t'.map (fun p => extZero p.1 x * extZero p.2 y)).sum * A y) := by
            ext y; simp [add_mul]
          rw [hEq]
          exact hhead.add iht
      have heq_ae : ((T - listRankOp hQ₁c hQ₂c (l n)) A : Plane → ℂ) =ᵐ[volume]
          (fun x => ∫ y, D x y * A y) := by
        filter_upwards [hsub, hTA, hLA, hintT] with x hxs hxT hxL hixT
        change (T A - listRankOp hQ₁c hQ₂c (l n) A) x = _
        change T A x = _ at hxT
        rw [hxs, Pi.sub_apply, hxT, hxL, ← integral_sub hixT (hintL x)]
        congr 1; ext y; dsimp [D]; ring
      rw [Lp.norm_def, eLpNorm_congr_ae heq_ae]
      exact hbox.2.2
    have hlt : (1 / ((n : ℝ) + 1)) * C₁ * C₂ < ε := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hN' : C₁ * C₂ / ε < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [div_lt_iff₀ hε] at hN'
      rw [one_div, mul_assoc, inv_mul_lt_iff₀ hn1]
      linarith
    exact hnorm.trans_lt hlt
  exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall fun n =>
    listRankOp_compact hQ₁c hQ₂c (l n))

-- Build a ProductConvolution operator from smooth compactly supported g, h
private lemma mkProdConvOp_exists {g h : Plane → ℂ} {R₁ R₂ : ℝ}
    (hg_c : Continuous g) (hh_c : Continuous h)
    (hg_supp : ∀ x, x ∉ closedBall (0 : Plane) R₁ → g x = 0)
    (hh_supp : ∀ z, z ∉ closedBall (0 : Plane) R₂ → h z = 0) :
    ∃ T : Op, ProductConvolution g h T := by
  let Q₁ := closedBall (0 : Plane) R₁
  let Q₂ := closedBall (0 : Plane) (R₁ + R₂)
  have hQ₁c : IsCompact Q₁ := isCompact_closedBall 0 R₁
  have hQ₂c : IsCompact Q₂ := isCompact_closedBall 0 (R₁ + R₂)
  let K : Plane → Plane → ℂ := fun x y => g x * h (x - y)
  have hKc : Continuous (Function.uncurry K) :=
    (hg_c.comp continuous_fst).mul (hh_c.comp (continuous_fst.sub continuous_snd))
  have hKsupp : ∀ x y, x ∉ Q₁ ∨ y ∉ Q₂ → K x y = 0 := by
    intro x y hxy
    dsimp [K]
    rcases hxy with hx | hy
    · rw [hg_supp x hx, zero_mul]
    · by_cases hx : x ∈ Q₁
      · have hxz : x - y ∉ closedBall (0 : Plane) R₂ := by
          intro hmem
          apply hy
          simp only [Q₂, mem_closedBall, dist_zero_right]
          simp only [Q₁, mem_closedBall, dist_zero_right] at hx
          simp only [mem_closedBall, dist_zero_right] at hmem
          have : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
            calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
              _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
          linarith
        rw [hh_supp (x - y) hxz, mul_zero]
      · rw [hg_supp x hx, zero_mul]
  have hK_cs : HasCompactSupport (Function.uncurry K) := by
    refine HasCompactSupport.of_support_subset_isCompact (hQ₁c.prod hQ₂c) ?_
    intro p hp
    by_contra hnot
    exact hp (hKsupp p.1 p.2 (not_and_or.mp hnot))
  obtain ⟨M, hM0, hKbound⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖K x y‖ ≤ M := by
    obtain ⟨C, hC⟩ := hK_cs.exists_bound_of_continuous hKc
    exact ⟨max C 0, le_max_right _ _, fun x y => (hC (x, y)).trans (le_max_left _ _)⟩
  let T := mkBoxOp hQ₁c.measurableSet hQ₂c.measurableSet
    hQ₁c.measure_lt_top.ne hQ₂c.measure_lt_top.ne K M hM0
    hKc.aestronglyMeasurable hKsupp hKbound
  refine ⟨T, ?_, ?_, ?_⟩
  · exact hKc.memLp_of_hasCompactSupport hK_cs
  · exact mkBoxOp_compact_of_continuous hQ₁c hQ₂c K M hM0 hKc hKsupp hKbound
  · intro A
    filter_upwards [mkBoxOp_apply_ae hQ₁c.measurableSet hQ₂c.measurableSet
      hQ₁c.measure_lt_top.ne hQ₂c.measure_lt_top.ne K M hM0
      hKc.aestronglyMeasurable hKsupp hKbound A] with x hx
    rw [hx, ← integral_const_mul]
    congr 1; ext y; dsimp [K]; ring

-- Concrete smooth bump building blocks
private def bumpG : ContDiffBump (0 : Plane) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
private def bumpH : ContDiffBump (0 : Plane) := ⟨2, 3, by norm_num, by norm_num⟩

private def gBase (x : Plane) : ℂ := ((bumpG.normed (volume : Measure Plane) x : ℝ) : ℂ)
private def hBase (z : Plane) : ℂ := ((bumpH z : ℝ) : ℂ)

private def center (i : ℕ) : Plane := (10 * (i : ℝ), 0)
private def gComp (i : ℕ) (x : Plane) : ℂ := gBase (x - center i)
private def gFun (k : ℕ) (x : Plane) : ℂ := ∑ i ∈ Finset.range k, gComp i x

private def hShift (q : Plane) (z : Plane) : ℂ := hBase (z - q)
private def hId : Plane → ℂ := hShift 0
private def hPlus : Plane → ℂ := hShift (10, 0)
private def hMinus (k : ℕ) : Plane → ℂ := hShift (-(10 * ((k : ℝ) - 1)), 0)
private def hLim : Plane → ℂ := fun z => hId z + hPlus z

private def hTerm (k : ℕ) (m : ℕ) (z : Plane) : ℂ :=
  if m = 0 then hId z + hPlus z + hMinus k z
  else -(((2 : ℝ)⁻¹ ^ m : ℝ) : ℂ) * hMinus k z

private lemma gBase_smooth : SmoothBounded gBase := by
  constructor
  · exact Complex.ofRealCLM.contDiff.comp
      (bumpG.contDiff_normed (μ := (volume : Measure Plane)) (n := (⊤ : ℕ∞)))
  · obtain ⟨C, hC⟩ := (bumpG.hasCompactSupport_normed (μ := (volume : Measure Plane))).exists_bound_of_continuous
      (bumpG.continuous_normed (μ := (volume : Measure Plane)))
    exact ⟨C, fun x => by simpa [gBase] using hC x⟩

private lemma gBase_zero_of_notMem_ball {x : Plane} (hx : x ∉ ball (0 : Plane) 1) :
    gBase x = 0 := by
  have h : bumpG.normed (volume : Measure Plane) x = 0 := by
    by_contra hne
    have hmem : x ∈ Function.support (bumpG.normed (volume : Measure Plane)) := hne
    rw [bumpG.support_normed_eq] at hmem
    exact hx hmem
  simp [gBase, h]

private lemma gBase_integral : ∫ x : Plane, gBase x = 1 := by
  have h : ∫ x : Plane, gBase x = ((∫ x : Plane, bumpG.normed (volume : Measure Plane) x : ℝ) : ℂ) :=
    integral_ofReal
  rw [h, bumpG.integral_normed, Complex.ofReal_one]

private lemma gBase_memLp : MemLp gBase 2 volume :=
  (Complex.continuous_ofReal.comp bumpG.continuous_normed).memLp_of_hasCompactSupport
    (bumpG.hasCompactSupport_normed.comp_left Complex.ofReal_zero)

private lemma hBase_smooth : SmoothBounded hBase := by
  constructor
  · exact Complex.ofRealCLM.contDiff.comp (bumpH.contDiff (n := (⊤ : ℕ∞)))
  · exact ⟨1, fun z => by
      simp only [hBase, Complex.norm_real, Real.norm_of_nonneg bumpH.nonneg]
      exact bumpH.le_one⟩

private lemma hBase_one_of_mem_closedBall {z : Plane} (hz : z ∈ closedBall (0 : Plane) 2) :
    hBase z = 1 := by
  simp [hBase, bumpH.one_of_mem_closedBall hz]

private lemma hBase_zero_of_le_norm {z : Plane} (hz : 3 ≤ ‖z‖) : hBase z = 0 := by
  have h : bumpH z = 0 := bumpH.zero_of_le_dist (by simpa [bumpH, dist_zero_right] using hz)
  simp [hBase, h]

private lemma hShift_smooth (q : Plane) : SmoothBounded (hShift q) := by
  obtain ⟨hd, C, hC⟩ := hBase_smooth
  refine ⟨hd.comp (contDiff_id.sub contDiff_const), C, fun z => hC (z - q)⟩

private lemma hShift_memLp (q : Plane) : MemLp (hShift q) 2 volume := by
  have hmp : MeasurePreserving (fun z : Plane => z - q) volume volume :=
    measurePreserving_sub_right volume q
  have hbm : MemLp hBase 2 volume :=
    (Complex.continuous_ofReal.comp bumpH.continuous).memLp_of_hasCompactSupport
      (bumpH.hasCompactSupport.comp_left Complex.ofReal_zero)
  exact hbm.comp_measurePreserving hmp

private lemma gComp_smooth (i : ℕ) : SmoothBounded (gComp i) := by
  obtain ⟨hd, C, hC⟩ := gBase_smooth
  refine ⟨hd.comp (contDiff_id.sub contDiff_const), C, fun x => hC (x - center i)⟩

private lemma gComp_memLp (i : ℕ) : MemLp (gComp i) 2 volume :=
  gBase_memLp.comp_measurePreserving (measurePreserving_sub_right volume (center i))

private lemma gComp_integral (i : ℕ) : ∫ x : Plane, gComp i x = 1 := by
  dsimp [gComp]
  rw [integral_sub_right_eq_self]
  exact gBase_integral

private lemma gComp_zero_of_notMem_ball {i : ℕ} {x : Plane} (hx : x ∉ ball (center i) 1) :
    gComp i x = 0 := by
  apply gBase_zero_of_notMem_ball
  simpa [mem_ball, dist_eq_norm] using hx

private lemma gFun_smooth (k : ℕ) : SmoothBounded (gFun k) := by
  induction k with
  | zero =>
    refine ⟨contDiff_const, 0, fun _ => by simp [gFun]⟩
  | succ k ih =>
    obtain ⟨hd1, C1, hC1⟩ := ih
    obtain ⟨hd2, C2, hC2⟩ := gComp_smooth k
    have heq : gFun (k + 1) = fun x => gFun k x + gComp k x := by
      ext x; simp [gFun, Finset.sum_range_succ]
    rw [heq]
    exact ⟨hd1.add hd2, C1 + C2, fun x => (norm_add_le _ _).trans (add_le_add (hC1 x) (hC2 x))⟩

private lemma gFun_memLp (k : ℕ) : MemLp (gFun k) 2 volume := by
  induction k with
  | zero =>
    have h0 : gFun 0 = 0 := by ext x; simp [gFun]
    rw [h0]
    exact MemLp.zero
  | succ k ih =>
    have heq : gFun (k + 1) = fun x => gFun k x + gComp k x := by
      ext x; simp [gFun, Finset.sum_range_succ]
    rw [heq]
    exact ih.add (gComp_memLp k)

private lemma truncation_hTerm (k n : ℕ) (z : Plane) :
    truncation (hTerm k) n z = hLim z + (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) * hMinus k z := by
  induction n with
  | zero => simp [truncation, hTerm, hLim]
  | succ n ih =>
    rw [truncation, Finset.sum_range_succ]
    change truncation (hTerm k) n z + hTerm k (n + 1) z = _
    rw [ih]
    simp only [hTerm, Nat.succ_ne_zero, ↓reduceIte, pow_succ]
    push_cast
    ring

private lemma hasSum_hTerm (k : ℕ) (z : Plane) : HasSum (fun m => hTerm k m z) (hLim z) := by
  have hgeom : HasSum (fun m : ℕ => ((2 : ℝ)⁻¹ ^ (m + 1) : ℝ)) 1 := by
    have h0 : HasSum (fun m : ℕ => ((2 : ℝ)⁻¹ ^ m : ℝ)) 2 := by
      simpa [one_div] using hasSum_geometric_two
    have h1 := (hasSum_nat_add_iff' 1 (f := fun m : ℕ => ((2 : ℝ)⁻¹ ^ m : ℝ))).mpr h0
    simp only [Finset.sum_range_one, pow_zero] at h1
    norm_num at h1
    simpa [one_div] using h1
  have hgeomC : HasSum (fun m : ℕ => -(((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) * hMinus k z)
      (-hMinus k z) := by
    have h1 : HasSum (fun m : ℕ => (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ)) (1 : ℂ) := by
      simpa using Complex.ofRealCLM.hasSum hgeom
    simpa using (h1.neg).mul_right (hMinus k z)
  rw [← hasSum_nat_add_iff' 1 (f := fun m => hTerm k m z)]
  simp only [Finset.sum_range_one, hTerm, ↓reduceIte, Nat.succ_ne_zero]
  have hsub : hLim z - (hId z + hPlus z + hMinus k z) = -hMinus k z := by
    dsimp [hLim]; ring
  rw [hsub]
  exact hgeomC

-- Key geometric separation lemma for balls around center i = (10*i, 0)
private lemma norm_plane_ge_fst (p : Plane) : |p.1| ≤ ‖p‖ := by
  simp [Prod.norm_def]

private lemma hShift_eval_on_balls {i j : ℕ} {d : ℤ} {x y : Plane}
    (hx : x ∈ ball (center i) 1) (hy : y ∈ ball (center j) 1) :
    hShift (10 * (d : ℝ), 0) (x - y) = if (i : ℤ) - (j : ℤ) = d then 1 else 0 := by
  have hx' : ‖x - center i‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
  have hy' : ‖y - center j‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
  have hdiff : (x - y) - (10 * (d : ℝ), 0) =
      ((x - center i) - (y - center j)) + (center i - center j - (10 * (d : ℝ), 0)) := by
    ext
    · simp [center]; ring
    · simp [center]
  have hsmall : ‖(x - center i) - (y - center j)‖ < 2 := by
    calc ‖(x - center i) - (y - center j)‖
        ≤ ‖x - center i‖ + ‖y - center j‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add hx' hy'
      _ = 2 := by norm_num
  split_ifs with heq
  · have hzero : center i - center j - (10 * (d : ℝ), 0) = 0 := by
      have heqR : (i : ℝ) - (j : ℝ) = (d : ℝ) := by exact_mod_cast heq
      ext
      · simp [center]; linarith
      · simp [center]
    rw [hShift, hdiff, hzero, add_zero]
    exact hBase_one_of_mem_closedBall (by simp [mem_closedBall, dist_zero_right, hsmall.le])
  · rw [hShift, hdiff]
    apply hBase_zero_of_le_norm
    have hne : (i : ℤ) - (j : ℤ) - d ≠ 0 := sub_ne_zero.mpr heq
    have habs : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ) - d| := Int.one_le_abs hne
    have habsR : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ) - (d : ℝ)| := by exact_mod_cast habs
    have hbig : 10 ≤ ‖center i - center j - (10 * (d : ℝ), 0)‖ := by
      have hfst := norm_plane_ge_fst (center i - center j - (10 * (d : ℝ), 0))
      have h1 : (center i - center j - (10 * (d : ℝ), 0)).1 = 10 * ((i : ℝ) - (j : ℝ) - (d : ℝ)) := by
        simp [center]; ring
      rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hfst
      linarith
    have htri := norm_sub_le ((x - center i) - (y - center j) + (center i - center j - (10 * (d : ℝ), 0)))
      ((x - center i) - (y - center j))
    rw [add_sub_cancel_left] at htri
    linarith

private lemma gComp_disjoint {i j : ℕ} (hij : i ≠ j) {x : Plane}
    (hx : x ∈ ball (center i) 1) : gComp j x = 0 := by
  apply gComp_zero_of_notMem_ball
  intro hx'
  have h1 : ‖x - center i‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
  have h2 : ‖x - center j‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx'
  have h3 : ‖center j - center i‖ < 2 := by
    have : center j - center i = (x - center i) - (x - center j) := by abel
    rw [this]
    calc ‖(x - center i) - (x - center j)‖ ≤ ‖x - center i‖ + ‖x - center j‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add h1 h2
      _ = 2 := by norm_num
  have hne : (j : ℤ) - (i : ℤ) ≠ 0 := by omega
  have habsR : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hfst := norm_plane_ge_fst (center j - center i)
  have hval : (center j - center i).1 = 10 * ((j : ℝ) - (i : ℝ)) := by simp [center]; ring
  rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hfst
  linarith

-- Pairwise disjointness of the k balls and eigenvalue analysis
private lemma ball_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (ball (center i) 1) (ball (center j) 1) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : ‖x - center i‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
  have h2 : ‖x - center j‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx'
  have h3 : ‖center j - center i‖ < 2 := by
    have : center j - center i = (x - center i) - (x - center j) := by abel
    rw [this]
    calc ‖(x - center i) - (x - center j)‖ ≤ ‖x - center i‖ + ‖x - center j‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add h1 h2
      _ = 2 := by norm_num
  have hne : (j : ℤ) - (i : ℤ) ≠ 0 := by omega
  have habsR : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hfst := norm_plane_ge_fst (center j - center i)
  have hval : (center j - center i).1 = 10 * ((j : ℝ) - (i : ℝ)) := by simp [center]; ring
  rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hfst
  linarith

private def gVec (i : ℕ) : H := (gComp_memLp i).toLp (gComp i)

private def hEps (k : ℕ) (ε : ℝ) (z : Plane) : ℂ :=
  hId z + hPlus z + (ε : ℂ) * hMinus k z

private lemma hEps_memLp (k : ℕ) (ε : ℝ) : MemLp (hEps k ε) 2 volume :=
  ((hShift_memLp 0).add (hShift_memLp (10, 0))).add
    ((hShift_memLp (-(10 * ((k : ℝ) - 1)), 0)).const_mul (ε : ℂ))

private def balls (k : ℕ) : Set Plane := ⋃ i ∈ Finset.range k, ball (center i) 1

private def ballInt (A : H) (i : ℕ) : ℂ := ∫ y in ball (center i) 1, A y

private def stepCoeff (k : ℕ) (ε : ℝ) (c : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i = 0 then c 0 + (ε : ℂ) * c (k - 1) else c i + c (i - 1)

private lemma gComp_ballInt (i j : ℕ) :
    ∫ y in ball (center j) 1, gComp i y = if i = j then 1 else 0 := by
  split_ifs with heq
  · subst heq
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => gComp_zero_of_notMem_ball hx)]
    exact gComp_integral i
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact gComp_disjoint (Ne.symm heq) hx

private lemma gVec_ballInt (i j : ℕ) : ballInt (gVec i) j = if i = j then 1 else 0 := by
  dsimp [ballInt, gVec]
  rw [setIntegral_congr_ae measurableSet_ball
    ((gComp_memLp i).coeFn_toLp.mono fun x hx _ => hx)]
  exact gComp_ballInt i j

private lemma ballInt_zero (i : ℕ) : ballInt (0 : H) i = 0 := by
  change ∫ x in ball (center i) 1, ((0 : H) : Plane → ℂ) x = 0
  have h0 : ∀ᵐ x ∂(volume.restrict (ball (center i) 1)), ((0 : H) : Plane → ℂ) x = 0 :=
    ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure Plane))
  rw [integral_congr_ae h0, integral_zero]

private lemma gVec_ne_zero (i : ℕ) : gVec i ≠ 0 := by
  intro h0
  have h1 : ballInt (gVec i) i = 1 := by simp [gVec_ballInt]
  have h2 : ballInt (gVec i) i = 0 := by rw [h0]; exact ballInt_zero i
  norm_num [h1] at h2

private lemma ballInt_add (A B : H) (i : ℕ) : ballInt (A + B) i = ballInt A i + ballInt B i := by
  change ∫ y in ball (center i) 1, ((A + B : H) : Plane → ℂ) y =
    (∫ y in ball (center i) 1, (A : Plane → ℂ) y) + ∫ y in ball (center i) 1, (B : Plane → ℂ) y
  have : IsFiniteMeasure (volume.restrict (ball (center i) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hint1 : IntegrableOn (A : Plane → ℂ) (ball (center i) 1) volume :=
    ((Lp.memLp A).restrict (ball (center i) 1)).integrable one_le_two
  have hint2 : IntegrableOn (B : Plane → ℂ) (ball (center i) 1) volume :=
    ((Lp.memLp B).restrict (ball (center i) 1)).integrable one_le_two
  have hadd : ∀ᵐ y ∂(volume.restrict (ball (center i) 1)),
      ((A + B : H) : Plane → ℂ) y = A y + B y :=
    ae_restrict_of_ae (Lp.coeFn_add A B)
  rw [integral_congr_ae hadd, integral_add hint1 hint2]

private lemma ballInt_smul (c : ℂ) (A : H) (i : ℕ) : ballInt (c • A) i = c * ballInt A i := by
  change ∫ y in ball (center i) 1, ((c • A : H) : Plane → ℂ) y =
    c * ∫ y in ball (center i) 1, (A : Plane → ℂ) y
  have hsm : ∀ᵐ y ∂(volume.restrict (ball (center i) 1)),
      ((c • A : H) : Plane → ℂ) y = c * A y :=
    ae_restrict_of_ae (Lp.coeFn_smul c A)
  rw [integral_congr_ae hsm, integral_const_mul]

private lemma ballInt_sum (s : Finset ℕ) (f : ℕ → H) (i : ℕ) :
    ballInt (∑ j ∈ s, f j) i = ∑ j ∈ s, ballInt (f j) i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ballInt_zero i
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ballInt_add, ih]

private lemma hEps_eval_on_balls {k i j : ℕ} (hk : 2 ≤ k) (_hi : i < k) (hj : j < k)
    (ε : ℝ) {x y : Plane} (hx : x ∈ ball (center i) 1) (hy : y ∈ ball (center j) 1) :
    hEps k ε (x - y) =
      (if i = j then (1 : ℂ) else 0) +
      (if i = j + 1 then (1 : ℂ) else 0) +
      (if i = 0 ∧ j = k - 1 then (ε : ℂ) else 0) := by
  dsimp [hEps, hId, hPlus, hMinus]
  have h1 : hShift 0 (x - y) = if i = j then 1 else 0 := by
    have := hShift_eval_on_balls (d := 0) hx hy
    rw [show (10 * ((0 : ℤ) : ℝ), (0 : ℝ)) = (0 : Plane) by simp] at this
    simpa [sub_eq_zero] using this
  have h2 : hShift (10, 0) (x - y) = if i = j + 1 then 1 else 0 := by
    have := hShift_eval_on_balls (d := 1) hx hy
    have hiff : ((i : ℤ) - (j : ℤ) = 1) ↔ i = j + 1 := by omega
    simpa [hiff] using this
  have h3 : hShift (-(10 * ((k : ℝ) - 1)), 0) (x - y) =
      if i = 0 ∧ j = k - 1 then 1 else 0 := by
    have := hShift_eval_on_balls (d := -((k : ℤ) - 1)) hx hy
    have hd : (10 * ((-((k : ℤ) - 1) : ℤ) : ℝ), (0 : ℝ)) = (-(10 * ((k : ℝ) - 1)), 0) := by
      ext
      · simp; ring
      · simp
    rw [hd] at this
    have hiff : ((i : ℤ) - (j : ℤ) = -((k : ℤ) - 1)) ↔ (i = 0 ∧ j = k - 1) := by omega
    rwa [if_congr hiff rfl rfl] at this
  rw [h1, h2, h3]
  split_ifs <;> ring

private lemma sum_entry_eq_stepCoeff {k i : ℕ} (hk : 2 ≤ k) (hi : i < k) (ε : ℝ) (c : ℕ → ℂ) :
    ∑ j ∈ Finset.range k,
      ((if i = j then (1 : ℂ) else 0) +
       (if i = j + 1 then (1 : ℂ) else 0) +
       (if i = 0 ∧ j = k - 1 then (ε : ℂ) else 0)) * c j =
      stepCoeff k ε c i := by
  simp only [add_mul, Finset.sum_add_distrib]
  have s1 : ∑ j ∈ Finset.range k, (if i = j then (1 : ℂ) else 0) * c j = c i := by
    simp [Finset.mem_range.mpr hi]
  have s2 : ∑ j ∈ Finset.range k, (if i = j + 1 then (1 : ℂ) else 0) * c j =
      if i = 0 then 0 else c (i - 1) := by
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [if_neg hi0]
      have hmem : i - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (i - 1)]
      · rw [if_pos (by omega : i = i - 1 + 1), one_mul]
      · intro j _ hne
        rw [if_neg (by omega : i ≠ j + 1), zero_mul]
      · intro hnot; exact (hnot hmem).elim
  have s3 : ∑ j ∈ Finset.range k, (if i = 0 ∧ j = k - 1 then (ε : ℂ) else 0) * c j =
      if i = 0 then (ε : ℂ) * c (k - 1) else 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      simp [hmem]
    · simp [hi0]
  rw [s1, s2, s3]
  dsimp [stepCoeff]
  split_ifs with h0
  · subst h0; ring
  · ring

private lemma T_eps_action_of_supp {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} {T : Op}
    (hT : ProductConvolution (gFun k) (hEps k ε) T) {A : H}
    (hsupp : ∀ᵐ y ∂(volume : Measure Plane), y ∉ balls k → A y = 0) :
    T A = ∑ i ∈ Finset.range k, stepCoeff k ε (ballInt A) i • gVec i := by
  have hsum_ae : ∀ᵐ x ∂(volume : Measure Plane),
      (∑ i ∈ Finset.range k, stepCoeff k ε (ballInt A) i • gVec i : H) x =
      ∑ i ∈ Finset.range k, stepCoeff k ε (ballInt A) i * gComp i x := by
    have h1 : ∀ s : Finset ℕ, ∀ᵐ x ∂(volume : Measure Plane),
        (∑ i ∈ s, stepCoeff k ε (ballInt A) i • gVec i : H) x =
        ∑ i ∈ s, stepCoeff k ε (ballInt A) i * gComp i x := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
        change ((0 : H) : Plane → ℂ) x = 0
        exact hx
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hadd := Lp.coeFn_add (stepCoeff k ε (ballInt A) a • gVec a)
          (∑ i ∈ s, stepCoeff k ε (ballInt A) i • gVec i)
        have hsm := Lp.coeFn_smul (stepCoeff k ε (ballInt A) a) (gVec a)
        filter_upwards [hadd, hsm, (gComp_memLp a).coeFn_toLp, ih] with x hxa hxs hxg hxih
        rw [hxa, Pi.add_apply, hxs, Pi.smul_apply, hxih]
        have hxg' : gVec a x = gComp a x := hxg
        rw [hxg', smul_eq_mul, Finset.sum_insert ha]
    exact h1 (Finset.range k)
  apply Lp.ext_iff.mpr
  filter_upwards [hT.2.2 A, hsum_ae] with x hxT hxS
  rw [hxT, hxS]
  by_cases hxb : x ∈ balls k
  · simp only [balls, Set.mem_iUnion, Finset.mem_range] at hxb
    obtain ⟨i, hi, hxi⟩ := hxb
    have hg_eq : gFun k x = gComp i x := by
      dsimp [gFun]
      rw [Finset.sum_eq_single i]
      · intro j _ hji; exact gComp_disjoint (Ne.symm hji) hxi
      · intro hni; exact (hni (Finset.mem_range.mpr hi)).elim
    have hsum_eq : ∑ j ∈ Finset.range k, stepCoeff k ε (ballInt A) j * gComp j x =
        stepCoeff k ε (ballInt A) i * gComp i x := by
      rw [Finset.sum_eq_single i]
      · intro j _ hji; rw [gComp_disjoint (Ne.symm hji) hxi, mul_zero]
      · intro hni; exact (hni (Finset.mem_range.mpr hi)).elim
    rw [hg_eq, hsum_eq, mul_comm]
    congr 1
    have hmp : MeasurePreserving (fun y : Plane => x - y) volume volume :=
      Measure.measurePreserving_sub_left volume x
    have hint_all : Integrable (fun y => hEps k ε (x - y) * A y) volume := by
      simpa [Pi.mul_def] using ((hEps_memLp k ε).comp_measurePreserving hmp).integrable_mul (Lp.memLp A)
    have hzero_compl : ∀ᵐ y ∂(volume : Measure Plane), y ∉ balls k → hEps k ε (x - y) * A y = 0 := by
      filter_upwards [hsupp] with y hy hny
      rw [hy hny, mul_zero]
    have hset_eq : ∫ y, hEps k ε (x - y) * A y = ∫ y in balls k, hEps k ε (x - y) * A y := by
      have hbm : MeasurableSet (balls k) :=
        Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball
      rw [← integral_indicator hbm]
      apply integral_congr_ae
      filter_upwards [hzero_compl] with y hy
      by_cases hyb : y ∈ balls k
      · simp [hyb]
      · simp [hyb, hy hyb]
    rw [hset_eq]
    have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint (fun j => ball (center j) 1) :=
      fun j₁ _ j₂ _ hne => ball_disjoint hne
    rw [balls, integral_biUnion_finset (Finset.range k) (fun _ _ => measurableSet_ball) hdisj
      (fun j _ => hint_all.integrableOn)]
    have hterm : ∀ j ∈ Finset.range k,
        ∫ y in ball (center j) 1, hEps k ε (x - y) * A y =
          ((if i = j then (1 : ℂ) else 0) +
           (if i = j + 1 then (1 : ℂ) else 0) +
           (if i = 0 ∧ j = k - 1 then (ε : ℂ) else 0)) * ballInt A j := by
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      dsimp only [ballInt]
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      dsimp only
      rw [hEps_eval_on_balls hk hi hj' ε hxi hy]
    rw [Finset.sum_congr rfl hterm]
    exact sum_entry_eq_stepCoeff hk hi ε (ballInt A)
  · have hg0 : gFun k x = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply gComp_zero_of_notMem_ball
      intro hxi
      exact hxb (Set.mem_biUnion hi hxi)
    have hs0 : ∑ i ∈ Finset.range k, stepCoeff k ε (ballInt A) i * gComp i x = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have : gComp i x = 0 := gComp_zero_of_notMem_ball fun hxi => hxb (Set.mem_biUnion hi hxi)
      rw [this, mul_zero]
    rw [hg0, zero_mul, hs0]

private lemma gVec_supp {k i : ℕ} (hi : i < k) :
    ∀ᵐ y ∂(volume : Measure Plane), y ∉ balls k → gVec i y = 0 := by
  filter_upwards [(gComp_memLp i).coeFn_toLp] with y hy hny
  have hy' : gVec i y = gComp i y := hy
  rw [hy']
  exact gComp_zero_of_notMem_ball fun hyi => hny (Set.mem_biUnion (Finset.mem_range.mpr hi) hyi)

private lemma T_eps_apply_gVec {k j : ℕ} (hk : 2 ≤ k) (hj : j < k) {ε : ℝ} {T : Op}
    (hT : ProductConvolution (gFun k) (hEps k ε) T) :
    T (gVec j) = ∑ i ∈ Finset.range k,
      stepCoeff k ε (fun m => if j = m then 1 else 0) i • gVec i := by
  rw [T_eps_action_of_supp hk hT (gVec_supp hj)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [stepCoeff, gVec_ballInt]

private lemma T_eps_eigenvalue_eq {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} {T : Op}
    (hT : ProductConvolution (gFun k) (hEps k ε) T) {μ : ℂ} (hμ : μ ≠ 0)
    (hev : HasEigenvalue T.toLinearMap μ) :
    (μ - 1) ^ k = (ε : ℂ) := by
  obtain ⟨A, hA⟩ := hev.exists_hasEigenvector
  have hTA : T A = μ • A := hA.apply_eq_smul
  have hsupp : ∀ᵐ x ∂(volume : Measure Plane), x ∉ balls k → A x = 0 := by
    have hsm := Lp.coeFn_smul μ A
    filter_upwards [hT.2.2 A, hsm] with x hxT hxsm hnx
    have hgx : gFun k x = 0 := Finset.sum_eq_zero fun i hi =>
      gComp_zero_of_notMem_ball fun hxi => hnx (Set.mem_biUnion hi hxi)
    rw [hTA] at hxT
    rw [hxsm, Pi.smul_apply, smul_eq_mul, hgx, zero_mul] at hxT
    exact (mul_eq_zero.mp hxT).resolve_left hμ
  have hact := T_eps_action_of_supp hk hT hsupp
  rw [hTA] at hact
  set c := ballInt A
  have hrec : ∀ i < k, μ * c i = stepCoeff k ε c i := by
    intro i hi
    have h1 : ballInt (μ • A) i = μ * c i := ballInt_smul μ A i
    have h2 : ballInt (∑ j ∈ Finset.range k, stepCoeff k ε c j • gVec j) i = stepCoeff k ε c i := by
      rw [ballInt_sum]
      simp [ballInt_smul, gVec_ballInt, Finset.mem_range.mpr hi]
    rw [← h1, hact, h2]
  have hstep : ∀ i < k, 0 < i → (μ - 1) * c i = c (i - 1) := by
    intro i hi hi0
    have := hrec i hi
    simp only [stepCoeff, Nat.ne_of_gt hi0, ↓reduceIte] at this
    linear_combination this
  have hstep0 : (μ - 1) * c 0 = (ε : ℂ) * c (k - 1) := by
    have := hrec 0 (by omega)
    simp only [stepCoeff, ↓reduceIte] at this
    linear_combination this
  have hpow : ∀ i < k, (μ - 1) ^ i * c i = c 0 := by
    intro i hi
    induction i with
    | zero => simp
    | succ m ih =>
      have hm : m < k := by omega
      have h1 := hstep (m + 1) hi (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel] at h1
      calc (μ - 1) ^ (m + 1) * c (m + 1)
          = (μ - 1) ^ m * ((μ - 1) * c (m + 1)) := by ring
        _ = (μ - 1) ^ m * c m := by rw [h1]
        _ = c 0 := ih hm
  have hck_ne : c (k - 1) ≠ 0 := by
    intro h0
    have hall : ∀ d ≤ k - 1, c (k - 1 - d) = 0 := by
      intro d hd
      induction d with
      | zero => simpa using h0
      | succ m ih =>
        have hm : m ≤ k - 1 := by omega
        have hpos : 0 < k - 1 - m := by omega
        have hlt : k - 1 - m < k := by omega
        have h1 := hstep (k - 1 - m) hlt hpos
        rw [ih hm, mul_zero] at h1
        have heq : k - 1 - (m + 1) = k - 1 - m - 1 := by omega
        rw [heq, ← h1]
    have hc_all : ∀ j < k, c j = 0 := by
      intro j hj
      have := hall (k - 1 - j) (by omega)
      have heq : k - 1 - (k - 1 - j) = j := by omega
      rwa [heq] at this
    have hcoeff0 : ∀ j ∈ Finset.range k, stepCoeff k ε c j = 0 := by
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      dsimp [stepCoeff]
      split_ifs with h0
      · rw [hc_all 0 (by omega), hc_all (k - 1) (by omega)]; ring
      · rw [hc_all j hj', hc_all (j - 1) (by omega)]; ring
    have hzero : μ • A = 0 := by
      rw [hact]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hcoeff0 j hj, zero_smul]
    exact hA.2 ((smul_eq_zero.mp hzero).resolve_left hμ)
  have hfinal : (μ - 1) ^ k * c (k - 1) = (ε : ℂ) * c (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    calc (μ - 1) ^ k * c (k - 1)
        = (μ - 1) * ((μ - 1) ^ (k - 1) * c (k - 1)) := by
          conv_lhs => lhs; rw [hk1, pow_succ]
          ring
      _ = (μ - 1) * c 0 := by rw [hpow (k - 1) (by omega)]
      _ = (ε : ℂ) * c (k - 1) := hstep0
  exact mul_right_cancel₀ hck_ne hfinal

private lemma T_zero_leading {k : ℕ} (hk : 2 ≤ k) {T : Op}
    (hT : ProductConvolution (gFun k) hLim T) :
    Leading T 1 ∧ ∀ u : ℂ, Leading T u → u = 1 := by
  have hT' : ProductConvolution (gFun k) (hEps k 0) T := by
    have heq : hEps k 0 = hLim := by ext z; simp [hEps, hLim]
    rwa [heq]
  have hev1 : HasEigenvalue T.toLinearMap 1 := by
    apply hasEigenvalue_of_hasEigenvector (x := gVec (k - 1))
    refine ⟨mem_genEigenspace_one.mpr ?_, gVec_ne_zero (k - 1)⟩
    change T (gVec (k - 1)) = (1 : ℂ) • gVec (k - 1)
    rw [T_eps_apply_gVec hk (by omega) hT']
    rw [Finset.sum_eq_single (k - 1)]
    · simp only [stepCoeff, show k - 1 ≠ 0 by omega, ↓reduceIte]
      have hne : k - 1 ≠ k - 1 - 1 := by omega
      simp [hne]
    · intro i hi hne
      have hi' : i < k := Finset.mem_range.mp hi
      simp only [stepCoeff, Complex.ofReal_zero, zero_mul, add_zero]
      by_cases h0 : i = 0
      · subst h0; simp [show k - 1 ≠ 0 by omega]
      · rw [if_neg h0]
        have hne1 : k - 1 ≠ i := hne.symm
        have hne2 : k - 1 ≠ i - 1 := by omega
        simp [hne1, hne2]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hall : ∀ u : ℂ, HasEigenvalue T.toLinearMap u → u = 0 ∨ u = 1 := by
    intro u hu
    by_cases h0 : u = 0
    · exact Or.inl h0
    · right
      have hpow := T_eps_eigenvalue_eq hk hT' h0 hu
      simp only [Complex.ofReal_zero, pow_eq_zero_iff (by omega : k ≠ 0)] at hpow
      exact sub_eq_zero.mp hpow
  have hlead : Leading T 1 := by
    refine ⟨hev1, fun u hu => ?_⟩
    rcases hall u hu with rfl | rfl <;> simp
  refine ⟨hlead, fun u hu => ?_⟩
  rcases hall u hu.1 with rfl | rfl
  · have := hu.2 1 hev1
    simp at this
    linarith
  · rfl

private lemma T_pos_leading {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) {T : Op}
    (hT : ProductConvolution (gFun k) (hEps k ε) T) :
    let r : ℝ := ε ^ ((k : ℝ)⁻¹)
    Leading T (1 + (r : ℂ)) ∧ ∀ u : ℂ, Leading T u → u = 1 + (r : ℂ) := by
  intro r
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hε _
  have hr_pow : r ^ k = ε := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, inv_mul_cancel₀ (by positivity : (k : ℝ) ≠ 0),
      Real.rpow_one]
  have hr_powC : (r : ℂ) ^ k = (ε : ℂ) := by exact_mod_cast hr_pow
  let b : ℕ → ℂ := fun j => (r : ℂ) ^ (k - 1 - j)
  let v : H := ∑ j ∈ Finset.range k, b j • gVec j
  have hv_ne : v ≠ 0 := by
    intro h0
    have hbi : ballInt v (k - 1) = 1 := by
      dsimp [v]
      rw [ballInt_sum]
      simp [ballInt_smul, gVec_ballInt, Finset.mem_range.mpr (by omega : k - 1 < k), b]
    have hb0 : ballInt v (k - 1) = 0 := by
      rw [h0]; exact ballInt_zero (k - 1)
    norm_num [hbi] at hb0
  have hv_supp : ∀ᵐ y ∂(volume : Measure Plane), y ∉ balls k → v y = 0 := by
    have hsum : ∀ s : Finset ℕ, (∀ j ∈ s, j < k) →
        ∀ᵐ y ∂(volume : Measure Plane), y ∉ balls k → (∑ j ∈ s, b j • gVec j : H) y = 0 := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with y hy _
        exact hy
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hadd := Lp.coeFn_add (b a • gVec a) (∑ j ∈ s, b j • gVec j)
        have hsm := Lp.coeFn_smul (b a) (gVec a)
        have hga := gVec_supp (hs a (Finset.mem_insert_self a s))
        have ih' := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
        filter_upwards [hadd, hsm, hga, ih'] with y hya hys hyga hyih hny
        rw [hya, Pi.add_apply, hys, Pi.smul_apply, hyga hny, hyih hny]; simp
    exact hsum (Finset.range k) (fun j hj => Finset.mem_range.mp hj)
  have hv_ballInt : ∀ i < k, ballInt v i = b i := by
    intro i hi
    dsimp [v]
    rw [ballInt_sum]
    simp [ballInt_smul, gVec_ballInt, Finset.mem_range.mpr hi]
  have hev : HasEigenvalue T.toLinearMap (1 + (r : ℂ)) := by
    apply hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨mem_genEigenspace_one.mpr ?_, hv_ne⟩
    change T v = (1 + (r : ℂ)) • v
    rw [T_eps_action_of_supp hk hT hv_supp, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    rw [smul_smul]
    congr 1
    dsimp [stepCoeff]
    split_ifs with h0
    · subst h0
      rw [hv_ballInt 0 (by omega), hv_ballInt (k - 1) (by omega)]
      dsimp [b]
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hk1 : k = (k - 1) + 1 := by omega
      rw [← hr_powC]
      conv_lhs => rhs; rw [hk1, pow_succ]
      ring
    · rw [hv_ballInt i hi', hv_ballInt (i - 1) (by omega)]
      dsimp [b]
      have heq : k - 1 - (i - 1) = (k - 1 - i) + 1 := by omega
      rw [heq, pow_succ]
      ring
  have hnorm_lead : ‖(1 + (r : ℂ))‖ = 1 + r := by
    rw [show (1 + (r : ℂ)) = ((1 + r : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hall : ∀ u : ℂ, HasEigenvalue T.toLinearMap u → u = 0 ∨ ‖u - 1‖ = r := by
    intro u hu
    by_cases h0 : u = 0
    · exact Or.inl h0
    · right
      have hpow := T_eps_eigenvalue_eq hk hT h0 hu
      have hnorm_pow : ‖u - 1‖ ^ k = r ^ k := by
        calc ‖u - 1‖ ^ k = ‖(u - 1) ^ k‖ := (norm_pow _ _).symm
          _ = ‖(ε : ℂ)‖ := by rw [hpow]
          _ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]
          _ = r ^ k := hr_pow.symm
      exact (pow_left_inj₀ (norm_nonneg _) hr_pos.le (by omega : k ≠ 0)).mp hnorm_pow
  have hlead : Leading T (1 + (r : ℂ)) := by
    refine ⟨hev, fun u hu => ?_⟩
    rw [hnorm_lead]
    rcases hall u hu with rfl | hdist
    · simp; linarith
    · calc ‖u‖ = ‖(1 : ℂ) + (u - 1)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖u - 1‖ := norm_add_le _ _
        _ = 1 + r := by rw [norm_one, hdist]
  refine ⟨hlead, fun u hu => ?_⟩
  have hnorm_u : ‖u‖ = 1 + r := le_antisymm (hnorm_lead ▸ hlead.2 u hu.1) (hnorm_lead ▸ hu.2 _ hev)
  rcases hall u hu.1 with rfl | hdist
  · simp at hnorm_u; linarith
  · set d : ℂ := u - 1
    have hd_norm : ‖d‖ = r := hdist
    have h1d : ‖1 + d‖ = 1 + r := by simpa [d] using hnorm_u
    have hsq1 : (1 + d.re) ^ 2 + d.im ^ 2 = (1 + r) ^ 2 := by
      have := congrArg (fun t : ℝ => t ^ 2) h1d
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at this
      linarith
    have hsq2 : d.re ^ 2 + d.im ^ 2 = r ^ 2 := by
      have := congrArg (fun t : ℝ => t ^ 2) hd_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    have hre : d.re = r := by nlinarith
    have him : d.im = 0 := by nlinarith
    have hd_eq : d = (r : ℂ) := Complex.ext hre him
    have : u = 1 + d := by dsimp [d]; ring
    rw [this, hd_eq]

-- Glue for the non-Holder counterexample
private lemma smoothBounded_const_mul {f : Plane → ℂ} (hf : SmoothBounded f) (c : ℂ) :
    SmoothBounded (fun x => c * f x) := by
  obtain ⟨hd, C, hC⟩ := hf
  refine ⟨contDiff_const.mul hd, ‖c‖ * max C 0, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (norm_nonneg _)

private lemma smoothBounded_add {f₁ f₂ : Plane → ℂ}
    (hf₁ : SmoothBounded f₁) (hf₂ : SmoothBounded f₂) :
    SmoothBounded (fun x => f₁ x + f₂ x) := by
  obtain ⟨hd₁, C₁, hC₁⟩ := hf₁
  obtain ⟨hd₂, C₂, hC₂⟩ := hf₂
  exact ⟨hd₁.add hd₂, C₁ + C₂, fun x => (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩

private lemma hLim_smooth : SmoothBounded hLim :=
  smoothBounded_add (hShift_smooth 0) (hShift_smooth (10, 0))

private lemma hLim_memLp : MemLp hLim 2 volume :=
  (hShift_memLp 0).add (hShift_memLp (10, 0))

private lemma hTerm_smooth (k m : ℕ) : SmoothBounded (hTerm k m) := by
  by_cases hm : m = 0
  · subst hm
    have heq : hTerm k 0 = fun z => (hId z + hPlus z) + hMinus k z := by ext z; simp [hTerm]
    rw [heq]
    exact smoothBounded_add hLim_smooth (hShift_smooth _)
  · have heq : hTerm k m = fun z => (-(((2 : ℝ)⁻¹ ^ m : ℝ) : ℂ)) * hMinus k z := by
      ext z; simp [hTerm, hm]
    rw [heq]
    exact smoothBounded_const_mul (hShift_smooth _) _

private lemma gFun_supp {k : ℕ} {x : Plane} (hx : x ∉ closedBall (0 : Plane) (10 * (k : ℝ) + 1)) :
    gFun k x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i < k := Finset.mem_range.mp hi
  apply gComp_zero_of_notMem_ball
  intro hmem
  apply hx
  simp only [mem_closedBall, dist_zero_right]
  simp only [mem_ball, dist_eq_norm] at hmem
  have hc : ‖center i‖ = 10 * (i : ℝ) := by
    simp [center, Prod.norm_def]
  have hle : ‖x‖ ≤ ‖x - center i‖ + ‖center i‖ := by
    calc ‖x‖ = ‖(x - center i) + center i‖ := by abel_nf
      _ ≤ ‖x - center i‖ + ‖center i‖ := norm_add_le _ _
  have hik : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hi'.le
  linarith

private lemma hShift_supp_of_norm {q z : Plane} {R : ℝ} (hq : ‖q‖ + 3 ≤ R)
    (hz : z ∉ closedBall (0 : Plane) R) : hShift q z = 0 := by
  apply hBase_zero_of_le_norm
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  have hle : ‖z‖ ≤ ‖z - q‖ + ‖q‖ := by
    calc ‖z‖ = ‖(z - q) + q‖ := by abel_nf
      _ ≤ ‖z - q‖ + ‖q‖ := norm_add_le _ _
  linarith

private lemma hEps_supp {k : ℕ} (hk : 2 ≤ k) (ε : ℝ) {z : Plane}
    (hz : z ∉ closedBall (0 : Plane) (10 * (k : ℝ) + 13)) : hEps k ε z = 0 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : hId z = 0 := hShift_supp_of_norm (by simp; linarith) hz
  have h2 : hPlus z = 0 := hShift_supp_of_norm (by
    have : ‖((10 : ℝ), (0 : ℝ))‖ = 10 := by simp [Prod.norm_def]
    rw [this]; linarith) hz
  have h3 : hMinus k z = 0 := hShift_supp_of_norm (by
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have : ‖(-(10 * ((k : ℝ) - 1)), (0 : ℝ))‖ = 10 * ((k : ℝ) - 1) := by
      rw [Prod.norm_def, norm_neg, norm_mul, norm_zero,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), Real.norm_of_nonneg hk1,
        max_eq_left (mul_nonneg (by norm_num) hk1)]
    rw [this]; linarith) hz
  simp [hEps, h1, h2, h3]

private lemma opNorm_sub_pos_counter {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) {T S : Op}
    (hT : ProductConvolution (gFun k) hLim T) (hS : ProductConvolution (gFun k) (hEps k ε) S) :
    0 < ‖T - S‖ := by
  have hT' : ProductConvolution (gFun k) (hEps k 0) T := by
    have heq : hEps k 0 = hLim := by ext z; simp [hEps, hLim]
    rwa [heq]
  have hTg : T (gVec (k - 1)) = gVec (k - 1) := by
    rw [T_eps_apply_gVec hk (by omega) hT']
    rw [Finset.sum_eq_single (k - 1)]
    · simp only [stepCoeff, show k - 1 ≠ 0 by omega, ↓reduceIte]
      have hne : k - 1 ≠ k - 1 - 1 := by omega
      simp [hne]
    · intro i hi hne
      have hi' : i < k := Finset.mem_range.mp hi
      simp only [stepCoeff, Complex.ofReal_zero, zero_mul, add_zero]
      by_cases h0 : i = 0
      · subst h0; simp [show k - 1 ≠ 0 by omega]
      · rw [if_neg h0]
        have hne1 : k - 1 ≠ i := hne.symm
        have hne2 : k - 1 ≠ i - 1 := by omega
        simp [hne1, hne2]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hSg : S (gVec (k - 1)) = (ε : ℂ) • gVec 0 + gVec (k - 1) := by
    rw [T_eps_apply_gVec hk (by omega) hS]
    have hmem0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hmemk : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have h0k : (0 : ℕ) ≠ k - 1 := by omega
    rw [← Finset.add_sum_erase _ _ hmem0]
    have hmemk' : k - 1 ∈ (Finset.range k).erase 0 := Finset.mem_erase.mpr ⟨h0k.symm, hmemk⟩
    rw [← Finset.add_sum_erase _ _ hmemk']
    have hrest : ∑ i ∈ ((Finset.range k).erase 0).erase (k - 1),
        stepCoeff k ε (fun m => if k - 1 = m then 1 else 0) i • gVec i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi1 : i ≠ k - 1 := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi3 : i < k := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
      simp only [stepCoeff, hi2, ↓reduceIte]
      have hne1 : k - 1 ≠ i := hi1.symm
      have hne2 : k - 1 ≠ i - 1 := by omega
      simp [hne1, hne2]
    rw [hrest, add_zero]
    congr 1
    · simp only [stepCoeff, ↓reduceIte, h0k.symm, zero_add, mul_one]
    · simp only [stepCoeff, h0k.symm, ↓reduceIte]
      have hne : k - 1 ≠ k - 1 - 1 := by omega
      simp [hne]
  have hdiff : (T - S) (gVec (k - 1)) = -((ε : ℂ) • gVec 0) := by
    change T (gVec (k - 1)) - S (gVec (k - 1)) = _
    rw [hTg, hSg]
    abel
  have hne : (T - S) (gVec (k - 1)) ≠ 0 := by
    rw [hdiff, neg_ne_zero]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') (gVec_ne_zero 0)
  have hpos : 0 < ‖(T - S) (gVec (k - 1))‖ := norm_pos_iff.mpr hne
  by_contra hle
  push Not at hle
  have h0 : ‖T - S‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hle' := le_opNorm (T - S) (gVec (k - 1))
  rw [h0, zero_mul] at hle'
  linarith

private lemma counterexample_non_holder (α C : ℝ) (hα : 0 < α) (hC : 0 < C) :
    ∃ (g h : Plane → ℂ) (a : ℕ → Plane → ℂ) (T : Op) (S : ℕ → Op) (z : ℂ) (w : ℕ → ℂ),
      SmoothBounded g ∧ SmoothBounded h ∧ (∀ m, SmoothBounded (a m)) ∧
      MemLp g 2 volume ∧ MemLp h 2 volume ∧
      (∀ n, MemLp (fun x => h x - truncation a n x) 2 volume) ∧
      (∀ x, HasSum (fun m => a m x) (h x)) ∧
      ProductConvolution g h T ∧ (∀ n, ProductConvolution g (truncation a n) (S n)) ∧
      Leading T z ∧ (∀ u : ℂ, Leading T u → u = z) ∧ z ≠ 0 ∧
      (∀ n, Leading (S n) (w n) ∧ ∀ u : ℂ, Leading (S n) u → u = w n) ∧
      Tendsto (fun n => ‖T - S n‖) atTop (𝓝 0) ∧
      Tendsto (fun n => (eLpNorm (fun x => h x - truncation a n x) 2 volume).toReal)
        atTop (𝓝 0) ∧
      ∃ n : ℕ, 0 < ‖T - S n‖ ∧
        C * ‖T - S n‖ ^ α < |‖z‖ - ‖w n‖| ∧
        C * ‖T - S n‖ ^ α < ‖z - w n‖ ∧
        C * (eLpNorm (fun x => h x - truncation a n x) 2 volume).toReal ^ α < ‖z - w n‖ := by
  let k : ℕ := max 2 (Nat.floor (1 / α) + 1)
  have hk : 2 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hinv_lt : (k : ℝ)⁻¹ < α := by
    have h1 : 1 / α < (Nat.floor (1 / α) + 1 : ℝ) := Nat.lt_floor_add_one (1 / α)
    have h2 : (Nat.floor (1 / α) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 2 _
    have h3 : 1 / α < (k : ℝ) := h1.trans_le h2
    rw [div_lt_iff₀ hα] at h3
    rw [inv_lt_iff_one_lt_mul₀ hk_pos]
    linarith
  have hT_ex : ∃ T : Op, ProductConvolution (gFun k) hLim T := by
    apply mkProdConvOp_exists (gFun_smooth k).1.continuous hLim_smooth.1.continuous
      (R₁ := 10 * (k : ℝ) + 1) (R₂ := 10 * (k : ℝ) + 13)
    · intro x hx; exact gFun_supp hx
    · intro z hz
      have := hEps_supp hk 0 hz
      simpa [hEps, hLim] using this
  obtain ⟨T, hT⟩ := hT_ex
  have hS_ex : ∀ n : ℕ, ∃ Sn : Op, ProductConvolution (gFun k) (truncation (hTerm k) n) Sn := by
    intro n
    have htrunc_eq : truncation (hTerm k) n = hEps k ((2 : ℝ)⁻¹ ^ n) := by
      ext z; exact truncation_hTerm k n z
    rw [htrunc_eq]
    apply mkProdConvOp_exists (gFun_smooth k).1.continuous
      (hLim_smooth.1.continuous.add (continuous_const.mul (hShift_smooth _).1.continuous))
      (R₁ := 10 * (k : ℝ) + 1) (R₂ := 10 * (k : ℝ) + 13)
    · intro x hx; exact gFun_supp hx
    · intro z hz; exact hEps_supp hk _ hz
  choose S hS using hS_ex
  let r : ℕ → ℝ := fun n => ((2 : ℝ)⁻¹ ^ n) ^ ((k : ℝ)⁻¹)
  let w : ℕ → ℂ := fun n => 1 + (r n : ℂ)
  have hdiff_eq : ∀ n : ℕ, (fun x => hLim x - truncation (hTerm k) n x) =
      (-(((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ)) • hMinus k := by
    intro n; ext x
    rw [truncation_hTerm k n x]
    simp [Pi.smul_apply, smul_eq_mul, hLim]
  have hdiff_memLp : ∀ n : ℕ, MemLp (fun x => hLim x - truncation (hTerm k) n x) 2 volume := by
    intro n
    rw [hdiff_eq n]
    exact (hShift_memLp _).const_smul _
  set Mh : ℝ := (eLpNorm (hMinus k) 2 volume).toReal
  set Mg : ℝ := (eLpNorm (gFun k) 2 volume).toReal
  have hdiff_norm : ∀ n : ℕ,
      (eLpNorm (fun x => hLim x - truncation (hTerm k) n x) 2 volume).toReal =
        (2 : ℝ)⁻¹ ^ n * Mh := by
    intro n
    rw [hdiff_eq n, eLpNorm_const_smul]
    have h1 : ‖-(((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
      rw [enorm_neg, enorm_eq_nnnorm, Complex.nnnorm_real, ← enorm_eq_nnnorm,
        Real.enorm_eq_ofReal (by positivity)]
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hpow_zero : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend_h : Tendsto (fun n => (eLpNorm (fun x => hLim x - truncation (hTerm k) n x) 2 volume).toReal)
      atTop (𝓝 0) := by
    simpa [hdiff_norm] using hpow_zero.mul_const Mh
  have hop_le : ∀ n : ℕ, ‖T - S n‖ ≤ Mg * ((2 : ℝ)⁻¹ ^ n * Mh) := by
    intro n
    rw [← hdiff_norm n]
    exact opNorm_sub_le_eLpNorm hT (hS n) (gFun_memLp k) (hdiff_memLp n)
  have htend_op : Tendsto (fun n => ‖T - S n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) hop_le ?_
    simpa using (hpow_zero.mul_const Mh).const_mul Mg
  have hleadT := T_zero_leading hk hT
  have hleadS : ∀ n, Leading (S n) (w n) ∧ ∀ u : ℂ, Leading (S n) u → u = w n := by
    intro n
    have hSn' : ProductConvolution (gFun k) (hEps k ((2 : ℝ)⁻¹ ^ n)) (S n) := by
      have heq : truncation (hTerm k) n = hEps k ((2 : ℝ)⁻¹ ^ n) := by
        ext z; exact truncation_hTerm k n z
      exact heq ▸ hS n
    exact T_pos_leading hk (by positivity) hSn'
  have hpos_op : ∀ n, 0 < ‖T - S n‖ := by
    intro n
    have hSn' : ProductConvolution (gFun k) (hEps k ((2 : ℝ)⁻¹ ^ n)) (S n) := by
      have heq : truncation (hTerm k) n = hEps k ((2 : ℝ)⁻¹ ^ n) := by
        ext z; exact truncation_hTerm k n z
      exact heq ▸ hS n
    exact opNorm_sub_pos_counter hk (by positivity) hT hSn'
  -- Find n breaking the Holder bound
  set M : ℝ := max (Mg * Mh) Mh + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ Mh := ENNReal.toReal_nonneg
    have : Mh ≤ max (Mg * Mh) Mh := le_max_right _ _
    linarith
  have hbase_lt : (2 : ℝ)⁻¹ ^ (α - (k : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hbase_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ (α - (k : ℝ)⁻¹) := by positivity
  have hratio_zero : Tendsto (fun n : ℕ => (C * M ^ α) * ((2 : ℝ)⁻¹ ^ (α - (k : ℝ)⁻¹)) ^ n)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt).const_mul (C * M ^ α)
  obtain ⟨n, hn_lt⟩ := (hratio_zero.eventually (gt_mem_nhds zero_lt_one)).exists
  have hr_pos : 0 < r n := Real.rpow_pos_of_pos (by positivity) _
  have hM_bound : C * (M * (2 : ℝ)⁻¹ ^ n) ^ α < r n := by
    have h1 : (M * (2 : ℝ)⁻¹ ^ n) ^ α = M ^ α * ((2 : ℝ)⁻¹ ^ n) ^ α :=
      Real.mul_rpow hM_pos.le (by positivity)
    have h2 : ((2 : ℝ)⁻¹ ^ n) ^ α = ((2 : ℝ)⁻¹ ^ (α - (k : ℝ)⁻¹)) ^ n * r n := by
      dsimp [r]
      rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) n, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ (α - (k : ℝ)⁻¹)) n,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [h1, h2]
    have : C * (M ^ α * (((2 : ℝ)⁻¹ ^ (α - (k : ℝ)⁻¹)) ^ n * r n)) =
        ((C * M ^ α) * ((2 : ℝ)⁻¹ ^ (α - (k : ℝ)⁻¹)) ^ n) * r n := by ring
    rw [this]
    nlinarith
  have hop_le_M : ‖T - S n‖ ≤ M * (2 : ℝ)⁻¹ ^ n := by
    have h1 : Mg * Mh ≤ M := (le_max_left _ _).trans (by linarith)
    calc ‖T - S n‖ ≤ Mg * ((2 : ℝ)⁻¹ ^ n * Mh) := hop_le n
      _ = (Mg * Mh) * (2 : ℝ)⁻¹ ^ n := by ring
      _ ≤ M * (2 : ℝ)⁻¹ ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hh_le_M : (eLpNorm (fun x => hLim x - truncation (hTerm k) n x) 2 volume).toReal ≤
      M * (2 : ℝ)⁻¹ ^ n := by
    rw [hdiff_norm n, mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) (by positivity)
  have hnorm_diff : ‖(1 : ℂ) - w n‖ = r n := by
    dsimp [w]
    rw [show (1 : ℂ) - (1 + (r n : ℂ)) = -(r n : ℂ) by ring, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
  have habs_diff : |‖(1 : ℂ)‖ - ‖w n‖| = r n := by
    dsimp [w]
    have hw_norm : ‖(1 : ℂ) + (r n : ℂ)‖ = 1 + r n := by
      rw [show (1 : ℂ) + (r n : ℂ) = ((1 + r n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [norm_one, hw_norm, show 1 - (1 + r n) = -r n by ring, abs_neg, abs_of_nonneg hr_pos.le]
  refine ⟨gFun k, hLim, hTerm k, T, S, 1, w, gFun_smooth k, hLim_smooth, hTerm_smooth k,
    gFun_memLp k, hLim_memLp, hdiff_memLp, hasSum_hTerm k, hT, hS,
    hleadT.1, hleadT.2, one_ne_zero, hleadS, htend_op, htend_h, n, hpos_op n, ?_, ?_, ?_⟩
  · rw [habs_diff]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hop_le_M hα.le) hC.le).trans_lt hM_bound
  · rw [hnorm_diff]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hop_le_M hα.le) hC.le).trans_lt hM_bound
  · rw [hnorm_diff]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hh_le_M hα.le) hC.le).trans_lt hM_bound

end
end OMA.P_mo_238590_c3

theorem OMA.solution : type_of% @OMA.S_mo_238590_c3.main := by
  refine ⟨?_, ?_, OMA.P_mo_238590_c3.counterexample_non_holder⟩
  · intro g h a T S _ _ _ hT hS
    refine ⟨?_, ?_⟩
    · intro n hg hd
      exact OMA.P_mo_238590_c3.opNorm_sub_le_eLpNorm hT (hS n) hg hd
    · intro z hz ε hε
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro n w hw hdiff hpeak
        exact OMA.P_mo_238590_c3.upper_resolvent_bound hT.2.1 hz hw hε hdiff hpeak
      · intro hz0
        refine ⟨OMA.P_mo_238590_c3.good_circle T hT.2.1 hz0 hε, ?_⟩
        intro r hr hsph n w hw hpeak
        exact OMA.P_mo_238590_c3.lower_resolvent_bound (hS n).2.1 hz hw hr.1
          (hr.2.trans_le (min_le_right _ _)) hsph hpeak
      · exact OMA.P_mo_238590_c3.modulus_convergence hT.2.1 (fun n => (hS n).2.1) hz hε
      · intro huniq
        exact OMA.P_mo_238590_c3.unique_complex_convergence hT.2.1 (fun n => (hS n).2.1) hz huniq hε
  · intro T S z w hT hS hNT hNS hz hw
    exact OMA.P_mo_238590_c3.normal_lipschitz hT hS hNT hNS hz hw
