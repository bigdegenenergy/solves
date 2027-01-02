import OMAStatements.S_mo_376481_c3

/-! The density argument for the moment criterion comes from mo-376481-c2.
Here the measure is fixed, its moments are evaluated, and the truncation and
Gram conditions are proved separately. -/

open OMA.S_mo_376481_c3
open MeasureTheory MvPolynomial Set
open scoped unitInterval

namespace OMA.P_mo_376481_c3

noncomputable section


private abbrev Square := I × I

private def μ : Measure Square := (volume : Measure I).prod volume

private instance : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((volume : Measure I).prod volume))

private instance : (volume : Measure I).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hne
  have hx' : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact x.property
  have hne' : (V ∩ Ioo (0 : ℝ) 1).Nonempty := mem_closure_iff.mp hx' V hV hx
  have hsub : V ∩ Ioo (0 : ℝ) 1 ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set I) := by
    intro y hy
    exact ⟨⟨y, Ioo_subset_Icc_self hy.2⟩, hy.1, rfl⟩
  rw [unitInterval.volume_apply]
  exact ((hV.inter isOpen_Ioo).measure_pos volume hne' |>.trans_le (measure_mono hsub)).ne'

private instance : μ.IsOpenPosMeasure :=
  inferInstanceAs (((volume : Measure I).prod volume).IsOpenPosMeasure)

private def xy (z : Square) : Fin 2 → ℝ := ![z.1.val, z.2.val]

private def mon (e : Exp₂) (z : Square) : ℝ :=
  z.1.val ^ e 0 * z.2.val ^ e 1

private lemma eval_mon (e : Exp₂) (z : Square) :
    eval (xy z) (monomial e (1 : ℝ)) = mon e z := by
  rw [eval_monomial, one_mul, Finsupp.prod_of_support_subset e (Finset.subset_univ _)]
  · rw [Fin.prod_univ_two]
    rfl
  · simp

private lemma mon_add (e f : Exp₂) (z : Square) :
    mon (e + f) z = mon e z * mon f z := by
  simp only [mon, Finsupp.add_apply, pow_add]
  ring

private lemma cEval (p : Poly) : Continuous (fun z : Square => eval (xy z) p) := by
  apply (MvPolynomial.continuous_eval p).comp (f := xy)
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

private lemma cMon (e : Exp₂) : Continuous (mon e) := by
  simpa only [eval_mon] using cEval (monomial e 1)

private lemma integral_unit_pow (n : ℕ) :
    (∫ x : I, x.val ^ n) = 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [unitInterval.volume_def, integral_subtype_comap (s := I) measurableSet_Icc (fun x : ℝ => x ^ n),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

private lemma integral_mon (e : Exp₂) : ∫ z, mon e z ∂μ = momentWeight e := by
  simpa only [μ, mon, integral_unit_pow, momentWeight] using
    (integral_prod_mul (μ := (volume : Measure I)) (ν := (volume : Measure I))
      (fun x : I => x.val ^ e 0) (fun y : I => y.val ^ e 1))

private lemma expansion (p : Poly) (z : Square) :
    (∑ i : p.support, coeff i.val p * mon i.val z) = eval (xy z) p := by
  rw [eval_eq]
  simpa only [← eval_mon, eval_monomial, one_mul, Finsupp.prod, Finset.attach_eq_univ] using
    (Finset.sum_attach p.support (fun e => coeff e p * ∏ i ∈ e.support, xy z i ^ e i))

private lemma entry (p : Poly) (s : Finset Exp₂) (i j : s) :
    momentMatrix p s i j = ∫ z, eval (xy z) p * mon i.val z * mon j.val z ∂μ := by
  change (∑ e ∈ p.support, coeff e p * momentWeight (e + i.val + j.val)) = _
  rw [← Finset.sum_attach]
  simp_rw [← expansion p, Finset.sum_mul]
  let f (e : p.support) (z : Square) := coeff e.val p * mon e.val z * mon i.val z * mon j.val z
  have h (e : p.support) : Integrable (f e) μ :=
    (((continuous_const.mul (cMon e.val)).mul (cMon i.val)).mul
      (cMon j.val)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum Finset.univ (f := f) (fun e _ => h e)]
  change (∑ e : p.support, coeff e.val p * momentWeight (e.val + i.val + j.val)) = _
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_mon, ← integral_const_mul]
  congr 1
  ext z
  simp only [f, mon_add]
  ring

private lemma quad (p : Poly) (s : Finset Exp₂) (x : s → ℝ) :
    star x ⬝ᵥ (momentMatrix p s).mulVec x =
      ∫ z, eval (xy z) p * (∑ i : s, x i * mon i.val z)^2 ∂μ := by
  simp only [dotProduct, Matrix.mulVec, entry, Pi.star_apply,
    star_trivial, Finset.mul_sum, ← integral_mul_const, ← integral_const_mul]
  have hi (i j : s) : Integrable (fun z : Square =>
      x i * (eval (xy z) p * mon i.val z * mon j.val z * x j)) μ :=
    (continuous_const.mul ((((cEval p).mul (cMon i.val)).mul
      (cMon j.val)).mul continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [← integral_finsetSum Finset.univ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply integral_congr_ae
  filter_upwards with z
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma hermitian (p : Poly) (s : Finset Exp₂) : (momentMatrix p s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial, momentMatrix]
  congr 1
  ext e
  rw [add_right_comm]

private def restrictPoly : Poly →ₐ[ℝ] C(Square, ℝ) where
  toFun p := ⟨_, cEval p⟩
  map_zero' := by ext z; exact map_zero (eval (xy z))
  map_one' := by ext z; exact map_one (eval (xy z))
  map_add' p q := by ext z; exact map_add (eval (xy z)) p q
  map_mul' p q := by ext z; exact map_mul (eval (xy z)) p q
  commutes' r := by ext z; change eval (xy z) (MvPolynomial.C r) = r; simp

private lemma cInt : Continuous (fun f : C(Square, ℝ) => ∫ z, f z ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro f
  apply continuousAt_of_dominated (F := fun h : C(Square, ℝ) => ⇑h)
    (bound := fun _ => ‖f‖ + 1)
  · exact Filter.Eventually.of_forall fun h => h.continuous.aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖f‖ < ‖f‖ + 1 by linarith))] with h hh
    exact Filter.Eventually.of_forall fun z => (h.norm_coe_le_norm z).trans (le_of_lt hh)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun z => (continuous_eval_const z).continuousAt

private lemma dense (f : C(Square, ℝ)) : f ∈ restrictPoly.range.topologicalClosure := by
  apply ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
  intro x y h
  have hn : xy x ≠ xy y := by
    intro e
    exact h (Prod.ext (Subtype.ext (congrFun e 0)) (Subtype.ext (congrFun e 1)))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  let q : C(Square, ℝ) := restrictPoly (X i)
  refine ⟨⇑q, ⟨q, ⟨X i, rfl⟩, rfl⟩, ?_⟩
  change eval (xy x) (X i) ≠ eval (xy y) (X i)
  simpa only [eval_X] using hi

private lemma psd_of_nonneg (p : Poly) (s : Finset Exp₂)
    (h : ∀ z : Square, 0 ≤ eval (xy z) p) : (momentMatrix p s).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hermitian p s, fun v => ?_⟩
  rw [quad]
  exact integral_nonneg fun z => mul_nonneg (h z) (sq_nonneg _)

private lemma allTests (p : Poly) (h : ∀ s : Finset Exp₂, (momentMatrix p s).PosSemidef)
    (f : C(Square, ℝ)) : 0 ≤ ∫ z, eval (xy z) p * (f z)^2 ∂μ := by
  let T := fun q : C(Square, ℝ) => ∫ z, eval (xy z) p * (q z)^2 ∂μ
  have ht : Continuous T :=
    cInt.comp (show Continuous (fun q : C(Square, ℝ) => restrictPoly p * q^2) by fun_prop)
  have hs : IsClosed {q | 0 ≤ T q} := isClosed_le continuous_const ht
  refine closure_minimal (s := Set.range restrictPoly) ?_ hs (dense f)
  rintro _ ⟨q, rfl⟩
  have hp := (h q.support).dotProduct_mulVec_nonneg (fun i => coeff i.val q)
  rw [quad] at hp
  change 0 ≤ ∫ z, eval (xy z) p * (eval (xy z) q)^2 ∂μ
  simpa only [expansion] using hp

private lemma nonneg_of_psd (p : Poly) (h : ∀ s : Finset Exp₂, (momentMatrix p s).PosSemidef)
    (z : Square) : 0 ≤ eval (xy z) p := by
  let G : Square → ℝ := fun w => eval (xy w) p
  have hc : Continuous G := cEval p
  let f : C(Square, ℝ) := ⟨fun w => max (-G w) 0, hc.neg.max continuous_const⟩
  by_contra! hn
  change G z < 0 at hn
  have hf : 0 < f z := lt_max_of_lt_left (neg_pos.mpr hn)
  have hp : 0 < ∫ w, -(G w * (f w)^2) ∂μ := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hc.mul (f.continuous.pow 2)).neg (.of_compactSpace _) _ (x := z)
    · exact neg_ne_zero.mpr (mul_ne_zero hn.ne (pow_ne_zero _ hf.ne'))
    · intro w
      change 0 ≤ -(G w * (max (-G w) 0)^2)
      by_cases hw : G w ≤ 0
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hw (sq_nonneg _))
      · rw [max_eq_right (by linarith : -G w ≤ 0)]
        simp
  rw [integral_neg] at hp
  exact (not_lt_of_ge (allTests p h f)) (neg_pos.mp hp)

private lemma exponent_zero (i j : ℕ) : exponent i j 0 = i := by simp [exponent]

private lemma exponent_one (i j : ℕ) : exponent i j 1 = j := by simp [exponent]

private lemma exponent_eta (e : Exp₂) : exponent (e 0) (e 1) = e := by
  ext i
  fin_cases i
  · exact exponent_zero _ _
  · exact exponent_one _ _

private lemma contained_order (s : Finset Exp₂) : ∃ n, s ⊆ order n := by
  classical
  let n := s.sup fun e => max (e 0) (e 1)
  refine ⟨n, fun e he => ?_⟩
  have hn : max (e 0) (e 1) ≤ n := Finset.le_sup (f := fun e => max (e 0) (e 1)) he
  exact Finset.mem_image.mpr ⟨(⟨e 0, by omega⟩, ⟨e 1, by omega⟩),
    Finset.mem_univ _, exponent_eta e⟩

private lemma all_orders (p : Poly) (h : ∀ n, (momentMatrix p (order n)).PosSemidef) :
    ∀ s : Finset Exp₂, (momentMatrix p s).PosSemidef := by
  intro s
  obtain ⟨n, hn⟩ := contained_order s
  let f : s → order n := fun e => ⟨e.val, hn e.property⟩
  have he : (momentMatrix p (order n)).submatrix f f = momentMatrix p s := by
    ext i j
    rfl
  rw [← he]
  exact (h n).submatrix f

private lemma pull_eval (a b c d x y : ℝ) (p : Poly) :
    eval ![x, y] (affinePullback a b c d p) =
      eval ![a + (b - a) * x, c + (d - c) * y] p := by
  change ((aeval ![x, y]).comp (aeval _)) p = aeval _ p
  have he : (aeval ![x, y]).comp
      (aeval ![C a + C (b - a) * X 0, C c + C (d - c) * X 1]) =
      aeval ![a + (b - a) * x, c + (d - c) * y] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact DFunLike.congr_fun he p

private lemma affine_mem {a b u : ℝ} (h : a ≤ b) (hu : u ∈ Icc (0 : ℝ) 1) :
    a + (b - a) * u ∈ Icc a b := by
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) hu.1)
  · have := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr h)
    linarith

private lemma affine_surj {a b x : ℝ} (hx : x ∈ Icc a b) :
    ∃ u : I, a + (b - a) * u.val = x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hab
  · exact ⟨0, by simpa using le_antisymm hx.1 hx.2⟩
  · refine ⟨⟨(x - a) / (b - a), div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 _)⟩, ?_⟩
    dsimp
    field_simp
    ring

private lemma moment_exact (a b c d : ℝ) (p : Poly) :
    nonnegativeOn a b c d p ↔
      b < a ∨ d < c ∨ ∀ n : ℕ, (momentMatrix (affinePullback a b c d p) (order n)).PosSemidef := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · by_cases hcd : c ≤ d
      · refine Or.inr (Or.inr (fun n => psd_of_nonneg _ _ fun z => ?_))
        unfold xy
        rw [pull_eval]
        exact h _ (affine_mem hab z.1.property) _ (affine_mem hcd z.2.property)
      · exact Or.inr (Or.inl (lt_of_not_ge hcd))
    · exact Or.inl (lt_of_not_ge hab)
  · rintro (hab | hcd | h) x hx y hy
    · exact (hab.not_ge (hx.1.trans hx.2)).elim
    · exact (hcd.not_ge (hy.1.trans hy.2)).elim
    · obtain ⟨u, hu⟩ := affine_surj hx
      obtain ⟨v, hv⟩ := affine_surj hy
      have hp := nonneg_of_psd _ (all_orders _ h) (u, v)
      simpa only [xy, pull_eval, hu, hv] using hp


private def testPoly (s : Finset Exp₂) (v : s → ℝ) : Poly :=
  ∑ i, monomial i.val (v i)

private lemma eval_monomial_xy (z : Square) (e : Exp₂) (r : ℝ) :
    eval (xy z) (monomial e r) = r * mon e z := by
  rw [← eval_mon, eval_monomial, eval_monomial, one_mul]

private lemma testPoly_coeff (s : Finset Exp₂) (v : s → ℝ) (i : s) :
    coeff i.val (testPoly s v) = v i := by
  classical
  rw [testPoly, coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_monomial, if_neg]
    exact fun he => hj (Subtype.ext he)
  · simp

private lemma testPoly_eval (s : Finset Exp₂) (v : s → ℝ) (z : Square) :
    eval (xy z) (testPoly s v) = ∑ i, v i * mon i.val z := by
  simp only [testPoly, map_sum, eval_monomial_xy]

private lemma interior_witness (s : Finset Exp₂) (v : s → ℝ) (hv : v ≠ 0) :
    ∃ z : Square, 0 < z.1.val ∧ eval (xy z) (testPoly s v) ≠ 0 := by
  by_contra! h
  have hp : testPoly s v = 0 := by
    apply MvPolynomial.funext_set (fun _ => Ioo (0 : ℝ) 1)
      (fun _ => Set.Ioo_infinite zero_lt_one)
    intro x hx
    have hx₀ := hx 0 (mem_univ _)
    have hx₁ := hx 1 (mem_univ _)
    let z : Square := (⟨x 0, Ioo_subset_Icc_self hx₀⟩, ⟨x 1, Ioo_subset_Icc_self hx₁⟩)
    have hz : xy z = x := by
      ext i
      fin_cases i <;> rfl
    rw [map_zero, ← hz]
    exact h z hx₀.1
  apply hv
  ext i
  rw [← testPoly_coeff s v i, hp, coeff_zero]
  rfl

private def quadratic (p : Poly) (s : Finset Exp₂) (v : s → ℝ) : ℝ :=
  star v ⬝ᵥ (momentMatrix p s).mulVec v

private lemma integral_quadratic (p : Poly) (s : Finset Exp₂) (v : s → ℝ) :
    quadratic p s v = ∫ z, eval (xy z) p * (eval (xy z) (testPoly s v))^2 ∂μ := by
  simp only [quadratic, quad, testPoly_eval]

private lemma continuous_quadratic (p : Poly) (s : Finset Exp₂) : Continuous (quadratic p s) := by
  unfold quadratic
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
  fun_prop

private lemma quadratic_smul (p : Poly) (s : Finset Exp₂) (r : ℝ) (v : s → ℝ) :
    quadratic p s (r • v) = r ^ 2 * quadratic p s v := by
  simp only [quadratic, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma quadratic_X_pos (s : Finset Exp₂) (v : s → ℝ) (hv : v ≠ 0) :
    0 < quadratic (X 0) s v := by
  obtain ⟨z, hz, hn⟩ := interior_witness s v hv
  rw [integral_quadratic]
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    ((cEval _).mul ((cEval _).pow 2)) (.of_compactSpace _)
    (fun w => mul_nonneg (by simpa only [eval_X, xy, Matrix.cons_val_zero] using w.1.property.1) (sq_nonneg _))
    (x := z) (mul_ne_zero (by simpa only [eval_X, xy, Matrix.cons_val_zero] using hz.ne') (pow_ne_zero _ hn))

private lemma quadratic_one_nonneg (s : Finset Exp₂) (v : s → ℝ) :
    0 ≤ quadratic 1 s v := by
  rw [integral_quadratic]
  exact integral_nonneg fun z => by simpa using sq_nonneg (eval (xy z) (testPoly s v))

private lemma quadratic_shift (s : Finset Exp₂) (v : s → ℝ) (ε : ℝ) :
    quadratic (X 0 - C ε) s v = quadratic (X 0) s v - ε * quadratic 1 s v := by
  simp only [integral_quadratic, map_sub, eval_C, map_one, one_mul, sub_mul]
  rw [integral_sub, integral_const_mul]
  · exact ((cEval (X 0)).mul ((cEval (testPoly s v)).pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact (continuous_const.mul ((cEval (testPoly s v)).pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

private lemma finite_shift (s : Finset Exp₂) :
    ∃ ε : ℝ, 0 < ε ∧ (momentMatrix (X 0 - C ε) s).PosSemidef := by
  let S := Metric.sphere (0 : s → ℝ) 1
  let ratio := fun v => quadratic (X 0) s v / (1 + quadratic 1 s v)
  have hden (v : s → ℝ) : 0 < 1 + quadratic 1 s v :=
    add_pos_of_pos_of_nonneg zero_lt_one (quadratic_one_nonneg s v)
  have hc : Continuous ratio :=
    (continuous_quadratic _ s).div (continuous_const.add (continuous_quadratic _ s))
      (fun v => (hden v).ne')
  have normalize (v : s → ℝ) (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_cases hS : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : s → ℝ) 1).exists_isMinOn hS hc.continuousOn
    have hw' : w ≠ 0 := by
      intro he
      have hw₁ := mem_sphere_zero_iff_norm.mp hw
      simp [he] at hw₁
    have hε : 0 < ratio w := div_pos (quadratic_X_pos s w hw') (hden w)
    refine ⟨ratio w, hε, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hermitian _ _, fun v => ?_⟩⟩
    change 0 ≤ quadratic _ s v
    by_cases hv : v = 0
    · simp [hv, quadratic]
    · let u := ‖v‖⁻¹ • v
      have hle : ratio w ≤ ratio u := hmin (normalize v hv)
      have hle' := (le_div_iff₀ (hden u)).mp hle
      have hu : 0 ≤ quadratic (X 0 - C (ratio w)) s u := by
        rw [quadratic_shift]
        dsimp only [ratio] at hle' ⊢
        exact sub_nonneg.mpr (le_trans (by
          rw [mul_add, mul_one]
          exact le_add_of_nonneg_left hε.le) hle')
      change 0 ≤ quadratic _ s (‖v‖⁻¹ • v) at hu
      rw [quadratic_smul] at hu
      exact nonneg_of_mul_nonneg_right hu (sq_pos_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv)))
  · refine ⟨1, zero_lt_one, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hermitian _ _, fun v => ?_⟩⟩
    have hv : v = 0 := by
      by_contra hn
      exact hS ⟨_, normalize v hn⟩
    simp [hv]

private lemma moment_truncation (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ (momentMatrix (X 0 - C ε) (order n)).PosSemidef ∧
      ¬ nonnegativeOn 0 1 0 1 (X 0 - C ε) := by
  obtain ⟨ε, hε, hpsd⟩ := finite_shift (order n)
  refine ⟨ε, hε, hpsd, fun h => ?_⟩
  have hh := h 0 (by simp) 0 (by simp)
  simp only [map_sub, eval_X, Matrix.cons_val_zero, eval_C, zero_sub, neg_nonneg] at hh
  exact hε.not_ge hh


private lemma eval_exponent (x y : ℝ) (i j : ℕ) (r : ℝ) :
    eval ![x, y] (monomial (exponent i j) r) = r * (x ^ i * y ^ j) := by
  rw [eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
  · rw [Fin.prod_univ_two, exponent_zero, exponent_one]
    rfl
  · simp

private lemma eval_gram {k l : ℕ} (Q : Matrix (Grid k l) (Grid k l) ℝ) (t u : ℝ) :
    eval ![t, u] (gram Q) =
      star (fun i : Grid k l => t ^ i.1.val * u ^ i.2.val) ⬝ᵥ
        Q.mulVec (fun i : Grid k l => t ^ i.1.val * u ^ i.2.val) := by
  simp only [gram, map_sum, eval_exponent, dotProduct, Matrix.mulVec, Pi.star_apply,
    star_trivial, Finset.mul_sum, pow_add]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma eval_cleared {k l : ℕ} (a b c d : ℝ) (A : Grid k l → ℝ) (t u : ℝ) :
    eval ![t, u] (cleared a b c d A) = (1 + t ^ 2) ^ k * (1 + u ^ 2) ^ l *
      eval ![(a + b * t ^ 2) / (1 + t ^ 2), (c + d * u ^ 2) / (1 + u ^ 2)] (input A) := by
  simp only [cleared, input, map_sum, map_mul, map_add, map_pow, map_one, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, eval_exponent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk : k = i.1.val + (k - i.1.val) := by have := i.1.isLt; omega
  have hl : l = i.2.val + (l - i.2.val) := by have := i.2.isLt; omega
  conv_rhs =>
    rw [show (1 + t ^ 2) ^ k = (1 + t ^ 2) ^ i.1.val * (1 + t ^ 2) ^ (k - i.1.val) by
      rw [← pow_add, ← hk]]
    rw [show (1 + u ^ 2) ^ l = (1 + u ^ 2) ^ i.2.val * (1 + u ^ 2) ^ (l - i.2.val) by
      rw [← pow_add, ← hl]]
  simp only [div_pow]
  have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hu : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp

private lemma fraction_surj {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ t : ℝ, t ^ 2 / (1 + t ^ 2) = x := by
  have hx' : 0 < 1 - x := sub_pos.mpr hx.2
  refine ⟨Real.sqrt (x / (1 - x)), ?_⟩
  rw [Real.sq_sqrt (div_nonneg hx.1 hx'.le)]
  have h : 1 + x / (1 - x) = 1 / (1 - x) := by field_simp; ring
  rw [h]
  field_simp

private lemma gram_sufficient (a b c d : ℝ) (k l : ℕ) (A : Grid k l → ℝ)
    (h : ∃ Q : Matrix (Grid k l) (Grid k l) ℝ, Q.PosSemidef ∧ gram Q = cleared a b c d A) :
    nonnegativeOn a b c d (input A) := by
  obtain ⟨Q, hQ, he⟩ := h
  let p := affinePullback a b c d (input A)
  let F := fun z : ℝ × ℝ => eval ![z.1, z.2] p
  have hF : Continuous F := by
    exact (MvPolynomial.continuous_eval p).comp (by fun_prop)
  have hclosed : IsClosed {z | 0 ≤ F z} := isClosed_le continuous_const hF
  have hsub : Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ⊆ {z | 0 ≤ F z} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change x ∈ Ico (0 : ℝ) 1 at hx
    change y ∈ Ico (0 : ℝ) 1 at hy
    obtain ⟨t, ht⟩ := fraction_surj hx
    obtain ⟨u, hu⟩ := fraction_surj hy
    have hnon : 0 ≤ eval ![t, u] (gram Q) := by
      rw [eval_gram]
      exact hQ.dotProduct_mulVec_nonneg _
    rw [he, eval_cleared] at hnon
    have hpos : 0 < (1 + t ^ 2) ^ k * (1 + u ^ 2) ^ l := by positivity
    change 0 ≤ eval ![x, y] (affinePullback a b c d (input A))
    rw [pull_eval]
    have hx' : (a + b * t ^ 2) / (1 + t ^ 2) = a + (b - a) * x := by
      rw [← ht]
      have ht' : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hy' : (c + d * u ^ 2) / (1 + u ^ 2) = c + (d - c) * y := by
      rw [← hu]
      have hu' : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [← hx', ← hy']
    exact nonneg_of_mul_nonneg_right hnon hpos
  have hall := closure_minimal hsub hclosed
  rw [closure_prod_eq, closure_Ico zero_ne_one] at hall
  intro x hx y hy
  obtain ⟨u, hu⟩ := affine_surj hx
  obtain ⟨v, hv⟩ := affine_surj hy
  have hval : 0 ≤ F (u.val, v.val) := hall ⟨u.property, v.property⟩
  simpa only [F, p, pull_eval, hu, hv] using hval

private lemma counterexample_eval (x y : ℝ) :
    eval ![x, y] (input counterexample) =
      x^2 * y * (1-y) + x * (1-x) * y^2 + (1-x)^2 * (1-y)^2 -
        3 * (x * (1-x) * y * (1-y)) := by
  norm_num [input, eval_exponent, counterexample, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

private lemma amgm_cube {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : a * b * c = d ^ 3) : 0 ≤ a + b + c - 3 * d := by
  have hm := Real.geom_mean_le_arith_mean3_weighted
    (show 0 ≤ (1 / 3 : ℝ) by norm_num) (show 0 ≤ (1 / 3 : ℝ) by norm_num)
    (show 0 ≤ (1 / 3 : ℝ) by norm_num) ha hb hc (by norm_num)
  rw [← Real.mul_rpow ha hb, ← Real.mul_rpow (mul_nonneg ha hb) hc, h,
    ← Real.rpow_natCast, ← Real.rpow_mul hd] at hm
  norm_num at hm
  linarith

private lemma counterexample_nonneg : nonnegativeOn 0 1 0 1 (input counterexample) := by
  intro x hx y hy
  rw [counterexample_eval]
  have hx₀ := hx.1
  have hx₁ := sub_nonneg.mpr hx.2
  have hy₀ := hy.1
  have hy₁ := sub_nonneg.mpr hy.2
  exact amgm_cube (by positivity) (by positivity) (by positivity) (by positivity) (by ring)

private lemma counterexample_cleared : cleared 0 1 0 1 counterexample =
    1 + monomial (exponent 4 2) 1 + monomial (exponent 2 4) 1 -
      monomial (exponent 2 2) 3 := by
  have hm (i j : ℕ) : monomial (exponent i j) (1 : ℝ) = (X 0 : Poly) ^ i * X 1 ^ j := by
    rw [exponent, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, mul_one]
  have h3 : monomial (exponent 2 2) (3 : ℝ) = 3 * ((X 0 : Poly) ^ 2 * X 1 ^ 2) := by
    rw [show (3 : ℝ) = 3 * 1 by norm_num, ← C_mul_monomial, hm]
    rw [map_ofNat (C : ℝ →+* Poly) 3]
  rw [hm, hm, h3]
  norm_num [cleared, counterexample, Fintype.sum_prod_type, Fin.sum_univ_succ, map_ofNat]
  ring

private lemma exponent_eq {i j k l : ℕ} :
    exponent i j = exponent k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨by simpa only [exponent_zero] using DFunLike.congr_fun h 0,
      by simpa only [exponent_one] using DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma coeff_gram {k l : ℕ} (Q : Matrix (Grid k l) (Grid k l) ℝ) (i j : ℕ) :
    coeff (exponent i j) (gram Q) =
      ∑ e, ∑ f, if e.1.val + f.1.val = i ∧ e.2.val + f.2.val = j then Q e f else 0 := by
  simp only [gram, coeff_sum, coeff_monomial, exponent_eq]

private lemma zero_row {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (i j : ι) (hi : Q i i = 0) : Q i j = 0 := by
  let f : Fin 2 → ι := ![i, j]
  have hd := (hQ.submatrix f).det_nonneg
  have hj : Q j i = Q i j := by
    simpa only [star_trivial] using hQ.isHermitian.apply i j
  change 0 ≤ (Q.submatrix f f).det at hd
  rw [Matrix.det_fin_two] at hd
  change 0 ≤ Q i i * Q j j - Q i j * Q j i at hd
  rw [hi, hj] at hd
  nlinarith

private lemma counterexample_no_gram :
    ¬ (∃ Q : Matrix (Grid 2 2) (Grid 2 2) ℝ, Q.PosSemidef ∧
      gram Q = cleared 0 1 0 1 counterexample) := by
  rintro ⟨Q, hQ, he⟩
  rw [counterexample_cleared] at he
  have matchCoeff (i j : ℕ) :=
    congrArg (coeff (exponent i j)) he
  have h20 := matchCoeff 4 0
  have h02 := matchCoeff 0 4
  have h22 := matchCoeff 4 4
  have h10 := matchCoeff 2 0
  have h01 := matchCoeff 0 2
  have h11 := matchCoeff 2 2
  have coeffOne (i j : ℕ) : coeff (exponent i j) (1 : Poly) = if 0 = i ∧ 0 = j then 1 else 0 := by
    rw [coeff_one, ← show exponent 0 0 = 0 by simp [exponent]]
    simp only [exponent_eq]
  norm_num [coeff_gram, coeff_monomial, coeffOne, exponent_eq, Fintype.sum_prod_type,
    Fin.sum_univ_succ] at h20 h02 h22 h10 h01 h11
  have r20 := fun j => zero_row hQ (2, 0) j h20
  have r02 := fun j => zero_row hQ (0, 2) j h02
  have r22 := fun j => zero_row hQ (2, 2) j h22
  have symm (i j : Grid 2 2) : Q i j = Q j i := by
    simpa only [star_trivial] using hQ.isHermitian.apply j i
  have c20 := fun j => (symm j (2, 0)).trans (r20 j)
  have c02 := fun j => (symm j (0, 2)).trans (r02 j)
  have c22 := fun j => (symm j (2, 2)).trans (r22 j)
  simp only [r20, r02, r22, c20, c02, c22, zero_add, add_zero] at h10 h01 h11
  have r10 := fun j => zero_row hQ (1, 0) j h10
  have r01 := fun j => zero_row hQ (0, 1) j h01
  have c10 := fun j => (symm j (1, 0)).trans (r10 j)
  have c01 := fun j => (symm j (0, 1)).trans (r01 j)
  simp only [r10, r01, c10, c01, zero_add, add_zero] at h11
  have hn : 0 ≤ Q (1, 1) (1, 1) := hQ.diag_nonneg
  linarith

end

theorem solutionProof : type_of% @OMA.S_mo_376481_c3.main :=
  ⟨moment_exact, moment_truncation, gram_sufficient, counterexample_nonneg, counterexample_no_gram⟩

end OMA.P_mo_376481_c3

theorem OMA.solution : type_of% @OMA.S_mo_376481_c3.main :=
  OMA.P_mo_376481_c3.solutionProof
