import OMAStatements.S_mo_348254_c2

open OMA.S_mo_348254_c2
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology ENNReal

private theorem modes (n : ℕ) (hn : 0 < n) :
    mode n 0 = 0 ∧ mode n π = 0 ∧
    (∀ x : ℝ, -deriv (deriv (mode n)) x = (n : ℝ)^2 * mode n x) ∧
    ((∫ x in (0 : ℝ)..π, mode n x) ≠ 0 ↔ Odd n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hd (x : ℝ) : HasDerivAt (mode n) (cos (n * x) * n) x := by
    change HasDerivAt (fun t : ℝ => sin (n * t)) _ x
    simpa using (((hasDerivAt_id x).const_mul (n : ℝ)).sin)
  have hd' (x : ℝ) : HasDerivAt (fun t : ℝ => cos (n * t) * n)
      (-sin (n * x) * n * n) x := by
    simpa using ((((hasDerivAt_id x).const_mul (n : ℝ)).cos).mul_const (n : ℝ))
  refine ⟨by simp [mode], by simp [mode, Real.sin_nat_mul_pi], ?_, ?_⟩
  · intro x
    have he : deriv (mode n) = fun t : ℝ => cos (n * t) * n :=
      funext fun t => (hd t).deriv
    rw [he, (hd' x).deriv]
    unfold mode
    ring
  · have hF (x : ℝ) : HasDerivAt (fun t : ℝ => -cos (n * t) / n) (mode n x) x := by
      have h := ((((hasDerivAt_id x).const_mul (n : ℝ)).cos).neg.div_const (n : ℝ))
      simpa [mode, hn'] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (Continuous.intervalIntegrable (by unfold mode; fun_prop) _ _)]
    simp [Real.cos_nat_mul_pi]
    constructor
    · intro h
      rcases Nat.even_or_odd n with he | ho
      · exact False.elim (h (by rw [he.neg_one_pow]; ring))
      · exact ho
    · intro h
      rw [h.neg_one_pow]
      intro hz
      field_simp at hz
      linarith

private theorem criterion : rangeCriterion := by
  intro E B _ _ _ _ _ e c lam hlam H T hT u
  let S := (Submodule.span ℝ (e '' {i | ⟪e i, c⟫ ≠ 0})).topologicalClosure
  have hzero (z : E) (hz : z ∈ S) (i : ℕ) (hi : ⟪e i, c⟫ = 0) :
      ⟪e i, z⟫ = 0 := by
    have hc : IsClosed {v : E | ⟪e i, v⟫ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    apply closure_minimal ?_ hc hz
    change (Submodule.span ℝ (e '' {j | ⟪e j, c⟫ ≠ 0}) : Set E) ⊆ _
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, hj, rfl⟩ := hw
      exact e.orthonormal.inner_eq_zero (by rintro rfl; exact hj hi)
    | zero => simp
    | add x y hx hy ihx ihy =>
      change ⟪e i, x + y⟫ = 0
      rw [inner_add_right, ihx, ihy, add_zero]
    | smul a x hx ih =>
      change ⟪e i, a • x⟫ = 0
      rw [inner_smul_right, ih, mul_zero]
  constructor
  · rintro ⟨v, hv, hTv⟩
    have hs := (hT ((u : E) - v)).mp ⟨u - v, rfl, by simpa [hTv]⟩
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
    · by_cases hi : ⟪e i, c⟫ = 0
      · simpa only [hi, if_true] using mul_nonneg (hlam i).le (sq_nonneg ⟪e i, (u : E)⟫)
      · simp [hi]
    · by_cases hi : ⟪e i, c⟫ = 0
      · simp [hi, inner_sub_right, hzero _ hv i hi]
      · simp [hi, le_of_lt (hlam i), mul_nonneg, sq_nonneg]
  · intro hu
    let v : S := S.orthogonalProjectionOnto (u : E)
    have hv (i : ℕ) (hi : ⟪e i, c⟫ ≠ 0) : ⟪e i, (u : E) - v⟫ = 0 := by
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (show e i ∈ e '' {j | ⟪e j, c⟫ ≠ 0} from ⟨i, hi, rfl⟩)))
        (S.sub_starProjection_mem_orthogonal (u : E))
    have hs : Summable (fun i => lam i * ⟪e i, (u : E) - v⟫ ^ 2) := by
      convert hu using 1
      ext i
      by_cases hi : ⟪e i, c⟫ = 0
      · simp [hi, inner_sub_right, hzero _ v.property i hi]
      · simp [hi, hv i hi]
    obtain ⟨w, hw, hTw⟩ := (hT _).mpr hs
    refine ⟨u - w, ?_, by simp [hTw]⟩
    change (u : E) - (w : E) ∈ S
    rw [hw, sub_sub_cancel]
    exact v.property

private theorem reflection : MeasurePreserving (fun x : ℝ => π - x) μ μ := by
  have h := (volume : Measure ℝ).measurePreserving_sub_left π
  have hp : (fun x : ℝ => π - x) ⁻¹' Icc 0 π = Icc 0 π := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  simpa only [hp] using h.restrict_preimage (measurableSet_Icc (a := (0 : ℝ)) (b := π))

private theorem mode_reflect (n : ℕ) (hn : Odd n) (x : ℝ) :
    mode n (π - x) = mode n x := by
  unfold mode
  rw [mul_sub, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi, hn.neg_one_pow]
  ring

private theorem trace_eq {f : ℝ → ℝ} (hf : H1 f) {v : Lp ℝ 2 μ}
    (hv : v ∈ X) (he : v =ᵐ[μ] f) : f 0 = f π := by
  let R := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ reflection
  have hfix : R v = v := by
    apply closure_minimal ?_ (isClosed_eq R.continuous continuous_id) hv
    intro w hw
    change R w = w
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨n, hn, hi, rfl⟩ := hw
      have ho := ((modes n hn).2.2.2).mp hi
      apply Lp.ext
      have hnLp : modeL2 n =ᵐ[μ] mode n := MemLp.coeFn_toLp _
      filter_upwards [Lp.coeFn_compMeasurePreserving (modeL2 n) reflection,
        reflection.quasiMeasurePreserving.ae_eq_comp hnLp, hnLp] with x h1 h2 h3
      exact h1.trans (h2.trans ((mode_reflect n ho x).trans h3.symm))
    | zero => simp
    | add x y hx hy ihx ihy => simp [map_add, ihx, ihy]
    | smul a x hx ih => simp [map_smul, ih]
  have h' : (fun x => f (π - x)) =ᵐ[μ] f := by
    filter_upwards [Lp.coeFn_compMeasurePreserving v reflection,
      reflection.quasiMeasurePreserving.ae_eq_comp he, he] with x h1 h2 h3
    exact h2.symm.trans (h1.symm.trans ((congrArg (fun w : Lp ℝ 2 μ => w x) hfix).trans h3))
  have hc : ContinuousOn f (Icc 0 π) := by
    simpa [uIcc_of_le pi_pos.le] using hf.1.continuousOn
  have hc' : ContinuousOn (fun x => f (π - x)) (Icc 0 π) :=
    hc.comp (by fun_prop) (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hh := Measure.eqOn_of_ae_eq h' hc' hc (by rw [interior_Icc, closure_Ioo pi_pos.ne])
  simpa using (hh (left_mem_Icc.mpr pi_pos.le)).symm

private def V : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ v ∈ X, v =ᵐ[μ] f}
  zero_mem' := ⟨0, X.zero_mem, Lp.coeFn_zero ℝ 2 μ⟩
  add_mem' := by
    rintro f g ⟨v, hv, he⟩ ⟨w, hw, hf⟩
    exact ⟨v + w, X.add_mem hv hw, (Lp.coeFn_add _ _).trans (he.add hf)⟩
  smul_mem' := by
    rintro a f ⟨v, hv, he⟩
    exact ⟨a • v, X.smul_mem a hv, (Lp.coeFn_smul _ _).trans (he.const_smul a)⟩

private theorem cos_powers (j k : ℕ) :
    (fun x : ℝ => cos (2*x)^j * mode (2*k+1) x) ∈ V := by
  induction j generalizing k with
  | zero =>
    have ho : Odd (2*k+1) := ⟨k, by omega⟩
    have hn : 0 < 2*k+1 := by omega
    simpa using (show mode (2*k+1) ∈ V from
      ⟨modeL2 _, Submodule.le_topologicalClosure _
        (Submodule.subset_span (show modeL2 (2*k+1) ∈ _ from
          ⟨_, hn, ((modes _ hn).2.2.2).mpr ho, rfl⟩)), MemLp.coeFn_toLp _⟩)
  | succ j ih =>
    cases k with
    | zero =>
      convert V.smul_mem (1/2 : ℝ) (V.sub_mem (ih 1) (ih 0)) using 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mode, Nat.cast_ofNat,
        Nat.cast_one, Nat.mul_zero, zero_add, one_mul]
      norm_num
      have h : sin (x - 2*x) = -sin x := by rw [show x - 2*x = -x by ring, sin_neg]
      rw [sin_sub] at h
      rw [show (3 : ℝ)*x = x+2*x by ring, sin_add, pow_succ]
      linear_combination cos (2*x)^j / 2 * h
    | succ k =>
      convert V.smul_mem (1/2 : ℝ) (V.add_mem (ih (k+2)) (ih k)) using 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mode, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_succ, pow_succ]
      rw [show (2 * ((k : ℝ) + 1 + 1) + 1) * x = (2 * (k + 1) + 1) * x + 2*x by ring,
        show (2 * (k : ℝ) + 1) * x = (2 * (k + 1) + 1) * x - 2*x by ring,
        sin_add, sin_sub]
      ring

open Polynomial in
private theorem poly_mem (p : Polynomial ℝ) :
    (fun x : ℝ => sin x * p.eval (cos (2*x))) ∈ V := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert V.add_mem hp hq using 1
    ext x
    simp [mul_add]
  | monomial n a =>
    convert V.smul_mem a (cos_powers n 0) using 1
    ext x
    simp [mode]
    ring

private noncomputable def polys : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => Polynomial.C (1/2) *
      (3 * polys n - Polynomial.C (1/2) * (1 - Polynomial.X) * polys n ^ 3)

private noncomputable def q (n : ℕ) (x : ℝ) := sin x * (polys n).eval (cos (2*x))

private theorem q_rec (n : ℕ) (x : ℝ) :
    q (n+1) x = q n x + q n x * (1 - q n x ^ 2) / 2 := by
  simp [q, polys, cos_two_mul]
  linear_combination
    ((polys n).eval (2 * cos x ^ 2 - 1))^3 * sin x / 2 * (sin_sq_add_cos_sq x)

private theorem q_bounds (x : ℝ) (hx : x ∈ Ioo 0 π) (n : ℕ) :
    sin x ≤ q n x ∧ q n x ≤ 1 := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  induction n with
  | zero => simpa [q, polys] using sin_le_one x
  | succ n ih =>
    rw [q_rec]
    have h0 := hs.le.trans ih.1
    have h1 : 0 ≤ 1 - q n x ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ih.2) (show 0 ≤ 1 + q n x by positivity)]
    constructor
    · exact ih.1.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg h0 h1) (by norm_num)))
    · nlinarith [mul_nonneg (sub_nonneg.mpr ih.2) (mul_nonneg (sub_nonneg.mpr ih.2) (show 0 ≤ q n x + 2 by positivity))]

private theorem q_limit (x : ℝ) (hx : x ∈ Ioo 0 π) :
    Tendsto (fun n => q n x) atTop (𝓝 1) := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  let r := 1 - sin x / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith [sin_le_one x]
  have hr' : r < 1 := by dsimp [r]; linarith
  have hbound (n : ℕ) : 1 - q n x ≤ r ^ n := by
    induction n with
    | zero => simp [q, polys, hs.le]
    | succ n ih =>
      obtain ⟨hlo, hhi⟩ := q_bounds x hx n
      have hq := hs.le.trans hlo
      rw [q_rec, pow_succ]
      calc
        _ = (1 - q n x) * (1 - q n x * (1 + q n x) / 2) := by ring
        _ ≤ (1 - q n x) * r := by
          apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hhi)
          dsimp [r]
          nlinarith [sq_nonneg (q n x)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hr
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr') (fun n => sub_nonneg.mpr (q_bounds x hx n).2) hbound
  have ht' := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub ht
  simpa only [sub_zero, sub_sub_cancel] using ht' 

private theorem one_mem : (fun _ : ℝ => (1 : ℝ)) ∈ V := by
  have he : ∀ᵐ x ∂μ, x ∈ Ioo 0 π := by
    change ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc 0 π), x ∈ Ioo 0 π
    rw [← restrict_Ioo_eq_restrict_Icc (μ := (volume : Measure ℝ))]
    exact ae_restrict_mem measurableSet_Ioo
  have hc (n : ℕ) : Continuous (q n) := by unfold q; fun_prop
  have hp (n : ℕ) : MemLp (q n) 2 μ := by
    refine MemLp.of_bound (hc n).aestronglyMeasurable 1 ?_
    filter_upwards [he] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ((sin_pos_of_pos_of_lt_pi hx.1 hx.2).le.trans (q_bounds x hx n).1)]
    exact (q_bounds x hx n).2
  let h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const _
  refine ⟨h1.toLp _, ?_, h1.coeFn_toLp⟩
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b := atTop) (f := fun n => (hp n).toLp (q n))
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' q hp _ h1).mpr
    have h (n : ℕ) : eLpNorm (q n - fun _ => 1) 2 μ =
        (∫⁻ x, ‖q n x - 1‖ₑ ^ 2 ∂μ) ^ (1/2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      norm_num [ENNReal.rpow_natCast]
    simp_rw [h]
    have hd : Tendsto (fun n => ∫⁻ x, ‖q n x - 1‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
      have hd' := tendsto_lintegral_of_dominated_convergence (μ := μ)
        (F := fun n x => ‖q n x - 1‖ₑ ^ 2) (f := fun _ => 0) (fun _ => 1)
      simp only [lintegral_zero] at hd'
      refine hd' (fun n => ((ENNReal.continuous_pow 2).comp (continuous_enorm.comp ((hc n).sub continuous_const))).measurable)
        (fun n => ?_) (by simp) ?_
      · filter_upwards [he] with x hx
        have hb := q_bounds x hx n
        have hh : ‖q n x - 1‖ₑ ≤ 1 := by
          rw [← enorm_one (G := ℝ), enorm_le_iff_norm_le, norm_one]
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [sin_pos_of_pos_of_lt_pi hx.1 hx.2]
        simpa using pow_le_pow_left' hh 2
      · filter_upwards [he] with x hx
        have hq : Tendsto (fun n => q n x - 1) atTop (𝓝 (0 : ℝ)) := by
          simpa only [sub_self] using (q_limit x hx).sub (tendsto_const_nhds (x := (1 : ℝ)))
        simpa [Function.comp_def] using
          ((ENNReal.continuous_pow 2).tendsto ‖(0 : ℝ)‖ₑ).comp ((continuous_enorm.tendsto (0 : ℝ)).comp hq)
    simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hd
  · apply Eventually.of_forall
    intro n
    obtain ⟨v, hv, heq⟩ := poly_mem (polys n)
    rwa [Lp.ext ((hp n).coeFn_toLp.trans heq.symm)]

theorem OMA.solution : type_of% @OMA.S_mo_348254_c2.main := by
  refine ⟨modes, ?_, ?_, criterion⟩
  · ext p
    constructor
    · rintro ⟨f, hf, ⟨v, hv, he⟩, rfl⟩
      change f 0 = f π
      exact trace_eq hf hv he
    · rcases p with ⟨a, b⟩
      intro hp
      change a = b at hp
      subst b
      refine ⟨fun _ => a, ⟨(show ContDiffOn ℝ 1 (fun _ : ℝ => a) _ by fun_prop).absolutelyContinuousOnInterval,
        memLp_const _, by simpa using (memLp_const (μ := μ) (p := 2) (0 : ℝ))⟩,
        ?_, rfl⟩
      change (fun _ : ℝ => a) ∈ V
      simpa only [Pi.smul_def, smul_eq_mul, mul_one] using V.smul_mem a one_mem
  · intro h
    have h01 : ((0, 1) : ℝ × ℝ) ∈ traceRange := by rw [h]; trivial
    obtain ⟨f, hf, ⟨v, hv, he⟩, hp⟩ := h01
    exact zero_ne_one ((congrArg Prod.fst hp).symm.trans ((trace_eq hf hv he).trans (congrArg Prod.snd hp)))
