import OMAStatements.S_arxiv_2303_13398_c2

open OMA.S_arxiv_2303_13398_c2

namespace OMA.P_arxiv_2303_13398_c2

open Complex MeasureTheory

/-! ### The first part -/

theorem zp {G : Type} [Group G] (x : G) : zpowersHom G x (Multiplicative.ofAdd 1) = x := by
  simp

theorem eig (m l : ℂ) (hm : m ≠ 0) (hl : l ≠ 0) :
    (MvPolynomial.aeval ![m, l] unknotAPolynomial = 0 ↔
        IsEigenvaluePair (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ) m l) := by
  have h0 : MvPolynomial.aeval ![m, l] unknotAPolynomial = l - 1 := by
    simp [unknotAPolynomial]
  rw [h0]
  constructor
  · intro h
    have hl1 : l = 1 := by linear_combination h
    subst hl1
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
        (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) = !![m, 0; 0, m⁻¹] := by
      let X : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨!![m, 0; 0, m⁻¹], by simp [Matrix.det_fin_two, hm]⟩
      exact ⟨zpowersHom _ X, congrArg Subtype.val (zp X)⟩
    refine ⟨hm, hl, ρ, ![1, 0], ?_, ?_, ?_⟩
    · intro h
      simpa using congrFun h 0
    · rw [hρ]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp
  · rintro ⟨-, -, ρ, v, hv, -, h2⟩
    rw [map_one] at h2
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have h3 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul] at h3
    have h4 : (l - 1) * v i = 0 := by linear_combination -h3
    exact (mul_eq_zero.mp h4).resolve_right hi

/-! ### Sections -/

theorem shift_frame (τ : ℂ) (r : ℕ) (a b p q : ℝ) :
    exp (-((2 * r + 1 : ℂ) / 4) * I * (4 * Real.pi * (a * q - b * p))) * frame τ r (p + a) (q + b) =
      exp (Real.pi * I * (2 * r + 1) * (2 * b * (p + τ * q) + a * b + b ^ 2 * τ)) * frame τ r p q := by
  unfold frame
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem shift_apply (τ : ℂ) (r : ℕ) (a b : ℝ) (Φ : ℝ → ℝ → ℂ) (g : ℂ → ℂ)
    (h : ∀ p q : ℝ, Φ p q = g (p + τ * q) * frame τ r p q) (p q : ℝ) :
    latticeShift r a b Φ p q = g ((p + τ * q) + a + b * τ) *
      exp (Real.pi * I * (2 * r + 1) * (2 * b * (p + τ * q) + a * b + b ^ 2 * τ)) * frame τ r p q := by
  rw [mul_assoc, ← shift_frame]
  unfold latticeShift
  rw [h]
  have : ((p + a : ℝ) : ℂ) + τ * ((q + b : ℝ) : ℂ) = (p + τ * q) + a + b * τ := by push_cast; ring
  rw [this]
  ring

theorem frame_ne (τ : ℂ) (r : ℕ) (p q : ℝ) : frame τ r p q ≠ 0 := Complex.exp_ne_zero _

theorem coords {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (((z.re - τ.re * (z.im / τ.im) : ℝ)) : ℂ) + τ * ((z.im / τ.im : ℝ) : ℂ) = z := by
  apply Complex.ext
  · simp
  · simp
    field_simp

theorem mem_iff {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) (Φ : ℝ → ℝ → ℂ) :
    Φ ∈ sections τ r ↔ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ p q : ℝ, Φ p q = g (p + τ * q) * frame τ r p q) ∧ (∀ z, g (z + 1) = g z) ∧
      ∀ z, g (z + τ) * exp (Real.pi * I * (2 * r + 1) * (2 * z + τ)) = g z := by
  constructor
  · rintro ⟨⟨g, hg, h1⟩, h2, h3⟩
    refine ⟨g, hg, h1, fun z => ?_, fun z => ?_⟩
    · have h := congrFun (congrFun h2 (z.re - τ.re * (z.im / τ.im))) (z.im / τ.im)
      rw [shift_apply τ r 1 0 Φ g h1, h1, coords hτ] at h
      have := mul_right_cancel₀ (frame_ne _ _ _ _) h
      simpa using this
    · have h := congrFun (congrFun h3 (z.re - τ.re * (z.im / τ.im))) (z.im / τ.im)
      rw [shift_apply τ r 0 1 Φ g h1, h1, coords hτ] at h
      have := mul_right_cancel₀ (frame_ne _ _ _ _) h
      simpa using this
  · rintro ⟨g, hg, h1, h2, h3⟩
    refine ⟨⟨g, hg, h1⟩, ?_, ?_⟩
    · funext p q
      rw [shift_apply τ r 1 0 Φ g h1, h1]
      congr 1
      simpa using h2 (p + τ * q)
    · funext p q
      rw [shift_apply τ r 0 1 Φ g h1, h1]
      congr 1
      simpa using h3 (p + τ * q)

theorem frame_cont (τ : ℂ) (r : ℕ) : Continuous (fun x : ℝ × ℝ => frame τ r x.1 x.2) := by
  unfold frame
  fun_prop

theorem sec_cont {τ : ℂ} {r : ℕ} {Φ : ℝ → ℝ → ℂ} (h : Φ ∈ sections τ r) :
    Continuous (fun x : ℝ × ℝ => Φ x.1 x.2) := by
  obtain ⟨⟨g, hg, h1⟩, -, -⟩ := h
  simp_rw [h1]
  have := hg.continuous
  exact (this.comp (by fun_prop)).mul (frame_cont τ r)

/-! ### Fourier coefficients -/

theorem translate (h : ℂ → ℂ) (hd : Differentiable ℂ h) (hp : ∀ z, h (z + 1) = h z) (w : ℂ) :
    ∫ x in (0 : ℝ)..1, h (x + w) = ∫ x in (0 : ℝ)..1, h x := by
  have h1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h 0 (1 + w.im * I)
    hd.differentiableOn
  have e1 : ∀ y : ℝ, h (1 + y * I) = h (y * I) := fun y => by rw [add_comm, hp]
  simp [e1] at h1
  have h2 : Function.Periodic (fun x : ℝ => h (x + w.im * I)) 1 := by
    intro x
    have : ((x + 1 : ℝ) : ℂ) + w.im * I = (x + w.im * I) + 1 := by push_cast; ring
    simp only [this, hp]
  have h3 := h2.intervalIntegral_add_eq w.re 0
  have h4 : ∫ x in (0 : ℝ)..1, h (x + w) = ∫ x in (0 : ℝ)..1, (fun x : ℝ => h (x + w.im * I)) (x + w.re) := by
    congr 1
    funext x
    congr 1
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast
    ring
  rw [h4, intervalIntegral.integral_comp_add_right (fun x : ℝ => h (x + w.im * I)) w.re]
  rw [zero_add, add_comm 1 w.re, h3, zero_add]
  linear_combination -h1

theorem fourier_zero (k : ℝ → ℂ) (hc : Continuous k) (hp : Function.Periodic k 1)
    (h : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, k x * exp (-(2 * Real.pi * I * n * x)) = 0) (x : ℝ) : k x = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let f : C(AddCircle (1 : ℝ), ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hc⟩
  have hf : ∀ x : ℝ, f (x : AddCircle (1 : ℝ)) = k x := fun x => rfl
  have h0 : fourierCoeff f = 0 := by
    funext n
    rw [fourierCoeff_eq_intervalIntegral f n 0]
    simp only [hf, zero_add, Pi.zero_apply]
    rw [← h n]
    simp only [div_one, one_smul]
    congr 1
    funext y
    rw [fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have h1 := has_pointwise_sum_fourier_series_of_summable (f := f) (by rw [h0]; exact summable_zero)
    (x : AddCircle (1 : ℝ))
  rw [h0, hf] at h1
  simp only [Pi.zero_apply, zero_smul] at h1
  exact h1.unique hasSum_zero

/-- Fourier coefficient. -/
noncomputable def co (g : ℂ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, g x * exp (-(2 * Real.pi * I * n * x))

theorem co_shift (g : ℂ → ℂ) (hd : Differentiable ℂ g) (hp : ∀ z, g (z + 1) = g z) (n : ℤ) (w : ℂ) :
    ∫ x in (0 : ℝ)..1, g (x + w) * exp (-(2 * Real.pi * I * n * x)) =
      exp (2 * Real.pi * I * n * w) * co g n := by
  have h := translate (fun z => g z * exp (-(2 * Real.pi * I * n * z)))
    (hd.mul (by fun_prop)) (fun z => by
      simp only [hp]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-n, by push_cast; ring⟩) w
  unfold co
  rw [← h, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

theorem co_rec {τ : ℂ} {r : ℕ} (g : ℂ → ℂ) (hd : Differentiable ℂ g) (hp : ∀ z, g (z + 1) = g z)
    (hq : ∀ z, g (z + τ) * exp (Real.pi * I * (2 * r + 1) * (2 * z + τ)) = g z) (n : ℤ) :
    co g (n + (2 * r + 1)) = 0 ↔ co g n = 0 := by
  have h := co_shift g hd hp n τ
  have h2 : ∫ x in (0 : ℝ)..1, g (x + τ) * exp (-(2 * Real.pi * I * n * x)) =
      exp (-(Real.pi * I * (2 * r + 1) * τ)) * co g (n + (2 * r + 1)) := by
    unfold co
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    have e : exp (-(2 * Real.pi * I * n * x)) = exp (Real.pi * I * (2 * r + 1) * (2 * x + τ)) *
        exp (-(Real.pi * I * (2 * r + 1) * τ)) *
        exp (-(2 * Real.pi * I * ((n + (2 * r + 1) : ℤ) : ℂ) * x)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hq x, e]
    ring
  rw [h2] at h
  constructor
  · intro h3
    rw [h3, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.exp_ne_zero _)
  · intro h3
    rw [h3, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)

theorem co_all {τ : ℂ} {r : ℕ} (g : ℂ → ℂ) (hd : Differentiable ℂ g) (hp : ∀ z, g (z + 1) = g z)
    (hq : ∀ z, g (z + τ) * exp (Real.pi * I * (2 * r + 1) * (2 * z + τ)) = g z)
    (h : ∀ i : Fin (2 * r + 1), co g ((i : ℕ) : ℤ) = 0) (z : ℂ) : g z = 0 := by
  have key : ∀ (j k : ℤ), co g (j + k * (2 * r + 1)) = 0 ↔ co g j = 0 := by
    intro j k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [← ih, ← co_rec g hd hp hq (j + i * (2 * r + 1))]
      ring_nf
    | pred i ih =>
      rw [← ih, ← co_rec g hd hp hq (j + (-i - 1) * (2 * r + 1))]
      ring_nf
  have all : ∀ n : ℤ, co g n = 0 := by
    intro n
    have hN : (0 : ℤ) < 2 * r + 1 := by positivity
    have h1 := Int.emod_nonneg n hN.ne'
    have h2 := Int.emod_lt_of_pos n hN
    have h3 := h ⟨(n % (2 * r + 1)).toNat, by omega⟩
    simp only [Int.toNat_of_nonneg h1] at h3
    rw [← key _ (n / (2 * r + 1))] at h3
    have e : n % (2 * r + 1) + n / (2 * r + 1) * (2 * r + 1) = n := by
      rw [mul_comm (n / _)]
      exact Int.emod_add_mul_ediv _ _
    rwa [e] at h3
  have := fourier_zero (fun x : ℝ => g (x + z)) (hd.continuous.comp (by fun_prop)) (fun x => by
    have : ((x + 1 : ℝ) : ℂ) + z = (x + z) + 1 := by push_cast; ring
    simp only [this, hp]) (fun n => by rw [co_shift g hd hp, all n, mul_zero]) 0
  simpa using this

theorem frame_zero (τ : ℂ) (r : ℕ) (p : ℝ) : frame τ r p 0 = 1 := by simp [frame]

/-- The coefficient functional on all sections. -/
noncomputable def coL (τ : ℂ) (r : ℕ) (n : ℤ) : sections τ r →ₗ[ℂ] ℂ where
  toFun Φ := ∫ x in (0 : ℝ)..1, (Φ : ℝ → ℝ → ℂ) x 0 * exp (-(2 * Real.pi * I * n * x))
  map_add' Φ Ψ := by
    have h1 := sec_cont Φ.2
    have h2 := sec_cont Ψ.2
    have h1' : Continuous (fun x : ℝ => (Φ : ℝ → ℝ → ℂ) x 0) := h1.comp (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ)))
    have h2' : Continuous (fun x : ℝ => (Ψ : ℝ → ℝ → ℂ) x 0) := h2.comp (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ)))
    rw [← intervalIntegral.integral_add]
    · congr 1
      funext x
      simp only [Submodule.coe_add, Pi.add_apply]
      ring
    · exact (h1'.mul (by fun_prop)).intervalIntegrable _ _
    · exact (h2'.mul (by fun_prop)).intervalIntegrable _ _
  map_smul' c Φ := by
    rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem finDim {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) : FiniteDimensional ℂ (sections τ r) := by
  apply FiniteDimensional.of_injective (LinearMap.pi fun i : Fin (2 * r + 1) => coL τ r ((i : ℕ) : ℤ))
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Φ h
  obtain ⟨g, hg, h1, h2, h3⟩ := (mem_iff hτ r _).mp Φ.2
  have h4 := co_all g hg h2 h3 (fun i => by
    have := congrFun h i
    simp only [LinearMap.pi_apply, Pi.zero_apply] at this
    rw [← this]
    simp only [coL, LinearMap.coe_mk, AddHom.coe_mk, co]
    congr 1
    funext x
    rw [h1, frame_zero]
    simp)
  apply Subtype.ext
  funext p q
  rw [h1, h4]
  simp

/-! ### The inner product -/

/-- The unit square. -/
abbrev sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

theorem integ (Φ A : ℝ → ℝ → ℂ) (h1 : Continuous (fun x : ℝ × ℝ => Φ x.1 x.2))
    (h2 : Continuous (fun x : ℝ × ℝ => A x.1 x.2)) :
    IntegrableOn (fun x : ℝ × ℝ => Φ x.1 x.2 * (starRingEnd ℂ) (A x.1 x.2)) sq := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact (h1.mul (Complex.continuous_conj.comp h2)).continuousOn

theorem inner_conj (τ : ℂ) (Φ Ψ : ℝ → ℝ → ℂ) :
    innerProd τ Φ Ψ = (starRingEnd ℂ) (innerProd τ Ψ Φ) := by
  unfold innerProd
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 2
  funext x
  simp [mul_comm]

/-- Pairing with a fixed function, linear in the section. -/
noncomputable def lin (τ : ℂ) (r : ℕ) (A : ℝ → ℝ → ℂ) (hA : Continuous (fun x : ℝ × ℝ => A x.1 x.2)) :
    sections τ r →ₗ[ℂ] ℂ where
  toFun Φ := innerProd τ Φ A
  map_add' Φ Ψ := by
    unfold innerProd
    rw [← mul_add, ← integral_add (integ _ _ (sec_cont Φ.2) hA) (integ _ _ (sec_cont Ψ.2) hA)]
    congr 2
    funext x
    simp only [Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' c Φ := by
    unfold innerProd
    rw [RingHom.id_apply, smul_eq_mul, mul_left_comm c]
    congr 1
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem definite {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) (w : ℝ → ℝ) (hw : Continuous w)
    (h0 : ∀ p, 0 ≤ w p) (h1 : ∀ p, 0 < p → p < 1 → 0 < w p) (Φ : sections τ r)
    (h : innerProd τ (fun p q => (w p : ℂ) * (Φ : ℝ → ℝ → ℂ) p q) Φ = 0) : Φ = 0 := by
  have hc := sec_cont Φ.2
  have hconst : ((Real.sqrt (τ.im / (2 * Real.pi)) * (4 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (τ.im / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast (by positivity : Real.sqrt (τ.im / (2 * Real.pi)) * (4 * Real.pi) ≠ 0)
  have h2 := (mul_eq_zero.mp h).resolve_left hconst
  have e : ∀ x : ℝ × ℝ, (w x.1 : ℂ) * (Φ : ℝ → ℝ → ℂ) x.1 x.2 * (starRingEnd ℂ) ((Φ : ℝ → ℝ → ℂ) x.1 x.2)
      = ((w x.1 * Complex.normSq ((Φ : ℝ → ℝ → ℂ) x.1 x.2) : ℝ) : ℂ) := by
    intro x
    rw [mul_assoc, Complex.mul_conj]
    push_cast
    rfl
  simp only [e] at h2
  have h3 : ∫ x in sq, w x.1 * Complex.normSq ((Φ : ℝ → ℝ → ℂ) x.1 x.2) = 0 := by
    have h3' : ((∫ x in sq, w x.1 * Complex.normSq ((Φ : ℝ → ℝ → ℂ) x.1 x.2) : ℝ) : ℂ) = 0 := by
      rw [← h2]
      exact (integral_ofReal (𝕜 := ℂ)).symm
    exact_mod_cast h3'
  have hcont : Continuous (fun x : ℝ × ℝ => w x.1 * Complex.normSq ((Φ : ℝ → ℝ → ℂ) x.1 x.2)) :=
    (hw.comp continuous_fst).mul (Complex.continuous_normSq.comp hc)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_nonneg (h0 _) (Complex.normSq_nonneg _))
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))] at h3
  have h4 := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self :
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ sq) h3
  have h5 := MeasureTheory.Measure.eqOn_open_of_ae_eq h4 (isOpen_Ioo.prod isOpen_Ioo)
    hcont.continuousOn continuousOn_const
  have h6 : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 → (Φ : ℝ → ℝ → ℂ) p q = 0 := by
    intro p q a b c d
    have := h5 (show (p, q) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 from ⟨⟨a, b⟩, ⟨c, d⟩⟩)
    have h7 := (mul_eq_zero.mp this).resolve_left (h1 p a b).ne'
    exact Complex.normSq_eq_zero.mp h7
  obtain ⟨g, hg, g1, g2, g3⟩ := (mem_iff hτ r _).mp Φ.2
  have cq : Continuous (fun z : ℂ => z.im / τ.im) := Complex.continuous_im.div_const _
  have cp : Continuous (fun z : ℂ => z.re - τ.re * (z.im / τ.im)) :=
    Complex.continuous_re.sub (continuous_const.mul cq)
  have hop : IsOpen {z : ℂ | (0 < z.re - τ.re * (z.im / τ.im) ∧ z.re - τ.re * (z.im / τ.im) < 1) ∧
      (0 < z.im / τ.im ∧ z.im / τ.im < 1)} :=
    ((isOpen_lt continuous_const cp).inter (isOpen_lt cp continuous_const)).inter
      ((isOpen_lt continuous_const cq).inter (isOpen_lt cq continuous_const))
  have hev : g =ᶠ[nhds (1 / 2 + τ / 2)] 0 := by
    refine Filter.eventually_of_mem (hop.mem_nhds ?_) ?_
    · have e1 : (1 / 2 + τ / 2 : ℂ).im / τ.im = 1 / 2 := by
        simp
        field_simp
      have e2 : (1 / 2 + τ / 2 : ℂ).re = 1 / 2 + τ.re / 2 := by simp
      simp only [Set.mem_setOf_eq, e1, e2]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro z ⟨⟨a, b⟩, c, d⟩
      have := h6 _ _ a b c d
      rw [g1, coords hτ] at this
      exact (mul_eq_zero.mp this).resolve_right (frame_ne _ _ _ _)
  have hz := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun z _ => hg.analyticAt z : AnalyticOnNhd ℂ g Set.univ) isPreconnected_univ (Set.mem_univ _) hev
  apply Subtype.ext
  funext p q
  rw [g1, hz (Set.mem_univ _)]
  simp

theorem symbol_eq (p q : ℝ) :
    aSymbol unknotAPolynomial p q = ((2 - 2 * Real.cos (2 * Real.pi * p) : ℝ) : ℂ) := by
  have h : Complex.cos (2 * Real.pi * p) =
      (exp (2 * Real.pi * I * p) + exp (-(2 * Real.pi * I * p))) / 2 := by
    rw [Complex.cos]
    congr 3 <;> ring_nf
  simp only [aSymbol, unknotAPolynomial, map_sub, MvPolynomial.aeval_X, map_one]
  push_cast
  rw [h]
  simp
  ring

theorem toeplitz {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) :
    ∃ T : sections τ r →ₗ[ℂ] sections τ r,
        IsToeplitz τ r (aSymbol unknotAPolynomial) T ∧
        (∀ T' : sections τ r →ₗ[ℂ] sections τ r, IsToeplitz τ r (aSymbol unknotAPolynomial) T' → T' = T) ∧
        (∀ Φ : sections τ r, T Φ = 0 → Φ = 0) := by
  have := finDim hτ r
  let b := Module.finBasis ℂ (sections τ r)
  let w : ℝ → ℝ := fun p => 2 - 2 * Real.cos (2 * Real.pi * p)
  have hw : Continuous w := by fun_prop
  have hwc : ∀ Ψ : sections τ r, Continuous (fun x : ℝ × ℝ => (w x.1 : ℂ) * (Ψ : ℝ → ℝ → ℂ) x.1 x.2) :=
    fun Ψ => (Complex.continuous_ofReal.comp (hw.comp continuous_fst)).mul (sec_cont Ψ.2)
  have hsym : ∀ Φ : sections τ r, (fun p q => aSymbol unknotAPolynomial p q * (Φ : ℝ → ℝ → ℂ) p q) =
      fun p q => (w p : ℂ) * (Φ : ℝ → ℝ → ℂ) p q := by
    intro Φ
    funext p q
    rw [symbol_eq]
  have hmove : ∀ Φ Ψ : sections τ r, innerProd τ (fun p q => (w p : ℂ) * (Φ : ℝ → ℝ → ℂ) p q) Ψ =
      innerProd τ Φ (fun p q => (w p : ℂ) * (Ψ : ℝ → ℝ → ℂ) p q) := by
    intro Φ Ψ
    unfold innerProd
    congr 2
    funext x
    rw [map_mul, Complex.conj_ofReal]
    ring
  -- definiteness
  have hdef : ∀ Φ : sections τ r, innerProd τ Φ Φ = 0 → Φ = 0 := by
    intro Φ h
    refine definite hτ r (fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ _ _ => one_pos) Φ ?_
    simpa using h
  -- two functions with the same pairings on the basis
  have hext : ∀ (A B : ℝ → ℝ → ℂ) (hA : Continuous (fun x : ℝ × ℝ => A x.1 x.2))
      (hB : Continuous (fun x : ℝ × ℝ => B x.1 x.2)),
      (∀ i, innerProd τ A (b i) = innerProd τ B (b i)) →
      ∀ Ψ : sections τ r, innerProd τ A Ψ = innerProd τ B Ψ := by
    intro A B hA hB h Ψ
    have h1 : lin τ r A hA = lin τ r B hB := by
      apply b.ext
      intro i
      change innerProd τ (b i) A = innerProd τ (b i) B
      rw [inner_conj, h i, ← inner_conj]
    have h2 : innerProd τ Ψ A = innerProd τ Ψ B := LinearMap.congr_fun h1 Ψ
    rw [inner_conj, h2, ← inner_conj]
  let G : sections τ r →ₗ[ℂ] (Fin (Module.finrank ℂ (sections τ r)) → ℂ) :=
    LinearMap.pi fun i => lin τ r (b i) (sec_cont (b i).2)
  let M : sections τ r →ₗ[ℂ] (Fin (Module.finrank ℂ (sections τ r)) → ℂ) :=
    LinearMap.pi fun i => lin τ r (fun p q => (w p : ℂ) * (b i : ℝ → ℝ → ℂ) p q) (hwc (b i))
  have hzero : ∀ Ψ : sections τ r, innerProd τ (fun _ _ => 0) Ψ = 0 := by
    intro Ψ
    simp [innerProd]
  have hG : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Φ h
    apply hdef
    rw [hext Φ (fun _ _ => 0) (sec_cont Φ.2) continuous_const (fun i => by
      rw [hzero]
      exact congrFun h i) Φ, hzero]
  let E := LinearMap.linearEquivOfInjective G hG (by simp)
  have hE : ∀ x, G (E.symm x) = x := fun x => E.apply_symm_apply x
  have hT : ∀ T : sections τ r →ₗ[ℂ] sections τ r,
      IsToeplitz τ r (aSymbol unknotAPolynomial) T ↔ ∀ Φ, G (T Φ) = M Φ := by
    intro T
    constructor
    · intro h Φ
      funext i
      have := h Φ (b i)
      rw [hsym, hmove] at this
      exact this
    · intro h Φ Ψ
      rw [hsym]
      refine hext _ _ (sec_cont (T Φ).2) (hwc Φ) (fun i => ?_) Ψ
      rw [hmove]
      exact congrFun (h Φ) i
  have hT0 : IsToeplitz τ r (aSymbol unknotAPolynomial) (E.symm.toLinearMap ∘ₗ M) := by
    rw [hT]
    intro Φ
    exact hE _
  refine ⟨E.symm.toLinearMap ∘ₗ M, hT0, ?_, ?_⟩
  · intro T' h'
    ext1 Φ
    apply hG
    rw [(hT T').mp h' Φ, (hT _).mp hT0 Φ]
  · intro Φ h
    have h1 := hT0 Φ Φ
    rw [h, hsym] at h1
    refine definite hτ r w hw (fun p => ?_) (fun p hp hp' => ?_) Φ ?_
    · have := Real.cos_le_one (2 * Real.pi * p)
      simp only [w]
      linarith
    · have : Real.cos (2 * Real.pi * p) ≠ 1 := by
        intro h
        rw [Real.cos_eq_one_iff_of_lt_of_lt] at h
        · have := Real.pi_pos
          have : 0 < 2 * Real.pi * p := by positivity
          linarith
        · have := Real.pi_pos
          have : 0 < 2 * Real.pi * p := by positivity
          linarith
        · have := Real.pi_pos
          nlinarith
      have h2 := lt_of_le_of_ne (Real.cos_le_one (2 * Real.pi * p)) this
      simp only [w]
      linarith
    · rw [← h1]
      exact hzero Φ

/-! ### The knot state -/

/-- The normalising constant. -/
noncomputable def cst (r : ℕ) : ℂ := ((((2 * r + 1 : ℝ) / (4 * Real.pi)) ^ (1 / 4 : ℝ) : ℝ) : ℂ)

theorem cst_ne (r : ℕ) : cst r ≠ 0 := by
  unfold cst
  have : 0 < ((2 * r + 1 : ℝ) / (4 * Real.pi)) ^ (1 / 4 : ℝ) := by positivity
  exact_mod_cast this.ne'

theorem g0_eq (τ : ℂ) (r : ℕ) (z : ℂ) :
    g0 τ r z = jacobiTheta₂ ((2 * r + 1) * z) ((2 * r + 1) * τ) := by
  unfold g0 jacobiTheta₂ jacobiTheta₂_term
  congr 1
  funext m
  congr 1
  ring

/-- The entire function of `psi`. -/
noncomputable def gp (τ : ℂ) (r : ℕ) (l : ℤ) (z : ℂ) : ℂ :=
  cst r * jacobiTheta₂ ((2 * r + 1) * z + l * τ) ((2 * r + 1) * τ) *
    exp (Real.pi * I * (2 * l * z + l ^ 2 * τ / (2 * r + 1)))

theorem N_ne (r : ℕ) : (2 * r + 1 : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : (2 * r + 1 : ℕ) ≠ 0)

theorem psi_eq (τ : ℂ) (r : ℕ) (l : ℤ) (p q : ℝ) :
    psi τ r l p q = gp τ r l (p + τ * q) * frame τ r p q := by
  have hN := N_ne r
  unfold psi
  rw [shift_apply τ r 0 _ (psi0 τ r) (fun z => cst r * g0 τ r z) (fun p q => by
    unfold psi0 cst; ring)]
  unfold gp
  rw [g0_eq]
  congr 2
  · congr 2
    push_cast
    field_simp
    ring
  · congr 1
    push_cast
    field_simp
    ring

theorem Nim {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) : 0 < ((2 * r + 1 : ℂ) * τ).im := by
  have : ((2 * r + 1 : ℂ) * τ).im = (2 * r + 1) * τ.im := by simp
  rw [this]
  positivity

theorem theta_nat (z τ : ℂ) (n : ℕ) : jacobiTheta₂ (z + n) τ = jacobiTheta₂ z τ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, jacobiTheta₂_add_left, ih]

theorem psi_mem {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) (l : ℤ) : psi τ r l ∈ sections τ r := by
  have hN := N_ne r
  rw [mem_iff hτ]
  refine ⟨gp τ r l, ?_, psi_eq τ r l, ?_, ?_⟩
  · intro z
    unfold gp
    have h1 : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ ((2 * r + 1) * z + l * τ) ((2 * r + 1) * τ)) z :=
      DifferentiableAt.comp (g := fun w => jacobiTheta₂ w ((2 * r + 1) * τ))
        (f := fun z : ℂ => (2 * r + 1) * z + l * τ) z
        (differentiableAt_jacobiTheta₂_fst ((2 * r + 1) * z + l * τ) (Nim hτ r))
        (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (2 * r + 1) * z + l * τ) z)
    exact (h1.const_mul _).mul (by fun_prop)
  · intro z
    unfold gp
    have e1 : (2 * r + 1 : ℂ) * (z + 1) + l * τ = ((2 * r + 1) * z + l * τ) + ((2 * r + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [e1, theta_nat]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨l, by ring⟩
  · intro z
    unfold gp
    have e1 : (2 * r + 1 : ℂ) * (z + τ) + l * τ = ((2 * r + 1) * z + l * τ) + (2 * r + 1) * τ := by
      ring
    rw [e1, jacobiTheta₂_add_left']
    have e2 : exp (Real.pi * I * (2 * l * z + l ^ 2 * τ / (2 * r + 1))) =
        exp (-Real.pi * I * ((2 * r + 1) * τ + 2 * ((2 * r + 1) * z + l * τ))) *
        exp (Real.pi * I * (2 * l * (z + τ) + l ^ 2 * τ / (2 * r + 1))) *
        exp (Real.pi * I * (2 * r + 1) * (2 * z + τ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [e2]
    ring

theorem psi_neg (τ : ℂ) (r : ℕ) (l : ℤ) (p q : ℝ) : psi τ r l (-p) (-q) = psi τ r (-l) p q := by
  rw [psi_eq, psi_eq]
  have h1 : frame τ r (-p) (-q) = frame τ r p q := by
    unfold frame
    congr 1
    push_cast
    ring
  rw [h1]
  congr 1
  unfold gp
  rw [← jacobiTheta₂_neg_left]
  congr 2
  · congr 2
    push_cast
    ring
  · congr 1
    push_cast
    ring

theorem phi_mem {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) (l : ℤ) : phi τ r l ∈ sections τ r :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (psi_mem hτ r l) (psi_mem hτ r (-l)))

theorem state_mem {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) : unknotState τ r ∈ sections τ r :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (phi_mem hτ r _)

theorem phi_neg (τ : ℂ) (r : ℕ) (l : ℤ) (p q : ℝ) : phi τ r l (-p) (-q) = - phi τ r l p q := by
  simp only [phi, Pi.smul_apply, Pi.sub_apply, psi_neg, neg_neg, smul_eq_mul]
  ring

theorem state_alt {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) : IsAlternating τ r (unknotState τ r) := by
  refine ⟨state_mem hτ r, fun p q => ?_⟩
  simp only [unknotState, Finset.sum_apply, Pi.smul_apply, phi_neg, smul_neg, Finset.sum_neg_distrib]

theorem int_exp (j : ℤ) : ∫ x in (0 : ℝ)..1, exp (2 * Real.pi * I * j * x) = if j = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hc : (2 * Real.pi * I * j : ℂ) ≠ 0 :=
      mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : exp (2 * Real.pi * I * j * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨j, by push_cast; ring⟩
    rw [this]
    simp

theorem co_psi {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) (l : ℤ) :
    HasSum (fun m : ℤ => cst r * exp (Real.pi * I * (l ^ 2 * τ / (2 * r + 1))) *
        (jacobiTheta₂_term m (l * τ) ((2 * r + 1) * τ) * if l - 1 + (2 * r + 1) * m = 0 then 1 else 0))
      (∫ x in (0 : ℝ)..1, psi τ r l x 0 * exp (-(2 * Real.pi * I * (1 : ℤ) * x))) := by
  have hs := (summable_jacobiTheta₂_term_iff (l * τ) ((2 * r + 1) * τ)).mpr (Nim hτ r)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := 1)
    (μ := volume)
    (F := fun (m : ℤ) (x : ℝ) => jacobiTheta₂_term m (l * τ) ((2 * r + 1) * τ) *
      exp (2 * Real.pi * I * ((l - 1 + (2 * r + 1) * m : ℤ) : ℂ) * x))
    (f := fun x : ℝ => jacobiTheta₂ ((2 * r + 1) * x + l * τ) ((2 * r + 1) * τ) *
      exp (2 * Real.pi * I * (l - 1) * x))
    (fun m _ => ‖jacobiTheta₂_term m (l * τ) ((2 * r + 1) * τ)‖)
    (fun m => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall fun x _ => by
      rw [norm_mul]
      have : (2 * Real.pi * I * ((l - 1 + (2 * r + 1) * m : ℤ) : ℂ) * x : ℂ) =
          ((2 * Real.pi * ((l - 1 + (2 * r + 1) * m : ℤ) : ℝ) * x : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I, mul_one])
    (Filter.Eventually.of_forall fun x _ => hs.norm)
    (by simp)
    (Filter.Eventually.of_forall fun x _ => by
      have h1 := (hasSum_jacobiTheta₂_term ((2 * r + 1) * x + l * τ) (Nim hτ r)).mul_right
        (exp (2 * Real.pi * I * (l - 1) * x))
      refine Eq.subst (motive := fun t => HasSum t _) (funext fun m => ?_) h1
      unfold jacobiTheta₂_term
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring)
  simp only [intervalIntegral.integral_const_mul, int_exp] at h
  have h2 := h.mul_left (cst r * exp (Real.pi * I * (l ^ 2 * τ / (2 * r + 1))))
  refine Eq.subst (motive := fun t => HasSum _ t) ?_ h2
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  rw [psi_eq, frame_zero]
  unfold gp
  have e : exp (Real.pi * I * (l ^ 2 * τ / (2 * r + 1))) * exp (2 * Real.pi * I * (l - 1) * x) =
      exp (Real.pi * I * (2 * l * x + l ^ 2 * τ / (2 * r + 1))) * exp (-(2 * Real.pi * I * (1 : ℤ) * x)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [Complex.ofReal_zero, mul_zero, add_zero, mul_one]
  linear_combination ((cst r * jacobiTheta₂ ((2 * r + 1) * x + l * τ) ((2 * r + 1) * τ))) * e

theorem coL_psi_zero {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) (l : ℤ)
    (hl : ∀ m : ℤ, l - 1 + (2 * r + 1) * m ≠ 0) :
    coL τ r 1 ⟨psi τ r l, psi_mem hτ r l⟩ = 0 := by
  have h := co_psi hτ r l
  simp only [hl, if_false, mul_zero] at h
  exact h.unique hasSum_zero

theorem coL_psi_one {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) :
    coL τ r 1 ⟨psi τ r 1, psi_mem hτ r 1⟩ ≠ 0 := by
  have h := co_psi hτ r 1
  have h2 := h.unique (hasSum_single 0 (fun m hm => by
    have : (1 : ℤ) - 1 + (2 * r + 1) * m ≠ 0 := by
      rw [sub_self, zero_add]
      exact mul_ne_zero (by positivity) hm
    rw [if_neg this, mul_zero, mul_zero]))
  change (∫ x in (0 : ℝ)..1, psi τ r 1 x 0 * exp (-(2 * Real.pi * I * (1 : ℤ) * x))) ≠ 0
  rw [h2]
  have e : (1 : ℤ) - 1 + (2 * r + 1) * 0 = 0 := by simp
  rw [if_pos e, mul_one]
  exact mul_ne_zero (mul_ne_zero (cst_ne r) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

theorem coL_phi {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) (l : ℤ) :
    coL τ r 1 ⟨phi τ r l, phi_mem hτ r l⟩ = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (coL τ r 1 ⟨psi τ r l, psi_mem hτ r l⟩ - coL τ r 1 ⟨psi τ r (-l), psi_mem hτ r (-l)⟩) := by
  rw [← map_sub, ← smul_eq_mul, ← map_smul]
  rfl

theorem state_ne {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) (hr : 1 ≤ r) :
    (⟨unknotState τ r, state_mem hτ r⟩ : sections τ r) ≠ 0 := by
  intro h
  have h1 : coL τ r 1 ⟨unknotState τ r, state_mem hτ r⟩ = 0 := by rw [h, map_zero]
  have h2 : (⟨unknotState τ r, state_mem hτ r⟩ : sections τ r) = ∑ n ∈ Finset.range r,
      (((2 * Real.sin (2 * Real.pi / (2 * r + 1)) / Real.sqrt (2 * r + 1) : ℝ) : ℂ) * unknotBracket r n) •
      (⟨phi τ r ((n : ℤ) + 1), phi_mem hτ r _⟩ : sections τ r) := by
    apply Subtype.ext
    simp [unknotState]
  have neg0 : ∀ n : ℕ, n < r → coL τ r 1 ⟨psi τ r (-((n : ℤ) + 1)), psi_mem hτ r _⟩ = 0 := by
    intro n hn
    apply coL_psi_zero hτ
    intro m hm
    have h3 : (2 * r + 1 : ℤ) * m = n + 2 := by linarith
    have h4 : 0 < m := by
      by_contra hc
      have : (2 * r + 1 : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      omega
    have : (2 * r + 1 : ℤ) * 1 ≤ (2 * r + 1 : ℤ) * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  rw [h2, map_sum, Finset.sum_eq_single 0] at h1
  · rw [map_smul, coL_phi hτ, neg0 0 (by omega), sub_zero, smul_eq_mul] at h1
    have hb : unknotBracket r 0 = 1 := by simp [unknotBracket]
    have hs : 0 < Real.sin (2 * Real.pi / (2 * r + 1)) := by
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have := Real.pi_pos
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ (by positivity)]
        nlinarith
    have hq : ((2 * Real.sin (2 * Real.pi / (2 * r + 1)) / Real.sqrt (2 * r + 1) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < 2 * Real.sin (2 * Real.pi / (2 * r + 1)) / Real.sqrt (2 * r + 1) := by positivity
      exact_mod_cast this.ne'
    have hw : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      have : 0 < 1 / Real.sqrt 2 := by positivity
      exact_mod_cast this.ne'
    have hp : coL τ r 1 ⟨psi τ r (((0 : ℕ) : ℤ) + 1), psi_mem hτ r _⟩ ≠ 0 := coL_psi_one hτ r
    rw [hb, mul_one] at h1
    exact mul_ne_zero hq (mul_ne_zero hw hp) h1
  · intro n hn hn0
    have hn' := Finset.mem_range.mp hn
    rw [map_smul, coL_phi hτ, neg0 n hn', coL_psi_zero hτ, sub_zero, mul_zero, smul_zero]
    intro m hm
    have h3 : (2 * r + 1 : ℤ) * (-m) = n := by linarith
    have h4 : 0 < -m := by
      by_contra hc
      have : (2 * r + 1 : ℤ) * (-m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      omega
    have : (2 * r + 1 : ℤ) * 1 ≤ (2 * r + 1 : ℤ) * (-m) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end OMA.P_arxiv_2303_13398_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398_c2.main := by
  refine ⟨fun m l hm hl => OMA.P_arxiv_2303_13398_c2.eig m l hm hl, fun τ r hτ hr => ?_⟩
  refine ⟨OMA.P_arxiv_2303_13398_c2.state_alt hτ r, ?_⟩
  obtain ⟨T, h1, h2, h3⟩ := OMA.P_arxiv_2303_13398_c2.toeplitz hτ r
  refine ⟨T, h1, h2, h3, fun Z hZ h => ?_⟩
  apply OMA.P_arxiv_2303_13398_c2.state_ne hτ r hr
  rw [← h3 Z h]
  exact Subtype.ext hZ.symm
