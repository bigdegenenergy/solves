import OMAStatements.S_mo_260502_c3

/-!
Proof of OMA.S_mo_260502_c3.main for MathOverflow 260502.
The L²-to-UnitAddCircle identification setup is reused from mo-260502-c2.
-/

namespace OMA.P_mo_260502_c3

open MeasureTheory Filter Set AddCircle OMA.S_mo_260502_c3
open scoped Topology InnerProductSpace

private lemma h01 : (0 : ℝ) < 1 := by norm_num

private lemma norm_fourier_eq_one (m : ℤ) (x : UnitAddCircle) :
    ‖(fourier m x : ℂ)‖ = 1 := by
  rw [fourier_apply]
  exact mem_sphere_zero_iff_norm.mp (toCircle _).2

private noncomputable def truncSum (a : ℤ → ℂ) (n : ℕ) : C(UnitAddCircle, ℂ) :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k • fourier k

private noncomputable def fejerMean (a : ℤ → ℂ) (N : ℕ) : C(UnitAddCircle, ℂ) :=
  ((N + 1 : ℝ)⁻¹) • ∑ n ∈ Finset.range (N + 1), truncSum a n

private lemma tendsto_cesaro {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {l : E} (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun N : ℕ => ((N + 1 : ℝ)⁻¹) • ∑ n ∈ Finset.range (N + 1), u n) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hu (ε / 2) (half_pos hε)
  let C : ℝ := ∑ n ∈ Finset.range K, ‖u n - l‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max K N₀, fun N hN => ?_⟩
  have hKN : K ≤ N := le_trans (le_max_left _ _) hN
  have hN₀N : N₀ ≤ N := le_trans (le_max_right _ _) hN
  have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  rw [dist_eq_norm]
  have hsub : ((N + 1 : ℝ)⁻¹) • (∑ n ∈ Finset.range (N + 1), u n) - l =
      ((N + 1 : ℝ)⁻¹) • ∑ n ∈ Finset.range (N + 1), (u n - l) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hsplit : ∑ n ∈ Finset.range (N + 1), ‖u n - l‖ =
      C + ∑ n ∈ Finset.Ico K (N + 1), ‖u n - l‖ := by
    have hsub_range : Finset.range K ⊆ Finset.range (N + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_sdiff hsub_range]
    have hsdiff : Finset.range (N + 1) \ Finset.range K = Finset.Ico K (N + 1) := by
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hsdiff, add_comm]
  have htail : ∑ n ∈ Finset.Ico K (N + 1), ‖u n - l‖ ≤ (N + 1 : ℝ) * (ε / 2) := by
    calc ∑ n ∈ Finset.Ico K (N + 1), ‖u n - l‖
        ≤ ∑ _n ∈ Finset.Ico K (N + 1), (ε / 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Ico] at hn
          exact (dist_eq_norm (u n) l ▸ hK n hn.1).le
      _ = ((Finset.Ico K (N + 1)).card : ℝ) * (ε / 2) := by simp
      _ ≤ (N + 1 : ℝ) * (ε / 2) := by
          gcongr
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le (N + 1) K
  have hnorm_sum : ‖∑ n ∈ Finset.range (N + 1), (u n - l)‖ ≤ C + (N + 1 : ℝ) * (ε / 2) := by
    calc ‖∑ n ∈ Finset.range (N + 1), (u n - l)‖
        ≤ ∑ n ∈ Finset.range (N + 1), ‖u n - l‖ := norm_sum_le _ _
      _ = C + ∑ n ∈ Finset.Ico K (N + 1), ‖u n - l‖ := hsplit
      _ ≤ C + (N + 1 : ℝ) * (ε / 2) := by linarith
  have hCsmall : (N + 1 : ℝ)⁻¹ * C < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hpos]
    have h1 : 2 * C / ε < (N + 1 : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₀N
      linarith
    have h2 : 2 * C < (N + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  calc (N + 1 : ℝ)⁻¹ * ‖∑ n ∈ Finset.range (N + 1), (u n - l)‖
      ≤ (N + 1 : ℝ)⁻¹ * (C + (N + 1 : ℝ) * (ε / 2)) := by gcongr
    _ = (N + 1 : ℝ)⁻¹ * C + ε / 2 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ < ε := by linarith

private lemma sum_Icc_eq_sum_sq {α : Type*} [AddCommMonoid α] (F : ℤ → α) :
    ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n, F m =
      ∑ j : Fin (N + 1), ∑ k : Fin (N + 1), F ((j.val : ℤ) - (k.val : ℤ)) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hadd :
        ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), F m =
          (∑ j : Fin (N + 1), F ((j.val : ℤ) - ((N + 1 : ℕ) : ℤ))) +
          ((∑ k : Fin (N + 1), F (((N + 1 : ℕ) : ℤ) - (k.val : ℤ))) + F 0) := by
      have hsplit1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          Finset.Icc (-((N + 1 : ℕ) : ℤ)) (-1) ∪ Finset.Icc (0 : ℤ) ((N + 1 : ℕ) : ℤ) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj1 : Disjoint (Finset.Icc (-((N + 1 : ℕ) : ℤ)) (-1))
          (Finset.Icc (0 : ℤ) ((N + 1 : ℕ) : ℤ)) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Icc] at hm1 hm2
        omega
      have hsplit2 : Finset.Icc (0 : ℤ) ((N + 1 : ℕ) : ℤ) =
          insert (0 : ℤ) (Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ)) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ) := by
        simp
      rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_insert hnotmem]
      have hneg : ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (-1), F m =
          ∑ j : Fin (N + 1), F ((j.val : ℤ) - ((N + 1 : ℕ) : ℤ)) := by
        refine (Finset.sum_nbij (fun j : Fin (N + 1) => (j.val : ℤ) - ((N + 1 : ℕ) : ℤ))
          ?_ ?_ ?_ ?_).symm
        · intro j _
          simp only [Finset.mem_Icc]
          omega
        · intro j₁ _ j₂ _ h
          dsimp only at h
          ext
          omega
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_Icc] at hm
          refine ⟨⟨(m + (N + 1 : ℕ)).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only
          omega
        · intro j _; rfl
      have hpos : ∑ m ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ), F m =
          ∑ k : Fin (N + 1), F (((N + 1 : ℕ) : ℤ) - (k.val : ℤ)) := by
        refine (Finset.sum_nbij (fun k : Fin (N + 1) => ((N + 1 : ℕ) : ℤ) - (k.val : ℤ))
          ?_ ?_ ?_ ?_).symm
        · intro k _
          simp only [Finset.mem_Icc]
          omega
        · intro k₁ _ k₂ _ h
          dsimp only at h
          ext
          omega
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_Icc] at hm
          refine ⟨⟨((N + 1 : ℕ) - m).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only
          omega
        · intro k _; rfl
      rw [hneg, hpos, add_comm (F 0)]
    have hstep :
        (∑ j : Fin (N + 2), ∑ k : Fin (N + 2), F ((j.val : ℤ) - (k.val : ℤ))) =
          (∑ j : Fin (N + 1), ∑ k : Fin (N + 1), F ((j.val : ℤ) - (k.val : ℤ))) +
          (∑ j : Fin (N + 1), F ((j.val : ℤ) - ((N + 1 : ℕ) : ℤ))) +
          ((∑ k : Fin (N + 1), F (((N + 1 : ℕ) : ℤ) - (k.val : ℤ))) + F 0) := by
      rw [Fin.sum_univ_castSucc (n := N + 1)]
      have h1 : ∀ j : Fin (N + 1),
          (∑ k : Fin (N + 2), F (((j.castSucc).val : ℤ) - (k.val : ℤ))) =
            (∑ k : Fin (N + 1), F ((j.val : ℤ) - (k.val : ℤ))) +
              F ((j.val : ℤ) - ((N + 1 : ℕ) : ℤ)) := fun j => by
        rw [Fin.sum_univ_castSucc (n := N + 1)]
        simp
      have h2 : (∑ k : Fin (N + 2), F (((Fin.last (N + 1)).val : ℤ) - (k.val : ℤ))) =
          (∑ k : Fin (N + 1), F (((N + 1 : ℕ) : ℤ) - (k.val : ℤ))) + F 0 := by
        rw [Fin.sum_univ_castSucc (n := N + 1)]
        simp
      simp_rw [h1, h2]
      rw [Finset.sum_add_distrib]
    rw [hadd, hstep, add_assoc]

private lemma fejerMean_re_le_of_toeplitz {a : ℤ → ℂ} {M : ℝ}
    (ht : toeplitzBounded a M) (N : ℕ) (x : UnitAddCircle) :
    (fejerMean a N x).re ≤ M := by
  let v : Fin (N + 1) → ℂ := fun k => fourier (-(k.val : ℤ)) x
  have hv_norm : ∑ k : Fin (N + 1), ‖v k‖ ^ 2 = (N + 1 : ℝ) := by
    have h1 : ∀ k : Fin (N + 1), ‖v k‖ = 1 := fun k => norm_fourier_eq_one _ x
    simp [h1]
  have hterm : ∀ j k : Fin (N + 1),
      a ((j.val : ℤ) - (k.val : ℤ)) * star (v j) * v k =
        a ((j.val : ℤ) - (k.val : ℤ)) * fourier ((j.val : ℤ) - (k.val : ℤ)) x := by
    intro j k
    simp only [v, Complex.star_def, ← fourier_neg, neg_neg, mul_assoc]
    congr 1
    rw [← fourier_add, sub_eq_add_neg]
  have hsum : (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
      a ((j.val : ℤ) - (k.val : ℤ)) * star (v j) * v k) =
      ∑ n ∈ Finset.range (N + 1), truncSum a n x := by
    simp_rw [hterm]
    rw [← sum_Icc_eq_sum_sq (fun m => a m * fourier m x) N]
    simp [truncSum]
  have hle := ht N v
  rw [hv_norm, hsum] at hle
  have hfejer : (fejerMean a N x).re =
      (N + 1 : ℝ)⁻¹ * (∑ n ∈ Finset.range (N + 1), truncSum a n x).re := by
    rw [fejerMean]
    simp only [ContinuousMap.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ContinuousMap.coe_sum, Finset.sum_apply]
  rw [hfejer]
  have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  rw [inv_mul_le_iff₀ hpos, mul_comm]
  exact hle

private lemma fourierCoeffOn_zero_one (g : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn h01 g n = ∫ x in Ioc (0 : ℝ) 1, fourier (-n) (x : UnitAddCircle) * g x := by
  have h1 : fourierCoeff (liftIoc (1 : ℝ) 0 g) n = fourierCoeffOn h01 g n := by
    simpa [zero_add] using fourierCoeff_liftIoc_eq (T := 1) (a := 0) g n
  have h2 := fourierCoeff_eq_intervalIntegral (T := 1) (liftIoc (1 : ℝ) 0 g) n 0
  rw [zero_add] at h2
  rw [← h1, h2, intervalIntegral.integral_of_le zero_le_one]
  simp only [div_one, one_smul, smul_eq_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  rw [liftIoc_coe_apply (by simpa using hx : x ∈ Ioc (0 : ℝ) (0 + 1))]

private lemma fourier_ortho_integral (m : ℤ) :
    ∫ x in Ioc (0 : ℝ) 1, (fourier m (x : UnitAddCircle) : ℂ) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * m)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * m * t))
          (fourier m (x : UnitAddCircle)) x := by
      intro x _
      have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
      have hd : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (m : ℂ)) * (t : ℂ))
          (2 * Real.pi * Complex.I * (m : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
          (2 * Real.pi * Complex.I * (m : ℂ))
      have hd2 := hd.cexp.const_mul (2 * Real.pi * Complex.I * (m : ℂ))⁻¹
      refine hd2.congr_deriv ?_
      rw [fourier_coe_apply]
      push_cast
      field_simp [hc]
    have hint : IntervalIntegrable (fun x : ℝ => (fourier m (x : UnitAddCircle) : ℂ))
        volume 0 1 :=
      ((fourier m).continuous.comp (AddCircle.continuous_mk' _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : (2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hexp1]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_self]

private lemma toeplitzBounded_iff_ae_le (h : ℝ → ℝ)
    (hh : MemLp h 2 (volume.restrict (Icc (0 : ℝ) 1))) (M : ℝ) :
    (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), h x ≤ M) ↔
      toeplitzBounded (fourierCoeffOn h01 (fun x => (h x : ℂ))) M := by
  let g : ℝ → ℂ := fun t => (h t : ℂ)
  let a : ℤ → ℂ := fourierCoeffOn h01 g
  have hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    rw [zero_add, restrict_Ioc_eq_restrict_Icc]
    exact hh.ofReal
  have hg_int : Integrable g (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [zero_add] at hg
    exact hg.integrable one_le_two
  constructor
  · intro hle N v
    let P : ℝ → ℂ := fun x => ∑ k : Fin (N + 1), v k * fourier (k.val : ℤ) (x : UnitAddCircle)
    have hP_cont : Continuous P := by
      refine continuous_finsetSum _ fun k _ => ?_
      exact continuous_const.mul ((fourier (k.val : ℤ)).continuous.comp (AddCircle.continuous_mk' _))
    have hterm_int : ∀ j k : Fin (N + 1),
        Integrable (fun x : ℝ => (fourier (-((j.val : ℤ) - (k.val : ℤ))) (x : UnitAddCircle) * g x) *
          star (v j) * v k) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      intro j k
      have h1 : Integrable (fun x : ℝ => fourier (-((j.val : ℤ) - (k.val : ℤ))) (x : UnitAddCircle) * g x)
          (volume.restrict (Ioc (0 : ℝ) 1)) := by
        refine hg_int.bdd_mul
          (((fourier _).continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable)
          (Eventually.of_forall fun x => (norm_fourier_eq_one _ _).le)
      exact (h1.mul_const _).mul_const _
    have hsum_eq : (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
        a ((j.val : ℤ) - (k.val : ℤ)) * star (v j) * v k) =
        ∫ x in Ioc (0 : ℝ) 1, ((h x * ‖P x‖ ^ 2 : ℝ) : ℂ) := by
      have hrew : ∀ j k : Fin (N + 1),
          a ((j.val : ℤ) - (k.val : ℤ)) * star (v j) * v k =
            ∫ x in Ioc (0 : ℝ) 1, (fourier (-((j.val : ℤ) - (k.val : ℤ))) (x : UnitAddCircle) * g x) *
              star (v j) * v k := by
        intro j k
        simp only [a, fourierCoeffOn_zero_one, integral_mul_const]
      simp_rw [hrew]
      simp_rw [← integral_finsetSum _ (fun k _ => hterm_int _ k)]
      rw [← integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hterm_int j k)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have hPsq : ((‖P x‖ ^ 2 : ℝ) : ℂ) = star (P x) * P x := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, hPsq]
      simp only [P, star_sum, star_mul]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hf : fourier (-((j.val : ℤ) - (k.val : ℤ))) (x : UnitAddCircle) =
          star (fourier (j.val : ℤ) (x : UnitAddCircle)) * fourier (k.val : ℤ) (x : UnitAddCircle) := by
        rw [Complex.star_def, ← fourier_neg, ← fourier_add]
        congr 1; ring
      rw [hf]
      simp only [g]
      ring
    have hh_int : Integrable h (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [restrict_Ioc_eq_restrict_Icc]
      exact hh.integrable one_le_two
    have hmul_int : Integrable (fun x => h x * ‖P x‖ ^ 2) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        (hP_cont.norm.pow 2).continuousOn
      refine hh_int.mul_bdd (c := C) (hP_cont.norm.pow 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC x ⟨hx.1.le, hx.2⟩
    have hre : (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
        a ((j.val : ℤ) - (k.val : ℤ)) * star (v j) * v k).re =
        ∫ x in Ioc (0 : ℝ) 1, h x * ‖P x‖ ^ 2 := by
      rw [hsum_eq]
      have hcomm := Complex.reCLM.integral_comp_comm hmul_int.ofReal
      simp only [Complex.reCLM_apply] at hcomm
      exact hcomm.symm
    have hP2_int : ∫ x in Ioc (0 : ℝ) 1, ‖P x‖ ^ 2 = ∑ k : Fin (N + 1), ‖v k‖ ^ 2 := by
      have hC_int : ∫ x in Ioc (0 : ℝ) 1, ((‖P x‖ ^ 2 : ℝ) : ℂ) =
          ((∑ k : Fin (N + 1), ‖v k‖ ^ 2 : ℝ) : ℂ) := by
        have hrew : ∀ x : ℝ, ((‖P x‖ ^ 2 : ℝ) : ℂ) =
            ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
              (star (v j) * v k) * fourier ((k.val : ℤ) - (j.val : ℤ)) (x : UnitAddCircle) := by
          intro x
          rw [show ((‖P x‖ ^ 2 : ℝ) : ℂ) = star (P x) * P x by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
          simp only [P, star_sum, star_mul]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, ← fourier_neg, sub_eq_add_neg, fourier_add]
          ring
        simp_rw [hrew]
        have hint_jk : ∀ j k : Fin (N + 1),
            Integrable (fun x : ℝ => (star (v j) * v k) *
              fourier ((k.val : ℤ) - (j.val : ℤ)) (x : UnitAddCircle))
              (volume.restrict (Ioc (0 : ℝ) 1)) := fun j k =>
          (continuous_const.mul ((fourier _).continuous.comp
            (AddCircle.continuous_mk' _))).integrableOn_Ioc
        rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hint_jk j k)]
        simp_rw [integral_finsetSum _ (fun k _ => hint_jk _ k), integral_const_mul,
          fourier_ortho_integral]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdiag : (∑ k : Fin (N + 1), star (v j) * v k *
            if (k.val : ℤ) - (j.val : ℤ) = 0 then (1 : ℂ) else 0) =
            star (v j) * v j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            have : (k.val : ℤ) - (j.val : ℤ) ≠ 0 := by
              intro h0
              apply hkj
              ext; omega
            simp [this]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hdiag, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have hP2_intC : Integrable (fun x : ℝ => ((‖P x‖ ^ 2 : ℝ) : ℂ))
          (volume.restrict (Ioc (0 : ℝ) 1)) :=
        (Complex.continuous_ofReal.comp (hP_cont.norm.pow 2)).integrableOn_Ioc
      have hcomm := Complex.reCLM.integral_comp_comm hP2_intC
      simp only [Complex.reCLM_apply, Complex.ofReal_re] at hcomm
      rw [hcomm, hC_int, Complex.ofReal_re]
    rw [hre, ← hP2_int, ← integral_const_mul]
    have hM_int : Integrable (fun x => M * ‖P x‖ ^ 2) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (continuous_const.mul (hP_cont.norm.pow 2)).integrableOn_Ioc
    refine integral_mono_ae hmul_int hM_int ?_
    rw [← restrict_Ioc_eq_restrict_Icc] at hle
    filter_upwards [hle] with x hx
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  · intro ht
    have hl := hg.memLp_liftIoc.haarAddCircle
    let F := hl.toLp _
    have hc : fourierCoeff F = a := by
      rw [fourierCoeff_congr_ae hl.coeFn_toLp]
      ext1 k
      simpa [a] using (fourierCoeff_liftIoc_eq (T := 1) (a := 0) g k)
    let L := ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle 1 _) ℂ
    have hps : Tendsto (fun n : ℕ => L (truncSum a n)) atTop (𝓝 F) := by
      have hs := hasSum_fourier_series_L2 F
      rw [hc] at hs
      simp only [truncSum, map_sum, map_smul]
      exact hs.comp Finset.tendsto_Icc_neg
    have hfejer_L2 : Tendsto (fun N : ℕ => L (fejerMean a N)) atTop (𝓝 F) := by
      have hces := tendsto_cesaro hps
      refine hces.congr fun N => ?_
      rw [fejerMean, ← map_sum L,
        ← algebraMap_smul ℂ ((N + 1 : ℝ)⁻¹) (∑ n ∈ Finset.range (N + 1), truncSum a n),
        ← algebraMap_smul ℂ ((N + 1 : ℝ)⁻¹) (L (∑ n ∈ Finset.range (N + 1), truncSum a n)),
        map_smul]
    obtain ⟨K, hK, hm⟩ := (tendstoInMeasure_of_tendsto_Lp hfejer_L2).exists_seq_tendsto_ae
    have ha : ∀ᵐ z : UnitAddCircle, Tendsto (fun j => fejerMean a (K j) z)
        atTop (𝓝 (liftIoc 1 0 g z)) := by
      rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
      have he : ∀ᵐ z ∂(@haarAddCircle 1 _), ∀ N : ℕ,
          L (fejerMean a N) z = fejerMean a N z :=
        ae_all_iff.mpr fun N => ContinuousMap.coeFn_toLp _ _
      filter_upwards [hm, he, hl.coeFn_toLp] with z hz ez fz
      rw [← fz]
      exact hz.congr' (Eventually.of_forall fun j => ez _)
    have hp := (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.ae ha
    rw [← restrict_Ioc_eq_restrict_Icc]
    rw [zero_add] at hp
    filter_upwards [hp, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    rw [liftIoc_coe_apply (by simpa using hmem : x ∈ Ioc 0 (0 + 1 : ℝ))] at hx
    have hre_t : Tendsto (fun j => (fejerMean a (K j) (x : UnitAddCircle)).re) atTop (𝓝 (h x)) := by
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp hx
      simpa [Function.comp_def, g] using h1
    exact le_of_tendsto hre_t (Eventually.of_forall fun j =>
      fejerMean_re_le_of_toeplitz ht (K j) (x : UnitAddCircle))

private lemma fourierCoeffOn_mul_eq_coeffConv (w f : ℝ → ℝ)
    (hw : MemLp w 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) (m : ℤ) :
    fourierCoeffOn h01 (fun x => ((w x * f x : ℝ) : ℂ)) m =
      coeffConv (fourierCoeffOn h01 (fun x => (w x : ℂ)))
        (fourierCoeffOn h01 (fun x => (f x : ℂ))) m := by
  let gw : ℝ → ℂ := fun t => (w t : ℂ)
  let gf : ℝ → ℂ := fun t => (f t : ℂ)
  let gwm : ℝ → ℂ := fun t => fourier m (t : UnitAddCircle) * (w t : ℂ)
  have hgw : MemLp gw 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    rw [zero_add, restrict_Ioc_eq_restrict_Icc]; exact hw.ofReal
  have hgf : MemLp gf 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    rw [zero_add, restrict_Ioc_eq_restrict_Icc]; exact hf.ofReal
  have hgwm : MemLp gwm 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    refine hgw.mul' (memLp_top_of_bound
      (((fourier m).continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable) 1
      (Eventually.of_forall fun x => (norm_fourier_eq_one m _).le))
  let F := hgf.memLp_liftIoc.haarAddCircle.toLp _
  let Wm := hgwm.memLp_liftIoc.haarAddCircle.toLp _
  have hinner : ⟪Wm, F⟫_ℂ = fourierCoeffOn h01 (fun x => ((w x * f x : ℝ) : ℂ)) m := by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∀ᵐ z ∂(@haarAddCircle 1 _),
        ⟪Wm z, F z⟫_ℂ = fourier (-m) z * liftIoc 1 0 (fun x => ((w x * f x : ℝ) : ℂ)) z := by
      have ha_wm := hgwm.memLp_liftIoc.haarAddCircle.coeFn_toLp
      have ha_f := hgf.memLp_liftIoc.haarAddCircle.coeFn_toLp
      filter_upwards [ha_wm, ha_f] with z hzm hzf
      rw [hzm, hzf, RCLike.inner_apply]
      simp only [liftIoc, Function.comp_apply, Set.domRestrict_apply, gwm, gf,
        AddCircle.coe_equivIoc, map_mul, Complex.conj_ofReal, ← fourier_neg, Complex.ofReal_mul]
      ring
    rw [integral_congr_ae hcongr]
    have hfc := fourierCoeff_liftIoc_eq (T := 1) (a := 0) (fun x => ((w x * f x : ℝ) : ℂ)) m
    simpa [fourierCoeff, zero_add] using hfc
  have hF_coeff : ∀ n : ℤ, ⟪fourierBasis n, F⟫_ℂ = fourierCoeffOn h01 gf n := by
    intro n
    rw [← fourierBasis.repr_apply_apply, fourierBasis_repr]
    rw [fourierCoeff_congr_ae hgf.memLp_liftIoc.haarAddCircle.coeFn_toLp]
    simpa [zero_add] using fourierCoeff_liftIoc_eq (T := 1) (a := 0) gf n
  have hWm_coeff : ∀ n : ℤ, ⟪Wm, fourierBasis n⟫_ℂ = fourierCoeffOn h01 gw (m - n) := by
    intro n
    rw [← inner_conj_symm, ← fourierBasis.repr_apply_apply, fourierBasis_repr]
    rw [fourierCoeff_congr_ae hgwm.memLp_liftIoc.haarAddCircle.coeFn_toLp]
    have h1 : fourierCoeff (liftIoc 1 0 gwm) n = fourierCoeffOn h01 gwm n := by
      simpa [zero_add] using fourierCoeff_liftIoc_eq (T := 1) (a := 0) gwm n
    rw [h1, fourierCoeffOn_zero_one, fourierCoeffOn_zero_one]
    have hint_gwm : Integrable (fun x : ℝ => fourier (-n) (x : UnitAddCircle) * gwm x)
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hgw_int : Integrable gwm (volume.restrict (Ioc (0 : ℝ) 1)) := by
        rw [zero_add] at hgwm; exact hgwm.integrable one_le_two
      refine hgw_int.bdd_mul
        (((fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable)
        (Eventually.of_forall fun x => (norm_fourier_eq_one (-n) _).le)
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_gwm
    have hcomm' : (starRingEnd ℂ) (∫ x in Ioc (0 : ℝ) 1, fourier (-n) (x : UnitAddCircle) * gwm x) =
        ∫ x in Ioc (0 : ℝ) 1, (starRingEnd ℂ) (fourier (-n) (x : UnitAddCircle) * gwm x) := by
      simpa using hcomm.symm
    rw [hcomm']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [gwm, gw, map_mul, Complex.conj_ofReal, ← fourier_neg]
    rw [← mul_assoc, ← fourier_add]
    congr 1; congr 1; ring
  have hsum := fourierBasis.hasSum_inner_mul_inner Wm F
  rw [hinner] at hsum
  simp_rw [hWm_coeff, hF_coeff] at hsum
  exact hsum.tsum_eq.symm

private lemma compact_essBound_of_local (f : ℝ → ℝ) {K : Set ℝ}
    (hK : IsCompact K) (hloc : ∀ x ∈ K, LocallyEssBoundedAt f x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ K → |f t| ≤ M := by
  classical
  choose δ hδ M hM using hloc
  let U : ℝ → Set ℝ := fun x => if hx : x ∈ K then Metric.ball x (δ x hx) else ∅
  have hU_open : ∀ x : ℝ, IsOpen (U x) := by
    intro x
    by_cases hx : x ∈ K
    · simp [U, hx, Metric.isOpen_ball]
    · simp [U, hx]
  have hcov : K ⊆ ⋃ x ∈ K, U x := by
    intro x hx
    exact Set.mem_biUnion hx (by simp [U, hx, hδ x hx])
  obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image (fun x _ => hU_open x) hcov
  let tf : Finset ℝ := htfin.toFinset
  by_cases htf_empty : tf = ∅
  · refine ⟨0, le_rfl, Eventually.of_forall fun y hy => ?_⟩
    have hyU := htcov hy
    rw [Set.mem_iUnion₂] at hyU
    obtain ⟨x, hxt, _⟩ := hyU
    have hx_mem : x ∈ tf := htfin.mem_toFinset.mpr hxt
    simp [htf_empty] at hx_mem
  · have htn : tf.Nonempty := Finset.nonempty_iff_ne_empty.mpr htf_empty
    let Mval : ℝ → ℝ := fun x => if hx : x ∈ K then max 0 (M x hx) else 0
    refine ⟨tf.sup' htn Mval, ?_, ?_⟩
    · have ⟨x0, hx0⟩ := htn
      have hx0K : x0 ∈ K := htK (htfin.mem_toFinset.mp hx0)
      calc (0 : ℝ) ≤ Mval x0 := by
            simp only [Mval, hx0K, ↓reduceDIte]
            exact le_max_left _ _
        _ ≤ tf.sup' htn Mval := Finset.le_sup' Mval hx0
    · have hae : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1),
          ∀ x, ∀ hx : x ∈ tf, |y - x| < δ x (htK (htfin.mem_toFinset.mp hx)) →
            |f y| ≤ M x (htK (htfin.mem_toFinset.mp hx)) :=
        (ae_ball_iff tf.countable_toSet).mpr fun x hx =>
          hM x (htK (htfin.mem_toFinset.mp hx))
      filter_upwards [hae] with y hy hyK
      have hyU := htcov hyK
      rw [Set.mem_iUnion₂] at hyU
      obtain ⟨x, hxt, hyx⟩ := hyU
      have hxtf : x ∈ tf := htfin.mem_toFinset.mpr hxt
      have hxK : x ∈ K := htK hxt
      simp only [U, hxK, ↓reduceDIte, Metric.mem_ball, Real.dist_eq] at hyx
      calc |f y| ≤ M x hxK := hy x hxtf hyx
        _ ≤ Mval x := by simp [Mval, hxK]
        _ ≤ tf.sup' htn Mval := Finset.le_sup' Mval hxtf

private lemma continuous_finset_inf_dist (S' : Finset ℝ) (hS'ne : S'.Nonempty) :
    Continuous (fun x : ℝ => S'.inf' hS'ne (fun s => |x - s|)) := by
  induction hS'ne using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using (continuous_id.sub continuous_const).abs
  | cons a s ha hs ih =>
    have heq : (fun x : ℝ => (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun r => |x - r|)) =
        fun x : ℝ => min |x - a| (s.inf' hs (fun r => |x - r|)) := by
      ext x
      exact Finset.inf'_cons hs (fun r => |x - r|)
    rw [heq]
    exact ((continuous_id.sub continuous_const).abs).min ih

private lemma exists_weight_of_locallyEssBoundedExceptFinite (f : ℝ → ℝ)
    (hf0 : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ f x)
    (hloc : LocallyEssBoundedExceptFinite f) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) ∧
      {x ∈ Icc (0 : ℝ) 1 | w x = 0}.Finite ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), w x * f x ≤ M := by
  obtain ⟨S, hSfin, hSloc⟩ := hloc
  let S' : Finset ℝ := (hSfin.inter_of_left (Icc (0 : ℝ) 1)).toFinset
  have hS'_mem : ∀ x, x ∈ S' ↔ x ∈ S ∧ x ∈ Icc (0 : ℝ) 1 := by
    intro x; simp [S']
  by_cases hS'_empty : S' = ∅
  · have hloc_all : ∀ x ∈ Icc (0 : ℝ) 1, LocallyEssBoundedAt f x := by
      intro x hx
      apply hSloc x
      refine ⟨hx, fun hxS => ?_⟩
      have : x ∈ S' := (hS'_mem x).mpr ⟨hxS, hx⟩
      simp [hS'_empty] at this
    obtain ⟨M, hM0, hM⟩ := compact_essBound_of_local f isCompact_Icc hloc_all
    refine ⟨fun _ => 1, continuousOn_const, fun _ _ => zero_le_one, ?_, M, hM0, ?_⟩
    · simp
    · filter_upwards [hM, ae_restrict_mem measurableSet_Icc] with x hx hmem
      have := hx hmem
      rw [one_mul]
      exact (le_abs_self (f x)).trans this
  · have hS'ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'_empty
    let d : ℝ → ℝ := fun x => S'.inf' hS'ne (fun s => |x - s|)
    have hd_cont : Continuous d := continuous_finset_inf_dist S' hS'ne
    have hd_nonneg : ∀ x, 0 ≤ d x := fun x =>
      (Finset.le_inf'_iff hS'ne _).mpr fun s _ => abs_nonneg _
    have hd_eq_zero : ∀ x, d x = 0 ↔ x ∈ S' := by
      intro x
      constructor
      · intro hd0
        obtain ⟨s, hs, hds⟩ := Finset.exists_mem_eq_inf' hS'ne (fun s => |x - s|)
        dsimp only [d] at hd0
        rw [hd0] at hds
        have : x = s := sub_eq_zero.mp (abs_eq_zero.mp hds.symm)
        rwa [this]
      · intro hx
        exact le_antisymm ((Finset.inf'_le (fun s => |x - s|) hx).trans (by simp)) (hd_nonneg x)
    have hKn : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (1 : ℝ) / (n + 1 : ℝ) ≤ d t → |f t| ≤ M := by
      intro n
      let K : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | (1 : ℝ) / (n + 1 : ℝ) ≤ d x}
      have hK_comp : IsCompact K :=
        isCompact_Icc.of_isClosed_subset
          (isClosed_Icc.inter (isClosed_le continuous_const hd_cont))
          (fun x hx => hx.1)
      have hK_loc : ∀ x ∈ K, LocallyEssBoundedAt f x := by
        intro x hx
        apply hSloc x
        refine ⟨hx.1, fun hxS => ?_⟩
        have hxS' : x ∈ S' := (hS'_mem x).mpr ⟨hxS, hx.1⟩
        have hd0 : d x = 0 := (hd_eq_zero x).mpr hxS'
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith [hx.2]
      obtain ⟨M, hM0, hM⟩ := compact_essBound_of_local f hK_comp hK_loc
      refine ⟨M, hM0, ?_⟩
      filter_upwards [hM, ae_restrict_mem measurableSet_Icc] with t ht htmem hdt
      exact ht ⟨htmem, hdt⟩
    choose M hM0 hM using hKn
    let B : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 2), (1 + M j)
    have hB_pos : ∀ n, 1 ≤ B n := by
      intro n
      have h0 : 1 + M 0 ≤ ∑ j ∈ Finset.range (n + 2), (1 + M j) :=
        Finset.single_le_sum (f := fun j => 1 + M j) (fun j _ => by linarith [hM0 j])
          (Finset.mem_range.mpr (by omega))
      linarith [hM0 0]
    have hB_mono : Monotone B := by
      intro a b hab
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun j _ _ => by linarith [hM0 j])
    have hM_le_B : ∀ k, M (k + 1) ≤ B k := by
      intro k
      have h1 : 1 + M (k + 1) ≤ ∑ j ∈ Finset.range (k + 2), (1 + M j) :=
        Finset.single_le_sum (f := fun j => 1 + M j) (fun j _ => by linarith [hM0 j])
          (Finset.mem_range.mpr (by omega))
      linarith
    have hM0_le_B0 : M 0 ≤ B 0 := by
      have h1 : 1 + M 0 ≤ ∑ j ∈ Finset.range 2, (1 + M j) :=
        Finset.single_le_sum (f := fun j => 1 + M j) (fun j _ => by linarith [hM0 j])
          (Finset.mem_range.mpr (by omega))
      linarith
    let g : ℕ → ℝ → ℝ := fun n r =>
      (1 / ((2 : ℝ) ^ (n + 1) * B n)) * min 1 (max 0 ((n + 2 : ℝ) * r - 1))
    have hg_cont : ∀ n, Continuous (g n) := fun n =>
      continuous_const.mul (continuous_const.min (continuous_const.max
        ((continuous_const.mul continuous_id).sub continuous_const)))
    have hg_nonneg : ∀ n r, 0 ≤ g n r := by
      intro n r
      have hBn_pos : 0 < B n := by linarith [hB_pos n]
      refine mul_nonneg (by positivity) ?_
      exact le_min zero_le_one (le_max_left _ _)
    have hg_bound : ∀ n r, ‖g n r‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      intro n r
      rw [Real.norm_of_nonneg (hg_nonneg n r)]
      have hBn_pos : 0 < B n := by linarith [hB_pos n]
      have hmin : min (1 : ℝ) (max 0 ((n + 2 : ℝ) * r - 1)) ≤ 1 := min_le_left _ _
      have h1 : 1 / ((2 : ℝ) ^ (n + 1) * B n) ≤ 1 / (2 : ℝ) ^ (n + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [hB_pos n, pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1)]
      calc g n r ≤ 1 / ((2 : ℝ) ^ (n + 1) * B n) * 1 :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ ≤ 1 / (2 : ℝ) ^ (n + 1) := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [one_div_pow]
    have hsum_u : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun _ _ h => Nat.succ.inj h)
    let φ : ℝ → ℝ := fun r => ∑' n : ℕ, g n r
    have hφ_cont : Continuous φ := continuous_tsum hg_cont hsum_u hg_bound
    have hφ_nonneg : ∀ r, 0 ≤ φ r := fun r => tsum_nonneg (fun n => hg_nonneg n r)
    have hφ_zero : φ 0 = 0 := by
      have : ∀ n, g n 0 = 0 := fun n => by simp [g]
      simp [φ, this]
    have hφ_pos : ∀ r, 0 < r → 0 < φ r := by
      intro r hr
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
      have hBn_pos : 0 < B n := by linarith [hB_pos n]
      have hterm_pos : 0 < g n r := by
        refine mul_pos (by positivity) ?_
        refine lt_min zero_lt_one ?_
        refine lt_max_of_lt_right ?_
        have h1 : 1 / r < (n + 2 : ℝ) := by linarith
        have h2 : 1 < (n + 2 : ℝ) * r := by rwa [div_lt_iff₀ hr] at h1
        linarith
      have hsum_g : Summable (fun m => g m r) :=
        Summable.of_norm_bounded hsum_u (fun m => hg_bound m r)
      exact lt_of_lt_of_le hterm_pos (hsum_g.le_tsum n (fun m _ => hg_nonneg m r))
    let w : ℝ → ℝ := fun x => φ (d x)
    refine ⟨w, (hφ_cont.comp hd_cont).continuousOn, fun x _ => hφ_nonneg (d x), ?_, 1, zero_le_one, ?_⟩
    · have hzeros : {x ∈ Icc (0 : ℝ) 1 | w x = 0} = (S' : Set ℝ) := by
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, w]
        constructor
        · rintro ⟨hx, hwx⟩
          have hd0 : d x = 0 := by
            by_contra hne
            have hpos : 0 < d x := lt_of_le_of_ne (hd_nonneg x) (Ne.symm hne)
            exact (hφ_pos (d x) hpos).ne' hwx
          exact (hd_eq_zero x).mp hd0
        · intro hx
          refine ⟨((hS'_mem x).mp hx).2, ?_⟩
          rw [(hd_eq_zero x).mpr hx, hφ_zero]
      rw [hzeros]
      exact S'.finite_toSet
    · have hall : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          ∀ n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ≤ d t → |f t| ≤ M n :=
        ae_all_iff.mpr hM
      have hS'_null : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∉ (S' : Set ℝ) := by
        rw [ae_iff]
        have hsub : {t : ℝ | ¬ t ∉ (S' : Set ℝ)} = (S' : Set ℝ) := by ext t; simp
        rw [hsub]
        exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (S'.finite_toSet.measure_zero volume))
      filter_upwards [hf0, hall, hS'_null] with t hft0 htn htnotS'
      have hdt_pos : 0 < d t :=
        lt_of_le_of_ne (hd_nonneg t) (Ne.symm fun h0 => htnotS' ((hd_eq_zero t).mp h0))
      have hsum_g : Summable (fun n => g n (d t)) :=
        Summable.of_norm_bounded hsum_u (fun n => hg_bound n (d t))
      have htsum_half : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
        have hshift : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) =
            (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
          rw [← tsum_mul_left]; congr 1; ext n; ring
        rw [hshift, tsum_geometric_two]; norm_num
      by_cases hdt1 : 1 ≤ d t
      · have hft : f t ≤ M 0 := by
          have := htn 0 (by simpa using hdt1)
          exact (le_abs_self (f t)).trans this
        have hB0_pos : 0 < B 0 := by linarith [hB_pos 0]
        have hwle : w t ≤ 1 / B 0 := by
          have hterm_le : ∀ n, g n (d t) ≤ (1 / B 0) * (1 / 2 : ℝ) ^ (n + 1) := by
            intro n
            have hBn : B 0 ≤ B n := hB_mono (Nat.zero_le n)
            have hBn_pos : 0 < B n := by linarith [hB_pos n]
            have hmin : min (1 : ℝ) (max 0 ((n + 2 : ℝ) * d t - 1)) ≤ 1 := min_le_left _ _
            have h1 : 1 / ((2 : ℝ) ^ (n + 1) * B n) ≤ 1 / ((2 : ℝ) ^ (n + 1) * B 0) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hBn (by positivity))
            calc g n (d t) ≤ 1 / ((2 : ℝ) ^ (n + 1) * B n) * 1 :=
                  mul_le_mul_of_nonneg_left hmin (by positivity)
              _ ≤ 1 / ((2 : ℝ) ^ (n + 1) * B 0) := by linarith
              _ = (1 / B 0) * (1 / 2 : ℝ) ^ (n + 1) := by rw [one_div_pow]; ring
          have hsum_rhs : Summable (fun n : ℕ => (1 / B 0) * (1 / 2 : ℝ) ^ (n + 1)) :=
            hsum_u.mul_left _
          calc w t = ∑' n : ℕ, g n (d t) := rfl
            _ ≤ ∑' n : ℕ, (1 / B 0) * (1 / 2 : ℝ) ^ (n + 1) :=
                hsum_g.tsum_le_tsum hterm_le hsum_rhs
            _ = (1 / B 0) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := tsum_mul_left
            _ = 1 / B 0 := by rw [htsum_half, mul_one]
        calc w t * f t ≤ (1 / B 0) * M 0 :=
              mul_le_mul hwle hft hft0 (by positivity)
          _ ≤ (1 / B 0) * B 0 :=
              mul_le_mul_of_nonneg_left hM0_le_B0 (by positivity)
          _ = 1 := one_div_mul_cancel hB0_pos.ne'
      · push Not at hdt1
        have hinv_gt1 : 1 < 1 / d t := one_lt_one_div hdt_pos hdt1
        let m : ℕ := Nat.floor (1 / d t)
        have hm_pos : 1 ≤ m := Nat.le_floor (by simpa using hinv_gt1.le)
        let k : ℕ := m - 1
        have hk_eq : k + 1 = m := Nat.sub_add_cancel hm_pos
        have hdt_le : d t ≤ 1 / (k + 1 : ℝ) := by
          have h1 : (m : ℝ) ≤ 1 / d t := Nat.floor_le (by positivity)
          have h2 : (k + 1 : ℝ) = (m : ℝ) := by exact_mod_cast hk_eq
          rw [h2, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
          have h3 := (le_div_iff₀ hdt_pos).mp h1
          linarith
        have hdt_ge : 1 / ((k + 1 : ℕ) + 1 : ℝ) ≤ d t := by
          have h1 : 1 / d t < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / d t)
          have h2 : ((k + 1 : ℕ) + 1 : ℝ) = (m : ℝ) + 1 := by
            push_cast [← hk_eq]; ring
          rw [h2, div_le_iff₀ (by positivity)]
          have := (div_lt_iff₀ hdt_pos).mp h1
          linarith
        have hft : f t ≤ M (k + 1) := by
          have := htn (k + 1) hdt_ge
          exact (le_abs_self (f t)).trans this
        have hzero_lt : ∀ n < k, g n (d t) = 0 := by
          intro n hn
          have hle1 : (n + 2 : ℝ) * d t ≤ 1 := by
            have hn1 : (n + 2 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ k + 1)
            calc (n + 2 : ℝ) * d t ≤ (k + 1 : ℝ) * (1 / (k + 1 : ℝ)) :=
                  mul_le_mul hn1 hdt_le hdt_pos.le (by positivity)
              _ = 1 := mul_one_div_cancel (by positivity)
          have hmax : max (0 : ℝ) ((n + 2 : ℝ) * d t - 1) = 0 := max_eq_left (by linarith)
          simp [g, hmax]
        have hBk_pos : 0 < B k := by linarith [hB_pos k]
        have hwle : w t ≤ 1 / B k := by
          have hterm_le : ∀ n, g n (d t) ≤ (1 / B k) * (1 / 2 : ℝ) ^ (n + 1) := by
            intro n
            by_cases hnk : n < k
            · rw [hzero_lt n hnk]
              positivity
            · push Not at hnk
              have hBn : B k ≤ B n := hB_mono hnk
              have hBn_pos : 0 < B n := by linarith [hB_pos n]
              have hmin : min (1 : ℝ) (max 0 ((n + 2 : ℝ) * d t - 1)) ≤ 1 := min_le_left _ _
              have h1 : 1 / ((2 : ℝ) ^ (n + 1) * B n) ≤ 1 / ((2 : ℝ) ^ (n + 1) * B k) :=
                one_div_le_one_div_of_le (by positivity)
                  (mul_le_mul_of_nonneg_left hBn (by positivity))
              calc g n (d t) ≤ 1 / ((2 : ℝ) ^ (n + 1) * B n) * 1 :=
                    mul_le_mul_of_nonneg_left hmin (by positivity)
                _ ≤ 1 / ((2 : ℝ) ^ (n + 1) * B k) := by linarith
                _ = (1 / B k) * (1 / 2 : ℝ) ^ (n + 1) := by rw [one_div_pow]; ring
          have hsum_rhs : Summable (fun n : ℕ => (1 / B k) * (1 / 2 : ℝ) ^ (n + 1)) :=
            hsum_u.mul_left _
          calc w t = ∑' n : ℕ, g n (d t) := rfl
            _ ≤ ∑' n : ℕ, (1 / B k) * (1 / 2 : ℝ) ^ (n + 1) :=
                hsum_g.tsum_le_tsum hterm_le hsum_rhs
            _ = (1 / B k) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := tsum_mul_left
            _ = 1 / B k := by rw [htsum_half, mul_one]
        calc w t * f t ≤ (1 / B k) * M (k + 1) :=
              mul_le_mul hwle hft hft0 (by positivity)
          _ ≤ (1 / B k) * B k :=
              mul_le_mul_of_nonneg_left (hM_le_B k) (by positivity)
          _ = 1 := one_div_mul_cancel hBk_pos.ne'

private lemma fourierCoeffOn_trigPoly_sq_mul {d : ℕ} (b : Fin (d + 1) → ℂ)
    (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) (m : ℤ) :
    let P : ℝ → ℂ := fun x => ∑ r : Fin (d + 1), b r * fourier (r.val : ℤ) (x : UnitAddCircle)
    fourierCoeffOn h01 (fun x => ((‖P x‖ ^ 2 * f x : ℝ) : ℂ)) m =
      finiteFilter b (fourierCoeffOn h01 (fun x => (f x : ℂ))) m := by
  intro P
  have hf_int : Integrable (fun x : ℝ => (f x : ℂ)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [restrict_Ioc_eq_restrict_Icc]
    exact hf.ofReal.integrable one_le_two
  have hint_rs : ∀ r s : Fin (d + 1),
      Integrable (fun x : ℝ => b r * star (b s) *
        (fourier (-(m - ((r.val : ℤ) - (s.val : ℤ)))) (x : UnitAddCircle) * (f x : ℂ)))
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro r s
    refine (hf_int.bdd_mul
      (((fourier _).continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable)
      (Eventually.of_forall fun x => (norm_fourier_eq_one _ _).le)).const_mul _
  rw [fourierCoeffOn_zero_one]
  have hpoint : ∀ x : ℝ, fourier (-m) (x : UnitAddCircle) * ((‖P x‖ ^ 2 * f x : ℝ) : ℂ) =
      ∑ r : Fin (d + 1), ∑ s : Fin (d + 1),
        b r * star (b s) *
          (fourier (-(m - ((r.val : ℤ) - (s.val : ℤ)))) (x : UnitAddCircle) * (f x : ℂ)) := by
    intro x
    have hPsq : ((‖P x‖ ^ 2 : ℝ) : ℂ) = P x * star (P x) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hPprod : P x * star (P x) = ∑ r : Fin (d + 1), ∑ s : Fin (d + 1),
        (b r * fourier (r.val : ℤ) (x : UnitAddCircle)) *
          (star (fourier (s.val : ℤ) (x : UnitAddCircle)) * star (b s)) := by
      simp only [P, star_sum, star_mul]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [Complex.ofReal_mul, hPsq, hPprod]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have hf_eq : fourier (-(m - ((r.val : ℤ) - (s.val : ℤ)))) (x : UnitAddCircle) =
        fourier (-m) (x : UnitAddCircle) * fourier (r.val : ℤ) (x : UnitAddCircle) *
          star (fourier (s.val : ℤ) (x : UnitAddCircle)) := by
      rw [Complex.star_def, ← fourier_neg, ← fourier_add, ← fourier_add]
      congr 1; ring
    rw [hf_eq]
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => hint_rs r s)]
  simp_rw [integral_finsetSum _ (fun s _ => hint_rs _ s), integral_const_mul]
  rw [finiteFilter]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [fourierCoeffOn_zero_one]

private lemma sin_pi_ge_quad (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    2 * u * (1 - u) ≤ Real.sin (Real.pi * u) := by
  by_cases h : u ≤ 1 / 2
  · have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * u) (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [Real.pi_ne_zero]
    rw [h2] at h1
    nlinarith
  · push Not at h
    have h1 := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * (1 - u))
      (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * (1 - u)) = 2 * (1 - u) := by field_simp [Real.pi_ne_zero]
    have h3 : Real.sin (Real.pi * (1 - u)) = Real.sin (Real.pi * u) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [h2, h3] at h1
    nlinarith

private lemma norm_exp_sub_ge_poly (ζ : ℂ) :
    ∃ (q : Polynomial ℝ) (c : ℝ), q ≠ 0 ∧ 0 < c ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        c * |q.eval x| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - ζ‖ := by
  by_cases hnorm : ‖ζ‖ ≠ 1
  · refine ⟨1, |1 - ‖ζ‖|, one_ne_zero, abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hnorm)), fun x _ => ?_⟩
    simp only [Polynomial.eval_one, abs_one, mul_one]
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
      have : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    calc |1 - ‖ζ‖| = |‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ - ‖ζ‖| := by rw [hexp]
      _ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - ζ‖ := abs_norm_sub_norm_le _ _
  · push Not at hnorm
    by_cases hζ1 : ζ = 1
    · subst hζ1
      refine ⟨Polynomial.X * (1 - Polynomial.X), 4, ?_, by norm_num, fun x hx => ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval (1 / 2 : ℝ)) h0
        norm_num at this
      · have harg : (2 * Real.pi * Complex.I * (x : ℂ)) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one]
        have hsin0 : 0 ≤ Real.sin (Real.pi * x) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
            (by nlinarith [Real.pi_pos, hx.2])
        have hq0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
        simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
          abs_of_nonneg hq0]
        have hdiv : (2 * Real.pi * x) / 2 = Real.pi * x := by ring
        rw [hdiv, Real.norm_of_nonneg (by linarith)]
        linarith [sin_pi_ge_quad x hx.1 hx.2]
    · let θ : ℝ := Complex.arg ζ
      let a : ℝ := if 0 < θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
      have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg ζ
      have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi ζ
      have hθ_ne0 : θ ≠ 0 := by
        intro h0
        apply hζ1
        have h1 := Complex.norm_mul_exp_arg_mul_I ζ
        dsimp only [θ] at h0
        rw [hnorm, h0] at h1
        simpa using h1.symm
      have ha0 : 0 < a := by
        simp only [a]
        split_ifs with h
        · positivity [Real.pi_pos]
        · have : 0 < θ + 2 * Real.pi := by linarith [Real.pi_pos]
          positivity [Real.pi_pos]
      have ha1 : a < 1 := by
        simp only [a]
        split_ifs with h
        · rw [div_lt_one (by positivity [Real.pi_pos])]; linarith [Real.pi_pos]
        · push Not at h
          have hlt : θ < 0 := lt_of_le_of_ne h hθ_ne0
          rw [div_lt_one (by positivity [Real.pi_pos])]; linarith
      have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I ζ
        rw [hnorm] at h1
        simp only [Complex.ofReal_one, one_mul] at h1
        rw [← h1]
        simp only [a]
        split_ifs with h
        · congr 1
          dsimp only [θ]
          push_cast
          field_simp [Real.pi_ne_zero]
        · have h2 : 2 * Real.pi * Complex.I * (((θ + 2 * Real.pi) / (2 * Real.pi) : ℝ) : ℂ) =
              (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
            push_cast
            field_simp [Real.pi_ne_zero]
          rw [h2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      let η : ℝ := min a (1 - a)
      have hη_pos : 0 < η := lt_min ha0 (sub_pos.mpr ha1)
      refine ⟨Polynomial.X - Polynomial.C a, 4 * η, Polynomial.X_sub_C_ne_zero a,
        by positivity, fun x hx => ?_⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [hζ_eq]
      have hfac : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) *
            (Complex.exp (Complex.I * ((2 * Real.pi * (x - a) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hfac, norm_mul]
      have hexp_a : ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))‖ = 1 := by
        have : (2 * Real.pi * Complex.I * (a : ℂ)) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp_a, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one]
      have hdiv : (2 * Real.pi * (x - a)) / 2 = Real.pi * (x - a) := by ring
      rw [hdiv, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsin_abs : |Real.sin (Real.pi * (x - a))| = Real.sin (Real.pi * |x - a|) := by
        rcases le_total 0 (x - a) with hxa | hxa
        · rw [abs_of_nonneg hxa]
          have h1 : x - a ≤ 1 := by linarith [hx.2]
          exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
        · rw [abs_of_nonpos hxa]
          have harg : Real.pi * -(x - a) = -(Real.pi * (x - a)) := by ring
          rw [harg, Real.sin_neg]
          have h1 : -(x - a) ≤ 1 := by linarith [hx.1]
          have hsn : 0 ≤ -Real.sin (Real.pi * (x - a)) := by
            rw [← Real.sin_neg, ← harg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi
              (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
          rw [← abs_neg (Real.sin (Real.pi * (x - a))), abs_of_nonneg hsn]
      rw [hsin_abs]
      have habs_le : |x - a| ≤ 1 - η := by
        rw [abs_le]
        constructor
        · have : η ≤ 1 - a := min_le_right _ _
          linarith [hx.1]
        · have : η ≤ a := min_le_left _ _
          linarith [hx.2]
      have hquad := sin_pi_ge_quad |x - a| (abs_nonneg _) (by linarith)
      have h1sub : η ≤ 1 - |x - a| := by linarith
      nlinarith [abs_nonneg (x - a)]

private lemma norm_multiset_prod_ge_poly (s : Multiset ℂ) :
    ∃ (q : Polynomial ℝ) (c : ℝ), q ≠ 0 ∧ 0 < c ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        c * |q.eval x| ≤ ‖(s.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod.eval
          (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))‖ := by
  induction s using Multiset.induction with
  | empty =>
    exact ⟨1, 1, one_ne_zero, zero_lt_one, fun _ _ => by simp⟩
  | cons ζ s ih =>
    obtain ⟨q₁, c₁, hq₁, hc₁, h₁⟩ := norm_exp_sub_ge_poly ζ
    obtain ⟨q₂, c₂, hq₂, hc₂, h₂⟩ := ih
    refine ⟨q₁ * q₂, c₁ * c₂, mul_ne_zero hq₁ hq₂, mul_pos hc₁ hc₂, fun x hx => ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul, abs_mul]
    rw [show (c₁ * c₂) * (|q₁.eval x| * |q₂.eval x|) = (c₁ * |q₁.eval x|) * (c₂ * |q₂.eval x|) by ring]
    exact mul_le_mul (h₁ x hx) (h₂ x hx) (mul_nonneg hc₂.le (abs_nonneg _)) (norm_nonneg _)

theorem main_proof :
    ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ f x) →
      let c : ℤ → ℂ :=
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (fun x => (f x : ℂ))
      (∀ g : ℝ → ℝ, AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)) →
        ((∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), f x ≤ g x) ↔
          toeplitzBounded
            (fun m =>
              coeffConv
                (fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
                  (fun x => ((1 / (1 + |g x|) : ℝ) : ℂ)))
                c m -
              fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
                (fun x => ((g x / (1 + |g x|) : ℝ) : ℂ)) m)
            0)) ∧
      (LocallyEssBoundedExceptFinite f ↔
        ∃ w : ℝ → ℝ, ContinuousOn w (Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) ∧
          {x ∈ Icc (0 : ℝ) 1 | w x = 0}.Finite ∧
          ∃ M : ℝ, 0 ≤ M ∧
            toeplitzBounded
              (coeffConv
                (fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
                  (fun x => (w x : ℂ)))
                c)
              M) ∧
      ((∃ p q : Polynomial ℝ, q ≠ 0 ∧
          ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), f x ≤ p.eval x / q.eval x) ↔
        ∃ (d : ℕ) (b : Fin (d + 1) → ℂ) (M : ℝ),
          b ≠ 0 ∧ 0 ≤ M ∧ toeplitzBounded (finiteFilter b c) M) := by
  intro f hf hf0 c
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    let w₁ : ℝ → ℝ := fun x => 1 / (1 + |g x|)
    let w₀ : ℝ → ℝ := fun x => g x / (1 + |g x|)
    have hg_abs : AEStronglyMeasurable (fun x => |g x|) (volume.restrict (Icc (0 : ℝ) 1)) :=
      continuous_abs.comp_aestronglyMeasurable hg
    have hden_inv : AEStronglyMeasurable (fun x => (1 + |g x|)⁻¹) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (aestronglyMeasurable_const.add hg_abs).inv₀
    have hw₁_meas : AEStronglyMeasurable w₁ (volume.restrict (Icc (0 : ℝ) 1)) := by
      simpa [w₁, one_div] using hden_inv
    have hw₀_meas : AEStronglyMeasurable w₀ (volume.restrict (Icc (0 : ℝ) 1)) := by
      have hmul : AEStronglyMeasurable (fun x => g x * (1 + |g x|)⁻¹)
          (volume.restrict (Icc (0 : ℝ) 1)) := hg.mul hden_inv
      simpa [w₀, div_eq_mul_inv] using hmul
    have hw₁_bdd : ∀ x, ‖w₁ x‖ ≤ 1 := fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [abs_nonneg (g x)]) (by positivity)
    have hw₀_bdd : ∀ x, ‖w₀ x‖ ≤ 1 := fun x => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + |g x|)]
      exact div_le_one_of_le₀ (by linarith [abs_nonneg (g x)]) (by positivity)
    have hw₁_L2 : MemLp w₁ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      MemLp.of_bound hw₁_meas 1 (Eventually.of_forall hw₁_bdd)
    have hw₀_L2 : MemLp w₀ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      MemLp.of_bound hw₀_meas 1 (Eventually.of_forall hw₀_bdd)
    have hw₁f_L2 : MemLp (fun x => w₁ x * f x) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      hf.mul' (memLp_top_of_bound hw₁_meas 1 (Eventually.of_forall hw₁_bdd))
    have hh_L2 : MemLp (fun x => w₁ x * f x - w₀ x) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
      hw₁f_L2.sub hw₀_L2
    have hcoeff : fourierCoeffOn h01 (fun x => ((w₁ x * f x - w₀ x : ℝ) : ℂ)) =
        fun m => coeffConv (fourierCoeffOn h01 (fun x => (w₁ x : ℂ))) c m -
          fourierCoeffOn h01 (fun x => (w₀ x : ℂ)) m := by
      ext m
      have hsub : fourierCoeffOn h01 (fun x => ((w₁ x * f x - w₀ x : ℝ) : ℂ)) m =
          fourierCoeffOn h01 (fun x => ((w₁ x * f x : ℝ) : ℂ)) m -
          fourierCoeffOn h01 (fun x => (w₀ x : ℂ)) m := by
        simp only [fourierCoeffOn_zero_one, Complex.ofReal_sub, mul_sub]
        have hi1 : Integrable (fun x : ℝ => fourier (-m) (x : UnitAddCircle) * ((w₁ x * f x : ℝ) : ℂ))
            (volume.restrict (Ioc (0 : ℝ) 1)) := by
          have h1 : Integrable (fun x : ℝ => ((w₁ x * f x : ℝ) : ℂ)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
            rw [restrict_Ioc_eq_restrict_Icc]; exact hw₁f_L2.ofReal.integrable one_le_two
          exact h1.bdd_mul
            (((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable)
            (Eventually.of_forall fun x => (norm_fourier_eq_one (-m) _).le)
        have hi2 : Integrable (fun x : ℝ => fourier (-m) (x : UnitAddCircle) * (w₀ x : ℂ))
            (volume.restrict (Ioc (0 : ℝ) 1)) := by
          have h2 : Integrable (fun x : ℝ => (w₀ x : ℂ)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
            rw [restrict_Ioc_eq_restrict_Icc]; exact hw₀_L2.ofReal.integrable one_le_two
          exact h2.bdd_mul
            (((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable)
            (Eventually.of_forall fun x => (norm_fourier_eq_one (-m) _).le)
        exact integral_sub hi1 hi2
      rw [hsub, fourierCoeffOn_mul_eq_coeffConv w₁ f hw₁_L2 hf m]
    have hae_iff : (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), f x ≤ g x) ↔
        (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), w₁ x * f x - w₀ x ≤ 0) := by
      refine eventually_congr (Eventually.of_forall fun x => ?_)
      have hd : 0 < 1 + |g x| := by positivity
      simp only [w₁, w₀, one_div, sub_nonpos]
      rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hd]
    rw [hae_iff, toeplitzBounded_iff_ae_le _ hh_L2 0, hcoeff]
  · constructor
    · intro hloc
      obtain ⟨w, hw_cont, hw0, hw_fin, M, hM0, hwf⟩ :=
        exists_weight_of_locallyEssBoundedExceptFinite f hf0 hloc
      refine ⟨w, hw_cont, hw0, hw_fin, M, hM0, ?_⟩
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
      have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc (0 : ℝ) 1)) :=
        hw_cont.aestronglyMeasurable measurableSet_Icc
      have hw_bdd : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), ‖w x‖ ≤ C := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hC x hx
      have hw_L2 : MemLp w 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
        MemLp.of_bound hw_meas C hw_bdd
      have hwf_L2 : MemLp (fun x => w x * f x) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
        hf.mul' (memLp_top_of_bound hw_meas C hw_bdd)
      have hconv : fourierCoeffOn h01 (fun x => ((w x * f x : ℝ) : ℂ)) =
          coeffConv (fourierCoeffOn h01 (fun x => (w x : ℂ))) c := by
        ext m; exact fourierCoeffOn_mul_eq_coeffConv w f hw_L2 hf m
      rw [← hconv]
      exact (toeplitzBounded_iff_ae_le (fun x => w x * f x) hwf_L2 M).mp hwf
    · rintro ⟨w, hw_cont, hw0, hw_fin, M, hM0, ht⟩
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
      have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc (0 : ℝ) 1)) :=
        hw_cont.aestronglyMeasurable measurableSet_Icc
      have hw_bdd : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), ‖w x‖ ≤ C := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hC x hx
      have hw_L2 : MemLp w 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
        MemLp.of_bound hw_meas C hw_bdd
      have hwf_L2 : MemLp (fun x => w x * f x) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
        hf.mul' (memLp_top_of_bound hw_meas C hw_bdd)
      have hconv : fourierCoeffOn h01 (fun x => ((w x * f x : ℝ) : ℂ)) =
          coeffConv (fourierCoeffOn h01 (fun x => (w x : ℂ))) c := by
        ext m; exact fourierCoeffOn_mul_eq_coeffConv w f hw_L2 hf m
      rw [← hconv] at ht
      have hwf := (toeplitzBounded_iff_ae_le (fun x => w x * f x) hwf_L2 M).mpr ht
      refine ⟨{x ∈ Icc (0 : ℝ) 1 | w x = 0}, hw_fin, fun x hx => ?_⟩
      have hwx_pos : 0 < w x :=
        lt_of_le_of_ne (hw0 x hx.1) (Ne.symm fun h0 => hx.2 ⟨hx.1, h0⟩)
      have hcont_at := (Metric.continuousOn_iff.mp hw_cont) x hx.1 (w x / 2) (half_pos hwx_pos)
      obtain ⟨δ, hδ, hδw⟩ := hcont_at
      refine ⟨δ, hδ, 2 * M / w x, ?_⟩
      filter_upwards [hf0, hwf, ae_restrict_mem measurableSet_Icc] with t hft0 hwt hmem hdist
      have hwt_ge : w x / 2 ≤ w t := by
        have h1 := hδw t hmem (by simpa [Real.dist_eq] using hdist)
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      rw [abs_of_nonneg hft0]
      have hmul : (w x / 2) * f t ≤ M :=
        le_trans (mul_le_mul_of_nonneg_right hwt_ge hft0) hwt
      rw [le_div_iff₀ hwx_pos]
      linarith
  · constructor
    · rintro ⟨p, q, hq, hle⟩
      obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((p * q).continuous.continuousOn)
      have hq2f : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), (q.eval x) ^ 2 * f x ≤ max Mp 0 := by
        have hroots_null : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), q.eval x ≠ 0 := by
          have hfin : {x : ℝ | q.eval x = 0}.Finite := by
            have : {x : ℝ | q.eval x = 0} = (q.roots.toFinset : Set ℝ) := by
              ext x; simp [Polynomial.mem_roots hq]
            rw [this]; exact Finset.finite_toSet _
          rw [ae_iff]
          have hsub : {x : ℝ | ¬ q.eval x ≠ 0} = {x : ℝ | q.eval x = 0} := by ext x; simp
          rw [hsub]
          exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (hfin.measure_zero volume))
        filter_upwards [hle, hroots_null, ae_restrict_mem measurableSet_Icc] with x hx hqx hmem
        have hq2_pos : 0 ≤ (q.eval x) ^ 2 := sq_nonneg _
        have h1 : (q.eval x) ^ 2 * f x ≤ (q.eval x) ^ 2 * (p.eval x / q.eval x) :=
          mul_le_mul_of_nonneg_left hx hq2_pos
        have h2 : (q.eval x) ^ 2 * (p.eval x / q.eval x) = (p * q).eval x := by
          rw [Polynomial.eval_mul]; field_simp [hqx]
        have h3 : (p * q).eval x ≤ Mp :=
          (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMp x hmem)
        exact h1.trans (h2.le.trans (h3.trans (le_max_left _ _)))
      obtain ⟨r, hr_eq⟩ := Polynomial.prod_multiset_X_sub_C_dvd q
      have hr_ne : r ≠ 0 := fun h0 => hq (by rw [hr_eq, h0, mul_zero])
      have hr_no_root : ∀ x : ℝ, r.eval x ≠ 0 := by
        intro x hrx
        have hmem : x ∈ r.roots := (Polynomial.mem_roots hr_ne).mpr hrx
        have hcard : q.roots.card =
            (q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod.roots.card + r.roots.card := by
          conv_lhs => rw [hr_eq]
          rw [Polynomial.roots_mul (by rwa [← hr_eq]), Multiset.card_add]
        have hprod_roots : (q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod.roots = q.roots :=
          Polynomial.roots_multiset_prod_X_sub_C q.roots
        rw [hprod_roots] at hcard
        have hr0 : r.roots.card = 0 := by omega
        have hrpos : 0 < r.roots.card := Multiset.card_pos.mpr (by
          intro h0; rw [h0] at hmem; simp at hmem)
        omega
      have hr_pos_min : ∃ cr : ℝ, 0 < cr ∧ ∀ x ∈ Icc (0 : ℝ) 1, cr ≤ |r.eval x| := by
        obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn
          (Set.nonempty_Icc.mpr zero_le_one) (r.continuous.abs.continuousOn)
        exact ⟨|r.eval x0|, abs_pos.mpr (hr_no_root x0), fun x hx => hmin hx⟩
      obtain ⟨cr, hcr_pos, hcr⟩ := hr_pos_min
      let Q : Polynomial ℂ :=
        ((q.roots.map (fun a : ℝ => Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)))).map
          (fun z => Polynomial.X - Polynomial.C z)).prod
      have hQ_monic : Q.Monic := Polynomial.monic_multisetProd_X_sub_C _
      let d : ℕ := Q.natDegree
      let b : Fin (d + 1) → ℂ := fun k => Q.coeff k.val
      have hb_ne : b ≠ 0 := by
        intro h0
        have hcoeff : Q.coeff Q.natDegree = 0 := congrFun h0 ⟨d, Nat.lt_succ_self d⟩
        exact one_ne_zero (hQ_monic.symm.trans hcoeff)
      let P : ℝ → ℂ := fun x => ∑ k : Fin (d + 1), b k * fourier (k.val : ℤ) (x : UnitAddCircle)
      have hP_eq : ∀ x : ℝ, P x = Q.eval (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) := by
        intro x
        dsimp only [P, b, d]
        rw [Polynomial.eval_eq_sum_range,
          Fin.sum_univ_eq_sum_range (fun k => Q.coeff k * fourier (k : ℤ) (x : UnitAddCircle))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [fourier_coe_apply]
        congr 1
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have hP_le : ∀ x ∈ Icc (0 : ℝ) 1,
          ‖P x‖ ≤ ((2 * Real.pi) ^ q.roots.card / cr) * |q.eval x| := by
        intro x hx
        rw [hP_eq x]
        have hQ_eval : ‖Q.eval (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))‖ ≤
            (2 * Real.pi) ^ q.roots.card *
              |(q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod.eval x| := by
          have hind : ∀ s : Multiset ℝ,
              ‖((s.map (fun a : ℝ => Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)))).map
                  (fun z => Polynomial.X - Polynomial.C z)).prod.eval
                  (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))‖ ≤
                (2 * Real.pi) ^ s.card * |(s.map (fun a => Polynomial.X - Polynomial.C a)).prod.eval x| := by
            intro s
            induction s using Multiset.induction with
            | empty => simp
            | cons a s ih =>
              simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
                Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul, abs_mul,
                Multiset.card_cons, pow_succ]
              have hfac : ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) -
                  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))‖ ≤ 2 * Real.pi * |x - a| := by
                have hrew : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) -
                    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) =
                    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) *
                      (Complex.exp (Complex.I * ((2 * Real.pi * (x - a) : ℝ) : ℂ)) - 1) := by
                  rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring
                rw [hrew, norm_mul]
                have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))‖ = 1 := by
                  have : (2 * Real.pi * Complex.I * (a : ℂ)) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
                    push_cast; ring
                  rw [this, Complex.norm_exp_ofReal_mul_I]
                rw [hexp1, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
                  abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                have hsin := Real.abs_sin_le_abs (x := (2 * Real.pi * (x - a)) / 2)
                have hdiv : (2 * Real.pi * (x - a)) / 2 = Real.pi * (x - a) := by ring
                rw [hdiv, abs_mul, abs_of_pos Real.pi_pos] at hsin
                rw [hdiv]
                linarith
              calc ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) -
                    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))‖ *
                    ‖((s.map (fun a : ℝ => Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)))).map
                        (fun z => Polynomial.X - Polynomial.C z)).prod.eval
                      (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))‖
                  ≤ (2 * Real.pi * |x - a|) *
                      ((2 * Real.pi) ^ s.card * |(s.map (fun a => Polynomial.X - Polynomial.C a)).prod.eval x|) :=
                    mul_le_mul hfac ih (norm_nonneg _) (by positivity [Real.pi_pos])
                _ = (2 * Real.pi) ^ s.card * (2 * Real.pi) * (|x - a| *
                      |(s.map (fun a => Polynomial.X - Polynomial.C a)).prod.eval x|) := by ring
          exact hind q.roots
        have hq_abs : cr * |(q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod.eval x| ≤
            |q.eval x| := by
          conv_rhs => rw [hr_eq]
          rw [Polynomial.eval_mul, abs_mul, mul_comm cr]
          exact mul_le_mul_of_nonneg_left (hcr x hx) (abs_nonneg _)
        have hdiv_le : |(q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod.eval x| ≤
            |q.eval x| / cr := (le_div_iff₀ hcr_pos).mpr (by linarith)
        calc ‖Q.eval (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))‖
            ≤ (2 * Real.pi) ^ q.roots.card *
                |(q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod.eval x| := hQ_eval
          _ ≤ (2 * Real.pi) ^ q.roots.card * (|q.eval x| / cr) :=
                mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg (by positivity [Real.pi_pos]) _)
          _ = ((2 * Real.pi) ^ q.roots.card / cr) * |q.eval x| := by ring
      let Kconst : ℝ := (2 * Real.pi) ^ q.roots.card / cr
      let M : ℝ := Kconst ^ 2 * max Mp 0
      refine ⟨d, b, M, hb_ne, by positivity, ?_⟩
      have hP_cont : Continuous P := by
        refine continuous_finsetSum _ fun k _ => ?_
        exact continuous_const.mul ((fourier (k.val : ℤ)).continuous.comp (AddCircle.continuous_mk' _))
      have hPf_L2 : MemLp (fun x => ‖P x‖ ^ 2 * f x) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
        obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hP_cont.norm.pow 2).continuousOn
        refine hf.mul' (memLp_top_of_bound (hP_cont.norm.pow 2).aestronglyMeasurable CP ?_)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hCP x hx
      have hfilt : fourierCoeffOn h01 (fun x => ((‖P x‖ ^ 2 * f x : ℝ) : ℂ)) = finiteFilter b c := by
        ext m; exact fourierCoeffOn_trigPoly_sq_mul b f hf m
      rw [← hfilt, ← toeplitzBounded_iff_ae_le (fun x => ‖P x‖ ^ 2 * f x) hPf_L2 M]
      filter_upwards [hf0, hq2f, ae_restrict_mem measurableSet_Icc] with x hfx0 hqx hmem
      have hP2 : ‖P x‖ ^ 2 ≤ Kconst ^ 2 * (q.eval x) ^ 2 := by
        have h1 := hP_le x hmem
        have h2 : ‖P x‖ ^ 2 ≤ (Kconst * |q.eval x|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        simpa [mul_pow, sq_abs] using h2
      calc ‖P x‖ ^ 2 * f x ≤ (Kconst ^ 2 * (q.eval x) ^ 2) * f x :=
            mul_le_mul_of_nonneg_right hP2 hfx0
        _ = Kconst ^ 2 * ((q.eval x) ^ 2 * f x) := by ring
        _ ≤ Kconst ^ 2 * max Mp 0 := mul_le_mul_of_nonneg_left hqx (sq_nonneg _)
    · rintro ⟨d, b, M, hb_ne, hM0, ht⟩
      let P : ℝ → ℂ := fun x => ∑ k : Fin (d + 1), b k * fourier (k.val : ℤ) (x : UnitAddCircle)
      have hP_cont : Continuous P := by
        refine continuous_finsetSum _ fun k _ => ?_
        exact continuous_const.mul ((fourier (k.val : ℤ)).continuous.comp (AddCircle.continuous_mk' _))
      have hPf_L2 : MemLp (fun x => ‖P x‖ ^ 2 * f x) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
        obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hP_cont.norm.pow 2).continuousOn
        refine hf.mul' (memLp_top_of_bound (hP_cont.norm.pow 2).aestronglyMeasurable CP ?_)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hCP x hx
      have hfilt : fourierCoeffOn h01 (fun x => ((‖P x‖ ^ 2 * f x : ℝ) : ℂ)) = finiteFilter b c := by
        ext m; exact fourierCoeffOn_trigPoly_sq_mul b f hf m
      rw [← hfilt] at ht
      have hP2f := (toeplitzBounded_iff_ae_le (fun x => ‖P x‖ ^ 2 * f x) hPf_L2 M).mpr ht
      let Q : Polynomial ℂ := ∑ k : Fin (d + 1), Polynomial.C (b k) * Polynomial.X ^ k.val
      have hQ_ne : Q ≠ 0 := by
        intro h0
        apply hb_ne
        ext k
        have hk : Q.coeff k.val = b k := by
          simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            have : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
            simp [this]
          · intro hk'; exact absurd (Finset.mem_univ k) hk'
        simp [← hk, h0]
      have hP_eq : ∀ x : ℝ, P x = Q.eval (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) := by
        intro x
        simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, fourier_coe_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have hsplit := (IsAlgClosed.splits Q).eq_prod_roots
      obtain ⟨q, cq, hq_ne, hcq_pos, hq_le⟩ := norm_multiset_prod_ge_poly Q.roots
      have hlc_pos : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
      let Ctot : ℝ := (‖Q.leadingCoeff‖ * cq) ^ 2
      have hCtot_pos : 0 < Ctot := by positivity
      refine ⟨Polynomial.C (M / Ctot), q ^ 2, pow_ne_zero 2 hq_ne, ?_⟩
      have hroots_null : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), q.eval x ≠ 0 := by
        have hfin : {x : ℝ | q.eval x = 0}.Finite := by
          have : {x : ℝ | q.eval x = 0} = (q.roots.toFinset : Set ℝ) := by
            ext x; simp [Polynomial.mem_roots hq_ne]
          rw [this]; exact Finset.finite_toSet _
        rw [ae_iff]
        have hsub : {x : ℝ | ¬ q.eval x ≠ 0} = {x : ℝ | q.eval x = 0} := by ext x; simp
        rw [hsub]
        exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (hfin.measure_zero volume))
      filter_upwards [hf0, hP2f, hroots_null, ae_restrict_mem measurableSet_Icc] with x hfx0 hPx hqx hmem
      have hlb : ‖Q.leadingCoeff‖ * cq * |q.eval x| ≤ ‖P x‖ := by
        rw [hP_eq x]
        conv_rhs => rw [hsplit]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hq_le x hmem) (norm_nonneg _)
      have hlb2 : Ctot * (q.eval x) ^ 2 ≤ ‖P x‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hlb 2
        simpa [Ctot, mul_pow, sq_abs] using h1
      have hq2_pos : 0 < (q.eval x) ^ 2 := sq_pos_of_ne_zero hqx
      simp only [Polynomial.eval_C, Polynomial.eval_pow]
      rw [le_div_iff₀ hq2_pos, le_div_iff₀ hCtot_pos]
      have hmul : Ctot * (q.eval x) ^ 2 * f x ≤ M :=
        le_trans (mul_le_mul_of_nonneg_right hlb2 hfx0) hPx
      linarith

end OMA.P_mo_260502_c3

theorem OMA.solution : type_of% @OMA.S_mo_260502_c3.main :=
  OMA.P_mo_260502_c3.main_proof
