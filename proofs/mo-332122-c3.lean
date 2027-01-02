import OMAStatements.S_mo_332122_c3

/-!
Proof of the full periodic Gagliardo-Nirenberg interpolation inequalities in H^1_T(R^n)
for all dimensions n >= 1 and all admissible exponents r, extending the PeriodicH1
setup of mo-332122-c2.

Strategy:
1. Establish the Loomis-Whitney inequality on R^n (n >= 2) and deduce the sharp
   cube W^{1,1}(Q) -> L^{n/(n-1)}(Q) inequality on Q = [0, T]^n with constant 1.
2. Apply it to the smooth regularizations (||v||^2 + eps^2)^(p/2) and send eps -> 0+
   to obtain the master power-gradient bound for C^1 functions on Q.
3. Deduce the smooth Gagliardo-Nirenberg inequality with T-independent constant:
   - n = 1: direct 1D FTC bound for r = infinity, then interpolation for 2 <= r < infinity.
   - n = 2: master bound with p = r/2 plus Holder interpolation for r >= 4, then
     interpolation between L^2 and L^4 for 2 <= r < 4.
   - n >= 3: master bound with p = 2(n-1)/(n-2) for the critical Sobolev exponent
     2* = 2n/(n-2), then Holder interpolation between L^2 and L^{2*} for 2 <= r <= 2*.
4. Prove the Poincare inequality on Q = [0, T]^n by induction on n for mean-zero C^1 functions.
5. Pass from the approximating C^1 periodic sequence in PeriodicH1 to u by extracting
   an a.e.-convergent subsequence and applying Fatou / essential-supremum lower
   semicontinuity (and mean-value subtraction in the mean-zero case).
-/

namespace OMA.P_mo_332122_c3

open OMA.S_mo_332122_c3 MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Section 1: Cube, measure, and gradient helpers -/

private def cube (n : ℕ) (T : ℝ) : Set (X n) :=
  Set.Icc (0 : X n) (fun _ => T)

private lemma cell_eq (n : ℕ) (T : ℝ) : cell n T = volume.restrict (cube n T) := rfl

private lemma measurableSet_cube (n : ℕ) (T : ℝ) : MeasurableSet (cube n T) :=
  measurableSet_Icc

private lemma isCompact_cube (n : ℕ) (T : ℝ) : IsCompact (cube n T) :=
  isCompact_Icc

private lemma zero_mem_cube (n : ℕ) {T : ℝ} (hT : 0 < T) : (0 : X n) ∈ cube n T :=
  ⟨fun _ => le_rfl, fun _ => hT.le⟩

private lemma cube_eq_pi (n : ℕ) (T : ℝ) :
    cube n T = Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) T) := by
  ext x
  simp [cube, Set.mem_Icc, Pi.le_def]

private lemma volume_cube (n : ℕ) {T : ℝ} (_hT : 0 < T) :
    volume (cube n T) = (ENNReal.ofReal T) ^ n := by
  rw [cube_eq_pi, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

private lemma volume_cube_lt_top (n : ℕ) {T : ℝ} (hT : 0 < T) :
    volume (cube n T) < ∞ := by
  rw [volume_cube n hT]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private lemma isFiniteMeasure_cell (n : ℕ) {T : ℝ} (hT : 0 < T) :
    IsFiniteMeasure (cell n T) := by
  refine ⟨?_⟩
  rw [cell_eq, Measure.restrict_apply_univ]
  exact volume_cube_lt_top n hT

private lemma insertNth_mem_cube_iff {m : ℕ} (k : Fin (m + 1)) (T : ℝ) (t : ℝ) (y : X m) :
    k.insertNth (α := fun _ => ℝ) t y ∈ cube (m + 1) T ↔
      t ∈ Set.Icc (0 : ℝ) T ∧ y ∈ cube m T := by
  simp only [cube, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
  constructor
  · intro ⟨h0, hT⟩
    refine ⟨⟨?_, ?_⟩, fun j => ?_, fun j => ?_⟩
    · simpa using h0 k
    · simpa using hT k
    · simpa using h0 (k.succAbove j)
    · simpa using hT (k.succAbove j)
  · intro ⟨⟨ht0, htT⟩, hy0, hyT⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rcases eq_or_ne i k with rfl | hne
      · simpa using ht0
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simpa using hy0 j
    · rcases eq_or_ne i k with rfl | hne
      · simpa using htT
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simpa using hyT j

private lemma gradVec_apply_le {n : ℕ} (L : X n →L[ℝ] ℂ) (i : Fin n) :
    ‖L (Pi.single i (1 : ℝ))‖ ≤ ‖gradVec L‖ := by
  simpa [gradVec] using PiLp.norm_apply_le (gradVec L) i

private lemma gradVec_sub {n : ℕ} (A B : X n →L[ℝ] ℂ) :
    gradVec (A - B) = gradVec A - gradVec B := by
  ext i
  simp [gradVec]

private lemma norm_gradVec_le {n : ℕ} (L : X n →L[ℝ] ℂ) :
    ‖gradVec L‖ ≤ Real.sqrt n * ‖L‖ := by
  rw [gradVec, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖L (Pi.single i (1 : ℝ))‖ ^ 2 ≤ (n : ℝ) * ‖L‖ ^ 2 := by
    calc ∑ i : Fin n, ‖L (Pi.single i (1 : ℝ))‖ ^ 2
        ≤ ∑ _i : Fin n, ‖L‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖L (Pi.single i (1 : ℝ))‖ ≤ ‖L‖ := by
            have hsing : ‖(Pi.single i (1 : ℝ) : X n)‖ = 1 := by
              rw [Pi.norm_single, Real.norm_eq_abs, abs_one]
            simpa [hsing] using L.le_opNorm (Pi.single i (1 : ℝ))
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (n : ℝ) * ‖L‖ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, ‖L (Pi.single i (1 : ℝ))‖ ^ 2)
      ≤ Real.sqrt ((n : ℝ) * ‖L‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * Real.sqrt (‖L‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt n * ‖L‖ := by rw [Real.sqrt_sq (norm_nonneg L)]

private lemma enorm_gradVec_sq_eq {n : ℕ} (L : X n →L[ℝ] ℂ) :
    ‖gradVec L‖ₑ ^ (2 : ℝ) = ∑ i : Fin n, ‖L (Pi.single i (1 : ℝ))‖ₑ ^ (2 : ℝ) := by
  have hreal : ‖gradVec L‖ ^ 2 = ∑ i : Fin n, ‖L (Pi.single i (1 : ℝ))‖ ^ 2 := by
    rw [gradVec, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h2 : ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z ^ (2 : ℕ) := fun z => ENNReal.rpow_two z
  simp_rw [h2, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, hreal]

private lemma continuous_gradVec {n : ℕ} :
    Continuous (gradVec (n := n)) := by
  have h : Continuous (fun L : X n →L[ℝ] ℂ => fun i : Fin n => L (Pi.single i (1 : ℝ))) :=
    continuous_pi fun i => continuous_id.clm_apply continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp h

private lemma continuous_gradVec_fderiv {n : ℕ} {v : X n → ℂ} (hv : ContDiff ℝ 1 v) :
    Continuous (fun x => gradVec (fderiv ℝ v x)) :=
  continuous_gradVec.comp (hv.continuous_fderiv one_ne_zero)

private lemma eLpNorm_lt_top_of_continuous {n : ℕ} {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] {f : X n → E} (hf : Continuous f) (p : ℝ≥0∞) :
    eLpNorm f p (cell n T) < ∞ := by
  have := isFiniteMeasure_cell n hT
  obtain ⟨M, hM⟩ := (isCompact_cube n T).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (zero_mem_cube n hT))
  have hle : eLpNorm f p (cell n T) ≤ eLpNorm (fun _ : X n => M) p (cell n T) := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_cube n T)] with x hx
    rw [Real.norm_of_nonneg hM0]
    exact hM x hx
  refine lt_of_le_of_lt hle ?_
  exact (memLp_const M).eLpNorm_lt_top

private lemma eLpNorm_ofReal_eq {n : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (f : X n → E) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) (cell n T) =
      (∫⁻ x in cube n T, ‖f x‖ₑ ^ p) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hpT : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT, ENNReal.toReal_ofReal hp.le, cell_eq]

private lemma eLpNorm_two_eq {n : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    (f : X n → E) :
    eLpNorm f 2 (cell n T) = (∫⁻ x in cube n T, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, eLpNorm_ofReal_eq f (by norm_num)]

private lemma eLpNorm_two_le_mul_of_pointwise {n : ℕ} {T : ℝ}
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : X n → E} {g : X n → F} {c : ℝ} (hc : 0 ≤ c) (hle : ∀ x, ‖f x‖ ≤ c * ‖g x‖) :
    eLpNorm f 2 (cell n T) ≤ ENNReal.ofReal c * eLpNorm g 2 (cell n T) := by
  rw [eLpNorm_two_eq, eLpNorm_two_eq]
  have hpt : ∀ x, ‖f x‖ₑ ^ (2 : ℝ) ≤ (ENNReal.ofReal c) ^ (2 : ℝ) * ‖g x‖ₑ ^ (2 : ℝ) := fun x => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have := ENNReal.ofReal_le_ofReal (hle x)
    rw [ENNReal.ofReal_mul hc, ofReal_norm, ofReal_norm] at this
    exact this
  have hint : ∫⁻ x in cube n T, ‖f x‖ₑ ^ (2 : ℝ) ≤
      (ENNReal.ofReal c) ^ (2 : ℝ) * ∫⁻ x in cube n T, ‖g x‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
    exact lintegral_mono hpt
  have hrt := ENNReal.rpow_le_rpow hint (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul] at hrt
  simpa using hrt

private lemma gnTheta_bounds {n : ℕ} (hn : 1 ≤ n) {r : ℝ≥0∞} (hr : AdmissibleExp n r) :
    0 ≤ gnTheta n r ∧ gnTheta n r ≤ 1 := by
  rcases hr with ⟨hr2, hcase⟩
  have hinv_le : (r⁻¹).toReal ≤ 1 / 2 := by
    have hle : r⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 hr2
    have h2ne : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
    have := ENNReal.toReal_mono h2ne hle
    simpa [ENNReal.toReal_inv] using this
  have hθ0 : 0 ≤ gnTheta n r := by
    dsimp [gnTheta]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  refine ⟨hθ0, ?_⟩
  rcases hcase with rfl | ⟨rfl, _⟩ | ⟨hn3, hrq⟩
  · dsimp [gnTheta]
    have : 0 ≤ (r⁻¹).toReal := ENNReal.toReal_nonneg
    linarith
  · dsimp [gnTheta]
    have : 0 ≤ (r⁻¹).toReal := ENNReal.toReal_nonneg
    linarith
  · dsimp [gnTheta]
    set q : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)
    have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hnm2 : (0 : ℝ) < n - 2 := by linarith
    have hn_pos : (0 : ℝ) < n := by linarith
    have hq0 : 0 < q := by dsimp [q]; positivity
    have hinv_ge : (ENNReal.ofReal q)⁻¹ ≤ r⁻¹ := ENNReal.inv_le_inv.2 hrq
    have hr0 : r ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hr2).ne'
    have hinv_ne : r⁻¹ ≠ ∞ := by simp [hr0]
    have hge := ENNReal.toReal_mono hinv_ne hinv_ge
    rw [← ENNReal.ofReal_inv_of_pos hq0, ENNReal.toReal_ofReal (inv_nonneg.2 hq0.le)] at hge
    have hcalc : (n : ℝ) * (1 / 2 - q⁻¹) = 1 := by
      dsimp [q]; field_simp; ring
    nlinarith

/-! ### Section 2: Loomis-Whitney inequality and cube W^{1,1} -> L^{n/(n-1)} bound -/

private lemma lw_pa {m : ℕ} (i : Fin (m + 1)) :
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    MeasurePreserving e (.prod volume volume) volume ∧ MeasurableEmbedding e :=
  ⟨(volume_preserving_piFinSuccAbove _ i).symm, MeasurableEquiv.measurableEmbedding _⟩

private lemma lw_hq (m : ℕ) {k : ℕ} {α : Type*} [MeasurableSpace α] {M : Measure α}
    {u : α → ℝ≥0∞} (U : Measurable u) {v : Fin k → α → ℝ≥0∞} (V : ∀ j, Measurable (v j)) :
    let p : ℝ := ↑(m + 2); let s : ℝ := ↑(m + 1)
    (∫⁻ a, u a ^ p⁻¹ * ∏ j, v j a ^ p⁻¹ ∂M) ^ (m + 2) ≤
      (∫⁻ a, u a ∂M) * (∫⁻ a, ∏ j, v j a ^ s⁻¹ ∂M) ^ (m + 1) := by
  intro p s; set q := p / s
  have S : 0 < s := Nat.cast_pos.2 m.succ_pos
  have P : 0 < p := Nat.cast_pos.2 (m + 1).succ_pos
  have C : p.HolderConjugate q := (Real.holderConjugate_iff.2 ⟨(one_lt_div S).2
    (by dsimp [s, p]; push_cast; linarith), by dsimp [q, p, s]; field_simp; push_cast; ring⟩).symm
  rw [← ENNReal.rpow_natCast]
  refine (ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq M C
    (U.pow_const _).aemeasurable
    (Finset.measurable_prod _ fun j _ => (V j).pow_const _).aemeasurable) P.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ P.le, ← ENNReal.rpow_mul, one_div_mul_cancel P.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul, one_div_div, div_mul_cancel₀ _ P.ne',
    ENNReal.rpow_natCast]
  exact congrArg₂ _ (lintegral_congr fun _ => by
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ P.ne', ENNReal.rpow_one]) (congrArg (· ^ _)
    (lintegral_congr fun _ => (ENNReal.prod_rpow_of_nonneg (div_pos P S).le).symm.trans
      (Finset.prod_congr rfl fun _ _ => by
        rw [← ENNReal.rpow_mul, div_eq_mul_inv, inv_mul_cancel_left₀ P.ne'])))

private lemma lw_hl : ∀ d (f : Fin (d + 1) → ℝ → ℝ≥0∞), (∀ j, Measurable (f j)) →
    (∫⁻ a, ∏ j, f j a ^ ((d + 1 : ℕ) : ℝ)⁻¹) ^ (d + 1) ≤ ∏ j, ∫⁻ a, f j a
  | 0, _, _ => by simp
  | m + 1, f, hf => by
      rw [lintegral_congr fun _ => (Fin.prod_univ_castSucc _).trans (mul_comm _ _),
        Fin.prod_univ_castSucc, mul_comm]
      exact (lw_hq m (hf _) fun _ => hf _).trans (mul_le_mul_right (lw_hl m _ fun _ => hf _) _)

private lemma lw_ineq : ∀ d (g : Fin (d + 2) → (Fin (d + 1) → ℝ) → ℝ≥0∞), (∀ k, Measurable (g k)) →
    (∫⁻ x : Fin (d + 2) → ℝ, ∏ k, g k (k.removeNth x) ^ ((d + 1 : ℕ) : ℝ)⁻¹) ^ (d + 1) ≤
      ∏ k, ∫⁻ y, g k y
  | 0, g, C => by
      obtain ⟨P, E⟩ := lw_pa (1 : Fin 2)
      have B : Measurable fun t : ℝ => g 0 fun _ => t :=
        (C 0).comp (measurable_pi_lambda _ fun _ => measurable_id)
      rw [pow_one, ← P.lintegral_comp_emb E, lintegral_congr fun p : ℝ × (Fin 1 → ℝ) =>
        show _ = g 0 (fun _ => p.1) * g 1 p.2 by
          rw [Fin.prod_univ_two]; simp only [zero_add, Nat.cast_one, inv_one, ENNReal.rpow_one]
          congr 2 <;> exact funext fun i => by rw [show i = 0 from Fin.ext (by omega)]; rfl,
        lintegral_prod (fun p : ℝ × (Fin 1 → ℝ) => g 0 (fun _ => p.1) * g 1 p.2)
          ((B.comp measurable_fst).mul ((C 1).comp measurable_snd)).aemeasurable,
        Fin.prod_univ_two]
      simp only [lintegral_const_mul _ (C 1)]
      rw [lintegral_mul_const _ B,
        show (∫⁻ t : ℝ, g 0 fun _ => t) = ∫⁻ y : Fin 1 → ℝ, g 0 y from
          (volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp_emb
            (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding (g 0)]
  | m + 1, g, C => by
      let p : ℝ := ↑(m + 2); have Q : 0 < p := by positivity
      set L := Fin.last (m + 2); set I := Fin.last (m + 1)
      obtain ⟨P, E⟩ := lw_pa L; obtain ⟨M, F⟩ := lw_pa I
      let G (j : Fin (m + 2)) z := ∫⁻ t, g j.castSucc (I.insertNth t z)
      have H (j) : Measurable (G j) := ((C _).comp F.measurable).lintegral_prod_left'
      rw [← P.lintegral_comp_emb E]
      refine ((pow_le_pow_left' ((lintegral_prod_symm _
        (Finset.measurable_prod _ fun k _ => ((C k).comp (measurable_pi_lambda _ fun _ =>
          (measurable_pi_apply _).comp E.measurable)).pow_const _).aemeasurable).trans_le
        (lintegral_mono fun y : Fin (m + 2) → ℝ => show _ ≤ g L y ^ p⁻¹ *
          ∏ j, G j (j.removeNth y) ^ p⁻¹ from ?_)) _).trans (lw_hq m (C L) fun j => (H j).comp
        (measurable_pi_lambda _ fun r => measurable_pi_apply (j.succAbove r)))).trans ?_
      · have A (j : Fin (m + 2)) : Measurable fun t => g j.castSucc (I.insertNth t
          (j.removeNth y)) := (C _).comp (F.measurable.comp (measurable_id.prodMk
          (measurable_const (a := j.removeNth y))))
        change (∫⁻ t, ∏ k, g k (k.removeNth (L.insertNth (α := fun _ => ℝ) t y)) ^ p⁻¹) ≤ _
        rw [lintegral_congr fun t => show _ = g L y ^ p⁻¹ * ∏ j : Fin (m + 2),
          g j.castSucc (I.insertNth t (j.removeNth y)) ^ p⁻¹ by
          rw [Fin.prod_univ_castSucc, mul_comm, L.removeNth_insertNth]
          exact congrArg (_ * ·)
            (Finset.prod_congr rfl fun _ _ => congrArg (· ^ p⁻¹) (congrArg _ (funext
              (Fin.lastCases (by simp [L, I, Fin.removeNth]) fun _ => by
                simp [L, I, Fin.removeNth, Fin.castSucc_succAbove_castSucc])))),
          lintegral_const_mul _ (Finset.measurable_prod _ fun j _ => (A j).pow_const _)]
        refine mul_le_mul_right ((le_of_eq ?_).trans ((ENNReal.rpow_le_rpow (lw_hl (m + 1) _ A)
          (inv_nonneg.2 Q.le)).trans_eq (ENNReal.prod_rpow_of_nonneg (inv_nonneg.2 Q.le)).symm)) _
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ Q.ne', ENNReal.rpow_one]
      · rw [mul_comm, Fin.prod_univ_castSucc]
        exact mul_le_mul_left ((lw_ineq m G H).trans_eq
          (Fintype.prod_congr _ _ fun _ => (lintegral_prod_symm _
            ((C _).comp F.measurable).aemeasurable).symm.trans (M.lintegral_comp_emb F _))) _

private lemma complex_norm_sq_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (f t).re * f'.re + 2 * (f t).im * f'.im) t := by
  have hre : HasDerivAt (fun s => (f s).re) f'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s => (f s).im) f'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : (fun s => ‖f s‖ ^ 2) = (fun s => (f s).re ^ 2 + (f s).im ^ 2) := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  have h1 : HasDerivAt (fun s => (f s).re ^ 2 + (f s).im ^ 2)
      ((2 : ℕ) * (f t).re ^ (2 - 1) * f'.re + (2 : ℕ) * (f t).im ^ (2 - 1) * f'.im) t :=
    (hre.pow 2).add (him.pow 2)
  exact h1.congr_deriv (by norm_num)

private lemma abs_two_re_im_le (z w : ℂ) :
    |2 * z.re * w.re + 2 * z.im * w.im| ≤ 2 * ‖z‖ * ‖w‖ := by
  have hsq : (2 * z.re * w.re + 2 * z.im * w.im) ^ 2 ≤ (2 * ‖z‖ * ‖w‖) ^ 2 := by
    have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hcalc : (2 * ‖z‖ * ‖w‖) ^ 2 = 4 * ‖z‖ ^ 2 * ‖w‖ ^ 2 := by ring
    rw [hcalc, hz, hw]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have hnn : 0 ≤ 2 * ‖z‖ * ‖w‖ := by positivity
  nlinarith [sq_abs (2 * z.re * w.re + 2 * z.im * w.im), abs_nonneg (2 * z.re * w.re + 2 * z.im * w.im)]

private lemma insertNth_line {m : ℕ} (k : Fin (m + 1)) (y : X m) (t : ℝ) :
    k.insertNth (α := fun _ => ℝ) t y =
      k.insertNth (α := fun _ => ℝ) 0 y + t • Pi.single k (1 : ℝ) := by
  ext i
  rcases eq_or_ne i k with rfl | hne
  · simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    simp [Fin.succAbove_ne]

private lemma hasDerivAt_insertNth {m : ℕ} (k : Fin (m + 1)) (y : X m) (t : ℝ) :
    HasDerivAt (fun s => k.insertNth (α := fun _ => ℝ) s y) (Pi.single k (1 : ℝ)) t := by
  have heq : (fun s => k.insertNth (α := fun _ => ℝ) s y) =
      (fun s => k.insertNth (α := fun _ => ℝ) 0 y + s • Pi.single k (1 : ℝ)) :=
    funext (insertNth_line k y)
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single k (1 : ℝ))).const_add
    (k.insertNth (α := fun _ => ℝ) 0 y)

private lemma ftc_abs_le_Icc {T a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    {φ df g : ℝ → ℝ} (hd : ∀ s, HasDerivAt φ (df s) s) (hdf : Continuous df)
    (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s) (hle : ∀ s, |df s| ≤ g s) :
    |φ b - φ a| ≤ ∫ s in Set.Icc 0 T, g s := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hdf.intervalIntegrable a b)]
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono hdf.norm.integrableOn_Ioc hg.integrableOn_Ioc hle).trans ?_
    exact setIntegral_mono_set hg.integrableOn_Icc (Eventually.of_forall hg0)
      (Eventually.of_forall fun s hs => ⟨le_trans ha.1 hs.1.le, le_trans hs.2 hb.2⟩)
  · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hba,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono hdf.norm.integrableOn_Ioc hg.integrableOn_Ioc hle).trans ?_
    exact setIntegral_mono_set hg.integrableOn_Icc (Eventually.of_forall hg0)
      (Eventually.of_forall fun s hs => ⟨le_trans hb.1 hs.1.le, le_trans hs.2 ha.2⟩)

private lemma ftc_norm_le_Icc {T a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    {φ df : ℝ → ℂ} (hd : ∀ s, HasDerivAt φ (df s) s) (hdf : Continuous df) :
    ‖φ b - φ a‖ ≤ ∫ s in Set.Icc 0 T, ‖df s‖ := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hdf.intervalIntegrable a b)]
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_set hdf.norm.integrableOn_Icc
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun s hs => ⟨le_trans ha.1 hs.1.le, le_trans hs.2 hb.2⟩)
  · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hba]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_set hdf.norm.integrableOn_Icc
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun s hs => ⟨le_trans hb.1 hs.1.le, le_trans hs.2 ha.2⟩)

private lemma cube_slice_bound_rpow {m : ℕ} {T p ε : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hε : 0 < ε)
    {v : X (m + 1) → ℂ} (hv : ContDiff ℝ 1 v) (k : Fin (m + 1)) {x : X (m + 1)}
    (hx : x ∈ cube (m + 1) T) :
    let w (z : X (m + 1)) : ℝ := (‖v z‖ ^ 2 + ε ^ 2) ^ (p / 2)
    let G (z : X (m + 1)) : ℝ :=
      p * (‖v z‖ ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖gradVec (fderiv ℝ v z)‖
    ENNReal.ofReal (w x) ≤
      ∫⁻ s in Set.Icc (0 : ℝ) T,
        ENNReal.ofReal (T⁻¹ * w (k.insertNth s (k.removeNth x)) +
          G (k.insertNth s (k.removeNth x))) := by
  intro w G
  set y : X m := k.removeNth x
  set γ : ℝ → X (m + 1) := fun s => k.insertNth s y
  have hγ_cont : Continuous γ := by
    have heq : γ = fun s => k.insertNth (α := fun _ => ℝ) 0 y + s • Pi.single k (1 : ℝ) :=
      funext (insertNth_line k y)
    rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
  have hxk : x k ∈ Set.Icc (0 : ℝ) T := by
    simpa [cube, Set.mem_Icc, Pi.le_def] using And.intro (hx.1 k) (hx.2 k)
  have hγxk : γ (x k) = x := by simp [γ, y]
  have hpos : ∀ s, 0 < ‖v (γ s)‖ ^ 2 + ε ^ 2 := fun s => by positivity
  have hd_v : ∀ s, HasDerivAt (fun r => v (γ r)) (fderiv ℝ v (γ s) (Pi.single k 1)) s := fun s =>
    (hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_insertNth k y s)
  let dsq (s : ℝ) : ℝ :=
    2 * (v (γ s)).re * (fderiv ℝ v (γ s) (Pi.single k 1)).re +
    2 * (v (γ s)).im * (fderiv ℝ v (γ s) (Pi.single k 1)).im
  have hd_sq : ∀ s, HasDerivAt (fun r => ‖v (γ r)‖ ^ 2 + ε ^ 2) (dsq s) s := fun s =>
    (complex_norm_sq_hasDerivAt (hd_v s)).add_const (ε ^ 2)
  let dw (s : ℝ) : ℝ := (p / 2) * (‖v (γ s)‖ ^ 2 + ε ^ 2) ^ (p / 2 - 1) * dsq s
  have hd_w : ∀ s, HasDerivAt (fun r => w (γ r)) (dw s) s := fun s => by
    have h1 := (hd_sq s).rpow_const (p := p / 2) (Or.inl (hpos s).ne')
    exact h1.congr_deriv (by dsimp [dw]; ring)
  have hdw_cont : Continuous dw := by
    have hv_c : Continuous (fun s => v (γ s)) := hv.continuous.comp hγ_cont
    have hdv_c : Continuous (fun s => fderiv ℝ v (γ s) (Pi.single k 1)) :=
      ((hv.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
    have hdsq_c : Continuous dsq := by
      refine Continuous.add ?_ ?_
      · exact (continuous_const.mul (Complex.continuous_re.comp hv_c)).mul
          (Complex.continuous_re.comp hdv_c)
      · exact (continuous_const.mul (Complex.continuous_im.comp hv_c)).mul
          (Complex.continuous_im.comp hdv_c)
    have hbase_c : Continuous (fun s => ‖v (γ s)‖ ^ 2 + ε ^ 2) :=
      (hv_c.norm.pow 2).add continuous_const
    exact (continuous_const.mul (hbase_c.rpow_const fun s => Or.inl (hpos s).ne')).mul hdsq_c
  have hG_cont : Continuous (fun s => G (γ s)) := by
    have hbase_c : Continuous (fun s => ‖v (γ s)‖ ^ 2 + ε ^ 2) :=
      ((hv.continuous.comp hγ_cont).norm.pow 2).add continuous_const
    exact (continuous_const.mul (hbase_c.rpow_const fun s => Or.inl (hpos s).ne')).mul
      ((continuous_gradVec_fderiv hv).norm.comp hγ_cont)
  have hG_nn : ∀ s, 0 ≤ G (γ s) := fun s => by
    dsimp [G]; positivity
  have hdw_le : ∀ s, |dw s| ≤ G (γ s) := fun s => by
    dsimp [dw, G]
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith),
      abs_of_nonneg (Real.rpow_nonneg (hpos s).le _)]
    have h1 := abs_two_re_im_le (v (γ s)) (fderiv ℝ v (γ s) (Pi.single k 1))
    have h2 : ‖fderiv ℝ v (γ s) (Pi.single k 1)‖ ≤ ‖gradVec (fderiv ℝ v (γ s))‖ :=
      gradVec_apply_le _ k
    have h3 : ‖v (γ s)‖ ≤ (‖v (γ s)‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc ‖v (γ s)‖ = Real.sqrt (‖v (γ s)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖v (γ s)‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hexp : (‖v (γ s)‖ ^ 2 + ε ^ 2) ^ (p / 2 - 1) * (‖v (γ s)‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) =
        (‖v (γ s)‖ ^ 2 + ε ^ 2) ^ ((p - 1) / 2) := by
      rw [← Real.rpow_add (hpos s)]
      congr 1; ring
    calc (p / 2) * (‖v (γ s)‖ ^ 2 + ε ^ 2) ^ (p / 2 - 1) * |dsq s|
        ≤ (p / 2) * (‖v (γ s)‖ ^ 2 + ε ^ 2) ^ (p / 2 - 1) *
            (2 * ‖v (γ s)‖ * ‖fderiv ℝ v (γ s) (Pi.single k 1)‖) := by
          gcongr
      _ = p * ((‖v (γ s)‖ ^ 2 + ε ^ 2) ^ (p / 2 - 1) * ‖v (γ s)‖) *
            ‖fderiv ℝ v (γ s) (Pi.single k 1)‖ := by ring
      _ ≤ p * ((‖v (γ s)‖ ^ 2 + ε ^ 2) ^ (p / 2 - 1) * (‖v (γ s)‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ)) *
            ‖gradVec (fderiv ℝ v (γ s))‖ := by
          gcongr
      _ = p * (‖v (γ s)‖ ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖gradVec (fderiv ℝ v (γ s))‖ := by
          rw [hexp]
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) T,
      w x ≤ w (γ t) + ∫ s in Set.Icc (0 : ℝ) T, G (γ s) := by
    intro t ht
    have hftc := ftc_abs_le_Icc ht hxk hd_w hdw_cont hG_cont hG_nn hdw_le
    rw [hγxk] at hftc
    linarith [(le_abs_self (w x - w (γ t))).trans hftc]
  have hw_cont : Continuous (fun s => w (γ s)) :=
    (((hv.continuous.comp hγ_cont).norm.pow 2).add continuous_const).rpow_const
      fun s => Or.inl (hpos s).ne'
  have hint_step : T * w x ≤ (∫ t in Set.Icc (0 : ℝ) T, w (γ t)) +
      T * ∫ s in Set.Icc (0 : ℝ) T, G (γ s) := by
    have hc1 : IntegrableOn (fun _ : ℝ => w x) (Set.Icc 0 T) volume :=
      continuous_const.integrableOn_Icc
    have hc2 : IntegrableOn (fun _ : ℝ => ∫ s in Set.Icc (0 : ℝ) T, G (γ s)) (Set.Icc 0 T) volume :=
      continuous_const.integrableOn_Icc
    have h1 := setIntegral_mono_on hc1 (hw_cont.integrableOn_Icc.add hc2) measurableSet_Icc hpoint
    simp only [Pi.add_apply] at h1
    rw [setIntegral_const, smul_eq_mul, integral_add hw_cont.integrableOn_Icc hc2,
      setIntegral_const, smul_eq_mul] at h1
    have hvol : volume.real (Set.Icc (0 : ℝ) T) = T := by
      simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hT.le]
    simpa [hvol] using h1
  have hreal : w x ≤ ∫ s in Set.Icc (0 : ℝ) T, (T⁻¹ * w (γ s) + G (γ s)) := by
    rw [integral_add (hw_cont.integrableOn_Icc.const_mul T⁻¹) hG_cont.integrableOn_Icc,
      integral_const_mul]
    have hTinv : 0 < T⁻¹ := inv_pos.2 hT
    have hmul := mul_le_mul_of_nonneg_left hint_step hTinv.le
    rw [inv_mul_cancel_left₀ hT.ne', mul_add, inv_mul_cancel_left₀ hT.ne'] at hmul
    exact hmul
  have hnn : ∀ s, 0 ≤ T⁻¹ * w (γ s) + G (γ s) := fun s => by
    have hw0 : 0 ≤ w (γ s) := Real.rpow_nonneg (hpos s).le _
    exact add_nonneg (mul_nonneg (inv_nonneg.2 hT.le) hw0) (hG_nn s)
  have hint_comb : IntegrableOn (fun s => T⁻¹ * w (γ s) + G (γ s)) (Set.Icc 0 T) volume :=
    (hw_cont.integrableOn_Icc.const_mul T⁻¹).add hG_cont.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint_comb (Eventually.of_forall hnn)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma cube_sobolev_rpow_eps {d : ℕ} {T p ε : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hε : 0 < ε)
    {v : X (d + 2) → ℂ} (hv : ContDiff ℝ 1 v) :
    let n : ℕ := d + 2
    let w (z : X n) : ℝ := (‖v z‖ ^ 2 + ε ^ 2) ^ (p / 2)
    let G (z : X n) : ℝ :=
      p * (‖v z‖ ^ 2 + ε ^ 2) ^ ((p - 1) / 2) * ‖gradVec (fderiv ℝ v z)‖
    (∫⁻ x in cube n T, ‖v x‖ₑ ^ (p * (n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ∫⁻ x in cube n T, ENNReal.ofReal (T⁻¹ * w x + G x) := by
  intro n w G
  set s : ℝ := ((d + 1 : ℕ) : ℝ)
  set nr : ℝ := ((d + 2 : ℕ) : ℝ)
  have hns : nr - 1 = s := by dsimp [nr, s]; push_cast; ring
  have hs0 : 0 < s := by positivity
  have hnr0 : 0 < nr := by positivity
  let H (z : X n) : ℝ≥0∞ := ENNReal.ofReal (T⁻¹ * w z + G z)
  have hH_meas : Measurable H := by
    have hbase : Continuous (fun z : X n => ‖v z‖ ^ 2 + ε ^ 2) :=
      (hv.continuous.norm.pow 2).add continuous_const
    have hpos : ∀ z : X n, ‖v z‖ ^ 2 + ε ^ 2 ≠ 0 := fun z => by positivity
    have hw_c : Continuous w := hbase.rpow_const fun z => Or.inl (hpos z)
    have hG_c : Continuous G :=
      (continuous_const.mul (hbase.rpow_const fun z => Or.inl (hpos z))).mul
        (continuous_gradVec_fderiv hv).norm
    exact ENNReal.continuous_ofReal.measurable.comp
      ((continuous_const.mul hw_c).add hG_c).measurable
  let g (k : Fin n) (y : X (d + 1)) : ℝ≥0∞ :=
    (cube (d + 1) T).indicator (fun y => ∫⁻ t in Set.Icc (0 : ℝ) T, H (k.insertNth t y)) y
  have hg_meas : ∀ k, Measurable (g k) := fun k => by
    obtain ⟨_, E⟩ := lw_pa k
    have hinner : Measurable (fun y : X (d + 1) =>
        ∫⁻ t in Set.Icc (0 : ℝ) T, H (k.insertNth t y)) := by
      have hm : Measurable (fun q : ℝ × X (d + 1) => H (k.insertNth q.1 q.2)) :=
        hH_meas.comp E.measurable
      exact hm.lintegral_prod_left'
    exact hinner.indicator (measurableSet_cube (d + 1) T)
  have hpoint : ∀ x ∈ cube n T,
      ‖v x‖ₑ ^ (p * nr / s) ≤ ∏ k : Fin n, g k (k.removeNth x) ^ s⁻¹ := by
    intro x hx
    have hvw : ‖v x‖ₑ ^ p ≤ ENNReal.ofReal (w x) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (v x)) (show (0 : ℝ) ≤ p by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖v x‖ ^ p = (‖v x‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; norm_num; ring
      rw [h1]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ε]) (by linarith)
    have hlhs : ‖v x‖ₑ ^ (p * nr / s) = ∏ _k : Fin n, (‖v x‖ₑ ^ p) ^ s⁻¹ := by
      rw [Finset.prod_const, Finset.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      congr 1; dsimp [nr]; ring
    rw [hlhs]
    refine Finset.prod_le_prod' fun k _ => ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hs0.le)
    have hrem : k.removeNth x ∈ cube (d + 1) T := by
      have hmem := (insertNth_mem_cube_iff k T (x k) (k.removeNth x)).1 (by simpa using hx)
      exact hmem.2
    rw [show g k (k.removeNth x) = ∫⁻ t in Set.Icc (0 : ℝ) T, H (k.insertNth t (k.removeNth x)) from
      Set.indicator_of_mem hrem _]
    exact hvw.trans (cube_slice_bound_rpow hT hp hε hv k hx)
  have h1 : (∫⁻ x in cube n T, ‖v x‖ₑ ^ (p * nr / s)) ^ (d + 1) ≤
      ∏ k : Fin n, ∫⁻ y, g k y := by
    refine (pow_le_pow_left' ?_ (d + 1)).trans (lw_ineq d g hg_meas)
    have hmono : ∫⁻ x in cube n T, ‖v x‖ₑ ^ (p * nr / s) ≤
        ∫⁻ x in cube n T, ∏ k : Fin n, g k (k.removeNth x) ^ s⁻¹ :=
      setLIntegral_mono' (measurableSet_cube n T) hpoint
    have hset : ∫⁻ x in cube n T, ∏ k : Fin n, g k (k.removeNth x) ^ s⁻¹ ≤
        ∫⁻ x : Fin (d + 2) → ℝ, ∏ k : Fin (d + 2), g k (k.removeNth x) ^ s⁻¹ :=
      setLIntegral_le_lintegral (cube n T) _
    exact hmono.trans hset
  have hgk_int : ∀ k : Fin n, ∫⁻ y, g k y = ∫⁻ x in cube n T, H x := fun k => by
    obtain ⟨P, E⟩ := lw_pa k
    have hprod : ∫⁻ y, g k y =
        ∫⁻ q : ℝ × X (d + 1), (Set.Icc (0 : ℝ) T ×ˢ cube (d + 1) T).indicator
          (fun q => H (k.insertNth q.1 q.2)) q ∂(volume.prod volume) := by
      have hm_ind : Measurable (fun q : ℝ × X (d + 1) =>
          (Set.Icc (0 : ℝ) T ×ˢ cube (d + 1) T).indicator
            (fun q => H (k.insertNth q.1 q.2)) q) :=
        (hH_meas.comp E.measurable).indicator
          (measurableSet_Icc.prod (measurableSet_cube (d + 1) T))
      rw [lintegral_prod_symm _ hm_ind.aemeasurable]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ cube (d + 1) T
      · simp only [g, Set.indicator_of_mem hy]
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Set.Icc (0 : ℝ) T <;> simp [ht, hy]
      · simp only [g, Set.indicator_of_notMem hy]
        symm
        convert lintegral_zero with t
        simp [hy]
    rw [hprod]
    have hcomp : ∫⁻ q : ℝ × X (d + 1), (Set.Icc (0 : ℝ) T ×ˢ cube (d + 1) T).indicator
        (fun q => H (k.insertNth q.1 q.2)) q ∂(volume.prod volume) =
        ∫⁻ q : ℝ × X (d + 1), (cube n T).indicator H
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin n => ℝ) k).symm q) ∂(volume.prod volume) := by
      refine lintegral_congr fun ⟨t, y⟩ => ?_
      change (Set.Icc (0 : ℝ) T ×ˢ cube (d + 1) T).indicator
          (fun q => H (k.insertNth q.1 q.2)) (t, y) =
        (cube n T).indicator H (k.insertNth t y)
      by_cases hmem : t ∈ Set.Icc (0 : ℝ) T ∧ y ∈ cube (d + 1) T
      · have hmem' : k.insertNth (α := fun _ => ℝ) t y ∈ cube n T :=
          (insertNth_mem_cube_iff k T t y).2 hmem
        simp [Set.mem_prod, hmem, hmem']
      · have hmem' : k.insertNth (α := fun _ => ℝ) t y ∉ cube n T := by
          rwa [insertNth_mem_cube_iff]
        have hmem_p : (t, y) ∉ Set.Icc (0 : ℝ) T ×ˢ cube (d + 1) T := by
          simpa [Set.mem_prod] using hmem
        rw [Set.indicator_of_notMem hmem_p, Set.indicator_of_notMem hmem']
    rw [hcomp, P.lintegral_comp_emb E, lintegral_indicator (measurableSet_cube n T)]
  simp_rw [hgk_int, Finset.prod_const, Finset.card_fin] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hnr0.le)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h2
  have hexp1 : ((d + 1 : ℕ) : ℝ) * nr⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by
    rw [hns]; dsimp [s, nr, n]; rw [div_eq_mul_inv]
  have hexp2 : ((n : ℕ) : ℝ) * nr⁻¹ = 1 := by
    dsimp [nr, n]; exact mul_inv_cancel₀ hnr0.ne'
  rw [hexp1, hexp2, ENNReal.rpow_one] at h2
  rw [← hns] at h2
  exact h2

private lemma cube_sobolev_rpow {d : ℕ} {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    {v : X (d + 2) → ℂ} (hv : ContDiff ℝ 1 v) :
    let n : ℕ := d + 2
    (∫⁻ x in cube n T, ‖v x‖ₑ ^ (p * (n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      (ENNReal.ofReal T)⁻¹ * (∫⁻ x in cube n T, ‖v x‖ₑ ^ p) +
        ENNReal.ofReal p * (∫⁻ x in cube n T, ‖v x‖ₑ ^ (p - 1) * ‖gradVec (fderiv ℝ v x)‖ₑ) := by
  intro n
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε_pos : ∀ j, 0 < ε j := fun j => by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : ∀ j,
      (∫⁻ x in cube n T, ‖v x‖ₑ ^ (p * (n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ENNReal.ofReal (∫ x in cube n T,
        (T⁻¹ * (‖v x‖ ^ 2 + (ε j) ^ 2) ^ (p / 2) +
          p * (‖v x‖ ^ 2 + (ε j) ^ 2) ^ ((p - 1) / 2) * ‖gradVec (fderiv ℝ v x)‖)) := by
    intro j
    have hstep := cube_sobolev_rpow_eps hT hp (hε_pos j) hv
    have hcont : Continuous (fun x : X n =>
        T⁻¹ * (‖v x‖ ^ 2 + (ε j) ^ 2) ^ (p / 2) +
          p * (‖v x‖ ^ 2 + (ε j) ^ 2) ^ ((p - 1) / 2) * ‖gradVec (fderiv ℝ v x)‖) := by
      have hbase : Continuous (fun x : X n => ‖v x‖ ^ 2 + (ε j) ^ 2) :=
        (hv.continuous.norm.pow 2).add continuous_const
      have hpos : ∀ x : X n, ‖v x‖ ^ 2 + (ε j) ^ 2 ≠ 0 := fun x => by
        have := hε_pos j; positivity
      exact (continuous_const.mul (hbase.rpow_const fun x => Or.inl (hpos x))).add
        ((continuous_const.mul (hbase.rpow_const fun x => Or.inl (hpos x))).mul
          (continuous_gradVec_fderiv hv).norm)
    have hnn : ∀ x : X n, 0 ≤
        T⁻¹ * (‖v x‖ ^ 2 + (ε j) ^ 2) ^ (p / 2) +
          p * (‖v x‖ ^ 2 + (ε j) ^ 2) ^ ((p - 1) / 2) * ‖gradVec (fderiv ℝ v x)‖ := fun x => by
      have h1 : 0 ≤ (‖v x‖ ^ 2 + (ε j) ^ 2) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
      have h2 : 0 ≤ (‖v x‖ ^ 2 + (ε j) ^ 2) ^ ((p - 1) / 2) := Real.rpow_nonneg (by positivity) _
      have h3 : 0 ≤ T⁻¹ := inv_nonneg.2 hT.le
      have h4 : 0 ≤ p := by linarith
      positivity
    rw [ofReal_integral_eq_lintegral_ofReal (hcont.continuousOn.integrableOn_compact (isCompact_cube n T))
      (Eventually.of_forall hnn)]
    exact hstep
  obtain ⟨Mv, hMv⟩ := (isCompact_cube n T).exists_bound_of_continuousOn hv.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ := (isCompact_cube n T).exists_bound_of_continuousOn
    (continuous_gradVec_fderiv hv).continuousOn
  have hMv0 : 0 ≤ Mv := le_trans (norm_nonneg _) (hMv 0 (zero_mem_cube n hT))
  have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg 0 (zero_mem_cube n hT))
  let F (j : ℕ) (x : X n) : ℝ :=
    T⁻¹ * (‖v x‖ ^ 2 + (ε j) ^ 2) ^ (p / 2) +
      p * (‖v x‖ ^ 2 + (ε j) ^ 2) ^ ((p - 1) / 2) * ‖gradVec (fderiv ℝ v x)‖
  let F0 (x : X n) : ℝ :=
    T⁻¹ * ‖v x‖ ^ p + p * ‖v x‖ ^ (p - 1) * ‖gradVec (fderiv ℝ v x)‖
  let B : ℝ := T⁻¹ * (Mv ^ 2 + 1) ^ (p / 2) + p * (Mv ^ 2 + 1) ^ ((p - 1) / 2) * Mg
  have hlim_int : Tendsto (fun j => ∫ x in cube n T, F j x) atTop
      (𝓝 (∫ x in cube n T, F0 x)) := by
    have : IsFiniteMeasure (volume.restrict (cube n T)) := isFiniteMeasure_cell n hT
    refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
    · intro j
      have hbase : Continuous (fun x : X n => ‖v x‖ ^ 2 + (ε j) ^ 2) :=
        (hv.continuous.norm.pow 2).add continuous_const
      have hpos : ∀ x : X n, ‖v x‖ ^ 2 + (ε j) ^ 2 ≠ 0 := fun x => by
        have := hε_pos j; positivity
      exact ((continuous_const.mul (hbase.rpow_const fun x => Or.inl (hpos x))).add
        ((continuous_const.mul (hbase.rpow_const fun x => Or.inl (hpos x))).mul
          (continuous_gradVec_fderiv hv).norm)).aestronglyMeasurable
    · intro j
      filter_upwards [ae_restrict_mem (measurableSet_cube n T)] with x hx
      have hε1 : (ε j) ^ 2 ≤ 1 := by
        have h1 : ε j ≤ 1 := by
          dsimp [ε]
          rw [div_le_one (by positivity)]
          linarith
        nlinarith [hε_pos j]
      have hvx : ‖v x‖ ^ 2 ≤ Mv ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMv x hx) 2
      have hgx : ‖gradVec (fderiv ℝ v x)‖ ≤ Mg := hMg x hx
      have hnn : 0 ≤ F j x := by
        dsimp [F]
        have h1 : 0 ≤ (‖v x‖ ^ 2 + (ε j) ^ 2) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
        have h2 : 0 ≤ (‖v x‖ ^ 2 + (ε j) ^ 2) ^ ((p - 1) / 2) := Real.rpow_nonneg (by positivity) _
        have h3 : 0 ≤ T⁻¹ := inv_nonneg.2 hT.le
        have h4 : 0 ≤ p := by linarith
        positivity
      rw [Real.norm_of_nonneg hnn]
      dsimp [F, B]
      have hp1 : 0 ≤ (p - 1) / 2 := by linarith
      have hp2 : 0 ≤ p / 2 := by linarith
      have hpow1 : (‖v x‖ ^ 2 + (ε j) ^ 2) ^ (p / 2) ≤ (Mv ^ 2 + 1) ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hp2
      have hpow2 : (‖v x‖ ^ 2 + (ε j) ^ 2) ^ ((p - 1) / 2) ≤ (Mv ^ 2 + 1) ^ ((p - 1) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hp1
      gcongr
    · refine Eventually.of_forall fun x => ?_
      have hbase_t : Tendsto (fun j => ‖v x‖ ^ 2 + (ε j) ^ 2) atTop (𝓝 (‖v x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have hpow1_eq : (‖v x‖ ^ 2) ^ (p / 2) = ‖v x‖ ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; norm_num; ring
      have hpow2_eq : (‖v x‖ ^ 2) ^ ((p - 1) / 2) = ‖v x‖ ^ (p - 1) := by
        by_cases h0 : ‖v x‖ = 0
        · by_cases hp1 : p = 1
          · simp [h0, hp1]
          · have hp_gt : 0 < p - 1 := sub_pos.2 (lt_of_le_of_ne hp (Ne.symm hp1))
            simp [h0, Real.zero_rpow hp_gt.ne', Real.zero_rpow (div_pos hp_gt zero_lt_two).ne']
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; norm_num; ring
      have ht1 : Tendsto (fun j => (‖v x‖ ^ 2 + (ε j) ^ 2) ^ (p / 2)) atTop (𝓝 (‖v x‖ ^ p)) := by
        rw [← hpow1_eq]
        exact (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp hbase_t
      have ht2 : Tendsto (fun j => (‖v x‖ ^ 2 + (ε j) ^ 2) ^ ((p - 1) / 2)) atTop
          (𝓝 (‖v x‖ ^ (p - 1))) := by
        by_cases hp1 : p = 1
        · simp [hp1]
        · rw [← hpow2_eq]
          exact (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp hbase_t
      exact (tendsto_const_nhds.mul ht1).add ((tendsto_const_nhds.mul ht2).mul tendsto_const_nhds)
  have hle_lim :
      (∫⁻ x in cube n T, ‖v x‖ₑ ^ (p * (n : ℝ) / ((n : ℝ) - 1))) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ENNReal.ofReal (∫ x in cube n T, F0 x) :=
    ge_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_int) hbound
  have hF0_cont : Continuous F0 := by
    have h1 : Continuous (fun x : X n => ‖v x‖ ^ p) :=
      hv.continuous.norm.rpow_const fun _ => Or.inr (by linarith)
    have h2 : Continuous (fun x : X n => ‖v x‖ ^ (p - 1)) := by
      by_cases hp1 : p = 1
      · simp [hp1]; exact continuous_const
      · exact hv.continuous.norm.rpow_const fun _ => Or.inr (by linarith)
    exact (continuous_const.mul h1).add
      ((continuous_const.mul h2).mul (continuous_gradVec_fderiv hv).norm)
  have hF0_nn : ∀ x : X n, 0 ≤ F0 x := fun x => by
    dsimp [F0]
    have h1 : 0 ≤ ‖v x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    have h2 : 0 ≤ ‖v x‖ ^ (p - 1) := Real.rpow_nonneg (norm_nonneg _) _
    have h3 : 0 ≤ T⁻¹ := inv_nonneg.2 hT.le
    have h4 : 0 ≤ p := by linarith
    positivity
  rw [ofReal_integral_eq_lintegral_ofReal (hF0_cont.continuousOn.integrableOn_compact (isCompact_cube n T))
    (Eventually.of_forall hF0_nn)] at hle_lim
  refine hle_lim.trans_eq ?_
  have hsplit : (fun x : X n => ENNReal.ofReal (F0 x)) =
      (fun x : X n => (ENNReal.ofReal T)⁻¹ * ‖v x‖ₑ ^ p +
        ENNReal.ofReal p * (‖v x‖ₑ ^ (p - 1) * ‖gradVec (fderiv ℝ v x)‖ₑ)) := by
    ext x
    dsimp [F0]
    have h1 : 0 ≤ T⁻¹ * ‖v x‖ ^ p := mul_nonneg (inv_nonneg.2 hT.le) (Real.rpow_nonneg (norm_nonneg _) _)
    have h2 : 0 ≤ p * ‖v x‖ ^ (p - 1) * ‖gradVec (fderiv ℝ v x)‖ := by
      have := Real.rpow_nonneg (norm_nonneg (v x)) (p - 1); positivity
    have hp0 : (0 : ℝ) ≤ p := by linarith
    have hpm1 : (0 : ℝ) ≤ p - 1 := by linarith
    rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul (inv_nonneg.2 hT.le),
      ENNReal.ofReal_inv_of_pos hT, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0,
      ofReal_norm]
    congr 1
    rw [mul_assoc, ENNReal.ofReal_mul hp0,
      ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ofReal_norm]
    congr 2
    by_cases hp1 : p = 1
    · simp [hp1]
    · rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpm1, ofReal_norm]
  rw [hsplit, lintegral_add_left]
  · rw [lintegral_const_mul, lintegral_const_mul]
    · exact ((hv.continuous.enorm.measurable.pow_const _).mul
        (continuous_gradVec_fderiv hv).enorm.measurable)
    · exact hv.continuous.enorm.measurable.pow_const _
  · exact (hv.continuous.enorm.measurable.pow_const _).const_mul _

private lemma cube_sobolev_rpow_cs {d : ℕ} {T p : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    {v : X (d + 2) → ℂ} (hv : ContDiff ℝ 1 v) :
    (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (p * ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1))) ^
      ((((d + 2 : ℕ) : ℝ) - 1) / ((d + 2 : ℕ) : ℝ)) ≤
      (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (2 * (p - 1))) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal p * gradL2Norm T (fderiv ℝ v) +
          (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell (d + 2) T)) := by
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hcs1 : ∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ p ≤
      (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (2 * (p - 1))) ^ (1 / 2 : ℝ) *
        eLpNorm v 2 (cell (d + 2) T) := by
    have heq : (fun x : X (d + 2) => ‖v x‖ₑ ^ p) = (fun x => ‖v x‖ₑ ^ (p - 1) * ‖v x‖ₑ) := by
      ext x
      by_cases hx : ‖v x‖ₑ = 0
      · simp [hx, ENNReal.zero_rpow_of_pos (show 0 < p by linarith)]
      · conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ hx enorm_ne_top, ENNReal.rpow_one]
    rw [heq]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (cell (d + 2) T) h22
      (hv.continuous.enorm.measurable.pow_const _).aemeasurable
      hv.continuous.enorm.measurable.aemeasurable).trans_eq ?_
    rw [eLpNorm_two_eq, cell_eq]
    congr 2
    exact lintegral_congr fun x => by rw [← ENNReal.rpow_mul]; congr 1; ring
  have hcs2 : ∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (p - 1) * ‖gradVec (fderiv ℝ v x)‖ₑ ≤
      (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (2 * (p - 1))) ^ (1 / 2 : ℝ) *
        gradL2Norm T (fderiv ℝ v) := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (cell (d + 2) T) h22
      (hv.continuous.enorm.measurable.pow_const _).aemeasurable
      (continuous_gradVec_fderiv hv).enorm.measurable.aemeasurable).trans_eq ?_
    rw [gradL2Norm, eLpNorm_two_eq, cell_eq]
    congr 2
    exact lintegral_congr fun x => by rw [← ENNReal.rpow_mul]; congr 1; ring
  calc (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (p * ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1))) ^
        ((((d + 2 : ℕ) : ℝ) - 1) / ((d + 2 : ℕ) : ℝ))
      ≤ (ENNReal.ofReal T)⁻¹ * (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ p) +
          ENNReal.ofReal p * (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (p - 1) * ‖gradVec (fderiv ℝ v x)‖ₑ) :=
        cube_sobolev_rpow hT hp hv
    _ ≤ (ENNReal.ofReal T)⁻¹ * ((∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (2 * (p - 1))) ^ (1 / 2 : ℝ) *
          eLpNorm v 2 (cell (d + 2) T)) +
        ENNReal.ofReal p * ((∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (2 * (p - 1))) ^ (1 / 2 : ℝ) *
          gradL2Norm T (fderiv ℝ v)) := by gcongr
    _ = (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ (2 * (p - 1))) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal p * gradL2Norm T (fderiv ℝ v) +
          (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell (d + 2) T)) := by ring

/-! ### Section 3: Interpolation and smooth Gagliardo-Nirenberg inequalities -/

private lemma rpow_add_le_rpow_add_rpow (a b : ℝ≥0∞) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  by_cases hθ0 : θ = 0
  · subst hθ0; simp
  · exact ENNReal.rpow_add_le_add_rpow a b h0 h1

private lemma split_gn_rhs {a g C t : ℝ≥0∞} {θ : ℝ}
    (ha : a < ∞) (h1C : 1 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    a ^ (1 - θ) * (C * g + t⁻¹ * a) ^ θ ≤
      C * (g ^ θ * a ^ (1 - θ) + t ^ (-θ) * a) := by
  have hCθ : C ^ θ ≤ C := by
    have := ENNReal.rpow_le_rpow_of_exponent_le h1C hθ1
    simpa using this
  have hadd := rpow_add_le_rpow_add_rpow (C * g) (t⁻¹ * a) hθ0 hθ1
  have hmerge : a ^ (1 - θ) * a ^ θ = a := by
    by_cases h0 : a = 0
    · by_cases hθz : θ = 0
      · simp [h0, hθz]
      · simp [h0, ENNReal.zero_rpow_of_pos (lt_of_le_of_ne hθ0 (Ne.symm hθz))]
    · rw [← ENNReal.rpow_add _ _ h0 ha.ne]; simp
  calc a ^ (1 - θ) * (C * g + t⁻¹ * a) ^ θ
      ≤ a ^ (1 - θ) * ((C * g) ^ θ + (t⁻¹ * a) ^ θ) := by gcongr
    _ = C ^ θ * (g ^ θ * a ^ (1 - θ)) + t ^ (-θ) * (a ^ (1 - θ) * a ^ θ) := by
        rw [mul_add, ENNReal.mul_rpow_of_nonneg _ _ hθ0, ENNReal.mul_rpow_of_nonneg _ _ hθ0,
          ENNReal.rpow_neg, ENNReal.inv_rpow]
        ring
    _ ≤ C * (g ^ θ * a ^ (1 - θ)) + C * (t ^ (-θ) * a) := by
        rw [hmerge]
        exact add_le_add (by gcongr) (le_mul_of_one_le_left' h1C)
    _ = C * (g ^ θ * a ^ (1 - θ) + t ^ (-θ) * a) := by ring

private lemma eLpNorm_interp_two {n : ℕ} {T r q α : ℝ} (h2r : 2 ≤ r) (hrq : r ≤ q)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hinv : 1 / r = (1 - α) / 2 + α / q)
    {v : X n → ℂ} (hv : Continuous v) :
    eLpNorm v (ENNReal.ofReal r) (cell n T) ≤
      eLpNorm v 2 (cell n T) ^ (1 - α) * eLpNorm v (ENNReal.ofReal q) (cell n T) ^ α := by
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  by_cases hαz : α = 0
  · have hr2 : r = 2 := by
      rw [hαz] at hinv
      simp at hinv
      exact hinv
    subst hαz; subst hr2
    simp
  · by_cases hαo : α = 1
    · have hrq' : r = q := by
        rw [hαo] at hinv
        simp at hinv
        exact hinv
      subst hαo; subst hrq'
      simp
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      have h1α_pos : 0 < 1 - α := sub_pos.2 (lt_of_le_of_ne hα1 hαo)
      set p1 : ℝ := 2 / (r * (1 - α))
      set q1 : ℝ := q / (r * α)
      have hp1_gt : 1 < p1 := by
        dsimp [p1]
        rw [one_lt_div (by positivity)]
        have : r * (1 - α) / 2 < 1 := by
          have h1 : 1 = r * ((1 - α) / 2 + α / q) := by
            rw [← hinv]; field_simp
          have h2 : 0 < r * (α / q) := by positivity
          linarith
        linarith
      have hconj : p1.HolderConjugate q1 := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp1_gt, ?_⟩
        dsimp [p1, q1]
        rw [inv_div, inv_div]
        have : r * (1 - α) / 2 + r * α / q = r * ((1 - α) / 2 + α / q) := by ring
        rw [this, ← hinv]
        field_simp
      rw [eLpNorm_ofReal_eq v hr0, eLpNorm_two_eq v, eLpNorm_ofReal_eq v hq0]
      have hsplit : (fun x : X n => ‖v x‖ₑ ^ r) =
          (fun x => ‖v x‖ₑ ^ (r * (1 - α)) * ‖v x‖ₑ ^ (r * α)) := by
        ext x
        by_cases hx : ‖v x‖ₑ = 0
        · simp [hx, ENNReal.zero_rpow_of_pos hr0,
            ENNReal.zero_rpow_of_pos (mul_pos hr0 h1α_pos)]
        · rw [← ENNReal.rpow_add _ _ hx enorm_ne_top]
          congr 1; ring
      have hhold : ∫⁻ x in cube n T, ‖v x‖ₑ ^ r ≤
          (∫⁻ x in cube n T, ‖v x‖ₑ ^ (2 : ℝ)) ^ (1 / p1) *
            (∫⁻ x in cube n T, ‖v x‖ₑ ^ q) ^ (1 / q1) := by
        rw [hsplit]
        refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (cell n T) hconj
          (hv.enorm.measurable.pow_const _).aemeasurable
          (hv.enorm.measurable.pow_const _).aemeasurable).trans_eq ?_
        rw [cell_eq]
        congr 2
        · refine lintegral_congr fun x => ?_
          rw [← ENNReal.rpow_mul]; congr 1
          dsimp [p1]; field_simp
        · refine lintegral_congr fun x => ?_
          rw [← ENNReal.rpow_mul]; congr 1
          dsimp [q1]; field_simp
      refine (ENNReal.rpow_le_rpow hhold (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 2 <;> dsimp [p1, q1] <;> field_simp

private lemma cancel_rpow_le {a b : ℝ≥0∞} {α β : ℝ} (ha : a < ∞) (hβ : 0 < β) (hα : 0 ≤ α)
    (h : a ^ (α + β) ≤ a ^ α * b) : a ^ β ≤ b := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [ENNReal.zero_rpow_of_pos hβ]
  · have hα_ne0 : a ^ α ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ha0) ha.ne).ne'
    have hα_neT : a ^ α ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hα ha.ne
    rw [ENNReal.rpow_add _ _ ha0 ha.ne] at h
    exact (ENNReal.mul_le_mul_iff_right hα_ne0 hα_neT).1 h

private lemma gn_smooth_n1_top {T : ℝ} (hT : 0 < T) {v : X 1 → ℂ} (hv : ContDiff ℝ 1 v) :
    eLpNorm v ⊤ (cell 1 T) ≤
      eLpNorm v 2 (cell 1 T) ^ (1 / 2 : ℝ) *
        (2 * gradL2Norm T (fderiv ℝ v) + (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell 1 T)) ^
          (1 / 2 : ℝ) := by
  rw [eLpNorm_exponent_top]
  set R : ℝ≥0∞ :=
    eLpNorm v 2 (cell 1 T) ^ (1 / 2 : ℝ) *
      (2 * gradL2Norm T (fderiv ℝ v) + (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell 1 T)) ^
        (1 / 2 : ℝ)
  have hpoint : ∀ x ∈ cube 1 T, ‖v x‖ₑ ≤ R := by
    intro x hx
    set γ : ℝ → X 1 := fun s _ => s
    have hγ_eq : γ = fun s => (0 : Fin 1).insertNth (α := fun _ => ℝ) s ((0 : Fin 1).removeNth x) := by
      funext s; ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi; simp [γ]
    have hγ_cont : Continuous γ := continuous_pi fun _ => continuous_id
    have hxk : x 0 ∈ Set.Icc (0 : ℝ) T := by
      simpa [cube, Set.mem_Icc, Pi.le_def] using And.intro (hx.1 0) (hx.2 0)
    have hγxk : γ (x 0) = x := by
      ext i; rw [Fin.eq_zero i]
    have hd_γ : ∀ s, HasDerivAt γ (Pi.single (0 : Fin 1) (1 : ℝ)) s := fun s => by
      rw [hγ_eq]; exact hasDerivAt_insertNth (0 : Fin 1) ((0 : Fin 1).removeNth x) s
    have hd_v : ∀ s, HasDerivAt (fun r => v (γ r)) (fderiv ℝ v (γ s) (Pi.single 0 1)) s := fun s =>
      (hv.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (hd_γ s)
    let dsq (s : ℝ) : ℝ :=
      2 * (v (γ s)).re * (fderiv ℝ v (γ s) (Pi.single 0 1)).re +
      2 * (v (γ s)).im * (fderiv ℝ v (γ s) (Pi.single 0 1)).im
    have hd_sq : ∀ s, HasDerivAt (fun r => ‖v (γ r)‖ ^ 2) (dsq s) s := fun s =>
      complex_norm_sq_hasDerivAt (hd_v s)
    let G (s : ℝ) : ℝ := 2 * ‖v (γ s)‖ * ‖gradVec (fderiv ℝ v (γ s))‖
    have hdsq_c : Continuous dsq := by
      have hv_c := hv.continuous.comp hγ_cont
      have hdv_c : Continuous (fun s => fderiv ℝ v (γ s) (Pi.single (0 : Fin 1) (1 : ℝ))) :=
        ((hv.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply
          (continuous_const : Continuous fun _ : ℝ => (Pi.single (0 : Fin 1) (1 : ℝ) : X 1))
      exact ((continuous_const.mul (Complex.continuous_re.comp hv_c)).mul
        (Complex.continuous_re.comp hdv_c)).add
        ((continuous_const.mul (Complex.continuous_im.comp hv_c)).mul
          (Complex.continuous_im.comp hdv_c))
    have hG_c : Continuous G :=
      (continuous_const.mul (hv.continuous.comp hγ_cont).norm).mul
        ((continuous_gradVec_fderiv hv).norm.comp hγ_cont)
    have hdw_le : ∀ s, |dsq s| ≤ G s := fun s => by
      refine (abs_two_re_im_le _ _).trans ?_
      dsimp [G]
      have h1 := gradVec_apply_le (fderiv ℝ v (γ s)) 0
      gcongr
    have hpt_t : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖v x‖ ^ 2 ≤ ‖v (γ t)‖ ^ 2 + ∫ s in Set.Icc (0 : ℝ) T, G s := by
      intro t ht
      have hftc := ftc_abs_le_Icc ht hxk hd_sq hdsq_c hG_c (fun _ => by dsimp [G]; positivity) hdw_le
      rw [hγxk] at hftc
      linarith [(le_abs_self (‖v x‖ ^ 2 - ‖v (γ t)‖ ^ 2)).trans hftc]
    have hnv_sq_cont : Continuous (fun t => ‖v (γ t)‖ ^ 2) :=
      (hv.continuous.comp hγ_cont).norm.pow 2
    have havg : ‖v x‖ ^ 2 ≤ T⁻¹ * (∫ t in Set.Icc (0 : ℝ) T, ‖v (γ t)‖ ^ 2) +
        ∫ s in Set.Icc (0 : ℝ) T, G s := by
      have hc1 : IntegrableOn (fun _ : ℝ => ‖v x‖ ^ 2) (Set.Icc 0 T) volume :=
        continuous_const.integrableOn_Icc
      have hc2 : IntegrableOn (fun _ : ℝ => ∫ s in Set.Icc (0 : ℝ) T, G s) (Set.Icc 0 T) volume :=
        continuous_const.integrableOn_Icc
      have h1 := setIntegral_mono_on hc1 (hnv_sq_cont.integrableOn_Icc.add hc2) measurableSet_Icc hpt_t
      simp only [Pi.add_apply] at h1
      rw [setIntegral_const, smul_eq_mul, integral_add hnv_sq_cont.integrableOn_Icc hc2,
        setIntegral_const, smul_eq_mul] at h1
      have hvol : volume.real (Set.Icc (0 : ℝ) T) = T := by
        simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hT.le]
      rw [hvol] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hT.le)
      rw [inv_mul_cancel_left₀ hT.ne', mul_add, inv_mul_cancel_left₀ hT.ne'] at hmul
      exact hmul
    have h1d_eq : ∀ (f : X 1 → ℝ≥0∞), Measurable f →
        ∫⁻ t in Set.Icc (0 : ℝ) T, f (γ t) = ∫⁻ z in cube 1 T, f z := fun f _ => by
      have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
      have hemb := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
      calc ∫⁻ t in Set.Icc (0 : ℝ) T, f (γ t)
          = ∫⁻ t : ℝ, (Set.Icc (0 : ℝ) T).indicator (fun t => f (γ t)) t :=
            (lintegral_indicator measurableSet_Icc _).symm
        _ = ∫⁻ t : ℝ, (cube 1 T).indicator f ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t) := by
            refine lintegral_congr fun t => ?_
            have heq_t : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t = γ t := by
              ext i; rw [Fin.eq_zero i]; rfl
            rw [heq_t]
            have hmem : γ t ∈ cube 1 T ↔ t ∈ Set.Icc (0 : ℝ) T := by
              simp [cube, γ, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one]
            by_cases ht : t ∈ Set.Icc (0 : ℝ) T
            · simp [ht, hmem.2 ht]
            · simp [ht, mt hmem.1 ht]
        _ = ∫⁻ z : Fin 1 → ℝ, (cube 1 T).indicator f z :=
            hmp.lintegral_comp_emb hemb ((cube 1 T).indicator f)
        _ = ∫⁻ z in cube 1 T, f z := lintegral_indicator (measurableSet_cube 1 T) f
    have hsq_enn : ‖v x‖ₑ ^ (2 : ℝ) ≤
        (ENNReal.ofReal T)⁻¹ * (∫⁻ z in cube 1 T, ‖v z‖ₑ ^ (2 : ℝ)) +
          2 * (∫⁻ z in cube 1 T, ‖v z‖ₑ * ‖gradVec (fderiv ℝ v z)‖ₑ) := by
      have hof := ENNReal.ofReal_le_ofReal havg
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast] at hof
      refine hof.trans ?_
      rw [ENNReal.ofReal_add
        (mul_nonneg (inv_nonneg.2 hT.le) (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _))
        (setIntegral_nonneg measurableSet_Icc fun _ _ => by dsimp [G]; positivity),
        ENNReal.ofReal_mul (inv_nonneg.2 hT.le), ENNReal.ofReal_inv_of_pos hT,
        ofReal_integral_eq_lintegral_ofReal hnv_sq_cont.integrableOn_Icc
          (Eventually.of_forall fun _ => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hG_c.integrableOn_Icc
          (Eventually.of_forall fun _ => by dsimp [G]; positivity)]
      have hl1 : ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (‖v (γ t)‖ ^ 2) =
          ∫⁻ z in cube 1 T, ‖v z‖ₑ ^ (2 : ℝ) := by
        have := h1d_eq (fun z => ‖v z‖ₑ ^ (2 : ℝ)) (hv.continuous.enorm.measurable.pow_const _)
        rw [← this]
        refine lintegral_congr fun t => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
        norm_num
      have hl2 : ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (G t) =
          2 * ∫⁻ z in cube 1 T, ‖v z‖ₑ * ‖gradVec (fderiv ℝ v z)‖ₑ := by
        have := h1d_eq (fun z => ‖v z‖ₑ * ‖gradVec (fderiv ℝ v z)‖ₑ)
          (hv.continuous.enorm.measurable.mul (continuous_gradVec_fderiv hv).enorm.measurable)
        have hm_prod : Measurable (fun t : ℝ => ‖v (γ t)‖ₑ * ‖gradVec (fderiv ℝ v (γ t))‖ₑ) :=
          ((hv.continuous.comp hγ_cont).enorm.measurable).mul
            (((continuous_gradVec_fderiv hv).comp hγ_cont).enorm.measurable)
        rw [← this, ← lintegral_const_mul 2 hm_prod]
        refine lintegral_congr fun t => ?_
        dsimp [G]
        rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (norm_nonneg _),
          ofReal_norm, ofReal_norm]
        norm_num
      rw [hl1, hl2]
    have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hcs : ∫⁻ z in cube 1 T, ‖v z‖ₑ * ‖gradVec (fderiv ℝ v z)‖ₑ ≤
        eLpNorm v 2 (cell 1 T) * gradL2Norm T (fderiv ℝ v) := by
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (cell 1 T) h22
        hv.continuous.enorm.measurable.aemeasurable
        (continuous_gradVec_fderiv hv).enorm.measurable.aemeasurable).trans_eq ?_
      rw [eLpNorm_two_eq, gradL2Norm, eLpNorm_two_eq, cell_eq]
    have hv2_sq : ∫⁻ z in cube 1 T, ‖v z‖ₑ ^ (2 : ℝ) = eLpNorm v 2 (cell 1 T) ^ (2 : ℝ) := by
      rw [eLpNorm_two_eq, ← ENNReal.rpow_mul]; norm_num
    have hsq_le : ‖v x‖ₑ ^ (2 : ℝ) ≤ R ^ (2 : ℝ) := by
      calc ‖v x‖ₑ ^ (2 : ℝ)
          ≤ (ENNReal.ofReal T)⁻¹ * (eLpNorm v 2 (cell 1 T) ^ (2 : ℝ)) +
              2 * (eLpNorm v 2 (cell 1 T) * gradL2Norm T (fderiv ℝ v)) := by
            rw [← hv2_sq]; exact hsq_enn.trans (by gcongr)
        _ = eLpNorm v 2 (cell 1 T) *
              (2 * gradL2Norm T (fderiv ℝ v) + (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell 1 T)) := by
            rw [ENNReal.rpow_two]; ring
        _ = R ^ (2 : ℝ) := by
            dsimp [R]
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
            norm_num
    have hrt := ENNReal.rpow_le_rpow hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hrt
    simpa using hrt
  rw [eLpNormEssSup]
  refine essSup_le_of_ae_le R ?_
  filter_upwards [ae_restrict_mem (measurableSet_cube 1 T)] with x hx
  exact hpoint x hx

private lemma gn_smooth_n1 {T : ℝ} (hT : 0 < T) {r : ℝ≥0∞} (hr : 2 ≤ r)
    {v : X 1 → ℂ} (hv : ContDiff ℝ 1 v) :
    let θ := gnTheta 1 r
    eLpNorm v r (cell 1 T) ≤
      (2 : ℝ≥0∞) * (gradL2Norm T (fderiv ℝ v) ^ θ * eLpNorm v 2 (cell 1 T) ^ (1 - θ) +
        (ENNReal.ofReal T) ^ (-θ) * eLpNorm v 2 (cell 1 T)) := by
  intro θ
  have htop := gn_smooth_n1_top hT hv
  by_cases hrT : r = ∞
  · subst hrT
    have hθ : θ = 1 / 2 := by dsimp [θ, gnTheta]; norm_num
    rw [hθ]
    have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hsp := split_gn_rhs (a := eLpNorm v 2 (cell 1 T)) (g := gradL2Norm T (fderiv ℝ v))
      (C := (2 : ℝ≥0∞)) (t := ENNReal.ofReal T) (θ := 1 / 2)
      (eLpNorm_lt_top_of_continuous hT hv.continuous 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [h12] at hsp ⊢
    exact htop.trans hsp
  · set s : ℝ := r.toReal
    have hr_eq : r = ENNReal.ofReal s := (ENNReal.ofReal_toReal hrT).symm
    have hs2 : 2 ≤ s := by
      have := ENNReal.toReal_mono hrT hr; simpa [s] using this
    have hs0 : 0 < s := by linarith
    have hθ_eq : θ = 1 / 2 - 1 / s := by
      dsimp [θ, gnTheta]
      rw [hr_eq, ← ENNReal.ofReal_inv_of_pos hs0, ENNReal.toReal_ofReal (inv_nonneg.2 hs0.le)]
      ring
    have hθ0 : 0 ≤ θ := by
      rw [hθ_eq]; have : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs2; linarith
    have hθhalf : θ ≤ 1 / 2 := by
      rw [hθ_eq]
      have : 0 ≤ 1 / s := by positivity
      linarith
    have hθ1 : θ ≤ 1 := by linarith
    have hinterp : eLpNorm v r (cell 1 T) ≤
        eLpNorm v 2 (cell 1 T) ^ (1 - 2 * θ) * eLpNorm v ⊤ (cell 1 T) ^ (2 * θ) := by
      rw [hr_eq, eLpNorm_ofReal_eq v hs0]
      have hae : ∀ᵐ x ∂cell 1 T, ‖v x‖ₑ ≤ eLpNorm v ⊤ (cell 1 T) := by
        rw [eLpNorm_exponent_top]; exact ae_le_eLpNormEssSup
      have hint : ∫⁻ x in cube 1 T, ‖v x‖ₑ ^ s ≤
          eLpNorm v ⊤ (cell 1 T) ^ (s - 2) * ∫⁻ x in cube 1 T, ‖v x‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_const_mul _ (hv.continuous.enorm.measurable.pow_const _)]
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        by_cases hx0 : ‖v x‖ₑ = 0
        · simp [hx0, ENNReal.zero_rpow_of_pos hs0]
        · conv_lhs => rw [show s = (s - 2) + 2 by ring]
          rw [ENNReal.rpow_add _ _ hx0 enorm_ne_top]
          gcongr
      refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, eLpNorm_two_eq,
        ← ENNReal.rpow_mul, mul_comm]
      have hexp1 : (1 / 2 : ℝ) * (1 - 2 * θ) = 1 / s := by
        rw [hθ_eq]; field_simp; ring
      have hexp2 : (s - 2) * (1 / s) = 2 * θ := by
        rw [hθ_eq]; field_simp
      rw [hexp1, hexp2]
    have hstep : eLpNorm v r (cell 1 T) ≤
        eLpNorm v 2 (cell 1 T) ^ (1 - θ) *
          (2 * gradL2Norm T (fderiv ℝ v) + (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell 1 T)) ^ θ := by
      refine hinterp.trans ?_
      have htop_pow : eLpNorm v ⊤ (cell 1 T) ^ (2 * θ) ≤
          (eLpNorm v 2 (cell 1 T) ^ (1 / 2 : ℝ) *
            (2 * gradL2Norm T (fderiv ℝ v) + (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell 1 T)) ^
              (1 / 2 : ℝ)) ^ (2 * θ) := ENNReal.rpow_le_rpow htop (by linarith)
      refine (mul_le_mul_right htop_pow _).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← mul_assoc]
      have h12 : (1 / 2 : ℝ) * (2 * θ) = θ := by ring
      rw [h12]
      congr 1
      by_cases h0 : eLpNorm v 2 (cell 1 T) = 0
      · by_cases hθz : θ = 0
        · simp [h0, hθz]
        · have hθp : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
          have h1θp : 0 < 1 - θ := by linarith
          simp [h0, ENNReal.zero_rpow_of_pos hθp, ENNReal.zero_rpow_of_pos h1θp]
      · rw [← ENNReal.rpow_add _ _ h0 (eLpNorm_lt_top_of_continuous hT hv.continuous 2).ne]
        congr 1; ring
    exact hstep.trans (split_gn_rhs (eLpNorm_lt_top_of_continuous hT hv.continuous 2)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hθ0 hθ1)

private lemma gn_smooth_n2_ge4 {T s : ℝ} (hT : 0 < T) (hs4 : 4 ≤ s)
    {v : X 2 → ℂ} (hv : ContDiff ℝ 1 v) :
    eLpNorm v (ENNReal.ofReal s) (cell 2 T) ≤
      eLpNorm v 2 (cell 2 T) ^ (2 / s) *
        (ENNReal.ofReal (s / 2) * gradL2Norm T (fderiv ℝ v) +
          (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell 2 T)) ^ (1 - 2 / s) := by
  have hs0 : 0 < s := by linarith
  have hp1 : 1 ≤ s / 2 := by linarith
  have hcs := cube_sobolev_rpow_cs (d := 0) (p := s / 2) hT hp1 hv
  have hpow_lhs :
      (∫⁻ x in cube 2 T, ‖v x‖ₑ ^ (s / 2 * ((0 + 2 : ℕ) : ℝ) / (((0 + 2 : ℕ) : ℝ) - 1))) ^
        ((((0 + 2 : ℕ) : ℝ) - 1) / ((0 + 2 : ℕ) : ℝ)) =
      eLpNorm v (ENNReal.ofReal s) (cell 2 T) ^ (s / 2) := by
    rw [eLpNorm_ofReal_eq v hs0, ← ENNReal.rpow_mul]
    have h1 : s / 2 * ((0 + 2 : ℕ) : ℝ) / (((0 + 2 : ℕ) : ℝ) - 1) = s := by norm_num
    have h2 : (((0 + 2 : ℕ) : ℝ) - 1) / ((0 + 2 : ℕ) : ℝ) = 1 / s * (s / 2) := by
      field_simp; norm_num
    rw [h1, h2]
  rw [hpow_lhs] at hcs
  have h2pm : 2 * (s / 2 - 1) = s - 2 := by ring
  rw [h2pm] at hcs
  set B : ℝ≥0∞ :=
    ENNReal.ofReal (s / 2) * gradL2Norm T (fderiv ℝ v) +
      (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell 2 T)
  have hinterp_rm2 :
      (∫⁻ x in cube 2 T, ‖v x‖ₑ ^ (s - 2)) ^ (1 / 2 : ℝ) ≤
        eLpNorm v 2 (cell 2 T) ^ (2 / (s - 2)) *
          eLpNorm v (ENNReal.ofReal s) (cell 2 T) ^ (s * (s - 4) / (2 * (s - 2))) := by
    by_cases hs4' : s = 4
    · subst hs4'
      rw [eLpNorm_two_eq]
      norm_num
    · have hs_gt4 : 4 < s := lt_of_le_of_ne hs4 (Ne.symm hs4')
      have hsm2 : 0 < s - 2 := by linarith
      have hconj : ((s - 2) / 2).HolderConjugate ((s - 2) / (s - 4)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div (by norm_num)).2 (by linarith), ?_⟩
        field_simp; ring
      have hsplit : (fun x : X 2 => ‖v x‖ₑ ^ (s - 2)) =
          (fun x => ‖v x‖ₑ ^ (4 / (s - 2)) * ‖v x‖ₑ ^ (s * (s - 4) / (s - 2))) := by
        ext x
        by_cases hx : ‖v x‖ₑ = 0
        · simp [hx, ENNReal.zero_rpow_of_pos hsm2,
            ENNReal.zero_rpow_of_pos (show 0 < 4 / (s - 2) by positivity)]
        · rw [← ENNReal.rpow_add _ _ hx enorm_ne_top]
          congr 1; field_simp; ring
      have hhold : ∫⁻ x in cube 2 T, ‖v x‖ₑ ^ (s - 2) ≤
          (∫⁻ x in cube 2 T, ‖v x‖ₑ ^ (2 : ℝ)) ^ (2 / (s - 2)) *
            (∫⁻ x in cube 2 T, ‖v x‖ₑ ^ s) ^ ((s - 4) / (s - 2)) := by
        rw [hsplit]
        refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (cell 2 T) hconj
          (hv.continuous.enorm.measurable.pow_const _).aemeasurable
          (hv.continuous.enorm.measurable.pow_const _).aemeasurable).trans_eq ?_
        rw [cell_eq, one_div_div, one_div_div]
        congr 2
        · refine lintegral_congr fun x => ?_
          rw [← ENNReal.rpow_mul]; congr 1; field_simp; ring
        · refine lintegral_congr fun x => ?_
          rw [← ENNReal.rpow_mul]; congr 1; field_simp
      refine (ENNReal.rpow_le_rpow hhold (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        eLpNorm_two_eq, eLpNorm_ofReal_eq v hs0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have ha1 : 2 / (s - 2) * (1 / 2 : ℝ) = (1 / 2 : ℝ) * (2 / (s - 2)) := by ring
      have ha2 : (s - 4) / (s - 2) * (1 / 2 : ℝ) = (1 / s) * (s * (s - 4) / (2 * (s - 2))) := by
        field_simp
      rw [ha1, ha2]
  have hcomb : eLpNorm v (ENNReal.ofReal s) (cell 2 T) ^
      (s * (s - 4) / (2 * (s - 2)) + s / (s - 2)) ≤
      eLpNorm v (ENNReal.ofReal s) (cell 2 T) ^ (s * (s - 4) / (2 * (s - 2))) *
        (eLpNorm v 2 (cell 2 T) ^ (2 / (s - 2)) * B) := by
    have hexp : s * (s - 4) / (2 * (s - 2)) + s / (s - 2) = s / 2 := by
      have : s - 2 ≠ 0 := by linarith
      field_simp; ring
    rw [hexp]
    calc eLpNorm v (ENNReal.ofReal s) (cell 2 T) ^ (s / 2)
        ≤ (∫⁻ x in cube 2 T, ‖v x‖ₑ ^ (s - 2)) ^ (1 / 2 : ℝ) * B := hcs
      _ ≤ (eLpNorm v 2 (cell 2 T) ^ (2 / (s - 2)) *
            eLpNorm v (ENNReal.ofReal s) (cell 2 T) ^ (s * (s - 4) / (2 * (s - 2)))) * B := by
          gcongr
      _ = eLpNorm v (ENNReal.ofReal s) (cell 2 T) ^ (s * (s - 4) / (2 * (s - 2))) *
            (eLpNorm v 2 (cell 2 T) ^ (2 / (s - 2)) * B) := by ring
  have hsm2_pos : 0 < s - 2 := by linarith
  have hsm4_nn : 0 ≤ s - 4 := by linarith
  have hcancel : eLpNorm v (ENNReal.ofReal s) (cell 2 T) ^ (s / (s - 2)) ≤
      eLpNorm v 2 (cell 2 T) ^ (2 / (s - 2)) * B :=
    cancel_rpow_le (eLpNorm_lt_top_of_continuous hT hv.continuous _)
      (by positivity) (by positivity) hcomb
  have hrt := ENNReal.rpow_le_rpow hcancel (show (0 : ℝ) ≤ (s - 2) / s by positivity)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul] at hrt
  have h1 : s / (s - 2) * ((s - 2) / s) = 1 := by
    have : s - 2 ≠ 0 := by linarith
    field_simp
  have h2 : 2 / (s - 2) * ((s - 2) / s) = 2 / s := by
    have : s - 2 ≠ 0 := by linarith
    field_simp
  have h3 : (s - 2) / s = 1 - 2 / s := by field_simp
  rw [h1, ENNReal.rpow_one, h2, h3] at hrt
  exact hrt

private lemma gn_smooth_n2 {T : ℝ} (hT : 0 < T) {r : ℝ≥0∞} (hr2 : 2 ≤ r) (hrT : r < ∞)
    {v : X 2 → ℂ} (hv : ContDiff ℝ 1 v) :
    let θ := gnTheta 2 r
    let C : ℝ≥0∞ := ENNReal.ofReal (max 2 (r.toReal / 2))
    eLpNorm v r (cell 2 T) ≤
      C * (gradL2Norm T (fderiv ℝ v) ^ θ * eLpNorm v 2 (cell 2 T) ^ (1 - θ) +
        (ENNReal.ofReal T) ^ (-θ) * eLpNorm v 2 (cell 2 T)) := by
  intro θ C
  set s : ℝ := r.toReal
  have hr_eq : r = ENNReal.ofReal s := (ENNReal.ofReal_toReal hrT.ne).symm
  have hs2 : 2 ≤ s := by
    have := ENNReal.toReal_mono hrT.ne hr2; simpa [s] using this
  have hs0 : 0 < s := by linarith
  have hθ_eq : θ = 1 - 2 / s := by
    dsimp [θ, gnTheta]
    rw [hr_eq, ← ENNReal.ofReal_inv_of_pos hs0, ENNReal.toReal_ofReal (inv_nonneg.2 hs0.le)]
    ring
  have hθ0 : 0 ≤ θ := by
    rw [hθ_eq]; have : 2 / s ≤ 1 := (div_le_one hs0).2 hs2; linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ_eq]
    have : 0 ≤ 2 / s := by positivity
    linarith
  have hstep : eLpNorm v r (cell 2 T) ≤
      eLpNorm v 2 (cell 2 T) ^ (1 - θ) *
        (C * gradL2Norm T (fderiv ℝ v) + (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell 2 T)) ^ θ := by
    by_cases hs4 : 4 ≤ s
    · rw [hr_eq]
      refine (gn_smooth_n2_ge4 hT hs4 hv).trans ?_
      have h1θ : 1 - θ = 2 / s := by rw [hθ_eq]; ring
      rw [h1θ, ← hθ_eq]
      have hleC : ENNReal.ofReal (s / 2) ≤ C := ENNReal.ofReal_le_ofReal (le_max_right 2 _)
      gcongr
    · push Not at hs4
      have h4 : eLpNorm v (ENNReal.ofReal 4) (cell 2 T) ≤
          eLpNorm v 2 (cell 2 T) ^ (1 / 2 : ℝ) *
            (C * gradL2Norm T (fderiv ℝ v) +
              (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell 2 T)) ^ (1 / 2 : ℝ) := by
        refine (gn_smooth_n2_ge4 hT le_rfl hv).trans ?_
        have h12 : (2 / 4 : ℝ) = 1 / 2 := by norm_num
        have h12' : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
        have h2C : ENNReal.ofReal (4 / 2) ≤ C := ENNReal.ofReal_le_ofReal (by
          have : (4 / 2 : ℝ) = 2 := by norm_num
          rw [this]; exact le_max_left 2 (s / 2))
        rw [h12, h12']
        gcongr
      have h2θ_le1 : 2 * θ ≤ 1 := by
        rw [hθ_eq]
        have : 1 / 2 ≤ 2 / s := by
          rw [div_le_div_iff₀ (by norm_num) hs0]; linarith
        linarith
      have hinv4 : 1 / s = (1 - 2 * θ) / 2 + 2 * θ / 4 := by
        rw [hθ_eq]; ring
      have hinterp := eLpNorm_interp_two (T := T) (r := s) (q := 4) (α := 2 * θ)
        hs2 hs4.le (by linarith) h2θ_le1 hinv4 hv.continuous
      rw [hr_eq]
      refine hinterp.trans ?_
      have h4pow := ENNReal.rpow_le_rpow h4 (show 0 ≤ 2 * θ by linarith)
      refine (mul_le_mul_right h4pow _).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← mul_assoc]
      have h12 : (1 / 2 : ℝ) * (2 * θ) = θ := by ring
      rw [h12]
      congr 1
      by_cases h0 : eLpNorm v 2 (cell 2 T) = 0
      · by_cases hθz : θ = 0
        · simp [h0, hθz]
        · have hθp : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
          have h1θp : 0 < 1 - θ := by
            rw [hθ_eq]
            have : 0 < 2 / s := by positivity
            linarith
          simp [h0, ENNReal.zero_rpow_of_pos hθp, ENNReal.zero_rpow_of_pos h1θp]
      · rw [← ENNReal.rpow_add _ _ h0 (eLpNorm_lt_top_of_continuous hT hv.continuous 2).ne]
        congr 1; ring
  have h1C : (1 : ℝ≥0∞) ≤ C := by
    dsimp [C]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
      _ ≤ ENNReal.ofReal (max 2 (s / 2)) :=
        ENNReal.ofReal_le_ofReal (le_trans (by norm_num) (le_max_left _ _))
  exact hstep.trans (split_gn_rhs (eLpNorm_lt_top_of_continuous hT hv.continuous 2) h1C hθ0 hθ1)

private lemma sobolev_crit_smooth {n : ℕ} (hn : 3 ≤ n) {T : ℝ} (hT : 0 < T)
    {v : X n → ℂ} (hv : ContDiff ℝ 1 v) :
    let q : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)
    let p : ℝ := 2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)
    eLpNorm v (ENNReal.ofReal q) (cell n T) ≤
      ENNReal.ofReal p * gradL2Norm T (fderiv ℝ v) +
        (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell n T) := by
  intro q p
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hn3 : (3 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast hn
  have hnm2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) - 2 := by linarith
  have hnm1 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by linarith
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hp1 : 1 ≤ p := by
    dsimp [p]; rw [le_div_iff₀ hnm2]; linarith
  have hcs := cube_sobolev_rpow_cs (d := d) (p := p) hT hp1 hv
  have hexp1 : p * ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1) = q := by
    dsimp [p, q]; field_simp
  have hexp2 : 2 * (p - 1) = q := by
    dsimp [p, q]; field_simp; ring
  rw [hexp1, hexp2] at hcs
  have hlhs :
      (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ q) ^ ((((d + 2 : ℕ) : ℝ) - 1) / ((d + 2 : ℕ) : ℝ)) =
      eLpNorm v (ENNReal.ofReal q) (cell (d + 2) T) ^ p := by
    rw [eLpNorm_ofReal_eq v hq0, ← ENNReal.rpow_mul]
    congr 1; dsimp [p, q]; field_simp
  have hrhs_pow :
      (∫⁻ x in cube (d + 2) T, ‖v x‖ₑ ^ q) ^ (1 / 2 : ℝ) =
      eLpNorm v (ENNReal.ofReal q) (cell (d + 2) T) ^ (p - 1) := by
    rw [eLpNorm_ofReal_eq v hq0, ← ENNReal.rpow_mul]
    congr 1; dsimp [p, q]; field_simp; ring
  rw [hlhs, hrhs_pow] at hcs
  have hcancel : eLpNorm v (ENNReal.ofReal q) (cell (d + 2) T) ^ (1 : ℝ) ≤
      ENNReal.ofReal p * gradL2Norm T (fderiv ℝ v) +
        (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell (d + 2) T) := by
    refine cancel_rpow_le (α := p - 1) (β := 1) (eLpNorm_lt_top_of_continuous hT hv.continuous _)
      zero_lt_one (by linarith) ?_
    simpa [sub_add_cancel] using hcs
  simpa using hcancel

private lemma gn_smooth_n3 {n : ℕ} (hn : 3 ≤ n) {T : ℝ} (hT : 0 < T)
    {r : ℝ≥0∞} (hr2 : 2 ≤ r) (hrq : r ≤ ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2)))
    {v : X n → ℂ} (hv : ContDiff ℝ 1 v) :
    let θ := gnTheta n r
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * ((n : ℝ) - 1) / ((n : ℝ) - 2))
    eLpNorm v r (cell n T) ≤
      C * (gradL2Norm T (fderiv ℝ v) ^ θ * eLpNorm v 2 (cell n T) ^ (1 - θ) +
        (ENNReal.ofReal T) ^ (-θ) * eLpNorm v 2 (cell n T)) := by
  intro θ C
  set q : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)
  set p : ℝ := 2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hrT : r ≠ ∞ := (lt_of_le_of_lt hrq ENNReal.ofReal_lt_top).ne
  set s : ℝ := r.toReal
  have hr_eq : r = ENNReal.ofReal s := (ENNReal.ofReal_toReal hrT).symm
  have hs2 : 2 ≤ s := by
    have := ENNReal.toReal_mono hrT hr2; simpa [s] using this
  have hsq : s ≤ q := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrq
    simpa [s, ENNReal.toReal_ofReal hq0.le] using this
  have hs0 : 0 < s := by linarith
  have hθ_eq : θ = (n : ℝ) * (1 / 2 - 1 / s) := by
    dsimp [θ, gnTheta]
    rw [hr_eq, ← ENNReal.ofReal_inv_of_pos hs0, ENNReal.toReal_ofReal (inv_nonneg.2 hs0.le)]
    ring
  have hθ0 : 0 ≤ θ := by
    rw [hθ_eq]
    have : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs2
    have : 0 ≤ (n : ℝ) := by linarith
    nlinarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ_eq]
    have h1 : 1 / q ≤ 1 / s := one_div_le_one_div_of_le hs0 hsq
    have h2 : (n : ℝ) * (1 / 2 - 1 / q) = 1 := by
      dsimp [q]; field_simp; ring
    have : 0 ≤ (n : ℝ) := by linarith
    nlinarith
  have hinv : 1 / s = (1 - θ) / 2 + θ / q := by
    rw [hθ_eq]; dsimp [q]; field_simp; ring
  have hinterp := eLpNorm_interp_two (T := T) hs2 hsq hθ0 hθ1 hinv hv.continuous
  have hcrit := sobolev_crit_smooth hn hT hv
  have hstep : eLpNorm v r (cell n T) ≤
      eLpNorm v 2 (cell n T) ^ (1 - θ) *
        (C * gradL2Norm T (fderiv ℝ v) + (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell n T)) ^ θ := by
    rw [hr_eq]
    refine hinterp.trans ?_
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hcrit hθ0) _
  have hp1 : 1 ≤ p := by dsimp [p]; rw [le_div_iff₀ hnm2]; linarith
  have h1C : (1 : ℝ≥0∞) ≤ C := by
    dsimp [C]; calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
      _ ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp1
  exact hstep.trans (split_gn_rhs (eLpNorm_lt_top_of_continuous hT hv.continuous 2) h1C hθ0 hθ1)

private lemma gn_smooth_all {n : ℕ} (hn : 1 ≤ n) {r : ℝ≥0∞} (hr : AdmissibleExp n r) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ 1 ≤ C ∧
    ∀ {T : ℝ}, 0 < T → ∀ {v : X n → ℂ}, ContDiff ℝ 1 v →
      let θ := gnTheta n r
      eLpNorm v r (cell n T) ≤
        C * (gradL2Norm T (fderiv ℝ v) ^ θ * eLpNorm v 2 (cell n T) ^ (1 - θ) +
          (ENNReal.ofReal T) ^ (-θ) * eLpNorm v 2 (cell n T)) := by
  rcases hr with ⟨hr2, hcase⟩
  rcases hcase with rfl | ⟨rfl, hrT⟩ | ⟨hn3, hrq⟩
  · exact ⟨2, by simp, by norm_num, fun {_} hT {_} hv => gn_smooth_n1 hT hr2 hv⟩
  · refine ⟨ENNReal.ofReal (max 2 (r.toReal / 2)), ENNReal.ofReal_lt_top, ?_,
      fun {_} hT {_} hv => gn_smooth_n2 hT hr2 hrT hv⟩
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
      _ ≤ ENNReal.ofReal (max 2 (r.toReal / 2)) :=
        ENNReal.ofReal_le_ofReal (le_trans (by norm_num) (le_max_left _ _))
  · refine ⟨ENNReal.ofReal (2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)), ENNReal.ofReal_lt_top, ?_,
      fun {_} hT {_} hv => gn_smooth_n3 hn3 hT hr2 hrq hv⟩
    have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hnm2 : (0 : ℝ) < n - 2 := by linarith
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
      _ ≤ ENNReal.ofReal (2 * ((n : ℝ) - 1) / ((n : ℝ) - 2)) :=
        ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hnm2]; linarith)

/-! ### Section 4: Poincare inequality on the cube [0, T]^n -/

private lemma enorm_add_sq_le (u w : ℂ) :
    ‖u + w‖ₑ ^ (2 : ℝ) ≤ 2 * ‖u‖ₑ ^ (2 : ℝ) + 2 * ‖w‖ₑ ^ (2 : ℝ) := by
  have hreal : ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have htri : ‖u + w‖ ≤ ‖u‖ + ‖w‖ := norm_add_le u w
    nlinarith [sq_nonneg (‖u‖ - ‖w‖), norm_nonneg (u + w), norm_nonneg u, norm_nonneg w]
  have hof := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm,
    ofReal_norm] at hof
  simpa [ENNReal.rpow_two] using hof

private lemma cube_lintegral_split {m : ℕ} (T : ℝ) (f : X (m + 1) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in cube (m + 1) T, f x =
      ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube m T,
        f ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) t y) := by
  obtain ⟨P, E⟩ := lw_pa (0 : Fin (m + 1))
  rw [← lintegral_indicator (measurableSet_cube (m + 1) T), ← P.lintegral_comp_emb E]
  have hcomp :
      ∫⁻ q : ℝ × X m,
        (cube (m + 1) T).indicator f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm q)
          ∂(volume.prod volume) =
      ∫⁻ q : ℝ × X m,
        (Set.Icc (0 : ℝ) T ×ˢ cube m T).indicator
          (fun q => f ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) q.1 q.2)) q
          ∂(volume.prod volume) := by
    refine lintegral_congr fun ⟨t, y⟩ => ?_
    change (cube (m + 1) T).indicator f ((0 : Fin (m + 1)).insertNth t y) =
      (Set.Icc (0 : ℝ) T ×ˢ cube m T).indicator
        (fun q => f ((0 : Fin (m + 1)).insertNth q.1 q.2)) (t, y)
    by_cases hmem : t ∈ Set.Icc (0 : ℝ) T ∧ y ∈ cube m T
    · have hmem' : (0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) t y ∈ cube (m + 1) T :=
        (insertNth_mem_cube_iff 0 T t y).2 hmem
      have hmem_p : (t, y) ∈ Set.Icc (0 : ℝ) T ×ˢ cube m T := hmem
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem_p]
    · have hmem' : (0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) t y ∉ cube (m + 1) T := by
        rwa [insertNth_mem_cube_iff]
      have hmem_p : (t, y) ∉ Set.Icc (0 : ℝ) T ×ˢ cube m T := hmem
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem_p]
  rw [hcomp]
  have hm_ind : Measurable (fun q : ℝ × X m =>
      (Set.Icc (0 : ℝ) T ×ˢ cube m T).indicator
        (fun q => f ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) q.1 q.2)) q) :=
    (hf.comp E.measurable).indicator (measurableSet_Icc.prod (measurableSet_cube m T))
  rw [lintegral_prod _ hm_ind.aemeasurable, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Set.Icc (0 : ℝ) T
  · rw [Set.indicator_of_mem ht, ← lintegral_indicator (measurableSet_cube m T)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ cube m T
    · have hty : (t, y) ∈ Set.Icc (0 : ℝ) T ×ˢ cube m T := ⟨ht, hy⟩
      rw [Set.indicator_of_mem hty, Set.indicator_of_mem hy]
    · have hty : (t, y) ∉ Set.Icc (0 : ℝ) T ×ˢ cube m T := fun h => hy h.2
      rw [Set.indicator_of_notMem hty, Set.indicator_of_notMem hy]
  · rw [Set.indicator_of_notMem ht]
    trans (∫⁻ _y : X m, (0 : ℝ≥0∞))
    · refine lintegral_congr fun y => Set.indicator_of_notMem (fun h => ht h.1) _
    · simp

private lemma lintegral_Icc_sq_le {T : ℝ} (_hT : 0 < T) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r in Set.Icc (0 : ℝ) T, g r) ^ (2 : ℝ) ≤
      ENNReal.ofReal T * ∫⁻ r in Set.Icc (0 : ℝ) T, g r ^ (2 : ℝ) := by
  have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Icc (0 : ℝ) T)) h22
    (f := fun _ => (1 : ℝ≥0∞)) measurable_const.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, one_mul] at hcs
  have hsq := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
  norm_num at hsq
  have hvol : ∫⁻ _r in Set.Icc (0 : ℝ) T, (1 : ℝ≥0∞) = ENNReal.ofReal T := by
    simp [Real.volume_Icc]
  simpa [hvol] using hsq

private lemma poincare_term1 {n : ℕ} {T : ℝ} (hT : 0 < T) {v : X (n + 1) → ℂ} (hv : ContDiff ℝ 1 v) :
    let ins (t : ℝ) (y : X n) : X (n + 1) := (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y
    ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
      ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ _z in cube n T,
        2 * ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ) ≤
    2 * (ENNReal.ofReal T) ^ (n + 3) *
      ∫⁻ x in cube (n + 1) T, ‖fderiv ℝ v x (Pi.single 0 1)‖ₑ ^ (2 : ℝ) := by
  intro ins
  have hins_cont : Continuous (fun q : ℝ × X n => ins q.1 q.2) :=
    continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
  have h1d_pt : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ y : X n,
      ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal T * ∫⁻ r in Set.Icc (0 : ℝ) T,
          ‖fderiv ℝ v (ins r y) (Pi.single 0 1)‖ₑ ^ (2 : ℝ) := by
    intro t ht s hs y
    have hγ_cont : Continuous (fun r => ins r y) :=
      hins_cont.comp (continuous_id.prodMk continuous_const)
    have hd_v : ∀ r, HasDerivAt (fun r => v (ins r y))
        (fderiv ℝ v (ins r y) (Pi.single 0 1)) r := fun r =>
      (hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_insertNth 0 y r)
    have hdf_c : Continuous (fun r => fderiv ℝ v (ins r y) (Pi.single 0 1)) :=
      ((hv.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
    have hftc := ftc_norm_le_Icc hs ht hd_v hdf_c
    have hof := ENNReal.ofReal_le_ofReal hftc
    rw [ofReal_norm, ofReal_integral_eq_lintegral_ofReal hdf_c.norm.integrableOn_Icc
      (Eventually.of_forall fun _ => norm_nonneg _)] at hof
    have hof' : ‖v (ins t y) - v (ins s y)‖ₑ ≤
        ∫⁻ r in Set.Icc (0 : ℝ) T, ‖fderiv ℝ v (ins r y) (Pi.single 0 1)‖ₑ := by
      simpa [ofReal_norm] using hof
    exact (ENNReal.rpow_le_rpow hof' (by norm_num)).trans
      (lintegral_Icc_sq_le hT hdf_c.enorm.measurable)
  have hstep :
      ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
        ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ _z in cube n T,
          2 * ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ _t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
        ∫⁻ _s in Set.Icc (0 : ℝ) T, ∫⁻ _z in cube n T,
          2 * (ENNReal.ofReal T * ∫⁻ r in Set.Icc (0 : ℝ) T,
            ‖fderiv ℝ v (ins r y) (Pi.single 0 1)‖ₑ ^ (2 : ℝ)) := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    refine setLIntegral_mono' (measurableSet_cube n T) fun y _ => ?_
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    refine setLIntegral_mono' (measurableSet_cube n T) fun _ _ => ?_
    exact mul_le_mul_right (h1d_pt t ht s hs y) 2
  refine hstep.trans_eq ?_
  have hvol_Icc : volume (Set.Icc (0 : ℝ) T) = ENNReal.ofReal T := by
    simp [Real.volume_Icc]
  have hvol_cube : volume (cube n T) = (ENNReal.ofReal T) ^ n := volume_cube n hT
  simp only [setLIntegral_const, hvol_cube, hvol_Icc]
  have hf0_meas : Measurable (fun q : ℝ × X n =>
      ‖fderiv ℝ v (ins q.1 q.2) (Pi.single 0 1)‖ₑ ^ (2 : ℝ)) :=
    ((((hv.continuous_fderiv one_ne_zero).comp hins_cont).clm_apply continuous_const).enorm.measurable.pow_const _)
  have hlin_y : Measurable (fun y : X n =>
      ∫⁻ r in Set.Icc (0 : ℝ) T, ‖fderiv ℝ v (ins r y) (Pi.single 0 1)‖ₑ ^ (2 : ℝ)) :=
    hf0_meas.lintegral_prod_left'
  have hpull :
      ∫⁻ y in cube n T,
        2 * (ENNReal.ofReal T * ∫⁻ r in Set.Icc (0 : ℝ) T,
          ‖fderiv ℝ v (ins r y) (Pi.single 0 1)‖ₑ ^ (2 : ℝ)) *
          (ENNReal.ofReal T) ^ n * ENNReal.ofReal T =
      (2 * (ENNReal.ofReal T) ^ (n + 2)) *
        ∫⁻ y in cube n T, ∫⁻ r in Set.Icc (0 : ℝ) T,
          ‖fderiv ℝ v (ins r y) (Pi.single 0 1)‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul _ hlin_y]
    refine lintegral_congr fun y => ?_
    ring
  rw [hpull]
  have hfub :
      ∫⁻ y in cube n T, ∫⁻ r in Set.Icc (0 : ℝ) T,
        ‖fderiv ℝ v (ins r y) (Pi.single 0 1)‖ₑ ^ (2 : ℝ) =
      ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
        ‖fderiv ℝ v (ins r y) (Pi.single 0 1)‖ₑ ^ (2 : ℝ) :=
    (lintegral_lintegral_swap hf0_meas.aemeasurable).symm
  rw [hfub, ← cube_lintegral_split T _
    (((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).enorm.measurable.pow_const _)]
  ring

private lemma poincare_slice_grad {n : ℕ} {v : X (n + 1) → ℂ} (hv : ContDiff ℝ 1 v) (s : ℝ) :
    let ins (t : ℝ) (y : X n) : X (n + 1) := (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y
    ContDiff ℝ 1 (fun y : X n => v (ins s y)) ∧
      ∀ y : X n,
        ‖gradVec (fderiv ℝ (fun y => v (ins s y)) y)‖ₑ ^ (2 : ℝ) =
          ∑ j : Fin n, ‖fderiv ℝ v (ins s y) (Pi.single j.succ 1)‖ₑ ^ (2 : ℝ) := by
  intro ins
  let L : X n →L[ℝ] X (n + 1) :=
    ContinuousLinearMap.pi fun i =>
      Fin.cases (0 : X n →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j) i
  have hins_aff : (fun y : X n => ins s y) = (fun y => ins s 0 + L y) := by
    ext y i
    refine Fin.cases ?_ ?_ i
    · simp [ins, L]
    · intro j; simp [ins, L]
  have hv_s : ContDiff ℝ 1 (fun y : X n => v (ins s y)) := by
    have h1 : ContDiff ℝ 1 (fun y : X n => ins s y) := by
      rw [hins_aff]; exact contDiff_const.add L.contDiff
    exact hv.comp h1
  refine ⟨hv_s, fun y => ?_⟩
  rw [enorm_gradVec_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfd : HasFDerivAt (fun y : X n => ins s y) L y := by
    rw [hins_aff]
    simpa using (hasFDerivAt_const (ins s 0) y).add (L.hasFDerivAt (x := y))
  have hcomp : HasFDerivAt (fun y : X n => v (ins s y))
      ((fderiv ℝ v (ins s y)).comp L) y :=
    (hv.differentiable one_ne_zero (ins s y)).hasFDerivAt.comp y hfd
  rw [hcomp.fderiv]
  have hL_sing : L (Pi.single j (1 : ℝ)) = Pi.single j.succ (1 : ℝ) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [L]
    · intro k
      simp only [L, ContinuousLinearMap.pi_apply, Fin.cases_succ,
        ContinuousLinearMap.proj_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne (Fin.succ_injective _ |>.ne hkj)]
  simp [hL_sing]

private lemma poincare_term2_swap {n : ℕ} (T : ℝ) {v : X (n + 1) → ℂ} (hv : ContDiff ℝ 1 v) :
    let ins (t : ℝ) (y : X n) : X (n + 1) := (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y
    ∫⁻ y in cube n T, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ z in cube n T,
      2 * ‖v (ins s y) - v (ins s z)‖ₑ ^ (2 : ℝ) =
    2 * ∫⁻ s in Set.Icc (0 : ℝ) T,
      ∫⁻ y in cube n T, ∫⁻ z in cube n T, ‖v (ins s y) - v (ins s z)‖ₑ ^ (2 : ℝ) := by
  intro ins
  have hins_cont : Continuous (fun q : ℝ × X n => ins q.1 q.2) :=
    continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
  have hm1 : Measurable (fun q : X n × ℝ =>
      ∫⁻ z in cube n T, ‖v (ins q.2 q.1) - v (ins q.2 z)‖ₑ ^ (2 : ℝ)) := by
    have hc1 : Continuous (fun p : (X n × ℝ) × X n => v (ins p.1.2 p.1.1)) :=
      hv.continuous.comp (hins_cont.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_fst)))
    have hc2 : Continuous (fun p : (X n × ℝ) × X n => v (ins p.1.2 p.2)) :=
      hv.continuous.comp (hins_cont.comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd))
    exact ((hc1.sub hc2).enorm.measurable.pow_const _).lintegral_prod_right'
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by simp
  simp_rw [lintegral_const_mul' (2 : ℝ≥0∞) _ h2ne]
  rw [lintegral_lintegral_swap hm1.aemeasurable]

private lemma poincare_split_sum {n : ℕ} (T : ℝ) {v : X (n + 1) → ℂ} (hv : ContDiff ℝ 1 v) :
    let ins (t : ℝ) (y : X n) : X (n + 1) := (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y
    ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
      ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ z in cube n T,
        ‖v (ins t y) - v (ins s z)‖ₑ ^ (2 : ℝ) ≤
    (∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
      ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ _z in cube n T,
        2 * ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ)) +
    (∫⁻ _t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
      ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ z in cube n T,
        2 * ‖v (ins s y) - v (ins s z)‖ₑ ^ (2 : ℝ)) := by
  intro ins
  have hins_cont : Continuous (fun q : ℝ × X n => ins q.1 q.2) :=
    continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
  have htri : ∀ t y s z,
      ‖v (ins t y) - v (ins s z)‖ₑ ^ (2 : ℝ) ≤
        2 * ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ) +
        2 * ‖v (ins s y) - v (ins s z)‖ₑ ^ (2 : ℝ) := fun t y s z => by
    have := enorm_add_sq_le (v (ins t y) - v (ins s y)) (v (ins s y) - v (ins s z))
    simpa [sub_add_sub_cancel] using this
  have hmeas_t1 : ∀ t s : ℝ, ∀ y : X n,
      Measurable (fun _z : X n => 2 * ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ)) := fun _ _ _ =>
    measurable_const
  have hmeas_t1_s : ∀ t : ℝ, ∀ y : X n,
      Measurable (fun s : ℝ => ∫⁻ _z in cube n T, 2 * ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ)) := by
    intro t y
    simp only [setLIntegral_const]
    exact (((continuous_const.sub
      (hv.continuous.comp (hins_cont.comp (continuous_id.prodMk continuous_const)))).enorm.measurable.pow_const _).const_mul 2).mul_const _
  have hmeas_t1_y : ∀ t : ℝ,
      Measurable (fun y : X n => ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ _z in cube n T,
        2 * ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ)) := by
    intro t
    have hm : Measurable (fun q : X n × ℝ =>
        ∫⁻ _z in cube n T, 2 * ‖v (ins t q.1) - v (ins q.2 q.1)‖ₑ ^ (2 : ℝ)) := by
      simp only [setLIntegral_const]
      have hc1 : Continuous (fun q : X n × ℝ => v (ins t q.1)) :=
        hv.continuous.comp (hins_cont.comp (continuous_const.prodMk continuous_fst))
      have hc2 : Continuous (fun q : X n × ℝ => v (ins q.2 q.1)) :=
        hv.continuous.comp (hins_cont.comp (continuous_snd.prodMk continuous_fst))
      exact (((hc1.sub hc2).enorm.measurable.pow_const _).const_mul 2).mul_const _
    exact hm.lintegral_prod_right'
  have hmeas_t1_t :
      Measurable (fun t : ℝ => ∫⁻ y in cube n T, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ _z in cube n T,
        2 * ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ)) := by
    have hm : Measurable (fun q : (ℝ × X n) × ℝ =>
        ∫⁻ _z in cube n T, 2 * ‖v (ins q.1.1 q.1.2) - v (ins q.2 q.1.2)‖ₑ ^ (2 : ℝ)) := by
      simp only [setLIntegral_const]
      have hc1 : Continuous (fun q : (ℝ × X n) × ℝ => v (ins q.1.1 q.1.2)) :=
        hv.continuous.comp (hins_cont.comp continuous_fst)
      have hc2 : Continuous (fun q : (ℝ × X n) × ℝ => v (ins q.2 q.1.2)) :=
        hv.continuous.comp (hins_cont.comp (continuous_snd.prodMk
          (continuous_snd.comp continuous_fst)))
      exact (((hc1.sub hc2).enorm.measurable.pow_const _).const_mul 2).mul_const _
    exact (hm.lintegral_prod_right' (ν := volume.restrict (Set.Icc (0 : ℝ) T))).lintegral_prod_right'
  calc ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
        ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ z in cube n T,
          ‖v (ins t y) - v (ins s z)‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
          ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ z in cube n T,
            (2 * ‖v (ins t y) - v (ins s y)‖ₑ ^ (2 : ℝ) +
              2 * ‖v (ins s y) - v (ins s z)‖ₑ ^ (2 : ℝ)) := by
        refine lintegral_mono fun t => lintegral_mono fun y =>
          lintegral_mono fun s => lintegral_mono fun z => htri t y s z
    _ = _ := by
        simp_rw [lintegral_add_left (hmeas_t1 _ _ _),
          lintegral_add_left (hmeas_t1_s _ _),
          lintegral_add_left (hmeas_t1_y _),
          lintegral_add_left hmeas_t1_t]

private lemma poincare_double_integral :
    ∀ (n : ℕ) {T : ℝ} (hT : 0 < T) {v : X n → ℂ} (hv : ContDiff ℝ 1 v),
      ∫⁻ x in cube n T, ∫⁻ y in cube n T, ‖v x - v y‖ₑ ^ (2 : ℝ) ≤
        ((2 : ℝ≥0∞) ^ n) * (ENNReal.ofReal T) ^ (n + 2) *
          ∫⁻ x in cube n T, ‖gradVec (fderiv ℝ v x)‖ₑ ^ (2 : ℝ)
  | 0, T, _, v, _ => by
      have h0 : ∀ x y : X 0, ‖v x - v y‖ₑ ^ (2 : ℝ) = 0 := fun x y => by
        rw [Subsingleton.elim x y]; simp
      simp [h0]
  | n + 1, T, hT, v, hv => by
      let ins (t : ℝ) (y : X n) : X (n + 1) := (0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y
      have hins_cont : Continuous (fun q : ℝ × X n => ins q.1 q.2) :=
        continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
      have hmeas_diff : Measurable (fun q : X (n + 1) × X (n + 1) => ‖v q.1 - v q.2‖ₑ ^ (2 : ℝ)) :=
        ((hv.continuous.comp continuous_fst).sub (hv.continuous.comp continuous_snd)).enorm.measurable.pow_const _
      have hsplit_lhs :
          ∫⁻ x in cube (n + 1) T, ∫⁻ x' in cube (n + 1) T, ‖v x - v x'‖ₑ ^ (2 : ℝ) =
          ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
            ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ z in cube n T,
              ‖v (ins t y) - v (ins s z)‖ₑ ^ (2 : ℝ) := by
        rw [cube_lintegral_split T _ (hmeas_diff.lintegral_prod_right')]
        refine lintegral_congr fun t => lintegral_congr fun y => ?_
        have hm_y : Measurable (fun x' : X (n + 1) => ‖v (ins t y) - v x'‖ₑ ^ (2 : ℝ)) :=
          ((continuous_const (y := v (ins t y))).sub hv.continuous).enorm.measurable.pow_const _
        exact cube_lintegral_split T (fun x' => ‖v (ins t y) - v x'‖ₑ ^ (2 : ℝ)) hm_y
      rw [hsplit_lhs]
      have hterm1 := poincare_term1 hT hv
      have hterm2 :
          ∫⁻ _t in Set.Icc (0 : ℝ) T, ∫⁻ y in cube n T,
            ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ z in cube n T,
              2 * ‖v (ins s y) - v (ins s z)‖ₑ ^ (2 : ℝ) ≤
          ((2 : ℝ≥0∞) ^ (n + 1)) * (ENNReal.ofReal T) ^ (n + 3) *
            ∫⁻ x in cube (n + 1) T,
              ∑ j : Fin n, ‖fderiv ℝ v x (Pi.single j.succ 1)‖ₑ ^ (2 : ℝ) := by
        have hvol_Icc : volume (Set.Icc (0 : ℝ) T) = ENNReal.ofReal T := by
          simp [Real.volume_Icc]
        rw [setLIntegral_const, hvol_Icc, poincare_term2_swap T hv]
        have hih_s : ∀ s : ℝ,
            ∫⁻ y in cube n T, ∫⁻ z in cube n T, ‖v (ins s y) - v (ins s z)‖ₑ ^ (2 : ℝ) ≤
              ((2 : ℝ≥0∞) ^ n) * (ENNReal.ofReal T) ^ (n + 2) *
                ∫⁻ y in cube n T,
                  ∑ j : Fin n, ‖fderiv ℝ v (ins s y) (Pi.single j.succ 1)‖ₑ ^ (2 : ℝ) := fun s => by
          obtain ⟨hv_s, hgrad_s⟩ := poincare_slice_grad hv s
          rw [← lintegral_congr hgrad_s]
          exact poincare_double_integral n hT hv_s
        have hstep2 :
            2 * (∫⁻ s in Set.Icc (0 : ℝ) T,
              ∫⁻ y in cube n T, ∫⁻ z in cube n T, ‖v (ins s y) - v (ins s z)‖ₑ ^ (2 : ℝ)) *
              ENNReal.ofReal T ≤
            2 * (∫⁻ s in Set.Icc (0 : ℝ) T,
              ((2 : ℝ≥0∞) ^ n) * (ENNReal.ofReal T) ^ (n + 2) *
                ∫⁻ y in cube n T,
                  ∑ j : Fin n, ‖fderiv ℝ v (ins s y) (Pi.single j.succ 1)‖ₑ ^ (2 : ℝ)) *
              ENNReal.ofReal T := by
          gcongr with s
          exact hih_s s
        refine hstep2.trans_eq ?_
        have hmeas_sum : Measurable (fun x : X (n + 1) =>
            ∑ j : Fin n, ‖fderiv ℝ v x (Pi.single j.succ 1)‖ₑ ^ (2 : ℝ)) :=
          Finset.measurable_sum _ fun j _ =>
            ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).enorm.measurable.pow_const _
        have hmeas_inner : Measurable (fun s : ℝ =>
            ∫⁻ y in cube n T,
              ∑ j : Fin n, ‖fderiv ℝ v (ins s y) (Pi.single j.succ 1)‖ₑ ^ (2 : ℝ)) :=
          (hmeas_sum.comp hins_cont.measurable).lintegral_prod_right'
        rw [lintegral_const_mul _ hmeas_inner, ← cube_lintegral_split T _ hmeas_sum]
        ring
      refine (poincare_split_sum T hv).trans ((add_le_add hterm1 hterm2).trans ?_)
      have h2le : (2 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (n + 1) := by
        calc (2 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ≥0∞) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hcomb :
          2 * (ENNReal.ofReal T) ^ (n + 3) *
            (∫⁻ x in cube (n + 1) T, ‖fderiv ℝ v x (Pi.single 0 1)‖ₑ ^ (2 : ℝ)) +
          ((2 : ℝ≥0∞) ^ (n + 1)) * (ENNReal.ofReal T) ^ (n + 3) *
            (∫⁻ x in cube (n + 1) T,
              ∑ j : Fin n, ‖fderiv ℝ v x (Pi.single j.succ 1)‖ₑ ^ (2 : ℝ)) ≤
          ((2 : ℝ≥0∞) ^ (n + 1)) * (ENNReal.ofReal T) ^ (n + 3) *
            ((∫⁻ x in cube (n + 1) T, ‖fderiv ℝ v x (Pi.single 0 1)‖ₑ ^ (2 : ℝ)) +
              ∫⁻ x in cube (n + 1) T,
                ∑ j : Fin n, ‖fderiv ℝ v x (Pi.single j.succ 1)‖ₑ ^ (2 : ℝ)) := by
        rw [mul_add]
        gcongr
      refine hcomb.trans_eq ?_
      rw [← lintegral_add_left
        (((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).enorm.measurable.pow_const _)]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [enorm_gradVec_sq_eq, Fin.sum_univ_succ]

private lemma poincare_cube_smooth {n : ℕ} {T : ℝ} (hT : 0 < T)
    {v : X n → ℂ} (hv : ContDiff ℝ 1 v) (hmean : ∫ x, v x ∂cell n T = 0) :
    (ENNReal.ofReal T)⁻¹ * eLpNorm v 2 (cell n T) ≤
      (2 : ℝ≥0∞) ^ n * gradL2Norm T (fderiv ℝ v) := by
  have := isFiniteMeasure_cell n hT
  have hvol_real : volume.real (cube n T) = T ^ n := by
    rw [Measure.real, volume_cube n hT, ENNReal.toReal_pow, ENNReal.toReal_ofReal hT.le]
  have hpt : ∀ x : X n,
      (ENNReal.ofReal T) ^ n * ‖v x‖ₑ ≤ ∫⁻ y in cube n T, ‖v x - v y‖ₑ := fun x => by
    have hint_v : IntegrableOn v (cube n T) volume :=
      hv.continuous.continuousOn.integrableOn_compact (isCompact_cube n T)
    have hint_c : IntegrableOn (fun _ : X n => v x) (cube n T) volume :=
      integrableOn_const (volume_cube_lt_top n hT).ne
    have hsub_eq : (T ^ n : ℝ) • v x = ∫ y in cube n T, (v x - v y) := by
      rw [integral_sub hint_c hint_v, setIntegral_const, hvol_real,
        show (∫ y in cube n T, v y) = 0 from hmean, sub_zero]
    have hnorm : T ^ n * ‖v x‖ ≤ ∫ y in cube n T, ‖v x - v y‖ := by
      have h1 : ‖(T ^ n : ℝ) • v x‖ = T ^ n * ‖v x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hT.le n)]
      rw [← h1, hsub_eq]
      exact norm_integral_le_integral_norm _
    have hof := ENNReal.ofReal_le_ofReal hnorm
    have hint_norm : IntegrableOn (fun y => ‖v x - v y‖) (cube n T) volume :=
      ((continuous_const (y := v x)).sub hv.continuous).norm.continuousOn.integrableOn_compact
        (isCompact_cube n T)
    rw [ENNReal.ofReal_mul (pow_nonneg hT.le n), ENNReal.ofReal_pow hT.le,
      ofReal_norm,
      ofReal_integral_eq_lintegral_ofReal hint_norm
        (Eventually.of_forall fun _ => norm_nonneg _)] at hof
    simpa [ofReal_norm] using hof
  have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hsq_pt : ∀ x : X n,
      ((ENNReal.ofReal T) ^ n) ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 : ℝ) ≤
        (ENNReal.ofReal T) ^ n * ∫⁻ y in cube n T, ‖v x - v y‖ₑ ^ (2 : ℝ) := fun x => by
    have h1 := ENNReal.rpow_le_rpow (hpt x) (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h1
    refine h1.trans ?_
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (cell n T) h22
      (f := fun _ => (1 : ℝ≥0∞)) (g := fun y => ‖v x - v y‖ₑ) measurable_const.aemeasurable
      ((continuous_const (y := v x)).sub hv.continuous).enorm.measurable.aemeasurable
    have hcs2 := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hcs2
    norm_num at hcs2
    have hvol1 : ∫⁻ _y, (1 : ℝ≥0∞) ∂cell n T = (ENNReal.ofReal T) ^ n := by
      simp [cell_eq, volume_cube n hT]
    rw [cell_eq, Measure.restrict_apply_univ, volume_cube n hT] at hcs2
    simpa [cell_eq] using hcs2
  have hint_sq :
      ((ENNReal.ofReal T) ^ n) ^ (2 : ℝ) * ∫⁻ x in cube n T, ‖v x‖ₑ ^ (2 : ℝ) ≤
        (ENNReal.ofReal T) ^ n *
          (((2 : ℝ≥0∞) ^ n) * (ENNReal.ofReal T) ^ (n + 2) *
            ∫⁻ x in cube n T, ‖gradVec (fderiv ℝ v x)‖ₑ ^ (2 : ℝ)) := by
    rw [← lintegral_const_mul _ (hv.continuous.enorm.measurable.pow_const _)]
    calc ∫⁻ x in cube n T, ((ENNReal.ofReal T) ^ n) ^ (2 : ℝ) * ‖v x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in cube n T,
            (ENNReal.ofReal T) ^ n * ∫⁻ y in cube n T, ‖v x - v y‖ₑ ^ (2 : ℝ) :=
          lintegral_mono hsq_pt
      _ = (ENNReal.ofReal T) ^ n *
            ∫⁻ x in cube n T, ∫⁻ y in cube n T, ‖v x - v y‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_const_mul]
          exact (((hv.continuous.comp continuous_fst).sub
            (hv.continuous.comp continuous_snd)).enorm.measurable.pow_const _).lintegral_prod_right'
      _ ≤ _ := mul_le_mul_right (poincare_double_integral n hT hv) _
  have hTn_ne0 : (ENNReal.ofReal T) ^ (2 * n) ≠ 0 := by
    have : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT).ne'
    exact pow_ne_zero _ this
  have hTn_neT : (ENNReal.ofReal T) ^ (2 * n) ≠ ∞ :=
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  have hrew_l : ((ENNReal.ofReal T) ^ n) ^ (2 : ℝ) = (ENNReal.ofReal T) ^ (2 * n) := by
    rw [ENNReal.rpow_two, ← pow_mul, mul_comm]
  have hrew_r :
      (ENNReal.ofReal T) ^ n *
        (((2 : ℝ≥0∞) ^ n) * (ENNReal.ofReal T) ^ (n + 2) *
          ∫⁻ x in cube n T, ‖gradVec (fderiv ℝ v x)‖ₑ ^ (2 : ℝ)) =
      (ENNReal.ofReal T) ^ (2 * n) *
        (((2 : ℝ≥0∞) ^ n) * (ENNReal.ofReal T) ^ 2 *
          ∫⁻ x in cube n T, ‖gradVec (fderiv ℝ v x)‖ₑ ^ (2 : ℝ)) := by
    have hpow : (ENNReal.ofReal T) ^ n * (ENNReal.ofReal T) ^ (n + 2) =
        (ENNReal.ofReal T) ^ (2 * n) * (ENNReal.ofReal T) ^ 2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (ENNReal.ofReal T) ^ n *
          (((2 : ℝ≥0∞) ^ n) * (ENNReal.ofReal T) ^ (n + 2) *
            ∫⁻ x in cube n T, ‖gradVec (fderiv ℝ v x)‖ₑ ^ (2 : ℝ))
        = ((ENNReal.ofReal T) ^ n * (ENNReal.ofReal T) ^ (n + 2)) *
            (((2 : ℝ≥0∞) ^ n) * ∫⁻ x in cube n T, ‖gradVec (fderiv ℝ v x)‖ₑ ^ (2 : ℝ)) := by ring
      _ = ((ENNReal.ofReal T) ^ (2 * n) * (ENNReal.ofReal T) ^ 2) *
            (((2 : ℝ≥0∞) ^ n) * ∫⁻ x in cube n T, ‖gradVec (fderiv ℝ v x)‖ₑ ^ (2 : ℝ)) := by
          rw [hpow]
      _ = _ := by ring
  rw [hrew_l, hrew_r] at hint_sq
  have hcancel := (ENNReal.mul_le_mul_iff_right hTn_ne0 hTn_neT).1 hint_sq
  have hrt := ENNReal.rpow_le_rpow hcancel (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← eLpNorm_two_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← eLpNorm_two_eq,
    ← gradL2Norm] at hrt
  have h2pow : (((2 : ℝ≥0∞) ^ n) ^ (1 / 2 : ℝ)) ≤ (2 : ℝ≥0∞) ^ n := by
    have hge1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n := one_le_pow₀ (by norm_num)
    simpa using ENNReal.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hTpow : ((ENNReal.ofReal T) ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal T := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [hTpow] at hrt
  have hle : eLpNorm v 2 (cell n T) ≤
      ENNReal.ofReal T * ((2 : ℝ≥0∞) ^ n * gradL2Norm T (fderiv ℝ v)) := by
    calc eLpNorm v 2 (cell n T)
        ≤ ((2 : ℝ≥0∞) ^ n) ^ (1 / 2 : ℝ) * ENNReal.ofReal T * gradL2Norm T (fderiv ℝ v) := hrt
      _ ≤ (2 : ℝ≥0∞) ^ n * ENNReal.ofReal T * gradL2Norm T (fderiv ℝ v) := by gcongr
      _ = ENNReal.ofReal T * ((2 : ℝ≥0∞) ^ n * gradL2Norm T (fderiv ℝ v)) := by ring
  have hmul := mul_le_mul_right hle (ENNReal.ofReal T)⁻¹
  have hTne0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT).ne'
  rw [← mul_assoc, ENNReal.inv_mul_cancel hTne0 ENNReal.ofReal_ne_top, one_mul] at hmul
  exact hmul

/-! ### Section 5: Passage to the limit in PeriodicH1 and final theorem -/

private lemma eLpNorm_tendsto_of_sub {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : ℕ → α → E} {u : α → E}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hu : MemLp u 2 μ)
    (hlim : Tendsto (fun j => eLpNorm (f j - u) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 (eLpNorm u 2 μ)) := by
  have hu_lt : eLpNorm u 2 μ < ∞ := hu.eLpNorm_lt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun j => eLpNorm u 2 μ - eLpNorm (f j - u) 2 μ)
    (h := fun j => eLpNorm u 2 μ + eLpNorm (f j - u) 2 μ) ?_ ?_ ?_ ?_
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl hu_lt.ne)
  · simpa using tendsto_const_nhds.add hlim
  · refine Eventually.of_forall fun j => ?_
    refine tsub_le_iff_right.2 ?_
    have htri := eLpNorm_add_le (hf j) ((hf j).sub hu.1).neg (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have heq : f j + -(f j - u) = u := by ext x; simp
    rw [heq, eLpNorm_neg] at htri
    exact htri
  · refine Eventually.of_forall fun j => ?_
    have htri := eLpNorm_add_le hu.1 ((hf j).sub hu.1) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have heq : u + (f j - u) = f j := by ext x; simp
    rw [heq] at htri
    exact htri

private lemma eLpNorm_le_of_ae_tendsto {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {r : ℝ≥0∞} (hr0 : r ≠ 0) {f : ℕ → α → E} {u : α → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (u x)))
    {M : ℕ → ℝ≥0∞} {M₀ : ℝ≥0∞} (hbound : ∀ k, eLpNorm (f k) r μ ≤ M k)
    (hM : Tendsto M atTop (𝓝 M₀)) :
    eLpNorm u r μ ≤ M₀ := by
  by_cases hrT : r = ∞
  · subst hrT
    rw [eLpNorm_exponent_top, eLpNormEssSup]
    refine essSup_le_of_ae_le M₀ ?_
    have hall : ∀ᵐ x ∂μ, ∀ k, ‖f k x‖ₑ ≤ M k := by
      rw [ae_all_iff]
      intro k
      filter_upwards [ae_le_eLpNormEssSup (f := f k) (μ := μ)] with x hx
      have hbk : eLpNormEssSup (f k) μ ≤ M k := by
        simpa [eLpNorm_exponent_top] using hbound k
      exact hx.trans hbk
    filter_upwards [hae, hall] with x hx hxk
    exact le_of_tendsto_of_tendsto (continuous_enorm.continuousAt.tendsto.comp hx) hM
      (Eventually.of_forall hxk)
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrT
    have hpow : ∀ k, ∫⁻ x, ‖f k x‖ₑ ^ r.toReal ∂μ ≤ M k ^ r.toReal := fun k => by
      have h1 := ENNReal.rpow_le_rpow (hbound k) hr_pos.le
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrT, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at h1
      exact h1
    have hlim_ae : ∀ᵐ x ∂μ,
        ‖u x‖ₑ ^ r.toReal = liminf (fun k => ‖f k x‖ₑ ^ r.toReal) atTop := by
      filter_upwards [hae] with x hx
      have ht : Tendsto (fun k => ‖f k x‖ₑ ^ r.toReal) atTop (𝓝 (‖u x‖ₑ ^ r.toReal)) :=
        ((ENNReal.continuous_rpow_const (y := r.toReal)).continuousAt.tendsto.comp
          (continuous_enorm.continuousAt.tendsto.comp hx))
      exact ht.liminf_eq.symm
    have hfatou : ∫⁻ x, ‖u x‖ₑ ^ r.toReal ∂μ ≤ M₀ ^ r.toReal := by
      calc ∫⁻ x, ‖u x‖ₑ ^ r.toReal ∂μ
          = ∫⁻ x, liminf (fun k => ‖f k x‖ₑ ^ r.toReal) atTop ∂μ := lintegral_congr_ae hlim_ae
        _ ≤ liminf (fun k => ∫⁻ x, ‖f k x‖ₑ ^ r.toReal ∂μ) atTop :=
            lintegral_liminf_le' fun k => (hf k).enorm.pow_const _
        _ ≤ liminf (fun k => M k ^ r.toReal) atTop :=
            liminf_le_liminf (Eventually.of_forall hpow) (by isBoundedDefault) (by isBoundedDefault)
        _ = M₀ ^ r.toReal :=
            ((ENNReal.continuous_rpow_const (y := r.toReal)).continuousAt.tendsto.comp hM).liminf_eq
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrT]
    have hrt := ENNReal.rpow_le_rpow hfatou (by positivity : (0 : ℝ) ≤ 1 / r.toReal)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one] at hrt
    exact hrt

private lemma gn_periodicH1_main {n : ℕ} (hn : 1 ≤ n) {r : ℝ≥0∞} (hr : AdmissibleExp n r)
    {C : ℝ≥0∞} (hCT : C < ∞) (h1C : 1 ≤ C)
    (hsmooth : ∀ {T : ℝ}, 0 < T → ∀ {v : X n → ℂ}, ContDiff ℝ 1 v →
      let θ := gnTheta n r
      eLpNorm v r (cell n T) ≤
        C * (gradL2Norm T (fderiv ℝ v) ^ θ * eLpNorm v 2 (cell n T) ^ (1 - θ) +
          (ENNReal.ofReal T) ^ (-θ) * eLpNorm v 2 (cell n T)))
    {T : ℝ} (hT : 0 < T) {u : X n → ℂ} {D : X n → X n →L[ℝ] ℂ} (hH1 : PeriodicH1 T u D) :
    let θ := gnTheta n r
    (eLpNorm u r (cell n T) ≤
      C * (gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ) +
        (ENNReal.ofReal T) ^ (-θ) * eLpNorm u 2 (cell n T))) ∧
    ((∫ x, u x ∂cell n T = 0) →
      eLpNorm u r (cell n T) ≤
        C * (1 + (2 : ℝ≥0∞) ^ n) * gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ)) := by
  intro θ
  have := isFiniteMeasure_cell n hT
  obtain ⟨hθ0, hθ1⟩ := gnTheta_bounds hn hr
  have hr0 : r ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hr.1).ne'
  rcases hH1 with ⟨_, _, hu2, hD2, v, hv_c1, _, hv_u, hv_D⟩
  have hgradD2 : MemLp (fun x => gradVec (D x)) 2 (cell n T) := by
    refine ⟨continuous_gradVec.comp_aestronglyMeasurable hD2.1, ?_⟩
    have hle := eLpNorm_two_le_mul_of_pointwise (T := T) (Real.sqrt_nonneg n)
      (fun x => norm_gradVec_le (D x))
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD2.eLpNorm_lt_top)
  have hgrad_sub : Tendsto (fun j => eLpNorm
      ((fun x => gradVec (fderiv ℝ (v j) x)) - (fun x => gradVec (D x))) 2 (cell n T))
      atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun j => ENNReal.ofReal (Real.sqrt n) *
        eLpNorm (fderiv ℝ (v j) - D) 2 (cell n T)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hv_D (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0 (fun _ => zero_le)
      (fun j => eLpNorm_two_le_mul_of_pointwise (T := T) (Real.sqrt_nonneg n) fun x => by
        rw [Pi.sub_apply, ← gradVec_sub]
        exact norm_gradVec_le ((fderiv ℝ (v j) - D) x))
  have hgrad_lim : Tendsto (fun j => gradL2Norm T (fderiv ℝ (v j))) atTop (𝓝 (gradL2Norm T D)) :=
    eLpNorm_tendsto_of_sub (fun j => (continuous_gradVec_fderiv (hv_c1 j)).aestronglyMeasurable)
      hgradD2 hgrad_sub
  have hu_lim : Tendsto (fun j => eLpNorm (v j) 2 (cell n T)) atTop (𝓝 (eLpNorm u 2 (cell n T))) :=
    eLpNorm_tendsto_of_sub (fun j => (hv_c1 j).continuous.aestronglyMeasurable) hu2 hv_u
  have hpart1 :
      eLpNorm u r (cell n T) ≤
        C * (gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ) +
          (ENNReal.ofReal T) ^ (-θ) * eLpNorm u 2 (cell n T)) := by
    have htm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun j => (hv_c1 j).continuous.aestronglyMeasurable) hu2.1 hv_u
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := htm.exists_seq_tendsto_ae
    have hM_lim : Tendsto (fun k =>
        C * (gradL2Norm T (fderiv ℝ (v (φ k))) ^ θ * eLpNorm (v (φ k)) 2 (cell n T) ^ (1 - θ) +
          (ENNReal.ofReal T) ^ (-θ) * eLpNorm (v (φ k)) 2 (cell n T))) atTop
        (𝓝 (C * (gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ) +
          (ENNReal.ofReal T) ^ (-θ) * eLpNorm u 2 (cell n T)))) := by
      have hg_k := hgrad_lim.comp hφ_mono.tendsto_atTop
      have hu_k := hu_lim.comp hφ_mono.tendsto_atTop
      have ht1 := (ENNReal.continuous_rpow_const (y := θ)).continuousAt.tendsto.comp hg_k
      have ht2 := (ENNReal.continuous_rpow_const (y := 1 - θ)).continuousAt.tendsto.comp hu_k
      have hm1 : Tendsto (fun k => gradL2Norm T (fderiv ℝ (v (φ k))) ^ θ *
            eLpNorm (v (φ k)) 2 (cell n T) ^ (1 - θ)) atTop
          (𝓝 (gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ))) :=
        ENNReal.Tendsto.mul ht1
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hu2.eLpNorm_lt_top.ne))
          ht2 (Or.inr (ENNReal.rpow_ne_top_of_nonneg hθ0 hgradD2.eLpNorm_lt_top.ne))
      have hTpow_ne : (ENNReal.ofReal T) ^ (-θ) ≠ ∞ := by
        rw [ENNReal.rpow_neg]
        exact ENNReal.inv_ne_top.2
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hT) ENNReal.ofReal_ne_top).ne'
      have hm2 : Tendsto (fun k => (ENNReal.ofReal T) ^ (-θ) *
            eLpNorm (v (φ k)) 2 (cell n T)) atTop
          (𝓝 ((ENNReal.ofReal T) ^ (-θ) * eLpNorm u 2 (cell n T))) :=
        ENNReal.Tendsto.const_mul hu_k (Or.inr hTpow_ne)
      exact ENNReal.Tendsto.const_mul (hm1.add hm2) (Or.inr hCT.ne)
    exact eLpNorm_le_of_ae_tendsto hr0 (fun k => (hv_c1 (φ k)).continuous.aestronglyMeasurable)
      hφ_ae (fun k => hsmooth hT (hv_c1 (φ k))) hM_lim
  refine ⟨hpart1, fun hmean => ?_⟩
  let c : ℕ → ℂ := fun j => (T ^ n)⁻¹ • ∫ x, v j x ∂cell n T
  let w : ℕ → X n → ℂ := fun j x => v j x - c j
  have hw_c1 : ∀ j, ContDiff ℝ 1 (w j) := fun j => (hv_c1 j).sub contDiff_const
  have hw_fderiv : ∀ j, fderiv ℝ (w j) = fderiv ℝ (v j) := fun j => by
    ext x h; simp [w, fderiv_sub_const]
  have hw_mean : ∀ j, ∫ x, w j x ∂cell n T = 0 := fun j => by
    have hv_int : Integrable (v j) (cell n T) :=
      (hv_c1 j).continuous.continuousOn.integrableOn_compact (isCompact_cube n T)
    have hc_int : Integrable (fun _ : X n => c j) (cell n T) := integrable_const (c j)
    rw [integral_sub hv_int hc_int, integral_const]
    have hvol_real : (cell n T).real Set.univ = T ^ n := by
      rw [Measure.real, cell_eq, Measure.restrict_apply_univ, volume_cube n hT,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hT.le]
    rw [hvol_real]
    dsimp [c]
    rw [← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (pow_ne_zero n hT.ne'), Complex.ofReal_one, one_mul, sub_self]
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun j => ‖c j‖) atTop (𝓝 0) := by
      refine squeeze_zero
        (g := fun j => (T ^ n)⁻¹ * (T ^ n) ^ (1 / 2 : ℝ) * (eLpNorm (v j - u) 2 (cell n T)).toReal)
        (fun _ => norm_nonneg _) (fun j => ?_) ?_
      · show ‖c j‖ ≤ (T ^ n)⁻¹ * (T ^ n) ^ (1 / 2 : ℝ) * (eLpNorm (v j - u) 2 (cell n T)).toReal
        dsimp [c]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hT.le n))]
        have hv_int : Integrable (v j) (cell n T) :=
          (hv_c1 j).continuous.continuousOn.integrableOn_compact (isCompact_cube n T)
        have hu_int : Integrable u (cell n T) := hu2.integrable (by norm_num)
        have hsub : ∫ x, v j x ∂cell n T = ∫ x, (v j - u) x ∂cell n T := by
          rw [Pi.sub_def, integral_sub hv_int hu_int, hmean, sub_zero]
        rw [hsub]
        have h1 : ‖∫ x, (v j - u) x ∂cell n T‖ ≤ ∫ x, ‖(v j - u) x‖ ∂cell n T :=
          norm_integral_le_integral_norm _
        have h2 : ∫ x, ‖(v j - u) x‖ ∂cell n T ≤
            (T ^ n) ^ (1 / 2 : ℝ) * (eLpNorm (v j - u) 2 (cell n T)).toReal := by
          have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (cell n T) h22
            (f := fun _ => (1 : ℝ≥0∞)) measurable_const.aemeasurable
            ((hv_c1 j).continuous.aestronglyMeasurable.sub hu2.1).enorm
          have hvol : ∫⁻ _x, (1 : ℝ≥0∞) ∂cell n T = (ENNReal.ofReal T) ^ n := by
            simp [cell_eq, volume_cube n hT]
          have hleft : ENNReal.ofReal (∫ x, ‖(v j - u) x‖ ∂cell n T) =
              ∫⁻ x, ‖(v j - u) x‖ₑ ∂cell n T := by
            rw [ofReal_integral_eq_lintegral_ofReal (hv_int.sub hu_int).norm
              (Eventually.of_forall fun _ => norm_nonneg _)]
            refine lintegral_congr fun x => by simp [ofReal_norm]
          have hlt : eLpNorm (v j - u) 2 (cell n T) < ∞ := by
            have hv2 : MemLp (v j) 2 (cell n T) :=
              ⟨(hv_c1 j).continuous.aestronglyMeasurable, eLpNorm_lt_top_of_continuous hT (hv_c1 j).continuous 2⟩
            exact (hv2.sub hu2).eLpNorm_lt_top
          have hright : ((ENNReal.ofReal T) ^ n) ^ (1 / 2 : ℝ) * eLpNorm (v j - u) 2 (cell n T) =
              ENNReal.ofReal ((T ^ n) ^ (1 / 2 : ℝ) * (eLpNorm (v j - u) 2 (cell n T)).toReal) := by
            rw [← ENNReal.ofReal_pow hT.le,
              ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hT.le n) (by norm_num),
              ← ENNReal.ofReal_toReal hlt.ne,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hT.le n) _),
              ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          have hcs' : ∫⁻ x, ‖(v j - u) x‖ₑ ∂cell n T ≤
              ((ENNReal.ofReal T) ^ n) ^ (1 / 2 : ℝ) * eLpNorm (v j - u) 2 (cell n T) := by
            rw [eLpNorm_two_eq]
            simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one, cell_eq,
              Measure.restrict_apply_univ, volume_cube n hT] at hcs ⊢
            exact hcs
          rw [← hleft, hright] at hcs'
          exact (ENNReal.ofReal_le_ofReal_iff
            (mul_nonneg (Real.rpow_nonneg (pow_nonneg hT.le n) _) ENNReal.toReal_nonneg)).1 hcs'
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 (pow_nonneg hT.le n))
      · have htoReal : Tendsto (fun j => (eLpNorm (v j - u) 2 (cell n T)).toReal) atTop (𝓝 0) := by
          have h1 : Tendsto (fun j => (eLpNorm (v j - u) 2 (cell n T)).toReal) atTop
              (𝓝 (0 : ℝ≥0∞).toReal) :=
            (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hv_u
          simpa using h1
        simpa using tendsto_const_nhds.mul htoReal
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim
  have hw_u : Tendsto (fun j => eLpNorm (w j - u) 2 (cell n T)) atTop (𝓝 0) := by
    have hconst_lim : Tendsto (fun j => eLpNorm (fun _ : X n => c j) 2 (cell n T)) atTop (𝓝 0) := by
      have heq : (fun j => eLpNorm (fun _ : X n => c j) 2 (cell n T)) =
          (fun j => ‖c j‖ₑ * ((ENNReal.ofReal T) ^ n) ^ (1 / 2 : ℝ)) := by
        ext j
        rw [eLpNorm_two_eq, setLIntegral_const, volume_cube n hT,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
      rw [heq]
      have h1 : Tendsto (fun j => ‖c j‖ₑ) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun j => ‖c j‖ₑ) atTop (𝓝 ‖(0 : ℂ)‖ₑ) :=
          (continuous_enorm.continuousAt (x := (0 : ℂ))).tendsto.comp hc_lim
        simpa using hcomp
      have hvol_fin : ((ENNReal.ofReal T) ^ n) ^ (1 / 2 : ℝ) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hvol_fin)
    have hadd0 : Tendsto (fun j => eLpNorm (v j - u) 2 (cell n T) +
        eLpNorm (fun _ : X n => c j) 2 (cell n T)) atTop (𝓝 0) := by
      simpa using hv_u.add hconst_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd0 (fun _ => zero_le)
      (fun j => ?_)
    have htri := eLpNorm_add_le ((hv_c1 j).continuous.aestronglyMeasurable.sub hu2.1)
      (aestronglyMeasurable_const (b := -c j)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have heq : (v j - u) + (fun _ => -c j) = w j - u := by
      ext x; simp [w]; ring
    rw [heq, show (fun _ : X n => -c j) = -(fun _ => c j) from rfl, eLpNorm_neg] at htri
    exact htri
  have hw_lim : Tendsto (fun j => eLpNorm (w j) 2 (cell n T)) atTop (𝓝 (eLpNorm u 2 (cell n T))) :=
    eLpNorm_tendsto_of_sub (fun j => (hw_c1 j).continuous.aestronglyMeasurable) hu2 hw_u
  have hw_bound : ∀ j,
      eLpNorm (w j) r (cell n T) ≤
        C * (1 + (2 : ℝ≥0∞) ^ n) *
          gradL2Norm T (fderiv ℝ (v j)) ^ θ * eLpNorm (w j) 2 (cell n T) ^ (1 - θ) := fun j => by
    have h1 := hsmooth hT (hw_c1 j)
    rw [hw_fderiv j] at h1
    have hpoin := poincare_cube_smooth hT (hw_c1 j) (hw_mean j)
    rw [hw_fderiv j] at hpoin
    have hpoin_θ :
        (ENNReal.ofReal T) ^ (-θ) * eLpNorm (w j) 2 (cell n T) ≤
          (2 : ℝ≥0∞) ^ n * (gradL2Norm T (fderiv ℝ (v j)) ^ θ *
            eLpNorm (w j) 2 (cell n T) ^ (1 - θ)) := by
      have hpow := ENNReal.rpow_le_rpow hpoin hθ0
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0, ENNReal.mul_rpow_of_nonneg _ _ hθ0,
        ENNReal.inv_rpow, ← ENNReal.rpow_neg] at hpow
      have h2le : ((2 : ℝ≥0∞) ^ n) ^ θ ≤ (2 : ℝ≥0∞) ^ n := by
        simpa using ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hθ1
      have hmerge : eLpNorm (w j) 2 (cell n T) ^ θ * eLpNorm (w j) 2 (cell n T) ^ (1 - θ) =
          eLpNorm (w j) 2 (cell n T) := by
        by_cases h0 : eLpNorm (w j) 2 (cell n T) = 0
        · by_cases hθz : θ = 0
          · simp [h0, hθz]
          · rw [h0, ENNReal.zero_rpow_of_pos (lt_of_le_of_ne hθ0 (Ne.symm hθz)), zero_mul]
        · rw [← ENNReal.rpow_add _ _ h0 (eLpNorm_lt_top_of_continuous hT (hw_c1 j).continuous 2).ne]
          simp
      calc (ENNReal.ofReal T) ^ (-θ) * eLpNorm (w j) 2 (cell n T)
          = ((ENNReal.ofReal T) ^ (-θ) * eLpNorm (w j) 2 (cell n T) ^ θ) *
              eLpNorm (w j) 2 (cell n T) ^ (1 - θ) := by rw [mul_assoc, hmerge]
        _ ≤ (((2 : ℝ≥0∞) ^ n) ^ θ * gradL2Norm T (fderiv ℝ (v j)) ^ θ) *
              eLpNorm (w j) 2 (cell n T) ^ (1 - θ) := by gcongr
        _ ≤ ((2 : ℝ≥0∞) ^ n * gradL2Norm T (fderiv ℝ (v j)) ^ θ) *
              eLpNorm (w j) 2 (cell n T) ^ (1 - θ) := by gcongr
        _ = _ := by ring
    calc eLpNorm (w j) r (cell n T)
        ≤ C * (gradL2Norm T (fderiv ℝ (v j)) ^ θ * eLpNorm (w j) 2 (cell n T) ^ (1 - θ) +
            (ENNReal.ofReal T) ^ (-θ) * eLpNorm (w j) 2 (cell n T)) := h1
      _ ≤ C * (gradL2Norm T (fderiv ℝ (v j)) ^ θ * eLpNorm (w j) 2 (cell n T) ^ (1 - θ) +
            (2 : ℝ≥0∞) ^ n * (gradL2Norm T (fderiv ℝ (v j)) ^ θ *
              eLpNorm (w j) 2 (cell n T) ^ (1 - θ))) := by gcongr
      _ = _ := by ring
  have htm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun j => (hw_c1 j).continuous.aestronglyMeasurable) hu2.1 hw_u
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := htm.exists_seq_tendsto_ae
  have hM_lim : Tendsto (fun k =>
      C * (1 + (2 : ℝ≥0∞) ^ n) *
        gradL2Norm T (fderiv ℝ (v (φ k))) ^ θ * eLpNorm (w (φ k)) 2 (cell n T) ^ (1 - θ)) atTop
      (𝓝 (C * (1 + (2 : ℝ≥0∞) ^ n) *
        gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ))) := by
    have hg_k := hgrad_lim.comp hφ_mono.tendsto_atTop
    have hw_k := hw_lim.comp hφ_mono.tendsto_atTop
    have ht1 := (ENNReal.continuous_rpow_const (y := θ)).continuousAt.tendsto.comp hg_k
    have ht2 := (ENNReal.continuous_rpow_const (y := 1 - θ)).continuousAt.tendsto.comp hw_k
    have hC2_ne : C * (1 + (2 : ℝ≥0∞) ^ n) ≠ ∞ :=
      ENNReal.mul_ne_top hCT.ne (ENNReal.add_ne_top.2 ⟨by simp, (ENNReal.pow_lt_top (by simp)).ne⟩)
    have hm1 : Tendsto (fun k => gradL2Norm T (fderiv ℝ (v (φ k))) ^ θ *
          eLpNorm (w (φ k)) 2 (cell n T) ^ (1 - θ)) atTop
        (𝓝 (gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ))) :=
      ENNReal.Tendsto.mul ht1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hu2.eLpNorm_lt_top.ne))
        ht2 (Or.inr (ENNReal.rpow_ne_top_of_nonneg hθ0 hgradD2.eLpNorm_lt_top.ne))
    have hrew := ENNReal.Tendsto.const_mul hm1 (Or.inr hC2_ne)
    simpa [mul_assoc] using hrew
  exact eLpNorm_le_of_ae_tendsto hr0 (fun k => (hw_c1 (φ k)).continuous.aestronglyMeasurable)
    hφ_ae (fun k => hw_bound (φ k)) hM_lim

private lemma le_h1Norm_left {n : ℕ} {T : ℝ} (u : X n → ℂ) (D : X n → X n →L[ℝ] ℂ) :
    eLpNorm u 2 (cell n T) ≤ h1Norm T u D := by
  dsimp [h1Norm]
  have h1 : eLpNorm u 2 (cell n T) ^ 2 ≤ eLpNorm u 2 (cell n T) ^ 2 + gradL2Norm T D ^ 2 :=
    le_self_add
  have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h2
  simpa using h2

private lemma le_h1Norm_right {n : ℕ} {T : ℝ} (u : X n → ℂ) (D : X n → X n →L[ℝ] ℂ) :
    gradL2Norm T D ≤ h1Norm T u D := by
  dsimp [h1Norm]
  have h1 : gradL2Norm T D ^ 2 ≤ eLpNorm u 2 (cell n T) ^ 2 + gradL2Norm T D ^ 2 :=
    le_add_self
  have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h2
  simpa using h2

end OMA.P_mo_332122_c3

theorem OMA.solution : type_of% @OMA.S_mo_332122_c3.main := by
  open OMA.S_mo_332122_c3 OMA.P_mo_332122_c3 MeasureTheory in
  intro n hn r hr
  obtain ⟨C₀, hC₀T, h1C₀, hsmooth⟩ := gn_smooth_all hn hr
  obtain ⟨hθ0, hθ1⟩ := gnTheta_bounds hn hr
  refine ⟨C₀ * (1 + (2 : ENNReal) ^ n), ?_, fun T hT u D hH1 => ?_⟩
  · exact ENNReal.mul_lt_top hC₀T
      (ENNReal.add_lt_top.2 ⟨by simp, ENNReal.pow_lt_top (by simp)⟩)
  · dsimp only
    set θ := gnTheta n r
    obtain ⟨h1, h3⟩ := gn_periodicH1_main hn hr hC₀T h1C₀ hsmooth hT hH1
    have hC_le : C₀ ≤ C₀ * (1 + (2 : ENNReal) ^ n) :=
      le_mul_of_one_le_right' le_self_add
    have hpart1 :
        eLpNorm u r (cell n T) ≤
          C₀ * (1 + (2 : ENNReal) ^ n) *
            (gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ) +
              (ENNReal.ofReal T) ^ (-θ) * eLpNorm u 2 (cell n T)) :=
      h1.trans (mul_le_mul_left hC_le _)
    have hpart2 :
        eLpNorm u r (cell n T) ≤
          C₀ * (1 + (2 : ENNReal) ^ n) * (1 + (ENNReal.ofReal T) ^ (-θ)) *
            eLpNorm u 2 (cell n T) ^ (1 - θ) * h1Norm T u D ^ θ := by
      refine hpart1.trans ?_
      have hu2_lt : eLpNorm u 2 (cell n T) < ⊤ := hH1.2.2.1.eLpNorm_lt_top
      have hmerge : eLpNorm u 2 (cell n T) ^ (1 - θ) * eLpNorm u 2 (cell n T) ^ θ =
          eLpNorm u 2 (cell n T) := by
        by_cases h0 : eLpNorm u 2 (cell n T) = 0
        · by_cases hθz : θ = 0
          · simp [h0, hθz]
          · rw [h0, ENNReal.zero_rpow_of_pos (lt_of_le_of_ne hθ0 (Ne.symm hθz)), mul_zero]
        · rw [← ENNReal.rpow_add _ _ h0 hu2_lt.ne]; simp
      have hle_g : gradL2Norm T D ^ θ ≤ h1Norm T u D ^ θ :=
        ENNReal.rpow_le_rpow (le_h1Norm_right u D) hθ0
      have hle_u : eLpNorm u 2 (cell n T) ^ θ ≤ h1Norm T u D ^ θ :=
        ENNReal.rpow_le_rpow (le_h1Norm_left u D) hθ0
      calc C₀ * (1 + (2 : ENNReal) ^ n) *
            (gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ) +
              (ENNReal.ofReal T) ^ (-θ) * eLpNorm u 2 (cell n T))
          = C₀ * (1 + (2 : ENNReal) ^ n) *
            (gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ) +
              (ENNReal.ofReal T) ^ (-θ) *
                (eLpNorm u 2 (cell n T) ^ (1 - θ) * eLpNorm u 2 (cell n T) ^ θ)) := by
            rw [hmerge]
        _ ≤ C₀ * (1 + (2 : ENNReal) ^ n) *
            (h1Norm T u D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ) +
              (ENNReal.ofReal T) ^ (-θ) *
                (eLpNorm u 2 (cell n T) ^ (1 - θ) * h1Norm T u D ^ θ)) := by gcongr
        _ = C₀ * (1 + (2 : ENNReal) ^ n) * (1 + (ENNReal.ofReal T) ^ (-θ)) *
              eLpNorm u 2 (cell n T) ^ (1 - θ) * h1Norm T u D ^ θ := by ring
    exact ⟨hpart1, hpart2, h3⟩
