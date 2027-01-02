import OMAStatements.S_mo_89047_c3

/-!
Proof of `OMA.S_mo_89047_c3.main` for MathOverflow 89047
(https://mathoverflow.net/questions/89047):

1. Bivariate Oehlert-type `O(1 / n^2)` delta-method bound on general
   probability spaces via fourth-order Taylor expansion along rays,
   cancellation of centered i.i.d. linear and cubic moments, and
   `O(n^(-q))` bounds on `2q`-th moments of centered sample means.
2. Sharpness of `O(1 / n^2)` using dependent Rademacher pairs `X = Y`
   and `g(x, y) = x^2 * y^2`.
3. Necessity of a growth hypothesis on `g`, lifting the geometric
   counterexample (`p`, `Z`, `g`) from `mo-89047-c2` to an infinite
   product probability space (`Measure.infinitePi`) and showing that
   the approximation error diverges to `+∞`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff

namespace OMA.P_mo_89047_c3

open OMA.S_mo_89047_c3

/-! Part A: Bivariate Taylor expansion and remainder bound -/

noncomputable def taylor1 (g : ℝ × ℝ → ℝ) (m v : ℝ × ℝ) : ℝ :=
  fderiv ℝ g m v

noncomputable def taylor2 (g : ℝ × ℝ → ℝ) (m v : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ g) m v v

noncomputable def taylor3 (g : ℝ × ℝ → ℝ) (m v : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ 3 g m (fun _ : Fin 3 => v)

noncomputable def taylorPoly3 (g : ℝ × ℝ → ℝ) (m v : ℝ × ℝ) : ℝ :=
  g m + taylor1 g m v + taylor2 g m v / 2 + taylor3 g m v / 6

lemma hasDerivAt_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {m v : ℝ × ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F (m + t • v)) :
    HasDerivAt (fun s : ℝ => F (m + s • v)) (fderiv ℝ F (m + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ => m + s • v) v t := by
    have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
      (hasDerivAt_id t).smul_const v
    simpa only [one_smul] using h1.const_add m
  exact hF.hasFDerivAt.comp_hasDerivAt t hline

lemma iteratedDeriv_comp_line {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 4 g) (m v : ℝ × ℝ) :
    ∀ k ≤ 4, ∀ t,
      iteratedDeriv k (fun s : ℝ => g (m + s • v)) t =
        iteratedFDeriv ℝ k g (m + t • v) (fun _ : Fin k => v) := by
  intro k
  induction k with
  | zero =>
    intro _ t
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro hk t
    rw [iteratedDeriv_succ]
    have hprev : iteratedDeriv k (fun s : ℝ => g (m + s • v)) =
        fun s => iteratedFDeriv ℝ k g (m + s • v) (fun _ : Fin k => v) :=
      funext (ih (by omega))
    rw [hprev]
    have hdiff_it : Differentiable ℝ (iteratedFDeriv ℝ k g) :=
      (hg.iteratedFDeriv_right (m := 1) (by exact_mod_cast (show 1 + k ≤ 4 by omega))).differentiable
        (by norm_num)
    have hdiff_eval : DifferentiableAt ℝ
        (fun y : ℝ × ℝ => iteratedFDeriv ℝ k g y (fun _ : Fin k => v)) (m + t • v) := by
      let ev : (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ (fun _ : Fin k => v)
      exact ev.differentiableAt.comp (m + t • v) (hdiff_it (m + t • v))
    rw [(hasDerivAt_comp_line hdiff_eval).deriv]
    have hsucc := (hdiff_it (m + t • v)).iteratedFDeriv_succ_apply_left' (m := fun _ : Fin (k + 1) => v)
    have htail : Fin.tail (fun _ : Fin (k + 1) => v) = fun _ : Fin k => v := rfl
    rw [htail] at hsucc
    exact hsucc.symm

lemma local_taylor_remainder {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 4 g) (m : ℝ × ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 →
      |g (m + v) - taylorPoly3 g m v| ≤ M * ‖v‖ ^ 4 := by
  have h4c : Continuous (fun z => iteratedFDeriv ℝ 4 g z) :=
    hg.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall m 1).exists_bound_of_continuousOn h4c.continuousOn
  refine ⟨max M₀ 0 / 6, by positivity, fun v hv => ?_⟩
  let φ : ℝ → ℝ := fun s => g (m + s • v)
  have hφ : ContDiff ℝ 4 φ :=
    hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hbound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (3 + 1) φ (Set.Icc 0 1) y‖ ≤ max M₀ 0 * ‖v‖ ^ 4 := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.contDiffAt.of_le le_rfl) hy]
    change ‖iteratedDeriv 4 φ y‖ ≤ max M₀ 0 * ‖v‖ ^ 4
    rw [iteratedDeriv_comp_line hg m v 4 le_rfl y]
    have hball : m + y • v ∈ Metric.closedBall m 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hy.1]
      exact mul_le_one₀ hy.2 (norm_nonneg v) hv
    have hMn : ‖iteratedFDeriv ℝ 4 g (m + y • v)‖ ≤ max M₀ 0 :=
      le_trans (hM₀ _ hball) (le_max_left _ _)
    calc
      ‖iteratedFDeriv ℝ 4 g (m + y • v) (fun _ : Fin 4 => v)‖
          ≤ ‖iteratedFDeriv ℝ 4 g (m + y • v)‖ * ∏ _i : Fin 4, ‖v‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 4 g (m + y • v)‖ * ‖v‖ ^ 4 := by simp [Finset.prod_const]
      _ ≤ max M₀ 0 * ‖v‖ ^ 4 := by gcongr
  have htaylor := taylor_mean_remainder_bound (f := φ) (a := 0) (b := 1) (x := 1) (n := 3)
    (by norm_num) hφ.contDiffOn (by norm_num) hbound
  have h0in : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hd1 : iteratedDeriv 1 φ 0 = taylor1 g m v := by
    rw [iteratedDeriv_comp_line hg m v 1 (by norm_num) 0, zero_smul, add_zero,
      iteratedFDeriv_one_apply]
    rfl
  have hd2 : iteratedDeriv 2 φ 0 = taylor2 g m v := by
    rw [iteratedDeriv_comp_line hg m v 2 (by norm_num) 0, zero_smul, add_zero,
      iteratedFDeriv_two_apply]
    rfl
  have hd3 : iteratedDeriv 3 φ 0 = taylor3 g m v := by
    rw [iteratedDeriv_comp_line hg m v 3 (by norm_num) 0, zero_smul, add_zero]
    rfl
  have heval : taylorWithinEval φ 3 (Set.Icc 0 1) 0 1 = taylorPoly3 g m v := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφ.contDiffAt.of_le (by norm_num)) h0in,
      iteratedDerivWithin_eq_iteratedDeriv hu (hφ.contDiffAt.of_le (by norm_num)) h0in,
      iteratedDerivWithin_eq_iteratedDeriv hu (hφ.contDiffAt.of_le (by norm_num)) h0in]
    rw [hd1, hd2, hd3]
    simp only [φ, zero_smul, add_zero, sub_zero, one_pow, mul_one, Nat.factorial,
      Nat.cast_ofNat, smul_eq_mul, taylorPoly3]
    ring
  rw [heval] at htaylor
  have hφ1 : φ 1 = g (m + v) := by simp [φ]
  rw [hφ1, Real.norm_eq_abs] at htaylor
  calc
    |g (m + v) - taylorPoly3 g m v|
        ≤ max M₀ 0 * ‖v‖ ^ 4 * (1 - 0) ^ (3 + 1) / (Nat.factorial 3 : ℝ) := htaylor
    _ = max M₀ 0 / 6 * ‖v‖ ^ 4 := by
        simp [Nat.factorial]
        ring

lemma taylor_poly3_bound (g : ℝ × ℝ → ℝ) (m : ℝ × ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℝ × ℝ,
      |taylorPoly3 g m v| ≤ B * (1 + ‖v‖ ^ 3) := by
  let c0 := |g m|
  let c1 := ‖fderiv ℝ g m‖
  let c2 := ‖fderiv ℝ (fderiv ℝ g) m‖
  let c3 := ‖iteratedFDeriv ℝ 3 g m‖
  refine ⟨c0 + c1 + c2 / 2 + c3 / 6, by positivity, fun v => ?_⟩
  have h1 : |taylor1 g m v| ≤ c1 * ‖v‖ := by
    simpa [taylor1, Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ g m) v
  have h2 : |taylor2 g m v| ≤ c2 * ‖v‖ ^ 2 := by
    calc
      |taylor2 g m v| = ‖fderiv ℝ (fderiv ℝ g) m v v‖ := rfl
      _ ≤ ‖fderiv ℝ (fderiv ℝ g) m v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ c2 * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ = c2 * ‖v‖ ^ 2 := by ring
  have h3 : |taylor3 g m v| ≤ c3 * ‖v‖ ^ 3 := by
    calc
      |taylor3 g m v| = ‖iteratedFDeriv ℝ 3 g m (fun _ : Fin 3 => v)‖ := rfl
      _ ≤ c3 * ∏ _i : Fin 3, ‖v‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = c3 * ‖v‖ ^ 3 := by simp [Finset.prod_const]
  have hp1 : ‖v‖ ≤ 1 + ‖v‖ ^ 3 := by
    by_cases hv : ‖v‖ ≤ 1
    · linarith [pow_nonneg (norm_nonneg v) 3]
    · push Not at hv
      have : ‖v‖ ≤ ‖v‖ ^ 3 := by nlinarith [sq_nonneg ‖v‖]
      linarith
  have hp2 : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 3 := by
    by_cases hv : ‖v‖ ≤ 1
    · have : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      linarith [pow_nonneg (norm_nonneg v) 3]
    · push Not at hv
      have : ‖v‖ ^ 2 ≤ ‖v‖ ^ 3 := by nlinarith [sq_nonneg ‖v‖]
      linarith
  have hp3 : ‖v‖ ^ 3 ≤ 1 + ‖v‖ ^ 3 := by linarith
  have hp0 : (1 : ℝ) ≤ 1 + ‖v‖ ^ 3 := by linarith [pow_nonneg (norm_nonneg v) 3]
  have htri : |taylorPoly3 g m v| ≤
      |g m| + |taylor1 g m v| + |taylor2 g m v| / 2 + |taylor3 g m v| / 6 := by
    unfold taylorPoly3
    have a1 := abs_add_le (g m + taylor1 g m v + taylor2 g m v / 2) (taylor3 g m v / 6)
    have a2 := abs_add_le (g m + taylor1 g m v) (taylor2 g m v / 2)
    have a3 := abs_add_le (g m) (taylor1 g m v)
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at a1
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at a2
    linarith
  calc
    |taylorPoly3 g m v|
        ≤ c0 * 1 + c1 * ‖v‖ + (c2 / 2) * ‖v‖ ^ 2 + (c3 / 6) * ‖v‖ ^ 3 := by linarith
    _ ≤ c0 * (1 + ‖v‖ ^ 3) + c1 * (1 + ‖v‖ ^ 3) + (c2 / 2) * (1 + ‖v‖ ^ 3) +
        (c3 / 6) * (1 + ‖v‖ ^ 3) := by
      gcongr
    _ = (c0 + c1 + c2 / 2 + c3 / 6) * (1 + ‖v‖ ^ 3) := by ring

lemma global_taylor_remainder {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 4 g) (m : ℝ × ℝ)
    {d q : ℕ} {C : ℝ} (hq : 2 ≤ q) (hd : d ≤ 2 * q)
    (hgrow : ∀ z : ℝ × ℝ, |g z| ≤ C * (1 + ‖z‖ ^ d)) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ v : ℝ × ℝ,
      |g (m + v) - taylorPoly3 g m v| ≤ M₁ * ‖v‖ ^ 4 + M₂ * ‖v‖ ^ (2 * q) := by
  obtain ⟨M₁, hM₁, hloc⟩ := local_taylor_remainder hg m
  obtain ⟨B, hB, hpoly⟩ := taylor_poly3_bound g m
  have hC : 0 ≤ C := by
    have h0 := hgrow 0
    have hpos : (0 : ℝ) < 1 + ‖(0 : ℝ × ℝ)‖ ^ d := by positivity
    nlinarith [abs_nonneg (g 0)]
  have hpow_le : ∀ (r : ℕ) (x : ℝ), 0 ≤ x → r ≤ 2 * q → x ^ r ≤ 1 + x ^ (2 * q) := by
    intro r x hx hr
    by_cases h1 : x ≤ 1
    · have : x ^ r ≤ 1 := pow_le_one₀ hx h1
      linarith [pow_nonneg hx (2 * q)]
    · push Not at h1
      have : x ^ r ≤ x ^ (2 * q) := pow_le_pow_right₀ h1.le hr
      linarith
  let K := C * (1 + (2 : ℝ) ^ d * ‖m‖ ^ d) + C * (2 : ℝ) ^ d + 2 * B
  have hK : 0 ≤ K := by positivity
  refine ⟨M₁, 2 * K, hM₁, by positivity, fun v => ?_⟩
  by_cases hv : ‖v‖ ≤ 1
  · calc
      |g (m + v) - taylorPoly3 g m v| ≤ M₁ * ‖v‖ ^ 4 := hloc v hv
      _ ≤ M₁ * ‖v‖ ^ 4 + 2 * K * ‖v‖ ^ (2 * q) := by
        linarith [mul_nonneg (show 0 ≤ 2 * K by positivity) (pow_nonneg (norm_nonneg v) (2 * q))]
  · push Not at hv
    have hmv : ‖m + v‖ ^ d ≤ (2 : ℝ) ^ d * (‖m‖ ^ d + ‖v‖ ^ d) := by
      have h1 : ‖m + v‖ ≤ ‖m‖ + ‖v‖ := norm_add_le m v
      have h2 : ‖m‖ + ‖v‖ ≤ 2 * max ‖m‖ ‖v‖ := by
        linarith [le_max_left ‖m‖ ‖v‖, le_max_right ‖m‖ ‖v‖]
      calc
        ‖m + v‖ ^ d ≤ (2 * max ‖m‖ ‖v‖) ^ d :=
          pow_le_pow_left₀ (norm_nonneg _) (le_trans h1 h2) d
        _ = (2 : ℝ) ^ d * (max ‖m‖ ‖v‖) ^ d := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ d * (‖m‖ ^ d + ‖v‖ ^ d) := by
          gcongr
          rcases le_total ‖m‖ ‖v‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg m) d]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg v) d]
    have hvd : ‖v‖ ^ d ≤ 1 + ‖v‖ ^ (2 * q) := hpow_le d ‖v‖ (norm_nonneg v) hd
    have hv3 : ‖v‖ ^ 3 ≤ 1 + ‖v‖ ^ (2 * q) := hpow_le 3 ‖v‖ (norm_nonneg v) (by omega)
    have hv2q : 1 ≤ ‖v‖ ^ (2 * q) := one_le_pow₀ hv.le
    have hgbound : |g (m + v)| ≤ C * (1 + (2 : ℝ) ^ d * ‖m‖ ^ d) + C * (2 : ℝ) ^ d * (1 + ‖v‖ ^ (2 * q)) := by
      calc
        |g (m + v)| ≤ C * (1 + ‖m + v‖ ^ d) := hgrow (m + v)
        _ ≤ C * (1 + (2 : ℝ) ^ d * (‖m‖ ^ d + ‖v‖ ^ d)) := by gcongr
        _ = C * (1 + (2 : ℝ) ^ d * ‖m‖ ^ d) + C * (2 : ℝ) ^ d * ‖v‖ ^ d := by ring
        _ ≤ C * (1 + (2 : ℝ) ^ d * ‖m‖ ^ d) + C * (2 : ℝ) ^ d * (1 + ‖v‖ ^ (2 * q)) := by gcongr
    have hpolybound : |taylorPoly3 g m v| ≤ 2 * B * (1 + ‖v‖ ^ (2 * q)) := by
      calc
        |taylorPoly3 g m v| ≤ B * (1 + ‖v‖ ^ 3) := hpoly v
        _ ≤ B * (1 + (1 + ‖v‖ ^ (2 * q))) := by gcongr
        _ ≤ 2 * B * (1 + ‖v‖ ^ (2 * q)) := by
          have : 1 + (1 + ‖v‖ ^ (2 * q)) ≤ 2 * (1 + ‖v‖ ^ (2 * q)) := by
            linarith [pow_nonneg (norm_nonneg v) (2 * q)]
          nlinarith
    have hdiff : |g (m + v) - taylorPoly3 g m v| ≤ 2 * K * ‖v‖ ^ (2 * q) := by
      calc
        |g (m + v) - taylorPoly3 g m v| ≤ |g (m + v)| + |taylorPoly3 g m v| := abs_sub _ _
        _ ≤ C * (1 + (2 : ℝ) ^ d * ‖m‖ ^ d) * 1 + C * (2 : ℝ) ^ d * (1 + ‖v‖ ^ (2 * q)) +
            2 * B * (1 + ‖v‖ ^ (2 * q)) := by linarith
        _ ≤ C * (1 + (2 : ℝ) ^ d * ‖m‖ ^ d) * (1 + ‖v‖ ^ (2 * q)) +
            C * (2 : ℝ) ^ d * (1 + ‖v‖ ^ (2 * q)) + 2 * B * (1 + ‖v‖ ^ (2 * q)) := by
          gcongr
          linarith [pow_nonneg (norm_nonneg v) (2 * q)]
        _ = K * (1 + ‖v‖ ^ (2 * q)) := by dsimp [K]; ring
        _ ≤ K * (2 * ‖v‖ ^ (2 * q)) := by gcongr; linarith
        _ = 2 * K * ‖v‖ ^ (2 * q) := by ring
    linarith [mul_nonneg hM₁ (pow_nonneg (norm_nonneg v) 4)]

/-! Part B: Coordinate expansions of Taylor terms -/

def basisVec (b : Bool) : ℝ × ℝ := if b then (1, 0) else (0, 1)

def coordProj (b : Bool) (w : ℝ × ℝ) : ℝ := if b then w.1 else w.2

lemma vec_eq_sum_basis (v : ℝ × ℝ) :
    v = v.1 • basisVec true + v.2 • basisVec false := by
  ext <;> simp [basisVec]

lemma taylor1_expand (g : ℝ × ℝ → ℝ) (m v : ℝ × ℝ) :
    taylor1 g m v = v.1 * fderiv ℝ g m (1, 0) + v.2 * fderiv ℝ g m (0, 1) := by
  unfold taylor1
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

lemma taylor2_expand (g : ℝ × ℝ → ℝ) (m v : ℝ × ℝ) :
    taylor2 g m v =
      v.1 * v.1 * (fderiv ℝ (fderiv ℝ g) m (1, 0) (1, 0)) +
      v.1 * v.2 * (fderiv ℝ (fderiv ℝ g) m (1, 0) (0, 1)) +
      v.2 * v.1 * (fderiv ℝ (fderiv ℝ g) m (0, 1) (1, 0)) +
      v.2 * v.2 * (fderiv ℝ (fderiv ℝ g) m (0, 1) (0, 1)) := by
  unfold taylor2
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

lemma multilinear3_expand (L : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ℝ × ℝ) ℝ) (v : ℝ × ℝ) :
    L (fun _ : Fin 3 => v) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        L ![basisVec a, basisVec b, basisVec c] * (coordProj a v * coordProj b v * coordProj c v) := by
  have hv : v = v.1 • basisVec true + v.2 • basisVec false := vec_eq_sum_basis v
  have hfun : (fun _ : Fin 3 => v) = ![v, v, v] := funext fun i => by fin_cases i <;> rfl
  rw [hfun]
  have hstep1 : ∀ w₁ w₂ : ℝ × ℝ,
      L ![v, w₁, w₂] = v.1 * L ![basisVec true, w₁, w₂] + v.2 * L ![basisVec false, w₁, w₂] := by
    intro w₁ w₂
    have hupd : ![v, w₁, w₂] = Function.update ![v, w₁, w₂] 0 (v.1 • basisVec true + v.2 • basisVec false) :=
      funext fun i => by fin_cases i <;> simp [← hv]
    rw [hupd, L.map_update_add, L.map_update_smul, L.map_update_smul]
    simp only [smul_eq_mul]
    have hu1 : Function.update ![v, w₁, w₂] 0 (basisVec true) = ![basisVec true, w₁, w₂] :=
      funext fun i => by fin_cases i <;> rfl
    have hu2 : Function.update ![v, w₁, w₂] 0 (basisVec false) = ![basisVec false, w₁, w₂] :=
      funext fun i => by fin_cases i <;> rfl
    rw [hu1, hu2]
  have hstep2 : ∀ w₀ w₂ : ℝ × ℝ,
      L ![w₀, v, w₂] = v.1 * L ![w₀, basisVec true, w₂] + v.2 * L ![w₀, basisVec false, w₂] := by
    intro w₀ w₂
    have hupd : ![w₀, v, w₂] = Function.update ![w₀, v, w₂] 1 (v.1 • basisVec true + v.2 • basisVec false) :=
      funext fun i => by fin_cases i <;> simp [← hv]
    rw [hupd, L.map_update_add, L.map_update_smul, L.map_update_smul]
    simp only [smul_eq_mul]
    have hu1 : Function.update ![w₀, v, w₂] 1 (basisVec true) = ![w₀, basisVec true, w₂] :=
      funext fun i => by fin_cases i <;> rfl
    have hu2 : Function.update ![w₀, v, w₂] 1 (basisVec false) = ![w₀, basisVec false, w₂] :=
      funext fun i => by fin_cases i <;> rfl
    rw [hu1, hu2]
  have hstep3 : ∀ w₀ w₁ : ℝ × ℝ,
      L ![w₀, w₁, v] = v.1 * L ![w₀, w₁, basisVec true] + v.2 * L ![w₀, w₁, basisVec false] := by
    intro w₀ w₁
    have hupd : ![w₀, w₁, v] = Function.update ![w₀, w₁, v] 2 (v.1 • basisVec true + v.2 • basisVec false) :=
      funext fun i => by fin_cases i <;> simp [← hv]
    rw [hupd, L.map_update_add, L.map_update_smul, L.map_update_smul]
    simp only [smul_eq_mul]
    have hu1 : Function.update ![w₀, w₁, v] 2 (basisVec true) = ![w₀, w₁, basisVec true] :=
      funext fun i => by fin_cases i <;> rfl
    have hu2 : Function.update ![w₀, w₁, v] 2 (basisVec false) = ![w₀, w₁, basisVec false] :=
      funext fun i => by fin_cases i <;> rfl
    rw [hu1, hu2]
  rw [hstep1, hstep2, hstep2, hstep3, hstep3, hstep3, hstep3]
  simp only [Fintype.sum_bool, coordProj, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma taylor3_expand (g : ℝ × ℝ → ℝ) (m v : ℝ × ℝ) :
    taylor3 g m v = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      iteratedFDeriv ℝ 3 g m ![basisVec a, basisVec b, basisVec c] *
        (coordProj a v * coordProj b v * coordProj c v) :=
  multilinear3_expand (iteratedFDeriv ℝ 3 g m) v

/-! Part C: Elementary product and moment inequalities -/

lemma prod_le_sum_pow {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (ha : ∀ r, 0 ≤ a r) :
    ∏ r : Fin k, a r ≤ ∑ r : Fin k, a r ^ k := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_max_image Finset.univ a hne
  calc
    ∏ r : Fin k, a r ≤ ∏ _r : Fin k, a r₀ :=
      Finset.prod_le_prod (fun r _ => ha r) (fun r hr => hmax r hr)
    _ = a r₀ ^ k := by simp [Finset.prod_const]
    _ ≤ ∑ r : Fin k, a r ^ k :=
      Finset.single_le_sum (fun r _ => pow_nonneg (ha r) k) hr₀

lemma card_small_image_maps (q n : ℕ) (hq : 0 < q) :
    ((Finset.univ : Finset (Fin (2 * q) → Fin n)).filter
      (fun f => (Finset.univ.image f).card ≤ q)).card ≤ q ^ (2 * q) * n ^ q := by
  classical
  let Φ : (Fin (2 * q) → Fin q) × (Fin q → Fin n) → (Fin (2 * q) → Fin n) :=
    fun p r => p.2 (p.1 r)
  have hsub : (Finset.univ : Finset (Fin (2 * q) → Fin n)).filter
      (fun f => (Finset.univ.image f).card ≤ q) ⊆ Finset.univ.image Φ := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hcard : (Finset.univ.image f).card ≤ q := hf.2
    have hne : (Finset.univ.image f).Nonempty :=
      ⟨f ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨j₀, _⟩ := hne
    let e := (Finset.univ.image f).equivFin
    let g : Fin q → Fin n := fun t =>
      if ht : t.1 < (Finset.univ.image f).card then (e.symm ⟨t.1, ht⟩).1 else j₀
    let h : Fin (2 * q) → Fin q := fun r =>
      ⟨(e ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩).1,
        lt_of_lt_of_le (e ⟨f r, _⟩).2 hcard⟩
    refine Finset.mem_image.mpr ⟨(h, g), Finset.mem_univ _, ?_⟩
    funext r
    simp only [Φ, g, h]
    have hlt : (e ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩).1 <
        (Finset.univ.image f).card := (e ⟨f r, _⟩).2
    rw [dif_pos hlt]
    have hfin : (⟨(e ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩).1, hlt⟩ :
        Fin (Finset.univ.image f).card) =
        e ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩ := rfl
    rw [hfin, Equiv.symm_apply_apply]
  calc
    ((Finset.univ : Finset (Fin (2 * q) → Fin n)).filter
        (fun f => (Finset.univ.image f).card ≤ q)).card
        ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin (2 * q) → Fin q) × (Fin q → Fin n))).card :=
      Finset.card_image_le
    _ = q ^ (2 * q) * n ^ q := by
      simp [Fintype.card_prod, Fintype.card_fin]

/-! Part D: Centered i.i.d. moment identities and bounds -/

section CenteredIID

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma integrable_pow_of_le {W₀ : Ω → ℝ × ℝ} {r M : ℕ}
    (hmeas : AEMeasurable W₀ μ) (hM : Integrable (fun x => ‖W₀ x‖ ^ M) μ) (hr : r ≤ M) :
    Integrable (fun x => ‖W₀ x‖ ^ r) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hM)
    ((hmeas.norm.pow_const r).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) r)]
  change ‖W₀ x‖ ^ r ≤ 1 + ‖W₀ x‖ ^ M
  by_cases h1 : ‖W₀ x‖ ≤ 1
  · have : ‖W₀ x‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    linarith [pow_nonneg (norm_nonneg (W₀ x)) M]
  · push Not at h1
    have : ‖W₀ x‖ ^ r ≤ ‖W₀ x‖ ^ M := pow_le_pow_right₀ h1.le hr
    linarith

lemma integrable_prod_coord {W : ℕ → Ω → ℝ × ℝ} {M k : ℕ} (hk : 0 < k) (hkM : k ≤ M)
    (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hM : Integrable (fun x => ‖W 0 x‖ ^ M) μ)
    (F : Fin k → ℝ × ℝ → ℝ) (hFcont : ∀ r, Continuous (F r))
    (hFbound : ∀ r w, |F r w| ≤ ‖w‖) (f : Fin k → ℕ) :
    Integrable (fun x => ∏ r : Fin k, F r (W (f r) x)) μ := by
  have hint_i : ∀ i, Integrable (fun x => ‖W i x‖ ^ k) μ := fun i => by
    have hMi : Integrable (fun x => ‖W i x‖ ^ M) μ := by
      have hidM : IdentDistrib (fun x => ‖W i x‖ ^ M) (fun x => ‖W 0 x‖ ^ M) μ μ :=
        (hid i).comp (continuous_norm.pow M).measurable
      exact hidM.integrable_iff.mpr hM
    exact integrable_pow_of_le (hid i).aemeasurable_fst hMi hkM
  have hsum : Integrable (fun x => ∑ r : Fin k, ‖W (f r) x‖ ^ k) μ :=
    integrable_finsetSum _ fun r _ => hint_i (f r)
  have hmeas : AEStronglyMeasurable (fun x => ∏ r : Fin k, F r (W (f r) x)) μ :=
    Finset.aestronglyMeasurable_fun_prod _ fun r _ =>
      ((hFcont r).measurable.comp_aemeasurable (hid (f r)).aemeasurable_fst).aestronglyMeasurable
  refine hsum.mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc
    ∏ r : Fin k, |F r (W (f r) x)| ≤ ∏ r : Fin k, ‖W (f r) x‖ :=
      Finset.prod_le_prod (fun r _ => abs_nonneg _) (fun r _ => hFbound r (W (f r) x))
    _ ≤ ∑ r : Fin k, ‖W (f r) x‖ ^ k := prod_le_sum_pow hk _ (fun r => norm_nonneg _)

lemma integral_prod_eq_zero_of_singleton_fiber {W : ℕ → Ω → ℝ × ℝ} {n k : ℕ}
    (hind : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (F : Fin k → ℝ × ℝ → ℝ) (hFcont : ∀ r, Continuous (F r))
    (hzero : ∀ r, ∫ x, F r (W 0 x) ∂μ = 0)
    (f : Fin k → Fin n)
    (j : Fin n) (r₀ : Fin k)
    (hfiber : Finset.univ.filter (fun r => f r = j) = {r₀}) :
    ∫ x, ∏ r : Fin k, F r (W (f r) x) ∂μ = 0 := by
  let g_i : Fin n → ℝ × ℝ → ℝ :=
    fun i w => ∏ r ∈ Finset.univ.filter (fun r => f r = i), F r w
  have hg_meas : ∀ i, Measurable (g_i i) := fun i =>
    Finset.measurable_prod _ fun r _ => (hFcont r).measurable
  have hprod_eq : ∀ x, ∏ r : Fin k, F r (W (f r) x) = ∏ i : Fin n, (g_i i ∘ W i.1) x := by
    intro x
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [g_i, Function.comp_apply]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [(Finset.mem_filter.mp hr).2]
  simp_rw [hprod_eq]
  have hind_fin : iIndepFun (fun i : Fin n => W i.1) μ := hind.precomp Fin.val_injective
  have hind_comp : iIndepFun (fun i : Fin n => g_i i ∘ W i.1) μ :=
    hind_fin.comp g_i hg_meas
  have hmeas_comp : ∀ i : Fin n, AEStronglyMeasurable (g_i i ∘ W i.1) μ := fun i =>
    ((hg_meas i).comp_aemeasurable (hid i.1).aemeasurable_fst).aestronglyMeasurable
  rw [hind_comp.integral_fun_prod_eq_prod_integral hmeas_comp]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have hj : ∀ x, (g_i j ∘ W j.1) x = F r₀ (W j.1 x) := fun x => by
    simp [g_i, hfiber]
  simp_rw [hj]
  have hidF : IdentDistrib (fun x => F r₀ (W j.1 x)) (fun x => F r₀ (W 0 x)) μ μ :=
    (hid j.1).comp (hFcont r₀).measurable
  rw [hidF.integral_eq, hzero r₀]

lemma integral_sum_mul_sum {W : ℕ → Ω → ℝ × ℝ} {M : ℕ} (hM2 : 2 ≤ M)
    (hind : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hM : Integrable (fun x => ‖W 0 x‖ ^ M) μ)
    (A B : ℝ × ℝ → ℝ) (hAc : Continuous A) (hBc : Continuous B)
    (hAb : ∀ w, |A w| ≤ ‖w‖) (hBb : ∀ w, |B w| ≤ ‖w‖)
    (hA0 : ∫ x, A (W 0 x) ∂μ = 0) (hB0 : ∫ x, B (W 0 x) ∂μ = 0)
    (n : ℕ) :
    ∫ x, (∑ i ∈ Finset.range n, A (W i x)) * (∑ j ∈ Finset.range n, B (W j x)) ∂μ =
      (n : ℝ) * ∫ x, A (W 0 x) * B (W 0 x) ∂μ := by
  have hrewrite : ∀ x, (∑ i ∈ Finset.range n, A (W i x)) * (∑ j ∈ Finset.range n, B (W j x)) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), A (W p.1.1 x) * B (W p.2.1 x) := by
    intro x
    rw [Finset.sum_range, Finset.sum_range, Finset.sum_mul_sum, ← Finset.sum_product']
    rfl
  simp_rw [hrewrite]
  have hint : ∀ p : Fin n × Fin n, Integrable (fun x => A (W p.1.1 x) * B (W p.2.1 x)) μ := by
    intro p
    let F : Fin 2 → ℝ × ℝ → ℝ := ![A, B]
    have hF : ∀ x, A (W p.1.1 x) * B (W p.2.1 x) =
        ∏ r : Fin 2, F r (W (![p.1.1, p.2.1] r) x) := fun x => by simp [F, Fin.prod_univ_two]
    simp_rw [hF]
    exact integrable_prod_coord (k := 2) (by norm_num) hM2 hid hM F
      (fun r => by fin_cases r <;> assumption)
      (fun r => by fin_cases r <;> assumption) _
  rw [integral_finsetSum _ (fun p _ => hint p)]
  have hterm : ∀ p : Fin n × Fin n,
      ∫ x, A (W p.1.1 x) * B (W p.2.1 x) ∂μ =
        if p.1 = p.2 then ∫ x, A (W 0 x) * B (W 0 x) ∂μ else 0 := by
    intro p
    split_ifs with hp
    · rw [hp]
      have hidAB : IdentDistrib (fun x => A (W p.2.1 x) * B (W p.2.1 x))
          (fun x => A (W 0 x) * B (W 0 x)) μ μ :=
        (hid p.2.1).comp (hAc.mul hBc).measurable
      exact hidAB.integral_eq
    · let F : Fin 2 → ℝ × ℝ → ℝ := ![A, B]
      have hF : ∀ x, A (W p.1.1 x) * B (W p.2.1 x) =
          ∏ r : Fin 2, F r (W ((![p.1, p.2] r).1) x) := fun x => by simp [F, Fin.prod_univ_two]
      simp_rw [hF]
      refine integral_prod_eq_zero_of_singleton_fiber hind hid F
        (fun r => by fin_cases r <;> assumption)
        (fun r => by fin_cases r <;> assumption)
        ![p.1, p.2] p.1 0 ?_
      ext r
      fin_cases r <;> simp [Ne.symm hp]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hcard : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 = p.2)).card = n := by
    have : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 = p.2) =
        Finset.univ.image (fun i : Fin n => (i, i)) := by
      ext ⟨i, j⟩
      simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h)]
    simp
  rw [hcard, nsmul_eq_mul]

lemma integral_sum_mul_sum_mul_sum {W : ℕ → Ω → ℝ × ℝ} {M : ℕ} (hM3 : 3 ≤ M)
    (hind : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (hM : Integrable (fun x => ‖W 0 x‖ ^ M) μ)
    (A B C : ℝ × ℝ → ℝ) (hAc : Continuous A) (hBc : Continuous B) (hCc : Continuous C)
    (hAb : ∀ w, |A w| ≤ ‖w‖) (hBb : ∀ w, |B w| ≤ ‖w‖) (hCb : ∀ w, |C w| ≤ ‖w‖)
    (hA0 : ∫ x, A (W 0 x) ∂μ = 0) (hB0 : ∫ x, B (W 0 x) ∂μ = 0) (hC0 : ∫ x, C (W 0 x) ∂μ = 0)
    (n : ℕ) :
    ∫ x, (∑ i ∈ Finset.range n, A (W i x)) * (∑ j ∈ Finset.range n, B (W j x)) *
      (∑ l ∈ Finset.range n, C (W l x)) ∂μ =
      (n : ℝ) * ∫ x, A (W 0 x) * B (W 0 x) * C (W 0 x) ∂μ := by
  have hrewrite : ∀ x,
      (∑ i ∈ Finset.range n, A (W i x)) * (∑ j ∈ Finset.range n, B (W j x)) *
        (∑ l ∈ Finset.range n, C (W l x)) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)),
        A (W p.1.1 x) * B (W p.2.1.1 x) * C (W p.2.2.1 x) := by
    intro x
    rw [Finset.sum_range, Finset.sum_range, Finset.sum_range,
      Finset.sum_mul_sum, Finset.sum_mul]
    have h2 : ∀ i : Fin n,
        (∑ j : Fin n, A (W i.1 x) * B (W j.1 x)) * (∑ l : Fin n, C (W l.1 x)) =
          ∑ q : Fin n × Fin n, A (W i.1 x) * B (W q.1.1 x) * C (W q.2.1 x) := fun i => by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rfl
    simp_rw [h2, ← Finset.sum_product']
    rfl
  simp_rw [hrewrite]
  have hint : ∀ p : Fin n × Fin n × Fin n,
      Integrable (fun x => A (W p.1.1 x) * B (W p.2.1.1 x) * C (W p.2.2.1 x)) μ := by
    intro p
    let F : Fin 3 → ℝ × ℝ → ℝ := ![A, B, C]
    have hF : ∀ x, A (W p.1.1 x) * B (W p.2.1.1 x) * C (W p.2.2.1 x) =
        ∏ r : Fin 3, F r (W (![p.1.1, p.2.1.1, p.2.2.1] r) x) := fun x => by
      simp [F, Fin.prod_univ_three, mul_assoc]
    simp_rw [hF]
    exact integrable_prod_coord (k := 3) (by norm_num) hM3 hid hM F
      (fun r => by fin_cases r <;> assumption)
      (fun r => by fin_cases r <;> assumption) _
  rw [integral_finsetSum _ (fun p _ => hint p)]
  have hterm : ∀ p : Fin n × Fin n × Fin n,
      ∫ x, A (W p.1.1 x) * B (W p.2.1.1 x) * C (W p.2.2.1 x) ∂μ =
        if p.1 = p.2.1 ∧ p.2.1 = p.2.2 then
          ∫ x, A (W 0 x) * B (W 0 x) * C (W 0 x) ∂μ
        else 0 := by
    rintro ⟨i, j, l⟩
    dsimp only
    split_ifs with hp
    · obtain ⟨rfl, rfl⟩ := hp
      have hidABC : IdentDistrib (fun x => A (W i.1 x) * B (W i.1 x) * C (W i.1 x))
          (fun x => A (W 0 x) * B (W 0 x) * C (W 0 x)) μ μ :=
        (hid i.1).comp ((hAc.mul hBc).mul hCc).measurable
      exact hidABC.integral_eq
    · let F : Fin 3 → ℝ × ℝ → ℝ := ![A, B, C]
      have hF : ∀ x, A (W i.1 x) * B (W j.1 x) * C (W l.1 x) =
          ∏ r : Fin 3, F r (W ((![i, j, l] r).1) x) := fun x => by
        simp [F, Fin.prod_univ_three, mul_assoc]
      simp_rw [hF]
      have hcont : ∀ r, Continuous (F r) := fun r => by fin_cases r <;> assumption
      have hz : ∀ r, ∫ x, F r (W 0 x) ∂μ = 0 := fun r => by fin_cases r <;> assumption
      by_cases hij : i = j
      · have hjl : j ≠ l := fun h => hp ⟨hij, h⟩
        refine integral_prod_eq_zero_of_singleton_fiber hind hid F hcont hz ![i, j, l] l 2 ?_
        ext r
        fin_cases r <;> simp [hij, hjl]
      · by_cases hil : i = l
        · subst hil
          refine integral_prod_eq_zero_of_singleton_fiber hind hid F hcont hz ![i, j, i] j 1 ?_
          ext r
          fin_cases r <;> simp [hij]
        · refine integral_prod_eq_zero_of_singleton_fiber hind hid F hcont hz ![i, j, l] i 0 ?_
          ext r
          fin_cases r <;> simp [Ne.symm hij, Ne.symm hil]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hcard : ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
      (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2)).card = n := by
    have : (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
        (fun p => p.1 = p.2.1 ∧ p.2.1 = p.2.2) =
        Finset.univ.image (fun i : Fin n => (i, i, i)) := by
      ext ⟨i, j, l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨i, rfl, rfl, rfl⟩
      · rintro ⟨k, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h)]
    simp
  rw [hcard, nsmul_eq_mul]

lemma integral_sum_pow_even_le {W : ℕ → Ω → ℝ × ℝ} {q : ℕ} (hq : 0 < q)
    (hind : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (h2q : Integrable (fun x => ‖W 0 x‖ ^ (2 * q)) μ)
    (A : ℝ × ℝ → ℝ) (hAc : Continuous A) (hAb : ∀ w, |A w| ≤ ‖w‖)
    (hA0 : ∫ x, A (W 0 x) ∂μ = 0)
    (n : ℕ) :
    ∫ x, (∑ i ∈ Finset.range n, A (W i x)) ^ (2 * q) ∂μ ≤
      (2 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) * (n : ℝ) ^ q := by
  classical
  have hrewrite : ∀ x, (∑ i ∈ Finset.range n, A (W i x)) ^ (2 * q) =
      ∑ f : Fin (2 * q) → Fin n, ∏ r : Fin (2 * q), A (W (f r).1 x) := by
    intro x
    rw [Finset.sum_range, Finset.sum_pow']
    rfl
  simp_rw [hrewrite]
  have hint : ∀ f : Fin (2 * q) → Fin n,
      Integrable (fun x => ∏ r : Fin (2 * q), A (W (f r).1 x)) μ := fun f =>
    integrable_prod_coord (k := 2 * q) (by omega) le_rfl hid h2q
      (fun _ => A) (fun _ => hAc) (fun _ => hAb) (fun r => (f r).1)
  rw [integral_finsetSum _ (fun f _ => hint f)]
  let S := (Finset.univ : Finset (Fin (2 * q) → Fin n)).filter
    (fun f => (Finset.univ.image f).card ≤ q)
  have hzero_out : ∀ f ∈ Finset.univ, f ∉ S →
      ∫ x, ∏ r : Fin (2 * q), A (W (f r).1 x) ∂μ = 0 := by
    intro f _ hfS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hfS
    have hex_one : ∃ j ∈ Finset.univ.image f,
        (Finset.univ.filter (fun r => f r = j)).card = 1 := by
      by_contra hno
      push Not at hno
      have hge2 : ∀ j ∈ Finset.univ.image f,
          2 ≤ (Finset.univ.filter (fun r => f r = j)).card := by
        intro j hj
        have hpos : 0 < (Finset.univ.filter (fun r => f r = j)).card := by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hne1 := hno j hj
        omega
      have hsum_card : ∑ j ∈ Finset.univ.image f,
          (Finset.univ.filter (fun r => f r = j)).card = 2 * q := by
        rw [← Finset.card_biUnion]
        · have hunion : (Finset.univ.image f).biUnion
              (fun j => Finset.univ.filter (fun r => f r = j)) = Finset.univ := by
            ext r
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_filter, iff_true]
            exact ⟨f r, ⟨r, rfl⟩, rfl⟩
          rw [hunion]
          simp
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro r hr₁ hr₂
          exact hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2)
      have hle : 2 * (Finset.univ.image f).card ≤ 2 * q := by
        calc
          2 * (Finset.univ.image f).card = ∑ _j ∈ Finset.univ.image f, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ Finset.univ.image f, (Finset.univ.filter (fun r => f r = j)).card :=
            Finset.sum_le_sum hge2
          _ = 2 * q := hsum_card
      omega
    obtain ⟨j, _, hjcard⟩ := hex_one
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hjcard
    exact integral_prod_eq_zero_of_singleton_fiber hind hid (fun _ => A)
      (fun _ => hAc) (fun _ => hA0) f j r₀ hr₀
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_out]
  have hterm_le : ∀ f : Fin (2 * q) → Fin n,
      ∫ x, ∏ r : Fin (2 * q), A (W (f r).1 x) ∂μ ≤
        2 * (q : ℝ) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ := by
    intro f
    have hint_i : ∀ i, Integrable (fun x => ‖W i x‖ ^ (2 * q)) μ := fun i =>
      ((hid i).comp (continuous_norm.pow (2 * q)).measurable).integrable_iff.mpr h2q
    have hsum_int : Integrable (fun x => ∑ r : Fin (2 * q), ‖W (f r).1 x‖ ^ (2 * q)) μ :=
      integrable_finsetSum _ fun r _ => hint_i (f r).1
    have hle_pt : ∀ x, ∏ r : Fin (2 * q), A (W (f r).1 x) ≤
        ∑ r : Fin (2 * q), ‖W (f r).1 x‖ ^ (2 * q) := fun x =>
      calc
        ∏ r : Fin (2 * q), A (W (f r).1 x)
            ≤ |∏ r : Fin (2 * q), A (W (f r).1 x)| := le_abs_self _
        _ = ∏ r : Fin (2 * q), |A (W (f r).1 x)| := Finset.abs_prod _ _
        _ ≤ ∏ r : Fin (2 * q), ‖W (f r).1 x‖ :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun r _ => hAb _)
        _ ≤ ∑ r : Fin (2 * q), ‖W (f r).1 x‖ ^ (2 * q) :=
          prod_le_sum_pow (by omega) _ (fun _ => norm_nonneg _)
    calc
      ∫ x, ∏ r : Fin (2 * q), A (W (f r).1 x) ∂μ
          ≤ ∫ x, ∑ r : Fin (2 * q), ‖W (f r).1 x‖ ^ (2 * q) ∂μ :=
        integral_mono (hint f) hsum_int hle_pt
      _ = ∑ r : Fin (2 * q), ∫ x, ‖W (f r).1 x‖ ^ (2 * q) ∂μ :=
        integral_finsetSum _ fun r _ => hint_i (f r).1
      _ = ∑ _r : Fin (2 * q), ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        exact ((hid (f r).1).comp (continuous_norm.pow (2 * q)).measurable).integral_eq
      _ = 2 * (q : ℝ) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hnonneg : 0 ≤ 2 * (q : ℝ) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun x => pow_nonneg (norm_nonneg _) _)
  calc
    ∑ f ∈ S, ∫ x, ∏ r : Fin (2 * q), A (W (f r).1 x) ∂μ
        ≤ ∑ _f ∈ S, (2 * (q : ℝ) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) :=
      Finset.sum_le_sum fun f _ => hterm_le f
    _ = (S.card : ℝ) * (2 * (q : ℝ) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((q ^ (2 * q) * n ^ q : ℕ) : ℝ) * (2 * (q : ℝ) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) := by
      gcongr
      exact_mod_cast card_small_image_maps q n hq
    _ = (2 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) * (n : ℝ) ^ q := by
      push_cast
      ring

lemma integrable_sampleMean_sub_pow {W : ℕ → Ω → ℝ × ℝ} {q : ℕ} (hq : 0 < q)
    (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (h2q : Integrable (fun x => ‖W 0 x‖ ^ (2 * q)) μ) (n : ℕ) :
    Integrable (fun x => ‖sampleMean W n x‖ ^ (2 * q)) μ := by
  have hint_i : ∀ i, Integrable (fun x => ‖W i x‖ ^ (2 * q)) μ := fun i =>
    ((hid i).comp (continuous_norm.pow (2 * q)).measurable).integrable_iff.mpr h2q
  have hmeas : AEMeasurable (sampleMean W n) μ := by
    have h1 : AEMeasurable (fun x => (∑ i ∈ Finset.range n, (W i x).1) / (n : ℝ)) μ :=
      (Finset.aemeasurable_fun_sum _ fun i _ =>
        continuous_fst.measurable.comp_aemeasurable (hid i).aemeasurable_fst).div_const _
    have h2 : AEMeasurable (fun x => (∑ i ∈ Finset.range n, (W i x).2) / (n : ℝ)) μ :=
      (Finset.aemeasurable_fun_sum _ fun i _ =>
        continuous_snd.measurable.comp_aemeasurable (hid i).aemeasurable_fst).div_const _
    exact h1.prodMk h2
  by_cases hn : n = 0
  · subst hn
    have : (fun x => ‖sampleMean W 0 x‖ ^ (2 * q)) = fun _ => (0 : ℝ) := by
      ext x; simp [sampleMean, zero_pow (by omega : 2 * q ≠ 0)]
    rw [this]; exact integrable_zero _ _ _
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdom : Integrable (fun x => (n : ℝ) ^ (2 * q) * ∑ i ∈ Finset.range n, ‖W i x‖ ^ (2 * q)) μ :=
    (integrable_finsetSum _ fun i _ => hint_i i).const_mul _
  refine hdom.mono' (hmeas.norm.pow_const (2 * q)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hnorm_le : ‖sampleMean W n x‖ ≤ ∑ i ∈ Finset.range n, ‖W i x‖ := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · simp only [sampleMean, Real.norm_eq_abs, abs_div, abs_of_nonneg hn_pos.le]
      calc
        |∑ i ∈ Finset.range n, (W i x).1| / (n : ℝ)
            ≤ |∑ i ∈ Finset.range n, (W i x).1| := div_le_self (abs_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hn)
        _ ≤ ∑ i ∈ Finset.range n, |(W i x).1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range n, ‖W i x‖ := Finset.sum_le_sum fun i _ => norm_fst_le (W i x)
    · simp only [sampleMean, Real.norm_eq_abs, abs_div, abs_of_nonneg hn_pos.le]
      calc
        |∑ i ∈ Finset.range n, (W i x).2| / (n : ℝ)
            ≤ |∑ i ∈ Finset.range n, (W i x).2| := div_le_self (abs_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hn)
        _ ≤ ∑ i ∈ Finset.range n, |(W i x).2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range n, ‖W i x‖ := Finset.sum_le_sum fun i _ => norm_snd_le (W i x)
  have hsum_pow : (∑ i ∈ Finset.range n, ‖W i x‖) ^ (2 * q) ≤
      (n : ℝ) ^ (2 * q) * ∑ i ∈ Finset.range n, ‖W i x‖ ^ (2 * q) := by
    have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun i => ‖W i x‖) hne
    calc
      (∑ i ∈ Finset.range n, ‖W i x‖) ^ (2 * q)
          ≤ (∑ _i ∈ Finset.range n, ‖W i₀ x‖) ^ (2 * q) :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_sum hmax) _
      _ = ((n : ℝ) * ‖W i₀ x‖) ^ (2 * q) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) ^ (2 * q) * ‖W i₀ x‖ ^ (2 * q) := mul_pow _ _ _
      _ ≤ (n : ℝ) ^ (2 * q) * ∑ i ∈ Finset.range n, ‖W i x‖ ^ (2 * q) := by
        gcongr
        exact Finset.single_le_sum (f := fun i => ‖W i x‖ ^ (2 * q))
          (fun i _ => pow_nonneg (norm_nonneg _) _) hi₀
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le _) hsum_pow

lemma integral_sampleMean_norm_pow_even_le {W : ℕ → Ω → ℝ × ℝ} {q : ℕ} (hq : 0 < q)
    (hind : iIndepFun W μ) (hid : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (h2q : Integrable (fun x => ‖W 0 x‖ ^ (2 * q)) μ)
    (hmean1 : ∫ x, (W 0 x).1 ∂μ = 0) (hmean2 : ∫ x, (W 0 x).2 ∂μ = 0)
    (n : ℕ) (hn : 0 < n) :
    ∫ x, ‖sampleMean W n x‖ ^ (2 * q) ∂μ ≤
      (4 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) / (n : ℝ) ^ q := by
  have hn' : (0 : ℝ) < n := by positivity
  have hpt : ∀ x, ‖sampleMean W n x‖ ^ (2 * q) ≤
      ((sampleMean W n x).1) ^ (2 * q) + ((sampleMean W n x).2) ^ (2 * q) := by
    intro x
    have hev1 : |(sampleMean W n x).1| ^ (2 * q) = ((sampleMean W n x).1) ^ (2 * q) := by
      rw [pow_mul, pow_mul, sq_abs]
    have hev2 : |(sampleMean W n x).2| ^ (2 * q) = ((sampleMean W n x).2) ^ (2 * q) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [Prod.norm_def]
    rcases le_total ‖(sampleMean W n x).1‖ ‖(sampleMean W n x).2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, hev2]
      have h1nn : 0 ≤ ((sampleMean W n x).1) ^ (2 * q) := by rw [← hev1]; positivity
      linarith
    · rw [max_eq_left h, Real.norm_eq_abs, hev1]
      have h2nn : 0 ≤ ((sampleMean W n x).2) ^ (2 * q) := by rw [← hev2]; positivity
      linarith
  have hint_norm : Integrable (fun x => ‖sampleMean W n x‖ ^ (2 * q)) μ :=
    integrable_sampleMean_sub_pow hq hid h2q n
  have hint_coord : ∀ A : ℝ × ℝ → ℝ, Continuous A → (∀ w, |A w| ≤ ‖w‖) →
      Integrable (fun x => (∑ i ∈ Finset.range n, A (W i x)) ^ (2 * q)) μ := by
    intro A hAc hAb
    have hrew : ∀ x, (∑ i ∈ Finset.range n, A (W i x)) ^ (2 * q) =
        ∑ f : Fin (2 * q) → Fin n, ∏ r : Fin (2 * q), A (W (f r).1 x) := fun x => by
      rw [Finset.sum_range, Finset.sum_pow']; rfl
    simp_rw [hrew]
    exact integrable_finsetSum _ fun f _ =>
      integrable_prod_coord (k := 2 * q) (by omega) le_rfl hid h2q
        (fun _ => A) (fun _ => hAc) (fun _ => hAb) (fun r => (f r).1)
  have hint1 : Integrable (fun x => ((sampleMean W n x).1) ^ (2 * q)) μ := by
    simp only [sampleMean, div_pow]
    exact (hint_coord Prod.fst continuous_fst (fun w => norm_fst_le w)).div_const _
  have hint2 : Integrable (fun x => ((sampleMean W n x).2) ^ (2 * q)) μ := by
    simp only [sampleMean, div_pow]
    exact (hint_coord Prod.snd continuous_snd (fun w => norm_snd_le w)).div_const _
  have hb1 := integral_sum_pow_even_le hq hind hid h2q Prod.fst continuous_fst
    (fun w => norm_fst_le w) hmean1 n
  have hb2 := integral_sum_pow_even_le hq hind hid h2q Prod.snd continuous_snd
    (fun w => norm_snd_le w) hmean2 n
  calc
    ∫ x, ‖sampleMean W n x‖ ^ (2 * q) ∂μ
        ≤ ∫ x, (((sampleMean W n x).1) ^ (2 * q) + ((sampleMean W n x).2) ^ (2 * q)) ∂μ :=
      integral_mono hint_norm (hint1.add hint2) hpt
    _ = (∫ x, ((sampleMean W n x).1) ^ (2 * q) ∂μ) +
        (∫ x, ((sampleMean W n x).2) ^ (2 * q) ∂μ) :=
      integral_add hint1 hint2
    _ = (∫ x, (∑ i ∈ Finset.range n, (W i x).1) ^ (2 * q) ∂μ) / (n : ℝ) ^ (2 * q) +
        (∫ x, (∑ i ∈ Finset.range n, (W i x).2) ^ (2 * q) ∂μ) / (n : ℝ) ^ (2 * q) := by
      simp only [sampleMean, div_pow, integral_div]
    _ ≤ ((2 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) * (n : ℝ) ^ q) /
          (n : ℝ) ^ (2 * q) +
        ((2 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) * (n : ℝ) ^ q) /
          (n : ℝ) ^ (2 * q) := by
      gcongr
    _ = (4 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) / (n : ℝ) ^ q := by
      have hpow : (n : ℝ) ^ (2 * q) = (n : ℝ) ^ q * (n : ℝ) ^ q := by
        rw [two_mul, pow_add]
      rw [hpow]
      field_simp
      ring

end CenteredIID

/-! Part E: Main Positive Theorem (Part 1 of `main`) -/

theorem part1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ × ℝ) (g : ℝ × ℝ → ℝ) (d q : ℕ) (C : ℝ)
    (hq : 2 ≤ q) (hd : d ≤ 2 * q)
    (hind : iIndepFun Z μ) (hid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    (h2q : Integrable (fun x => ‖Z 0 x‖ ^ (2 * q)) μ)
    (hg : ContDiff ℝ 4 g) (hgrow : ∀ z : ℝ × ℝ, |g z| ≤ C * (1 + ‖z‖ ^ d)) :
    (∀ n : ℕ, 0 < n → Integrable (fun x => g (sampleMean Z n x)) μ) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n →
      |(∫ x, g (sampleMean Z n x) ∂μ) - secondOrderApprox μ (Z 0) g n| ≤
        K / (n : ℝ) ^ 2) := by
  let m := meanVec μ (Z 0)
  let W : ℕ → Ω → ℝ × ℝ := fun i x => Z i x - m
  have hindW : iIndepFun W μ :=
    hind.comp (fun _ z => z - m) (fun _ => measurable_id.sub measurable_const)
  have hidW : ∀ i, IdentDistrib (W i) (W 0) μ μ := fun i =>
    (hid i).comp (measurable_id.sub measurable_const)
  have hZ1 : Integrable (fun x => (Z 0 x).1) μ := by
    have h1 := integrable_pow_of_le (hid 0).aemeasurable_fst h2q (r := 1) (by omega)
    refine h1.mono' (continuous_fst.measurable.comp_aemeasurable (hid 0).aemeasurable_fst).aestronglyMeasurable ?_
    filter_upwards with x
    simpa [pow_one] using norm_fst_le (Z 0 x)
  have hZ2 : Integrable (fun x => (Z 0 x).2) μ := by
    have h1 := integrable_pow_of_le (hid 0).aemeasurable_fst h2q (r := 1) (by omega)
    refine h1.mono' (continuous_snd.measurable.comp_aemeasurable (hid 0).aemeasurable_fst).aestronglyMeasurable ?_
    filter_upwards with x
    simpa [pow_one] using norm_snd_le (Z 0 x)
  have hWmean1 : ∫ x, (W 0 x).1 ∂μ = 0 := by
    change ∫ x, ((Z 0 x).1 - ∫ y, (Z 0 y).1 ∂μ) ∂μ = 0
    rw [integral_sub hZ1 (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hWmean2 : ∫ x, (W 0 x).2 ∂μ = 0 := by
    change ∫ x, ((Z 0 x).2 - ∫ y, (Z 0 y).2 ∂μ) ∂μ = 0
    rw [integral_sub hZ2 (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hW2q : Integrable (fun x => ‖W 0 x‖ ^ (2 * q)) μ := by
    have hdom : Integrable (fun x => (2 : ℝ) ^ (2 * q) * (‖Z 0 x‖ ^ (2 * q) + ‖m‖ ^ (2 * q))) μ :=
      (h2q.add (integrable_const _)).const_mul _
    refine hdom.mono' ((hidW 0).aemeasurable_fst.norm.pow_const (2 * q)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    have h1 : ‖Z 0 x - m‖ ≤ 2 * max ‖Z 0 x‖ ‖m‖ := by
      calc
        ‖Z 0 x - m‖ ≤ ‖Z 0 x‖ + ‖m‖ := norm_sub_le _ _
        _ ≤ 2 * max ‖Z 0 x‖ ‖m‖ := by linarith [le_max_left ‖Z 0 x‖ ‖m‖, le_max_right ‖Z 0 x‖ ‖m‖]
    calc
      ‖Z 0 x - m‖ ^ (2 * q) ≤ (2 * max ‖Z 0 x‖ ‖m‖) ^ (2 * q) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = (2 : ℝ) ^ (2 * q) * (max ‖Z 0 x‖ ‖m‖) ^ (2 * q) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (2 * q) * (‖Z 0 x‖ ^ (2 * q) + ‖m‖ ^ (2 * q)) := by
        gcongr
        rcases le_total ‖Z 0 x‖ ‖m‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (Z 0 x)) (2 * q)]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg m) (2 * q)]
  have hW4 : Integrable (fun x => ‖W 0 x‖ ^ 4) μ :=
    integrable_pow_of_le (hidW 0).aemeasurable_fst hW2q (by omega)
  have hshift : ∀ n : ℕ, 0 < n → ∀ x, sampleMean Z n x = m + sampleMean W n x := by
    intro n hn x
    have hn' : (n : ℝ) ≠ 0 := by positivity
    ext
    · simp only [sampleMean, W, Prod.fst_add, Prod.fst_sub, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
    · simp only [sampleMean, W, Prod.snd_add, Prod.snd_sub, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
  have hmeas_sm : ∀ n, AEMeasurable (sampleMean W n) μ := fun n =>
    ((Finset.aemeasurable_fun_sum _ fun i _ =>
      continuous_fst.measurable.comp_aemeasurable (hidW i).aemeasurable_fst).div_const _).prodMk
    ((Finset.aemeasurable_fun_sum _ fun i _ =>
      continuous_snd.measurable.comp_aemeasurable (hidW i).aemeasurable_fst).div_const _)
  have hint_g : ∀ n : ℕ, 0 < n → Integrable (fun x => g (sampleMean Z n x)) μ := by
    intro n hn
    have hC : 0 ≤ C := by
      have h0 := hgrow 0
      have hpos : (0 : ℝ) < 1 + ‖(0 : ℝ × ℝ)‖ ^ d := by positivity
      nlinarith [abs_nonneg (g 0)]
    have hsm2q := integrable_sampleMean_sub_pow (by omega : 0 < q) hidW hW2q n
    have hdom : Integrable (fun x => C * (1 + (2 : ℝ) ^ d * (‖m‖ ^ d + (1 + ‖sampleMean W n x‖ ^ (2 * q))))) μ :=
      ((integrable_const _).add (((integrable_const _).add ((integrable_const _).add hsm2q)).const_mul _)).const_mul _
    have hmeas_g : AEStronglyMeasurable (fun x => g (sampleMean Z n x)) μ := by
      have h1 : AEStronglyMeasurable (fun x => g (m + sampleMean W n x)) μ :=
        (hg.continuous.measurable.comp_aemeasurable
          ((measurable_const_add m).comp_aemeasurable (hmeas_sm n))).aestronglyMeasurable
      exact h1.congr (Filter.Eventually.of_forall fun x => by dsimp only; rw [hshift n hn x])
    refine hdom.mono' hmeas_g ?_
    filter_upwards with x
    rw [hshift n hn x, Real.norm_eq_abs]
    have hmv : ‖m + sampleMean W n x‖ ^ d ≤ (2 : ℝ) ^ d * (‖m‖ ^ d + ‖sampleMean W n x‖ ^ d) := by
      have h1 : ‖m + sampleMean W n x‖ ≤ 2 * max ‖m‖ ‖sampleMean W n x‖ := by
        calc
          ‖m + sampleMean W n x‖ ≤ ‖m‖ + ‖sampleMean W n x‖ := norm_add_le _ _
          _ ≤ 2 * max ‖m‖ ‖sampleMean W n x‖ := by linarith [le_max_left ‖m‖ ‖sampleMean W n x‖, le_max_right ‖m‖ ‖sampleMean W n x‖]
      calc
        ‖m + sampleMean W n x‖ ^ d ≤ (2 * max ‖m‖ ‖sampleMean W n x‖) ^ d :=
          pow_le_pow_left₀ (norm_nonneg _) h1 d
        _ = (2 : ℝ) ^ d * (max ‖m‖ ‖sampleMean W n x‖) ^ d := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ d * (‖m‖ ^ d + ‖sampleMean W n x‖ ^ d) := by
          gcongr
          rcases le_total ‖m‖ ‖sampleMean W n x‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg m) d]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg (sampleMean W n x)) d]
    have hpow : ‖sampleMean W n x‖ ^ d ≤ 1 + ‖sampleMean W n x‖ ^ (2 * q) := by
      by_cases h1 : ‖sampleMean W n x‖ ≤ 1
      · have hle1 : ‖sampleMean W n x‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg (sampleMean W n x)) h1
        linarith [pow_nonneg (norm_nonneg (sampleMean W n x)) (2 * q)]
      · push Not at h1
        have hle2 : ‖sampleMean W n x‖ ^ d ≤ ‖sampleMean W n x‖ ^ (2 * q) := pow_le_pow_right₀ h1.le hd
        linarith
    calc
      |g (m + sampleMean W n x)| ≤ C * (1 + ‖m + sampleMean W n x‖ ^ d) := hgrow _
      _ ≤ C * (1 + (2 : ℝ) ^ d * (‖m‖ ^ d + ‖sampleMean W n x‖ ^ d)) := by gcongr
      _ ≤ C * (1 + (2 : ℝ) ^ d * (‖m‖ ^ d + (1 + ‖sampleMean W n x‖ ^ (2 * q)))) := by gcongr
  refine ⟨hint_g, ?_⟩
  obtain ⟨M₁, M₂, hM₁, hM₂, hrem⟩ := global_taylor_remainder hg m hq hd hgrow
  have hcoord_cont : ∀ b, Continuous (coordProj b) := fun b => by
    cases b <;> [exact continuous_snd; exact continuous_fst]
  have hcoord_bound : ∀ b w, |coordProj b w| ≤ ‖w‖ := fun b w => by
    cases b
    · simpa [coordProj] using norm_snd_le w
    · simpa [coordProj] using norm_fst_le w
  have hcoord_zero : ∀ b, ∫ x, coordProj b (W 0 x) ∂μ = 0 := fun b => by
    cases b <;> [exact hWmean2; exact hWmean1]
  let C3 : ℝ := ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    |iteratedFDeriv ℝ 3 g m ![basisVec a, basisVec b, basisVec c]| *
      |∫ x, coordProj a (W 0 x) * coordProj b (W 0 x) * coordProj c (W 0 x) ∂μ| / 6
  let C4 : ℝ := M₁ * (4 * (2 : ℝ) * (2 : ℝ) ^ 4 * ∫ x, ‖W 0 x‖ ^ 4 ∂μ)
  let C2q : ℝ := M₂ * (4 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ)
  have hC3 : 0 ≤ C3 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hC4 : 0 ≤ C4 := mul_nonneg hM₁ (mul_nonneg (by positivity)
    (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _))
  have hC2q : 0 ≤ C2q := mul_nonneg hM₂ (mul_nonneg (by positivity)
    (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _))
  refine ⟨C3 + C4 + C2q, by positivity, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by positivity
  have hsm4 : Integrable (fun x => ‖sampleMean W n x‖ ^ 4) μ :=
    integrable_sampleMean_sub_pow (q := 2) (by norm_num) hidW hW4 n
  have hsm2q : Integrable (fun x => ‖sampleMean W n x‖ ^ (2 * q)) μ :=
    integrable_sampleMean_sub_pow (by omega : 0 < q) hidW hW2q n
  have hint_t1 : Integrable (fun x => taylor1 g m (sampleMean W n x)) μ := by
    have h1 := integrable_pow_of_le (hmeas_sm n) hsm4 (r := 1) (by norm_num)
    refine (h1.const_mul ‖fderiv ℝ g m‖).mono'
      (((fderiv ℝ g m).continuous.measurable.comp_aemeasurable (hmeas_sm n)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [pow_one]
    exact ContinuousLinearMap.le_opNorm (fderiv ℝ g m) (sampleMean W n x)
  have hint_t2 : Integrable (fun x => taylor2 g m (sampleMean W n x)) μ := by
    have h2 := integrable_pow_of_le (hmeas_sm n) hsm4 (r := 2) (by norm_num)
    have hcont : Continuous (fun v : ℝ × ℝ => taylor2 g m v) := by
      simp_rw [taylor2_expand g m]
      fun_prop
    refine (h2.const_mul ‖fderiv ℝ (fderiv ℝ g) m‖).mono'
      ((hcont.measurable.comp_aemeasurable (hmeas_sm n)).aestronglyMeasurable) ?_
    filter_upwards with x
    calc
      ‖taylor2 g m (sampleMean W n x)‖
          ≤ ‖fderiv ℝ (fderiv ℝ g) m (sampleMean W n x)‖ * ‖sampleMean W n x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ g) m‖ * ‖sampleMean W n x‖ * ‖sampleMean W n x‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ g) m‖ * ‖sampleMean W n x‖ ^ 2 := by ring
  have hint_t3 : Integrable (fun x => taylor3 g m (sampleMean W n x)) μ := by
    have h3 := integrable_pow_of_le (hmeas_sm n) hsm4 (r := 3) (by norm_num)
    have hcont : Continuous (fun v : ℝ × ℝ => taylor3 g m v) := by
      simp_rw [taylor3_expand g m]
      exact continuous_finsetSum _ fun a _ =>
        continuous_finsetSum _ fun b _ =>
          continuous_finsetSum _ fun c _ =>
            continuous_const.mul (((hcoord_cont a).mul (hcoord_cont b)).mul (hcoord_cont c))
    refine (h3.const_mul ‖iteratedFDeriv ℝ 3 g m‖).mono'
      ((hcont.measurable.comp_aemeasurable (hmeas_sm n)).aestronglyMeasurable) ?_
    filter_upwards with x
    calc
      ‖taylor3 g m (sampleMean W n x)‖
          ≤ ‖iteratedFDeriv ℝ 3 g m‖ * ∏ _i : Fin 3, ‖sampleMean W n x‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 3 g m‖ * ‖sampleMean W n x‖ ^ 3 := by simp [Finset.prod_const]
  have hint_poly3 : Integrable (fun x => taylorPoly3 g m (sampleMean W n x)) μ :=
    (((integrable_const (g m)).add hint_t1).add (hint_t2.div_const 2)).add (hint_t3.div_const 6)
  have hEt1 : ∫ x, taylor1 g m (sampleMean W n x) ∂μ = 0 := by
    simp_rw [taylor1_expand g m]
    have hW01 : Integrable (fun x => (W 0 x).1) μ :=
      (integrable_pow_of_le (hidW 0).aemeasurable_fst hW4 (r := 1) (by norm_num)).mono'
        (continuous_fst.measurable.comp_aemeasurable (hidW 0).aemeasurable_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simpa [pow_one] using norm_fst_le (W 0 x))
    have hW02 : Integrable (fun x => (W 0 x).2) μ :=
      (integrable_pow_of_le (hidW 0).aemeasurable_fst hW4 (r := 1) (by norm_num)).mono'
        (continuous_snd.measurable.comp_aemeasurable (hidW 0).aemeasurable_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simpa [pow_one] using norm_snd_le (W 0 x))
    have hWi1 : ∀ i, Integrable (fun x => (W i x).1) μ := fun i =>
      ((hidW i).comp continuous_fst.measurable).integrable_iff.mpr hW01
    have hWi2 : ∀ i, Integrable (fun x => (W i x).2) μ := fun i =>
      ((hidW i).comp continuous_snd.measurable).integrable_iff.mpr hW02
    have hsm1 : Integrable (fun x => (sampleMean W n x).1) μ :=
      (integrable_finsetSum _ fun i _ => hWi1 i).div_const _
    have hsm2 : Integrable (fun x => (sampleMean W n x).2) μ :=
      (integrable_finsetSum _ fun i _ => hWi2 i).div_const _
    rw [integral_add (hsm1.mul_const _) (hsm2.mul_const _), integral_mul_const, integral_mul_const]
    have h10 : ∫ x, (sampleMean W n x).1 ∂μ = 0 := by
      simp only [sampleMean, integral_div]
      rw [integral_finsetSum _ fun i _ => hWi1 i]
      have : ∀ i, ∫ x, (W i x).1 ∂μ = 0 := fun i => by
        have h1eq : ∫ x, (W i x).1 ∂μ = ∫ x, (W 0 x).1 ∂μ :=
          ((hidW i).comp continuous_fst.measurable).integral_eq
        rw [h1eq, hWmean1]
      simp [this]
    have h20 : ∫ x, (sampleMean W n x).2 ∂μ = 0 := by
      simp only [sampleMean, integral_div]
      rw [integral_finsetSum _ fun i _ => hWi2 i]
      have : ∀ i, ∫ x, (W i x).2 ∂μ = 0 := fun i => by
        have h2eq : ∫ x, (W i x).2 ∂μ = ∫ x, (W 0 x).2 ∂μ :=
          ((hidW i).comp continuous_snd.measurable).integral_eq
        rw [h2eq, hWmean2]
      simp [this]
    rw [h10, h20]
    ring
  have hEt2 : ∫ x, taylor2 g m (sampleMean W n x) ∂μ =
      (∫ x, taylor2 g m (W 0 x) ∂μ) / (n : ℝ) := by
    have hprod_sm : ∀ (A B : ℝ × ℝ → ℝ), Continuous A → Continuous B →
        (∀ w, |A w| ≤ ‖w‖) → (∀ w, |B w| ≤ ‖w‖) →
        (∫ x, A (W 0 x) ∂μ = 0) → (∫ x, B (W 0 x) ∂μ = 0) →
        (∀ x, A (sampleMean W n x) = (∑ i ∈ Finset.range n, A (W i x)) / (n : ℝ)) →
        (∀ x, B (sampleMean W n x) = (∑ i ∈ Finset.range n, B (W i x)) / (n : ℝ)) →
        ∫ x, A (sampleMean W n x) * B (sampleMean W n x) ∂μ =
          (∫ x, A (W 0 x) * B (W 0 x) ∂μ) / (n : ℝ) := by
      intro A B hAc hBc hAb hBb hA0 hB0 hAs hBs
      have hrew : ∀ x, A (sampleMean W n x) * B (sampleMean W n x) =
          ((∑ i ∈ Finset.range n, A (W i x)) * (∑ j ∈ Finset.range n, B (W j x))) /
            ((n : ℝ) * (n : ℝ)) := fun x => by
        rw [hAs x, hBs x, div_mul_div_comm]
      simp_rw [hrew]
      rw [integral_div, integral_sum_mul_sum (M := 4) (by norm_num) hindW hidW hW4
        A B hAc hBc hAb hBb hA0 hB0 n]
      field_simp
    have hint_sm_AB : ∀ (A B : ℝ × ℝ → ℝ), Continuous A → Continuous B →
        (∀ w, |A w| ≤ ‖w‖) → (∀ w, |B w| ≤ ‖w‖) →
        Integrable (fun x => A (sampleMean W n x) * B (sampleMean W n x)) μ := by
      intro A B hAc hBc hAb hBb
      have h2 := integrable_pow_of_le (hmeas_sm n) hsm4 (r := 2) (by norm_num)
      refine h2.mono' ((hAc.mul hBc).measurable.comp_aemeasurable (hmeas_sm n)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hAb _) (hBb _) (abs_nonneg _) (norm_nonneg _)
    have hint_W_AB : ∀ (A B : ℝ × ℝ → ℝ), Continuous A → Continuous B →
        (∀ w, |A w| ≤ ‖w‖) → (∀ w, |B w| ≤ ‖w‖) →
        Integrable (fun x => A (W 0 x) * B (W 0 x)) μ := by
      intro A B hAc hBc hAb hBb
      have h2 := integrable_pow_of_le (hidW 0).aemeasurable_fst hW4 (r := 2) (by norm_num)
      refine h2.mono' ((hAc.mul hBc).measurable.comp_aemeasurable (hidW 0).aemeasurable_fst).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hAb _) (hBb _) (abs_nonneg _) (norm_nonneg _)
    let H11 := fderiv ℝ (fderiv ℝ g) m (1, 0) (1, 0)
    let H12 := fderiv ℝ (fderiv ℝ g) m (1, 0) (0, 1)
    let H21 := fderiv ℝ (fderiv ℝ g) m (0, 1) (1, 0)
    let H22 := fderiv ℝ (fderiv ℝ g) m (0, 1) (0, 1)
    have i11 : Integrable (fun x => (sampleMean W n x).1 * (sampleMean W n x).1 * H11) μ :=
      (hint_sm_AB Prod.fst Prod.fst continuous_fst continuous_fst (fun w => norm_fst_le w) (fun w => norm_fst_le w)).mul_const H11
    have i12 : Integrable (fun x => (sampleMean W n x).1 * (sampleMean W n x).2 * H12) μ :=
      (hint_sm_AB Prod.fst Prod.snd continuous_fst continuous_snd (fun w => norm_fst_le w) (fun w => norm_snd_le w)).mul_const H12
    have i21 : Integrable (fun x => (sampleMean W n x).2 * (sampleMean W n x).1 * H21) μ :=
      (hint_sm_AB Prod.snd Prod.fst continuous_snd continuous_fst (fun w => norm_snd_le w) (fun w => norm_fst_le w)).mul_const H21
    have i22 : Integrable (fun x => (sampleMean W n x).2 * (sampleMean W n x).2 * H22) μ :=
      (hint_sm_AB Prod.snd Prod.snd continuous_snd continuous_snd (fun w => norm_snd_le w) (fun w => norm_snd_le w)).mul_const H22
    have j11 : Integrable (fun x => (W 0 x).1 * (W 0 x).1 * H11) μ :=
      (hint_W_AB Prod.fst Prod.fst continuous_fst continuous_fst (fun w => norm_fst_le w) (fun w => norm_fst_le w)).mul_const H11
    have j12 : Integrable (fun x => (W 0 x).1 * (W 0 x).2 * H12) μ :=
      (hint_W_AB Prod.fst Prod.snd continuous_fst continuous_snd (fun w => norm_fst_le w) (fun w => norm_snd_le w)).mul_const H12
    have j21 : Integrable (fun x => (W 0 x).2 * (W 0 x).1 * H21) μ :=
      (hint_W_AB Prod.snd Prod.fst continuous_snd continuous_fst (fun w => norm_snd_le w) (fun w => norm_fst_le w)).mul_const H21
    have j22 : Integrable (fun x => (W 0 x).2 * (W 0 x).2 * H22) μ :=
      (hint_W_AB Prod.snd Prod.snd continuous_snd continuous_snd (fun w => norm_snd_le w) (fun w => norm_snd_le w)).mul_const H22
    have hL : ∫ x, taylor2 g m (sampleMean W n x) ∂μ =
        (∫ x, (sampleMean W n x).1 * (sampleMean W n x).1 ∂μ) * H11 +
        (∫ x, (sampleMean W n x).1 * (sampleMean W n x).2 ∂μ) * H12 +
        (∫ x, (sampleMean W n x).2 * (sampleMean W n x).1 ∂μ) * H21 +
        (∫ x, (sampleMean W n x).2 * (sampleMean W n x).2 ∂μ) * H22 := by
      simp_rw [taylor2_expand g m]
      have i12' : Integrable (fun x => (sampleMean W n x).1 * (sampleMean W n x).1 * H11 +
          (sampleMean W n x).1 * (sampleMean W n x).2 * H12) μ := i11.add i12
      have i123' : Integrable (fun x => (sampleMean W n x).1 * (sampleMean W n x).1 * H11 +
          (sampleMean W n x).1 * (sampleMean W n x).2 * H12 +
          (sampleMean W n x).2 * (sampleMean W n x).1 * H21) μ := i12'.add i21
      rw [integral_add i123' i22, integral_add i12' i21, integral_add i11 i12]
      simp only [integral_mul_const]
    have hR : ∫ x, taylor2 g m (W 0 x) ∂μ =
        (∫ x, (W 0 x).1 * (W 0 x).1 ∂μ) * H11 +
        (∫ x, (W 0 x).1 * (W 0 x).2 ∂μ) * H12 +
        (∫ x, (W 0 x).2 * (W 0 x).1 ∂μ) * H21 +
        (∫ x, (W 0 x).2 * (W 0 x).2 ∂μ) * H22 := by
      simp_rw [taylor2_expand g m]
      have j12' : Integrable (fun x => (W 0 x).1 * (W 0 x).1 * H11 +
          (W 0 x).1 * (W 0 x).2 * H12) μ := j11.add j12
      have j123' : Integrable (fun x => (W 0 x).1 * (W 0 x).1 * H11 +
          (W 0 x).1 * (W 0 x).2 * H12 +
          (W 0 x).2 * (W 0 x).1 * H21) μ := j12'.add j21
      rw [integral_add j123' j22, integral_add j12' j21, integral_add j11 j12]
      simp only [integral_mul_const]
    rw [hL, hR]
    rw [hprod_sm Prod.fst Prod.fst continuous_fst continuous_fst (fun w => norm_fst_le w) (fun w => norm_fst_le w) hWmean1 hWmean1 (fun _ => rfl) (fun _ => rfl),
      hprod_sm Prod.fst Prod.snd continuous_fst continuous_snd (fun w => norm_fst_le w) (fun w => norm_snd_le w) hWmean1 hWmean2 (fun _ => rfl) (fun _ => rfl),
      hprod_sm Prod.snd Prod.fst continuous_snd continuous_fst (fun w => norm_snd_le w) (fun w => norm_fst_le w) hWmean2 hWmean1 (fun _ => rfl) (fun _ => rfl),
      hprod_sm Prod.snd Prod.snd continuous_snd continuous_snd (fun w => norm_snd_le w) (fun w => norm_snd_le w) hWmean2 hWmean2 (fun _ => rfl) (fun _ => rfl)]
    ring
  have hEt3 : |∫ x, taylor3 g m (sampleMean W n x) / 6 ∂μ| ≤ C3 / (n : ℝ) ^ 2 := by
    rw [integral_div]
    simp_rw [taylor3_expand g m]
    have hint_trip : ∀ a b c : Bool,
        Integrable (fun x => iteratedFDeriv ℝ 3 g m ![basisVec a, basisVec b, basisVec c] *
          (coordProj a (sampleMean W n x) * coordProj b (sampleMean W n x) *
            coordProj c (sampleMean W n x))) μ := by
      intro a b c
      have h3 := integrable_pow_of_le (hmeas_sm n) hsm4 (r := 3) (by norm_num)
      refine (h3.const_mul |iteratedFDeriv ℝ 3 g m ![basisVec a, basisVec b, basisVec c]|).mono'
        ((((hcoord_cont a).mul (hcoord_cont b) |>.mul (hcoord_cont c)).const_mul _).measurable.comp_aemeasurable
          (hmeas_sm n)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hle : |coordProj a (sampleMean W n x)| * |coordProj b (sampleMean W n x)| *
          |coordProj c (sampleMean W n x)| ≤ ‖sampleMean W n x‖ ^ 3 := by
        calc
          _ ≤ ‖sampleMean W n x‖ * ‖sampleMean W n x‖ * ‖sampleMean W n x‖ := by
            gcongr
            · exact hcoord_bound a _
            · exact hcoord_bound b _
            · exact hcoord_bound c _
          _ = ‖sampleMean W n x‖ ^ 3 := by ring
      gcongr
    rw [integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ => hint_trip a b c]
    have hsum_eq :
        ∑ a : Bool, ∫ x, (∑ b : Bool, ∑ c : Bool,
          iteratedFDeriv ℝ 3 g m ![basisVec a, basisVec b, basisVec c] *
            (coordProj a (sampleMean W n x) * coordProj b (sampleMean W n x) *
              coordProj c (sampleMean W n x))) ∂μ =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          iteratedFDeriv ℝ 3 g m ![basisVec a, basisVec b, basisVec c] *
            ((∫ x, coordProj a (W 0 x) * coordProj b (W 0 x) * coordProj c (W 0 x) ∂μ) / (n : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ => hint_trip a b c]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun c _ => hint_trip a b c]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_const_mul]
      congr 1
      have hcs : ∀ b' x, coordProj b' (sampleMean W n x) =
          (∑ i ∈ Finset.range n, coordProj b' (W i x)) / (n : ℝ) := fun b' x => by
        cases b' <;> rfl
      have hrew : ∀ x, coordProj a (sampleMean W n x) * coordProj b (sampleMean W n x) *
          coordProj c (sampleMean W n x) =
          ((∑ i ∈ Finset.range n, coordProj a (W i x)) * (∑ j ∈ Finset.range n, coordProj b (W j x)) *
            (∑ l ∈ Finset.range n, coordProj c (W l x))) / ((n : ℝ) ^ 3) := fun x => by
        rw [hcs a x, hcs b x, hcs c x]
        ring
      simp_rw [hrew]
      rw [integral_div, integral_sum_mul_sum_mul_sum (M := 4) (by norm_num) hindW hidW hW4
        (coordProj a) (coordProj b) (coordProj c) (hcoord_cont a) (hcoord_cont b) (hcoord_cont c)
        (hcoord_bound a) (hcoord_bound b) (hcoord_bound c)
        (hcoord_zero a) (hcoord_zero b) (hcoord_zero c) n]
      field_simp
    rw [hsum_eq, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    calc
      |∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          iteratedFDeriv ℝ 3 g m ![basisVec a, basisVec b, basisVec c] *
            ((∫ x, coordProj a (W 0 x) * coordProj b (W 0 x) * coordProj c (W 0 x) ∂μ) / (n : ℝ) ^ 2)| / 6
          ≤ (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
              |iteratedFDeriv ℝ 3 g m ![basisVec a, basisVec b, basisVec c] *
                ((∫ x, coordProj a (W 0 x) * coordProj b (W 0 x) * coordProj c (W 0 x) ∂μ) / (n : ℝ) ^ 2)|) / 6 := by
        gcongr
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
      _ = C3 / (n : ℝ) ^ 2 := by
        simp only [C3, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ)), Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
  have hEpoly3 : ∫ x, taylorPoly3 g m (sampleMean W n x) ∂μ =
      secondOrderApprox μ (Z 0) g n + ∫ x, taylor3 g m (sampleMean W n x) / 6 ∂μ := by
    have h01 : Integrable (fun x => g m + taylor1 g m (sampleMean W n x)) μ :=
      (integrable_const (g m)).add hint_t1
    have h012 : Integrable (fun x => g m + taylor1 g m (sampleMean W n x) +
        taylor2 g m (sampleMean W n x) / 2) μ := h01.add (hint_t2.div_const 2)
    have s1 := integral_add h012 (hint_t3.div_const 6)
    have s2 := integral_add h01 (hint_t2.div_const 2)
    have s3 := integral_add (integrable_const (g m)) hint_t1
    change ∫ x, (g m + taylor1 g m (sampleMean W n x) + taylor2 g m (sampleMean W n x) / 2) +
      taylor3 g m (sampleMean W n x) / 6 ∂μ = _
    rw [s1, s2, s3, integral_const, probReal_univ, one_smul, hEt1, add_zero, integral_div, hEt2]
    unfold secondOrderApprox taylor2
    dsimp only [m, W]
    ring
  have hErem : |∫ x, (g (sampleMean Z n x) - taylorPoly3 g m (sampleMean W n x)) ∂μ| ≤
      (C4 + C2q) / (n : ℝ) ^ 2 := by
    have h4bound := integral_sampleMean_norm_pow_even_le (q := 2) (by norm_num)
      hindW hidW hW4 hWmean1 hWmean2 n hn
    have h2qbound := integral_sampleMean_norm_pow_even_le (q := q) (by omega)
      hindW hidW hW2q hWmean1 hWmean2 n hn
    have hnpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ q :=
      pow_le_pow_right₀ (by exact_mod_cast hn) hq
    have hdiv_le : (4 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) / (n : ℝ) ^ q ≤
        (4 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) / (n : ℝ) ^ 2 := by
      gcongr
    calc
      |∫ x, (g (sampleMean Z n x) - taylorPoly3 g m (sampleMean W n x)) ∂μ|
          ≤ ∫ x, |g (sampleMean Z n x) - taylorPoly3 g m (sampleMean W n x)| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x, (M₁ * ‖sampleMean W n x‖ ^ 4 + M₂ * ‖sampleMean W n x‖ ^ (2 * q)) ∂μ := by
        refine integral_mono ((hint_g n hn).sub hint_poly3).abs
          ((hsm4.const_mul M₁).add (hsm2q.const_mul M₂)) fun x => ?_
        rw [hshift n hn x]
        exact hrem (sampleMean W n x)
      _ = M₁ * (∫ x, ‖sampleMean W n x‖ ^ 4 ∂μ) +
          M₂ * (∫ x, ‖sampleMean W n x‖ ^ (2 * q) ∂μ) := by
        rw [integral_add (hsm4.const_mul M₁) (hsm2q.const_mul M₂),
          integral_const_mul, integral_const_mul]
      _ ≤ M₁ * ((4 * (2 : ℝ) * (2 : ℝ) ^ 4 * ∫ x, ‖W 0 x‖ ^ 4 ∂μ) / (n : ℝ) ^ 2) +
          M₂ * ((4 * (q : ℝ) * (q : ℝ) ^ (2 * q) * ∫ x, ‖W 0 x‖ ^ (2 * q) ∂μ) / (n : ℝ) ^ 2) := by
        gcongr
        · exact h4bound
        · exact le_trans h2qbound hdiv_le
      _ = (C4 + C2q) / (n : ℝ) ^ 2 := by
        dsimp [C4, C2q]
        ring
  have hsplit : (∫ x, g (sampleMean Z n x) ∂μ) - secondOrderApprox μ (Z 0) g n =
      (∫ x, (g (sampleMean Z n x) - taylorPoly3 g m (sampleMean W n x)) ∂μ) +
      (∫ x, taylor3 g m (sampleMean W n x) / 6 ∂μ) := by
    rw [integral_sub (hint_g n hn) hint_poly3, hEpoly3]
    ring
  rw [hsplit]
  calc
    |(∫ x, (g (sampleMean Z n x) - taylorPoly3 g m (sampleMean W n x)) ∂μ) +
        (∫ x, taylor3 g m (sampleMean W n x) / 6 ∂μ)|
        ≤ |∫ x, (g (sampleMean Z n x) - taylorPoly3 g m (sampleMean W n x)) ∂μ| +
          |∫ x, taylor3 g m (sampleMean W n x) / 6 ∂μ| := abs_add_le _ _
    _ ≤ (C4 + C2q) / (n : ℝ) ^ 2 + C3 / (n : ℝ) ^ 2 := add_le_add hErem hEt3
    _ = (C3 + C4 + C2q) / (n : ℝ) ^ 2 := by ring

/-! Part F: Sharpness of `O(1 / n^2)` (Part 2 of `main`) -/

section SharpExample

noncomputable def coinMeasure : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

noncomputable def coinProdMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => coinMeasure)

instance : IsProbabilityMeasure coinProdMeasure := by
  unfold coinProdMeasure; infer_instance

def rad (b : Bool) : ℝ := if b then 1 else -1

def Zsharp (i : ℕ) (x : ℕ → Bool) : ℝ × ℝ := (rad (x i), rad (x i))

def gsharp (z : ℝ × ℝ) : ℝ := z.1 ^ 2 * z.2 ^ 2

lemma coinMeasure_singleton (b : Bool) : coinMeasure {b} = (1 / 2 : ENNReal) := by
  rw [coinMeasure, PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype_apply, Fintype.card_bool]

lemma integral_rad_coin : ∫ b : Bool, rad b ∂coinMeasure = 0 := by
  rw [coinMeasure, PMF.integral_eq_tsum _ _ (Integrable.of_finite)]
  rw [tsum_fintype, Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply, Fintype.card_bool, rad]

lemma fderiv_fderiv_gsharp_zero : fderiv ℝ (fderiv ℝ gsharp) (0, 0) = 0 := by
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun z =>
    (2 * z.1 * z.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * z.1 ^ 2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfg : fderiv ℝ gsharp = L := by
    funext z
    have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 2)
        ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2
      simpa [smul_smul, pow_one] using this
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.2 ^ 2)
        ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).pow 2
      simpa [smul_smul, pow_one] using this
    have hmul' := h1.mul h2
    have hLeq : z.1 ^ 2 • ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        z.2 ^ 2 • ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) = L z := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [L, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [hLeq] at hmul'
    exact hmul'.fderiv
  rw [hfg]
  have h0 : HasFDerivAt (𝕜 := ℝ) L (0 : ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)) (0, 0) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (show 0 < min 1 (c / 4) by positivity)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh1 : ‖h‖ < 1 := lt_of_lt_of_le hh (min_le_left _ _)
    have hhc : ‖h‖ < c / 4 := lt_of_lt_of_le hh (min_le_right _ _)
    have hL0 : L (0, 0) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [L]
    have h0add : ((0 : ℝ), (0 : ℝ)) + h = h := zero_add h
    rw [h0add, hL0, sub_zero, zero_apply, sub_zero]
    have hLh : ‖L h‖ ≤ 4 * ‖h‖ ^ 3 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have h1 : |h.1| ≤ ‖h‖ := norm_fst_le h
      have h2 : |h.2| ≤ ‖h‖ := norm_snd_le h
      have hv1 : |v.1| ≤ ‖v‖ := norm_fst_le v
      have hv2 : |v.2| ≤ ‖v‖ := norm_snd_le v
      rw [Real.norm_eq_abs]
      simp only [L, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      calc
        |2 * h.1 * h.2 ^ 2 * v.1 + 2 * h.1 ^ 2 * h.2 * v.2|
            ≤ |2 * h.1 * h.2 ^ 2 * v.1| + |2 * h.1 ^ 2 * h.2 * v.2| := abs_add_le _ _
        _ = 2 * |h.1| * |h.2| ^ 2 * |v.1| + 2 * |h.1| ^ 2 * |h.2| * |v.2| := by
          simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * ‖h‖ * ‖h‖ ^ 2 * ‖v‖ + 2 * ‖h‖ ^ 2 * ‖h‖ * ‖v‖ := by gcongr
        _ = 4 * ‖h‖ ^ 3 * ‖v‖ := by ring
    calc
      ‖L h‖ ≤ 4 * ‖h‖ ^ 3 := hLh
      _ = (4 * ‖h‖) * ‖h‖ * ‖h‖ := by ring
      _ ≤ (4 * (c / 4)) * 1 * ‖h‖ := by
        have h1 : 4 * ‖h‖ ≤ 4 * (c / 4) := by linarith
        have h2 : (4 * ‖h‖) * ‖h‖ ≤ (4 * (c / 4)) * 1 :=
          mul_le_mul h1 hh1.le (norm_nonneg h) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
      _ = c * ‖h‖ := by ring
  exact h0.fderiv

theorem part2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : ℕ → Ω → ℝ × ℝ) (g : ℝ × ℝ → ℝ),
      iIndepFun Z μ ∧
      (∀ i, IdentDistrib (Z i) (Z 0) μ μ) ∧
      ¬ IndepFun (fun x => (Z 0 x).1) (fun x => (Z 0 x).2) μ ∧
      (∀ r : ℕ, Integrable (fun x => ‖Z 0 x‖ ^ r) μ) ∧
      ContDiff ℝ ∞ g ∧
      (∃ d : ℕ, ∃ C : ℝ, ∀ z : ℝ × ℝ, |g z| ≤ C * (1 + ‖z‖ ^ d)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
        c / (n : ℝ) ^ 2 ≤
          |(∫ x, g (sampleMean Z n x) ∂μ) - secondOrderApprox μ (Z 0) g n| := by
  refine ⟨ℕ → Bool, inferInstance, coinProdMeasure, inferInstance, Zsharp, gsharp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => coinMeasure)
      (X := fun _ b => (rad b, rad b)) (fun _ => measurable_of_finite _)
  · intro i
    have hmp : ∀ j, IdentDistrib (fun x : ℕ → Bool => x j) (fun x : ℕ → Bool => x 0)
        coinProdMeasure coinProdMeasure := fun j =>
      { aemeasurable_fst := (measurable_pi_apply j).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := by
          unfold coinProdMeasure
          rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => coinMeasure) j).map_eq,
            (measurePreserving_eval_infinitePi (fun _ : ℕ => coinMeasure) 0).map_eq] }
    exact (hmp i).comp (measurable_of_finite (fun b => (rad b, rad b)))
  · intro hind
    have hset := indepFun_iff_measure_inter_preimage_eq_mul.mp hind
      ({(1 : ℝ)} : Set ℝ) ({(1 : ℝ)} : Set ℝ)
      (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hpre : (fun x : ℕ → Bool => (Zsharp 0 x).1) ⁻¹' {1} =
        (fun x : ℕ → Bool => x 0) ⁻¹' ({true} : Set Bool) := by
      ext x; cases h : x 0 <;> simp [Zsharp, rad, h]; norm_num
    have hpre2 : (fun x : ℕ → Bool => (Zsharp 0 x).2) ⁻¹' {1} =
        (fun x : ℕ → Bool => x 0) ⁻¹' ({true} : Set Bool) := by
      ext x; cases h : x 0 <;> simp [Zsharp, rad, h]; norm_num
    rw [hpre, hpre2, Set.inter_self] at hset
    have hmeas : coinProdMeasure ((fun x : ℕ → Bool => x 0) ⁻¹' ({true} : Set Bool)) =
        (1 / 2 : ENNReal) := by
      unfold coinProdMeasure
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => coinMeasure) 0).measure_preimage
        (measurableSet_singleton true).nullMeasurableSet, coinMeasure_singleton]
    rw [hmeas] at hset
    have hne : (1 / 2 : ENNReal) ≠ (1 / 2 : ENNReal) * (1 / 2 : ENNReal) := by
      intro heq
      have := congrArg ENNReal.toReal heq
      norm_num at this
    exact hne hset
  · intro r
    have hnorm : ∀ x : ℕ → Bool, ‖Zsharp 0 x‖ = 1 := fun x => by
      cases h : x 0 <;> simp [Zsharp, rad, h, Prod.norm_def]
    simp_rw [hnorm, one_pow]
    exact integrable_const 1
  · unfold gsharp; fun_prop
  · refine ⟨4, 1, fun z => ?_⟩
    rw [one_mul]
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    calc
      |gsharp z| = |z.1| ^ 2 * |z.2| ^ 2 := by simp [gsharp, abs_mul, abs_pow]
      _ ≤ ‖z‖ ^ 2 * ‖z‖ ^ 2 := by gcongr
      _ = ‖z‖ ^ 4 := by ring
      _ ≤ 1 + ‖z‖ ^ 4 := by linarith
  · refine ⟨1, zero_lt_one, fun n hn => ?_⟩
    have hm1 : ∫ x, (Zsharp 0 x).1 ∂coinProdMeasure = 0 := by
      have hmap : coinProdMeasure.map (Function.eval 0) = coinMeasure :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ => coinMeasure) 0).map_eq
      change ∫ x, rad (Function.eval 0 x) ∂coinProdMeasure = 0
      rw [← integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite rad).aestronglyMeasurable, hmap]
      exact integral_rad_coin
    have hmvec : meanVec coinProdMeasure (Zsharp 0) = (0, 0) := by
      ext <;> exact hm1
    have happrox : secondOrderApprox coinProdMeasure (Zsharp 0) gsharp n = 0 := by
      unfold secondOrderApprox
      dsimp only
      rw [hmvec, fderiv_fderiv_gsharp_zero]
      simp [gsharp]
    rw [happrox, sub_zero]
    let A : (ℕ → Bool) → ℝ := fun x => ((∑ i ∈ Finset.range n, rad (x i)) / (n : ℝ)) ^ 2
    have hrew : ∀ x, gsharp (sampleMean Zsharp n x) = A x ^ 2 := fun x => by
      simp only [gsharp, sampleMean, Zsharp, A]; ring
    simp_rw [hrew]
    have hA_bound : ∀ x, |A x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hle : |∑ i ∈ Finset.range n, rad (x i)| ≤ (n : ℝ) := by
        calc
          |∑ i ∈ Finset.range n, rad (x i)| ≤ ∑ i ∈ Finset.range n, |rad (x i)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by
            cases x i <;> simp [rad]
          _ = (n : ℝ) := by simp
      have hdiv : |(∑ i ∈ Finset.range n, rad (x i)) / (n : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
        exact (div_le_one (by positivity : (0 : ℝ) < n)).mpr hle
      have : ((∑ i ∈ Finset.range n, rad (x i)) / (n : ℝ)) ^ 2 =
          |(∑ i ∈ Finset.range n, rad (x i)) / (n : ℝ)| ^ 2 := (sq_abs _).symm
      dsimp only [A]
      rw [this]
      nlinarith [abs_nonneg ((∑ i ∈ Finset.range n, rad (x i)) / (n : ℝ))]
    have hA_meas : Measurable A := by
      refine ((Finset.measurable_sum _ fun i _ =>
        (measurable_of_finite rad).comp (measurable_pi_apply i)).div_const _).pow_const 2
    have hA_int : Integrable A coinProdMeasure :=
      Integrable.of_bound hA_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hA_bound)
    have hA2_int : Integrable (fun x => A x ^ 2) coinProdMeasure :=
      Integrable.of_bound (hA_meas.pow_const 2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]; have := hA_bound x; nlinarith [abs_nonneg (A x)])
    have hEA : ∫ x, A x ∂coinProdMeasure = 1 / (n : ℝ) := by
      have hindZ : iIndepFun Zsharp coinProdMeasure :=
        iIndepFun_infinitePi (P := fun _ : ℕ => coinMeasure)
          (X := fun _ b => (rad b, rad b)) (fun _ => measurable_of_finite _)
      have hidZ : ∀ i, IdentDistrib (Zsharp i) (Zsharp 0) coinProdMeasure coinProdMeasure := fun i =>
        ({ aemeasurable_fst := (measurable_pi_apply i).aemeasurable
           aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
           map_eq := by
             unfold coinProdMeasure
             rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => coinMeasure) i).map_eq,
               (measurePreserving_eval_infinitePi (fun _ : ℕ => coinMeasure) 0).map_eq] } :
          IdentDistrib (fun x : ℕ → Bool => x i) (fun x : ℕ → Bool => x 0)
            coinProdMeasure coinProdMeasure).comp (measurable_of_finite (fun b => (rad b, rad b)))
      have hZ2 : Integrable (fun x => ‖Zsharp 0 x‖ ^ 2) coinProdMeasure := by
        have hnorm : ∀ x, ‖Zsharp 0 x‖ = 1 := fun x => by
          cases h : x 0 <;> simp [Zsharp, rad, h, Prod.norm_def]
        simp_rw [hnorm, one_pow]
        exact integrable_const 1
      have hrewA : ∀ x, A x =
          ((∑ i ∈ Finset.range n, (Zsharp i x).1) * (∑ j ∈ Finset.range n, (Zsharp j x).1)) /
            ((n : ℝ) ^ 2) := fun x => by
        simp only [A, Zsharp, sq]
        ring
      simp_rw [hrewA]
      rw [integral_div, integral_sum_mul_sum (M := 2) le_rfl hindZ hidZ hZ2
        Prod.fst Prod.fst continuous_fst continuous_fst
        (fun w => norm_fst_le w) (fun w => norm_fst_le w) hm1 hm1 n]
      have hsq1 : ∀ x, (Zsharp 0 x).1 * (Zsharp 0 x).1 = 1 := fun x => by
        cases h : x 0 <;> simp [Zsharp, rad, h]
      simp_rw [hsq1]
      rw [integral_const, probReal_univ, one_smul]
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hvar : 0 ≤ ∫ x, (A x - 1 / (n : ℝ)) ^ 2 ∂coinProdMeasure :=
      integral_nonneg fun x => sq_nonneg _
    have hexpand : ∫ x, (A x - 1 / (n : ℝ)) ^ 2 ∂coinProdMeasure =
        (∫ x, A x ^ 2 ∂coinProdMeasure) - (1 / (n : ℝ)) ^ 2 := by
      have hsub_eq : ∀ x, (A x - 1 / (n : ℝ)) ^ 2 =
          A x ^ 2 - (2 / (n : ℝ)) * A x + (1 / (n : ℝ)) ^ 2 := fun x => by ring
      simp_rw [hsub_eq]
      have hsub_int : Integrable (fun x => A x ^ 2 - (2 / (n : ℝ)) * A x) coinProdMeasure :=
        hA2_int.sub (hA_int.const_mul _)
      rw [integral_add hsub_int (integrable_const _),
        integral_sub hA2_int (hA_int.const_mul _), integral_const_mul, hEA,
        integral_const, probReal_univ, one_smul]
      ring
    have hge : 1 / (n : ℝ) ^ 2 ≤ ∫ x, A x ^ 2 ∂coinProdMeasure := by
      have : (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 := by ring
      linarith
    exact le_trans hge (le_abs_self _)

end SharpExample

/-! Part G: Necessity of a growth condition (Part 3 of `main`, adapting `mo-89047-c2`) -/

section GrowthCounterexample

noncomputable def geomP (k : ℕ) : ENNReal := (2⁻¹ : ENNReal) * (2⁻¹ : ENNReal) ^ k

lemma geomP_hasSum : HasSum geomP 1 := by
  have htsum : ∑' k : ℕ, geomP k = 1 := by
    unfold geomP
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [← htsum]
  exact ENNReal.summable.hasSum

noncomputable def geomPMF : PMF ℕ := ⟨geomP, geomP_hasSum⟩

noncomputable def geomMeasure : Measure ℕ := geomPMF.toMeasure

instance : IsProbabilityMeasure geomMeasure := by
  unfold geomMeasure; infer_instance

noncomputable def geomProdMeasure : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => geomMeasure)

instance : IsProbabilityMeasure geomProdMeasure := by
  unfold geomProdMeasure; infer_instance

def Zgeom0 (k : ℕ) : ℝ × ℝ := ((k : ℝ) ^ 2, if k = 0 then 0 else 1)

def Zgeom (i : ℕ) (x : ℕ → ℕ) : ℝ × ℝ := Zgeom0 (x i)

noncomputable def ggeom (z : ℝ × ℝ) : ℝ :=
  z.1 * Real.exp (3 * z.1) * Real.smoothTransition (2 - z.1 * z.2)

lemma geomMeasure_singleton (k : ℕ) : geomMeasure {k} = geomP k := by
  rw [geomMeasure, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
  rfl

lemma ggeom_nonneg {n : ℕ} (x : ℕ → ℕ) : 0 ≤ ggeom (sampleMean Zgeom n x) := by
  have hx : 0 ≤ (sampleMean Zgeom n x).1 := by
    simp only [sampleMean, Zgeom, Zgeom0]
    positivity
  exact mul_nonneg (mul_nonneg hx (Real.exp_pos _).le) (Real.smoothTransition.nonneg _)

lemma ggeom_bounded_for_fixed_n (n : ℕ) (hn : 0 < n) :
    ∀ x : ℕ → ℕ, |ggeom (sampleMean Zgeom n x)| ≤
      ((2 * (n : ℝ)) ^ 2) * Real.exp (3 * (2 * (n : ℝ)) ^ 2) := by
  intro x
  rw [abs_of_nonneg (ggeom_nonneg x)]
  by_cases hex : ∃ i ∈ Finset.range n, 2 * n < x i
  · obtain ⟨i, hi, hbig⟩ := hex
    have hreal : 2 * (n : ℝ) < (x i : ℝ) := by exact_mod_cast hbig
    have h0 : x i ≠ 0 := by omega
    have hx : (x i : ℝ) ^ 2 ≤ ∑ j ∈ Finset.range n, (Zgeom j x).1 :=
      Finset.single_le_sum (f := fun j => (Zgeom j x).1)
        (fun j _ => by simp [Zgeom, Zgeom0]) hi
    have hy : 1 ≤ ∑ j ∈ Finset.range n, (Zgeom j x).2 := by
      have he : (Zgeom i x).2 = 1 := by simp [Zgeom, Zgeom0, h0]
      rw [← he]
      exact Finset.single_le_sum (f := fun j => (Zgeom j x).2)
        (fun j _ => by by_cases h : x j = 0 <;> simp [Zgeom, Zgeom0, h]) hi
    have hcut : 2 - (sampleMean Zgeom n x).1 * (sampleMean Zgeom n x).2 ≤ 0 := by
      apply sub_nonpos.mpr
      simp only [sampleMean, div_mul_div_comm]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * (n : ℝ))]
      calc
        2 * ((n : ℝ) * (n : ℝ)) ≤ (x i : ℝ) ^ 2 * 1 := by
          nlinarith [pow_le_pow_left₀ (by positivity) hreal.le 2]
        _ ≤ _ := mul_le_mul hx hy zero_le_one (le_trans (sq_nonneg _) hx)
    simp only [ggeom, Real.smoothTransition.zero_of_nonpos hcut, mul_zero]
    positivity
  · push Not at hex
    have hx1 : (sampleMean Zgeom n x).1 ≤ (2 * (n : ℝ)) ^ 2 := by
      simp only [sampleMean, Zgeom, Zgeom0]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      calc
        ∑ i ∈ Finset.range n, (x i : ℝ) ^ 2
            ≤ ∑ _i ∈ Finset.range n, (2 * (n : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : (x i : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hex i hi
          exact pow_le_pow_left₀ (by positivity) hle 2
        _ = (2 * (n : ℝ)) ^ 2 * (n : ℝ) := by simp [Finset.sum_const, mul_comm]
    have hx0 : 0 ≤ (sampleMean Zgeom n x).1 := by
      simp only [sampleMean, Zgeom, Zgeom0]; positivity
    have hst : Real.smoothTransition (2 - (sampleMean Zgeom n x).1 * (sampleMean Zgeom n x).2) ≤ 1 :=
      Real.smoothTransition.le_one _
    calc
      ggeom (sampleMean Zgeom n x)
          ≤ (sampleMean Zgeom n x).1 * Real.exp (3 * (sampleMean Zgeom n x).1) * 1 := by
        unfold ggeom
        gcongr
      _ = (sampleMean Zgeom n x).1 * Real.exp (3 * (sampleMean Zgeom n x).1) := mul_one _
      _ ≤ (2 * (n : ℝ)) ^ 2 * Real.exp (3 * (2 * (n : ℝ)) ^ 2) := by
        gcongr

lemma ggeom_integral_ge (n : ℕ) (hn : 0 < n) :
    (n : ℝ) ≤ ∫ x, ggeom (sampleMean Zgeom n x) ∂geomProdMeasure := by
  let E : Set (ℕ → ℕ) := Set.pi (Finset.range n : Set ℕ) (fun i => if i = 0 then {n} else {0})
  have hEmeas : MeasurableSet E :=
    MeasurableSet.pi (Finset.countable_toSet _) fun i _ => by
      split_ifs <;> exact measurableSet_singleton _
  have hEm : geomProdMeasure E = ((4⁻¹ : ENNReal) ^ n) := by
    unfold geomProdMeasure
    dsimp only [E]
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ => geomMeasure)
      (mt := fun i _ => by split_ifs <;> exact measurableSet_singleton _)]
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
    rw [← Finset.mul_prod_erase _ _ h0]
    simp only [ite_true, geomMeasure_singleton, geomP]
    have hrest : ∏ i ∈ (Finset.range n).erase 0,
        geomMeasure (if i = 0 then {n} else {0}) = (2⁻¹ : ENNReal) ^ (n - 1) := by
      have hcongr : ∀ i ∈ (Finset.range n).erase 0,
          geomMeasure (if i = 0 then {n} else {0}) = (2⁻¹ : ENNReal) := by
        intro i hi
        have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [hne, geomMeasure_singleton, geomP]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem h0,
        Finset.card_range]
    rw [hrest]
    have hmul : (2⁻¹ : ENNReal) * (2⁻¹ : ENNReal) ^ n * (2⁻¹ : ENNReal) ^ (n - 1) =
        ((2⁻¹ : ENNReal) * (2⁻¹ : ENNReal)) ^ n := by
      rw [mul_pow, mul_right_comm, ← pow_succ', Nat.sub_add_cancel hn]
    rw [hmul]
    congr 1
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have honE : ∀ x ∈ E, (n : ℝ) * (4 : ℝ) ^ n ≤ ggeom (sampleMean Zgeom n x) := by
    intro x hx
    have hx0 : x 0 = n := by
      have := hx 0 (Finset.mem_range.mpr hn)
      simpa using this
    have hxi : ∀ i ∈ Finset.range n, i ≠ 0 → x i = 0 := by
      intro i hi hne
      have := hx i hi
      simpa [hne] using this
    have hsm : sampleMean Zgeom n x = ((n : ℝ), 1 / (n : ℝ)) := by
      have h0in : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      ext
      · simp only [sampleMean]
        rw [← Finset.add_sum_erase _ _ h0in]
        have hrest : ∑ i ∈ (Finset.range n).erase 0, (Zgeom i x).1 = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simp [Zgeom, Zgeom0, hxi i (Finset.mem_of_mem_erase hi) (Finset.mem_erase.mp hi).1]
        rw [hrest, add_zero]
        simp [Zgeom, Zgeom0, hx0, sq, hn']
      · simp only [sampleMean]
        rw [← Finset.add_sum_erase _ _ h0in]
        have hrest : ∑ i ∈ (Finset.range n).erase 0, (Zgeom i x).2 = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simp [Zgeom, Zgeom0, hxi i (Finset.mem_of_mem_erase hi) (Finset.mem_erase.mp hi).1]
        rw [hrest, add_zero]
        simp [Zgeom, Zgeom0, hx0, hn.ne']
    rw [hsm]
    have he : 2 - (n : ℝ) * (1 / (n : ℝ)) = 1 := by
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    simp only [ggeom, he, Real.smoothTransition.one, mul_one]
    rw [mul_comm (3 : ℝ), Real.exp_nat_mul]
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h4 n) (by positivity)
  have hg_meas : Measurable (fun x => ggeom (sampleMean Zgeom n x)) := by
    have hsm : Measurable (sampleMean Zgeom n) :=
      ((Finset.measurable_sum _ fun i _ =>
        (measurable_of_countable (fun k => (Zgeom0 k).1)).comp (measurable_pi_apply i)).div_const _).prodMk
      ((Finset.measurable_sum _ fun i _ =>
        (measurable_of_countable (fun k => (Zgeom0 k).2)).comp (measurable_pi_apply i)).div_const _)
    exact ((continuous_fst.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp
        (continuous_const.sub (continuous_fst.mul continuous_snd)))).measurable.comp hsm
  have hg_int : Integrable (fun x => ggeom (sampleMean Zgeom n x)) geomProdMeasure :=
    Integrable.of_bound hg_meas.aestronglyMeasurable
      (((2 * (n : ℝ)) ^ 2) * Real.exp (3 * (2 * (n : ℝ)) ^ 2))
      (Filter.Eventually.of_forall (ggeom_bounded_for_fixed_n n hn))
  have h1 : ∫ x in E, ((n : ℝ) * (4 : ℝ) ^ n) ∂geomProdMeasure ≤
      ∫ x in E, ggeom (sampleMean Zgeom n x) ∂geomProdMeasure :=
    setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn hEmeas honE
  have h2 : ∫ x in E, ggeom (sampleMean Zgeom n x) ∂geomProdMeasure ≤
      ∫ x, ggeom (sampleMean Zgeom n x) ∂geomProdMeasure :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall ggeom_nonneg)
  have h3 : ∫ x in E, ((n : ℝ) * (4 : ℝ) ^ n) ∂geomProdMeasure = (n : ℝ) := by
    rw [setIntegral_const, Measure.real_def, hEm, ENNReal.toReal_pow]
    have h14 : (4⁻¹ : ENNReal).toReal = 1 / 4 := by norm_num
    rw [h14, smul_eq_mul]
    have : (1 / 4 : ℝ) ^ n * ((n : ℝ) * (4 : ℝ) ^ n) = (n : ℝ) * ((1 / 4 : ℝ) * 4) ^ n := by
      rw [mul_pow]; ring
    rw [this]
    norm_num
  linarith

theorem part3 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : ℕ → Ω → ℝ × ℝ) (g : ℝ × ℝ → ℝ),
      iIndepFun Z μ ∧
      (∀ i, IdentDistrib (Z i) (Z 0) μ μ) ∧
      ¬ IndepFun (fun x => (Z 0 x).1) (fun x => (Z 0 x).2) μ ∧
      (∀ r : ℕ, Integrable (fun x => ‖Z 0 x‖ ^ r) μ) ∧
      ContDiff ℝ ∞ g ∧
      (∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
        Integrable (fun x => |g (sampleMean Z n x)| ^ r) μ) ∧
      Tendsto (fun n : ℕ =>
        |(∫ x, g (sampleMean Z n x) ∂μ) - secondOrderApprox μ (Z 0) g n|)
        atTop atTop := by
  refine ⟨ℕ → ℕ, inferInstance, geomProdMeasure, inferInstance, Zgeom, ggeom,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => geomMeasure)
      (X := fun _ k => Zgeom0 k) (fun _ => measurable_of_countable _)
  · intro i
    exact ({ aemeasurable_fst := (measurable_pi_apply i).aemeasurable
             aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
             map_eq := by
               unfold geomProdMeasure
               rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => geomMeasure) i).map_eq,
                 (measurePreserving_eval_infinitePi (fun _ : ℕ => geomMeasure) 0).map_eq] } :
      IdentDistrib (fun x : ℕ → ℕ => x i) (fun x : ℕ → ℕ => x 0)
        geomProdMeasure geomProdMeasure).comp (measurable_of_countable Zgeom0)
  · intro hind
    have hset := indepFun_iff_measure_inter_preimage_eq_mul.mp hind
      ({(0 : ℝ)} : Set ℝ) ({(0 : ℝ)} : Set ℝ)
      (measurableSet_singleton 0) (measurableSet_singleton 0)
    have hpre1 : (fun x : ℕ → ℕ => (Zgeom 0 x).1) ⁻¹' {0} =
        (fun x : ℕ → ℕ => x 0) ⁻¹' ({0} : Set ℕ) := by
      ext x
      simp [Zgeom, Zgeom0]
    have hpre2 : (fun x : ℕ → ℕ => (Zgeom 0 x).2) ⁻¹' {0} =
        (fun x : ℕ → ℕ => x 0) ⁻¹' ({0} : Set ℕ) := by
      ext x
      by_cases h : x 0 = 0 <;> simp [Zgeom, Zgeom0, h]
    rw [hpre1, hpre2, Set.inter_self] at hset
    have hmeas : geomProdMeasure ((fun x : ℕ → ℕ => x 0) ⁻¹' ({0} : Set ℕ)) = (2⁻¹ : ENNReal) := by
      unfold geomProdMeasure
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => geomMeasure) 0).measure_preimage
        (measurableSet_singleton 0).nullMeasurableSet, geomMeasure_singleton]
      simp [geomP]
    rw [hmeas] at hset
    have hne : (2⁻¹ : ENNReal) ≠ (2⁻¹ : ENNReal) * (2⁻¹ : ENNReal) := by
      intro heq
      have := congrArg ENNReal.toReal heq
      norm_num at this
    exact hne hset
  · intro r
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => geomMeasure) 0
    have h1 : Integrable (fun k : ℕ => ‖Zgeom0 k‖ ^ r) geomMeasure := by
      refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun k => pow_nonneg (norm_nonneg _) r))]
      have hsum : geomMeasure = Measure.sum (fun k : ℕ => geomP k • Measure.dirac k) := by
        rw [← Measure.sum_smul_dirac geomMeasure]
        congr 1; funext k; rw [geomMeasure_singleton]
      rw [hsum, lintegral_sum_measure]
      simp_rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _)]
      have hsummable : Summable (fun k : ℕ => ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * (k : ℝ) ^ (2 * r)) := by
        have h := summable_pow_mul_geometric_of_norm_lt_one (2 * r)
          (by norm_num : ‖(1 : ℝ) / 2‖ < 1)
        refine (h.mul_left (1 / 2)).congr fun k => ?_
        ring
      have hle : ∑' k : ℕ, geomP k * ENNReal.ofReal (‖Zgeom0 k‖ ^ r) ≤
          ENNReal.ofReal (1 + ∑' k : ℕ, ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * (k : ℝ) ^ (2 * r)) := by
        have hterm : ∀ k : ℕ, geomP k * ENNReal.ofReal (‖Zgeom0 k‖ ^ r) ≤
            ENNReal.ofReal ((if k = 0 then (1 : ℝ) else 0) +
              ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * (k : ℝ) ^ (2 * r)) := by
          intro k
          have hgp : geomP k = ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
            have hhalf : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
            simp only [geomP]
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ← hhalf]
          rw [hgp, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          by_cases hk : k = 0
          · subst hk
            simp only [Zgeom0, ite_true, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0),
              Prod.norm_def, norm_zero, max_self]
            by_cases hr : r = 0
            · subst hr; norm_num
            · rw [zero_pow hr, mul_zero]; positivity
          · simp only [hk, ite_false, zero_add]
            have hnorm : ‖Zgeom0 k‖ = (k : ℝ) ^ 2 := by
              simp only [Zgeom0, hk, ite_false, Prod.norm_def, Real.norm_eq_abs, abs_one,
                abs_of_nonneg (sq_nonneg (k : ℝ))]
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
              exact max_eq_left (by nlinarith)
            rw [hnorm, ← pow_mul]
        calc
          ∑' k : ℕ, geomP k * ENNReal.ofReal (‖Zgeom0 k‖ ^ r)
              ≤ ∑' k : ℕ, ENNReal.ofReal ((if k = 0 then (1 : ℝ) else 0) +
                  ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * (k : ℝ) ^ (2 * r)) :=
            ENNReal.tsum_le_tsum hterm
          _ = ENNReal.ofReal (∑' k : ℕ, ((if k = 0 then (1 : ℝ) else 0) +
                ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * (k : ℝ) ^ (2 * r))) := by
            rw [ENNReal.ofReal_tsum_of_nonneg]
            · intro k; split_ifs <;> positivity
            · exact (hasSum_ite_eq 0 (1 : ℝ)).summable.add hsummable
          _ = ENNReal.ofReal (1 + ∑' k : ℕ, ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * (k : ℝ) ^ (2 * r)) := by
            rw [Summable.tsum_add (hasSum_ite_eq 0 (1 : ℝ)).summable hsummable, tsum_ite_eq]
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    exact hmp.integrable_comp_of_integrable h1
  · unfold ggeom
    apply ContDiff.mul
    · fun_prop
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · intro n hn r _
    have hg_meas : Measurable (fun x => ggeom (sampleMean Zgeom n x)) := by
      have hsm : Measurable (sampleMean Zgeom n) :=
        ((Finset.measurable_sum _ fun i _ =>
          (measurable_of_countable (fun k => (Zgeom0 k).1)).comp (measurable_pi_apply i)).div_const _).prodMk
        ((Finset.measurable_sum _ fun i _ =>
          (measurable_of_countable (fun k => (Zgeom0 k).2)).comp (measurable_pi_apply i)).div_const _)
      exact ((continuous_fst.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp
          (continuous_const.sub (continuous_fst.mul continuous_snd)))).measurable.comp hsm
    let B := ((2 * (n : ℝ)) ^ 2) * Real.exp (3 * (2 * (n : ℝ)) ^ 2)
    refine Integrable.of_bound ((hg_meas.abs.pow_const r).aestronglyMeasurable) (B ^ r)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ggeom_bounded_for_fixed_n n hn x) r
  · let m := meanVec geomProdMeasure (Zgeom 0)
    let H := ∫ x, fderiv ℝ (fderiv ℝ ggeom) m (Zgeom 0 x - m) (Zgeom 0 x - m) ∂geomProdMeasure
    have hlow : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) - (|ggeom m| + |H|) ≤
          |(∫ x, ggeom (sampleMean Zgeom n x) ∂geomProdMeasure) -
            secondOrderApprox geomProdMeasure (Zgeom 0) ggeom n| := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hge := ggeom_integral_ge n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hHle : |H / (2 * (n : ℝ))| ≤ |H| := by
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
        exact div_le_self (abs_nonneg H) (by linarith)
      have happrox_le : secondOrderApprox geomProdMeasure (Zgeom 0) ggeom n ≤ |ggeom m| + |H| := by
        unfold secondOrderApprox
        dsimp only [m, H]
        linarith [le_abs_self (ggeom m), le_abs_self (H / (2 * (n : ℝ)))]
      exact le_trans (by linarith) (le_abs_self _)
    have htend : Tendsto (fun n : ℕ => (n : ℝ) - (|ggeom m| + |H|)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono' atTop hlow htend

end GrowthCounterexample

end OMA.P_mo_89047_c3

theorem OMA.solution : type_of% @OMA.S_mo_89047_c3.main :=
  ⟨fun {_} _ μ _ Z g d q C hq hd hind hid h2q hg hgrow =>
      OMA.P_mo_89047_c3.part1 μ Z g d q C hq hd hind hid h2q hg hgrow,
   OMA.P_mo_89047_c3.part2,
   OMA.P_mo_89047_c3.part3⟩
