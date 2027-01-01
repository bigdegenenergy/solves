import OMAStatements.S_mo_496987_c2

open OMA.S_mo_496987_c2
open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

private theorem quadratic_hess (n : ℕ) (r : ℝ) (x : Space n) (i j : Fin n) :
    hess (fun y : Space n => ⟪y, y⟫ - r ^ 2) x i j =
      if i = j then 2 else 0 := by
  let A : Space n →L[ℝ] Space n →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have hd (y : Space n) :
      HasFDerivAt (fun z : Space n => ⟪z, z⟫ - r ^ 2) (A y) y := by
    let I := ContinuousLinearMap.id ℝ (Space n)
    have hI : HasFDerivAt (id : Space n → Space n) I y := hasFDerivAt_id y
    have h := (hI.inner ℝ hI).sub_const (r ^ 2)
    have hA : (fderivInnerCLM ℝ (y, y)).comp (I.prod I) = A y := by
      apply ContinuousLinearMap.ext
      intro z
      change ⟪y, z⟫ + ⟪z, y⟫ = (2 : ℝ) * ⟪y, z⟫
      rw [real_inner_comm z y, two_mul]
    exact hA ▸ h
  have he : fderiv ℝ (fun y : Space n => ⟪y, y⟫ - r ^ 2) = A :=
    funext fun y => (hd y).fderiv
  rw [hess, he, A.hasFDerivAt.fderiv]
  change (2 : ℝ) * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = _
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases hij : i = j <;> simp [hij]

theorem OMA.solution : type_of% @OMA.S_mo_496987_c2.main := by
  intro n hn p hp K δ hK hδ
  let r : ℝ := min (δ / 4) (min (1 / 4) (1 / (4 * K * n)))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : 0 < K * n := mul_pos hK hn'
  have hr : 0 < r := by dsimp [r]; positivity
  have hδr : r ≤ δ / 4 := min_le_left _ _
  have h1r : r ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hKr : r ≤ 1 / (4 * K * n) := (min_le_right _ _).trans (min_le_right _ _)
  let d := diam (ball (0 : Space n) r)
  have hd : d ≤ 2 * r := diam_ball hr.le
  have hd0 : 0 ≤ d := diam_nonneg
  have hd1 : d ≤ 1 := by linarith
  have hdp : d ^ n ≤ d := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [pow_succ]
    exact mul_le_of_le_one_left hd0 (pow_le_one₀ hd0 hd1)
  have hc : K * d ^ n * (2 * n) ≤ 1 := by
    have hb := (le_div_iff₀ (show 0 < 4 * K * n by positivity)).mp hKr
    calc
      K * d ^ n * (2 * n) ≤ K * (2 * r) * (2 * n) := by gcongr; exact hdp.trans hd
      _ = r * (4 * K * n) := by ring
      _ ≤ 1 := hb
  let u : Space n → ℝ := fun y => ⟪y, y⟫ - r ^ 2
  refine ⟨r, hr, by change d < δ; linarith, u, ?_, ?_, ?_⟩
  · exact ((contDiff_id : ContDiff ℝ ∞ (id : Space n → Space n)).inner ℝ contDiff_id).sub contDiff_const
  · intro x hx
    have hx' : ‖x‖ = r := by simpa [mem_sphere, dist_eq_norm] using hx
    simp [u, real_inner_self_eq_norm_sq, hx']
  · change K * d ^ n * _ < _
    have hl : lap u = fun _ => (2 * n : ℝ) := by
      funext x
      unfold lap u
      simp_rw [quadratic_hess]
      simp [mul_comm]
    have hs : hessSize u = fun _ => Real.sqrt (4 * n) := by
      funext x
      unfold hessSize u
      congr 1
      have hrow (i : Fin n) : (∑ j : Fin n, (if i = j then (2 : ℝ) else 0) ^ 2) = 4 := by
        norm_num [apply_ite (fun a : ℝ => a ^ 2)]
      simp_rw [quadratic_hess, hrow]
      simp [mul_comm]
    let μ := volume.restrict (ball (0 : Space n) r)
    haveI : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simpa [μ, Measure.restrict_apply_univ] using
        (isBounded_ball.measure_lt_top (μ := volume) : volume (ball (0 : Space n) r) < ⊤)
    haveI : NeZero μ := by
      refine ⟨fun h => ?_⟩
      have hz : μ Set.univ = 0 := by rw [h]; simp
      have hb : 0 < volume (ball (0 : Space n) r) :=
        isOpen_ball.measure_pos volume (nonempty_ball.mpr hr)
      exact hb.ne' (by simpa [μ, Measure.restrict_apply_univ] using hz)
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr (by linarith : 0 < p)]
    rw [hl, hs, lpNorm_const hp0 (NeZero.ne μ), lpNorm_const hp0 (NeZero.ne μ)]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ)),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hgt : 1 < Real.sqrt (4 * (n : ℝ)) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
      nlinarith
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (hc.trans_lt hgt) (Real.rpow_pos_of_pos (measureReal_univ_pos (μ := μ)) _)
