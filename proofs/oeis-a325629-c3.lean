import OMAStatements.S_oeis_a325629_c3

/-!
Proof of `OMA.S_oeis_a325629_c3.main`.

Let `ψ(u) = deriv (log ∘ Gamma) u` be the digamma function on `(0, ∞)`.
1. Log-convexity of `Gamma` (`Real.convexOn_log_Gamma`) implies `ψ` is monotone on `(0, ∞)`.
   Combining this with `ψ(u + 1) = ψ(u) + 1 / u` upgrades monotonicity to strict monotonicity
   and yields the coarse bounds `log (u - 1) ≤ ψ(u) ≤ log u`.
2. Telescoping `ψ(w + 1/2) - log w - 1 / (24 * w^2)` and
   `ψ(w + 1/2) - log w - 1 / (24 * (w^2 + 1/2))` under `w ↦ w + 1` gives the sharp two-sided
   bound `log w + 1 / (24 * (w^2 + 1/2)) < ψ(w + 1/2) < log w + 1 / (24 * w^2)` for all `w > 0`.
3. Applying these bounds to `deriv (log ∘ f) x = (log (32400 / π) - ψ((x + 1) / 2)) / 2`
   traps a root `x₀` via Darboux's theorem within `10⁻¹¹` of `64800 / π - π / 388800`.
   Strict monotonicity of `ψ` then yields strict unimodality of `f` on `(0, ∞)` with unique
   global maximizer `x₀`, and comparing `f 20626` with `f 20627` via the same digamma lower
   bound recovers the integer-sequence maximum at `n = 20626`.
-/

namespace OMA.P_oeis_a325629_c3

open Real Set
open OMA.S_oeis_a325629_c3

/-- The digamma function `ψ(u) = d/du log Γ(u)`. -/
noncomputable def ψ (u : ℝ) : ℝ :=
  deriv (fun t => log (Gamma t)) u

lemma differentiableAt_log_Gamma {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ (fun t => log (Gamma t)) u := by
  have hΓ : DifferentiableAt ℝ Gamma u :=
    differentiableAt_Gamma (fun m hm => by linarith [Nat.cast_nonneg (α := ℝ) m])
  exact hΓ.log (Gamma_pos_of_pos hu).ne'

lemma monotoneOn_ψ : MonotoneOn ψ (Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv (fun _ hu => differentiableAt_log_Gamma hu)

lemma ψ_add_one {u : ℝ} (hu : 0 < u) : ψ (u + 1) = ψ u + 1 / u := by
  have h1 : HasDerivAt (fun t => log (Gamma t)) (ψ (u + 1)) (u + 1) :=
    (differentiableAt_log_Gamma (by linarith)).hasDerivAt
  have h2 : HasDerivAt (fun t => t + 1) 1 u := (hasDerivAt_id u).add_const 1
  have hcomp : HasDerivAt (fun t => log (Gamma (t + 1))) (ψ (u + 1)) u := by
    have hc := h1.comp u h2
    rw [mul_one] at hc
    exact hc
  have h3 : HasDerivAt (fun t => log t + log (Gamma t)) (u⁻¹ + ψ u) u :=
    (hasDerivAt_log hu.ne').add (differentiableAt_log_Gamma hu).hasDerivAt
  have heq : (fun t => log (Gamma (t + 1))) =ᶠ[nhds u] (fun t => log t + log (Gamma t)) := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    rw [Gamma_add_one ht.ne', log_mul ht.ne' (Gamma_pos_of_pos ht).ne']
  have h4 : HasDerivAt (fun t => log t + log (Gamma t)) (ψ (u + 1)) u :=
    hcomp.congr_of_eventuallyEq heq.symm
  have huniq := h4.unique h3
  rw [one_div]
  linarith

lemma strictMonoOn_ψ : StrictMonoOn ψ (Ioi 0) := by
  intro u hu v hv huv
  have hu' : 0 < u := mem_Ioi.mp hu
  have hv' : 0 < v := mem_Ioi.mp hv
  have hle : ψ (u + 1) ≤ ψ (v + 1) :=
    monotoneOn_ψ (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith)
  rw [ψ_add_one hu', ψ_add_one hv'] at hle
  have hinv : 1 / v < 1 / u := one_div_lt_one_div_of_lt hu' huv
  linarith

lemma ψ_le_log {u : ℝ} (hu : 0 < u) : ψ u ≤ log u := by
  have hcont : ContinuousOn (fun t => log (Gamma t)) (Icc u (u + 1)) :=
    fun t ht => (differentiableAt_log_Gamma (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t => log (Gamma t)) (Ioo u (u + 1)) :=
    fun t ht => (differentiableAt_log_Gamma (by linarith [ht.1])).differentiableWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (fun t => log (Gamma t)) (by linarith : u < u + 1) hcont hdiff
  have hslope : (log (Gamma (u + 1)) - log (Gamma u)) / (u + 1 - u) = log u := by
    rw [Gamma_add_one hu.ne', log_mul hu.ne' (Gamma_pos_of_pos hu).ne']
    ring
  have hle : ψ u ≤ ψ c := monotoneOn_ψ (mem_Ioi.mpr hu) (mem_Ioi.mpr (by linarith [hc.1])) hc.1.le
  change ψ c = _ at hce
  linarith

lemma log_sub_one_le_ψ {u : ℝ} (hu : 1 < u) : log (u - 1) ≤ ψ u := by
  have hu1 : 0 < u - 1 := by linarith
  have hcont : ContinuousOn (fun t => log (Gamma t)) (Icc (u - 1) u) :=
    fun t ht => (differentiableAt_log_Gamma (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t => log (Gamma t)) (Ioo (u - 1) u) :=
    fun t ht => (differentiableAt_log_Gamma (by linarith [ht.1])).differentiableWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (fun t => log (Gamma t)) (by linarith : u - 1 < u) hcont hdiff
  have hslope : (log (Gamma u) - log (Gamma (u - 1))) / (u - (u - 1)) = log (u - 1) := by
    have hgu : Gamma u = (u - 1) * Gamma (u - 1) := by
      have := Gamma_add_one hu1.ne'
      rwa [sub_add_cancel] at this
    rw [hgu, log_mul hu1.ne' (Gamma_pos_of_pos hu1).ne']
    ring
  have hle : ψ c ≤ ψ u := monotoneOn_ψ (mem_Ioi.mpr (by linarith [hc.1])) (mem_Ioi.mpr (by linarith)) hc.2.le
  change ψ c = _ at hce
  linarith

lemma log_ratio_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    log ((1 + t) / (1 - t)) - 2 * t < 2 * t ^ 3 / (3 * (1 - t ^ 2) ^ 2) := by
  let h : ℝ → ℝ := fun x =>
    2 * x ^ 3 / (3 * (1 - x ^ 2) ^ 2) - (log (1 + x) - log (1 - x) - 2 * x)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) t,
      HasDerivAt h (2 * x ^ 4 * (7 - 3 * x ^ 2) / (3 * (1 - x ^ 2) ^ 3)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := lt_trans hx.2 ht1
    have h1p : (1 : ℝ) + x ≠ 0 := by linarith
    have h1m : (1 : ℝ) - x ≠ 0 := by linarith
    have hsq : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
    have hnum : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (6 * x ^ 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (2 * ((3 : ℕ) * x ^ (3 - 1))) x :=
        (hasDerivAt_pow 3 x).const_mul (2 : ℝ)
      rwa [show (2 : ℝ) * ((3 : ℕ) * x ^ (3 - 1)) = 6 * x ^ 2 by norm_num; ring] at h1
    have hden : HasDerivAt (fun y : ℝ => 3 * (1 - y ^ 2) ^ 2) (-12 * x * (1 - x ^ 2)) x := by
      have hsub1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-((2 : ℕ) * x ^ (2 - 1))) x :=
        ((hasDerivAt_pow 2 x).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => sub_eq_add_neg 1 (y ^ 2))
      have hsub : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
        rwa [show -((2 : ℕ) * x ^ (2 - 1)) = -2 * x by norm_num] at hsub1
      have hpow : HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ 2)
          ((2 : ℕ) * (1 - x ^ 2) ^ (2 - 1) * (-2 * x)) x :=
        hsub.pow 2
      have hmul : HasDerivAt (fun y : ℝ => 3 * (1 - y ^ 2) ^ 2)
          (3 * ((2 : ℕ) * (1 - x ^ 2) ^ (2 - 1) * (-2 * x))) x :=
        hpow.const_mul (3 : ℝ)
      rwa [show (3 : ℝ) * ((2 : ℕ) * (1 - x ^ 2) ^ (2 - 1) * (-2 * x)) =
          -12 * x * (1 - x ^ 2) by norm_num; ring] at hmul
    have hrat : HasDerivAt (fun y : ℝ => 2 * y ^ 3 / (3 * (1 - y ^ 2) ^ 2))
        ((6 * x ^ 2 * (3 * (1 - x ^ 2) ^ 2) - 2 * x ^ 3 * (-12 * x * (1 - x ^ 2))) /
          (3 * (1 - x ^ 2) ^ 2) ^ 2) x :=
      hnum.div hden (by positivity)
    have hlog1 : HasDerivAt (fun y : ℝ => log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add (1 : ℝ)).log h1p
    have h1m_f : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_id x).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => sub_eq_add_neg 1 y)
    have hlog2 : HasDerivAt (fun y : ℝ => log (1 - y)) (-1 / (1 - x)) x :=
      h1m_f.log h1m
    have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x :=
        (hasDerivAt_id x).const_mul (2 : ℝ)
      rwa [mul_one] at h1
    have htot : HasDerivAt h
        ((6 * x ^ 2 * (3 * (1 - x ^ 2) ^ 2) - 2 * x ^ 3 * (-12 * x * (1 - x ^ 2))) /
          (3 * (1 - x ^ 2) ^ 2) ^ 2 - (1 / (1 + x) - -1 / (1 - x) - 2)) x :=
      hrat.sub ((hlog1.sub hlog2).sub hlin)
    have hval : (6 * x ^ 2 * (3 * (1 - x ^ 2) ^ 2) - 2 * x ^ 3 * (-12 * x * (1 - x ^ 2))) /
          (3 * (1 - x ^ 2) ^ 2) ^ 2 - (1 / (1 + x) - -1 / (1 - x) - 2) =
        2 * x ^ 4 * (7 - 3 * x ^ 2) / (3 * (1 - x ^ 2) ^ 3) := by
      field_simp [h1p, h1m, hsq]
      ring
    rwa [hval] at htot
  have hcont : ContinuousOn h (Icc 0 t) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1p : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have h1m : (1 : ℝ) - x ≠ 0 := by linarith
    have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
    have hden : (3 : ℝ) * (1 - x ^ 2) ^ 2 ≠ 0 := by positivity
    have hc1 : ContinuousAt (fun y : ℝ => 2 * y ^ 3 / (3 * (1 - y ^ 2) ^ 2)) x :=
      ((continuous_const.mul (continuous_pow 3)).continuousAt).div
        ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).pow 2)).continuousAt) hden
    have hc2 : ContinuousAt (fun y : ℝ => log (1 + y) - log (1 - y) - 2 * y) x :=
      (((continuous_const.add continuous_id).continuousAt.log h1p).sub
        ((continuous_const.sub continuous_id).continuousAt.log h1m)).sub
        ((continuous_const.mul continuous_id).continuousAt)
    exact (hc1.sub hc2).continuousWithinAt
  have hmono : StrictMonoOn h (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx).deriv]
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := lt_trans hx.2 ht1
    have hpos1 : 0 < 7 - 3 * x ^ 2 := by nlinarith
    have hpos2 : 0 < 1 - x ^ 2 := by nlinarith
    positivity
  have h0lt : h 0 < h t := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at h0lt
  have hlogeq : log ((1 + t) / (1 - t)) = log (1 + t) - log (1 - t) :=
    log_div (by linarith) (by linarith)
  dsimp only [h] at h0lt
  linarith

lemma log_ratio_gt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t ^ 3 / (3 * (1 + 2 * t ^ 2 + 9 * t ^ 4)) < log ((1 + t) / (1 - t)) - 2 * t := by
  let k : ℝ → ℝ := fun x =>
    (log (1 + x) - log (1 - x) - 2 * x) - 2 * x ^ 3 / (3 * (1 + 2 * x ^ 2 + 9 * x ^ 4))
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) t,
      HasDerivAt k
        (2 * x ^ 4 * (13 + 77 * x ^ 2 + 99 * x ^ 4 + 243 * x ^ 6) /
          (3 * (1 - x ^ 2) * (1 + 2 * x ^ 2 + 9 * x ^ 4) ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := lt_trans hx.2 ht1
    have h1p : (1 : ℝ) + x ≠ 0 := by linarith
    have h1m : (1 : ℝ) - x ≠ 0 := by linarith
    have hsq : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
    have hqpos : 0 < 1 + 2 * x ^ 2 + 9 * x ^ 4 := by positivity
    have hnum : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (6 * x ^ 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (2 * ((3 : ℕ) * x ^ (3 - 1))) x :=
        (hasDerivAt_pow 3 x).const_mul (2 : ℝ)
      rwa [show (2 : ℝ) * ((3 : ℕ) * x ^ (3 - 1)) = 6 * x ^ 2 by norm_num; ring] at h1
    have hden : HasDerivAt (fun y : ℝ => 3 * (1 + 2 * y ^ 2 + 9 * y ^ 4))
        (12 * x + 108 * x ^ 3) x := by
      have h2 := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
      have h4 := (hasDerivAt_pow 4 x).const_mul (9 : ℝ)
      have hsum : HasDerivAt (fun y : ℝ => 1 + 2 * y ^ 2 + 9 * y ^ 4)
          (2 * ((2 : ℕ) * x ^ (2 - 1)) + 9 * ((4 : ℕ) * x ^ (4 - 1))) x :=
        (h2.const_add (1 : ℝ)).add h4
      have hmul : HasDerivAt (fun y : ℝ => 3 * (1 + 2 * y ^ 2 + 9 * y ^ 4))
          (3 * (2 * ((2 : ℕ) * x ^ (2 - 1)) + 9 * ((4 : ℕ) * x ^ (4 - 1)))) x :=
        hsum.const_mul (3 : ℝ)
      rwa [show (3 : ℝ) * (2 * ((2 : ℕ) * x ^ (2 - 1)) + 9 * ((4 : ℕ) * x ^ (4 - 1))) =
          12 * x + 108 * x ^ 3 by norm_num; ring] at hmul
    have hrat : HasDerivAt (fun y : ℝ => 2 * y ^ 3 / (3 * (1 + 2 * y ^ 2 + 9 * y ^ 4)))
        ((6 * x ^ 2 * (3 * (1 + 2 * x ^ 2 + 9 * x ^ 4)) - 2 * x ^ 3 * (12 * x + 108 * x ^ 3)) /
          (3 * (1 + 2 * x ^ 2 + 9 * x ^ 4)) ^ 2) x :=
      hnum.div hden (by positivity)
    have hlog1 : HasDerivAt (fun y : ℝ => log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add (1 : ℝ)).log h1p
    have h1m_f : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_id x).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => sub_eq_add_neg 1 y)
    have hlog2 : HasDerivAt (fun y : ℝ => log (1 - y)) (-1 / (1 - x)) x :=
      h1m_f.log h1m
    have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x :=
        (hasDerivAt_id x).const_mul (2 : ℝ)
      rwa [mul_one] at h1
    have htot : HasDerivAt k
        ((1 / (1 + x) - -1 / (1 - x) - 2) -
          (6 * x ^ 2 * (3 * (1 + 2 * x ^ 2 + 9 * x ^ 4)) - 2 * x ^ 3 * (12 * x + 108 * x ^ 3)) /
            (3 * (1 + 2 * x ^ 2 + 9 * x ^ 4)) ^ 2) x :=
      ((hlog1.sub hlog2).sub hlin).sub hrat
    have hval : (1 / (1 + x) - -1 / (1 - x) - 2) -
          (6 * x ^ 2 * (3 * (1 + 2 * x ^ 2 + 9 * x ^ 4)) - 2 * x ^ 3 * (12 * x + 108 * x ^ 3)) /
            (3 * (1 + 2 * x ^ 2 + 9 * x ^ 4)) ^ 2 =
        2 * x ^ 4 * (13 + 77 * x ^ 2 + 99 * x ^ 4 + 243 * x ^ 6) /
          (3 * (1 - x ^ 2) * (1 + 2 * x ^ 2 + 9 * x ^ 4) ^ 2) := by
      field_simp [h1p, h1m, hsq, hqpos.ne']
      ring
    rwa [hval] at htot
  have hcont : ContinuousOn k (Icc 0 t) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1p : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have h1m : (1 : ℝ) - x ≠ 0 := by linarith
    have hden : (3 : ℝ) * (1 + 2 * x ^ 2 + 9 * x ^ 4) ≠ 0 := by positivity
    have hc1 : ContinuousAt (fun y : ℝ => log (1 + y) - log (1 - y) - 2 * y) x :=
      (((continuous_const.add continuous_id).continuousAt.log h1p).sub
        ((continuous_const.sub continuous_id).continuousAt.log h1m)).sub
        ((continuous_const.mul continuous_id).continuousAt)
    have hc2 : ContinuousAt (fun y : ℝ => 2 * y ^ 3 / (3 * (1 + 2 * y ^ 2 + 9 * y ^ 4))) x :=
      ((continuous_const.mul (continuous_pow 3)).continuousAt).div
        ((continuous_const.mul ((continuous_const.add (continuous_const.mul (continuous_pow 2))).add
          (continuous_const.mul (continuous_pow 4)))).continuousAt) hden
    exact (hc1.sub hc2).continuousWithinAt
  have hmono : StrictMonoOn k (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx).deriv]
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := lt_trans hx.2 ht1
    have hpos1 : 0 < 1 - x ^ 2 := by nlinarith
    positivity
  have h0lt : k 0 < k t := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  have h0 : k 0 = 0 := by simp [k]
  rw [h0] at h0lt
  have hlogeq : log ((1 + t) / (1 - t)) = log (1 + t) - log (1 - t) :=
    log_div (by linarith) (by linarith)
  dsimp only [k] at h0lt
  linarith

lemma ψ_half_lt {w : ℝ} (hw : 0 < w) : ψ (w + 1 / 2) < log w + 1 / (24 * w ^ 2) := by
  let η : ℝ → ℝ := fun y => ψ (y + 1 / 2) - log y - 1 / (24 * y ^ 2)
  have hstep : ∀ {y : ℝ}, 0 < y → η y < η (y + 1) := by
    intro y hy
    have hψ : ψ (y + 1 + 1 / 2) = ψ (y + 1 / 2) + 1 / (y + 1 / 2) := by
      rw [show y + 1 + 1 / 2 = (y + 1 / 2) + 1 by ring]
      exact ψ_add_one (by linarith)
    set t : ℝ := 1 / (2 * y + 1)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hrat_arg : (y + 1) / y = (1 + t) / (1 - t) := by
      dsimp only [t]
      field_simp [hy.ne', (show (2 * y + 1 : ℝ) ≠ 0 by linarith)]
      ring
    have hinv_eq : 1 / (y + 1 / 2) = 2 * t := by
      dsimp only [t]
      field_simp [(show (2 * y + 1 : ℝ) ≠ 0 by linarith)]
    have hdiff_eq : 1 / (24 * y ^ 2) - 1 / (24 * (y + 1) ^ 2) =
        2 * t ^ 3 / (3 * (1 - t ^ 2) ^ 2) := by
      have h1mt2 : 1 - t ^ 2 = 4 * y * (y + 1) / (2 * y + 1) ^ 2 := by
        dsimp only [t]
        field_simp [(show (2 * y + 1 : ℝ) ≠ 0 by linarith)]
        ring
      rw [h1mt2]
      dsimp only [t]
      field_simp [hy.ne', (show (y + 1 : ℝ) ≠ 0 by linarith), (show (2 * y + 1 : ℝ) ≠ 0 by linarith)]
      ring
    have hineq := log_ratio_lt ht0 ht1
    rw [← hrat_arg, log_div (by linarith) hy.ne', ← hinv_eq, ← hdiff_eq] at hineq
    dsimp only [η]
    rw [hψ]
    linarith
  have hiter : ∀ (n : ℕ), η (w + 1) ≤ η (w + 1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (hstep (by linarith [Nat.cast_nonneg (α := ℝ) n])).le
  have hupper : ∀ {y : ℝ}, 0 < y → η y ≤ 1 / (2 * y) := by
    intro y hy
    have h1 : ψ (y + 1 / 2) ≤ log (y + 1 / 2) := ψ_le_log (by linarith)
    have h2 : log (y + 1 / 2) - log y = log ((y + 1 / 2) / y) := (log_div (by linarith) hy.ne').symm
    have h3 : log ((y + 1 / 2) / y) ≤ (y + 1 / 2) / y - 1 :=
      log_le_sub_one_of_pos (by positivity)
    have h4 : (y + 1 / 2) / y - 1 = 1 / (2 * y) := by field_simp [hy.ne']; ring
    have h5 : (0 : ℝ) ≤ 1 / (24 * y ^ 2) := by positivity
    dsimp only [η]
    linarith
  have hη : η w < 0 := by
    by_contra hge
    push Not at hge
    have hpos : 0 < η (w + 1) := lt_of_le_of_lt hge (hstep hw)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * η (w + 1)))
    have hypos : 0 < w + 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle1 : η (w + 1) ≤ 1 / (2 * (w + 1 + (n : ℝ))) := (hiter n).trans (hupper hypos)
    have hlt2 : 1 / (2 * (w + 1 + (n : ℝ))) < η (w + 1) := by
      rw [div_lt_iff₀ (by linarith)]
      have h1 : 1 / (2 * η (w + 1)) < w + 1 + (n : ℝ) := by linarith
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * η (w + 1))).mp h1
      linarith
    linarith
  dsimp only [η] at hη
  linarith

lemma ψ_half_gt {w : ℝ} (hw : 0 < w) : log w + 1 / (24 * (w ^ 2 + 1 / 2)) < ψ (w + 1 / 2) := by
  let ζ : ℝ → ℝ := fun y => ψ (y + 1 / 2) - log y - 1 / (24 * (y ^ 2 + 1 / 2))
  have hstep : ∀ {y : ℝ}, 0 < y → ζ (y + 1) < ζ y := by
    intro y hy
    have hψ : ψ (y + 1 + 1 / 2) = ψ (y + 1 / 2) + 1 / (y + 1 / 2) := by
      rw [show y + 1 + 1 / 2 = (y + 1 / 2) + 1 by ring]
      exact ψ_add_one (by linarith)
    set t : ℝ := 1 / (2 * y + 1)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hrat_arg : (y + 1) / y = (1 + t) / (1 - t) := by
      dsimp only [t]
      field_simp [hy.ne', (show (2 * y + 1 : ℝ) ≠ 0 by linarith)]
      ring
    have hinv_eq : 1 / (y + 1 / 2) = 2 * t := by
      dsimp only [t]
      field_simp [(show (2 * y + 1 : ℝ) ≠ 0 by linarith)]
    have hdiff_eq : 1 / (24 * (y ^ 2 + 1 / 2)) - 1 / (24 * ((y + 1) ^ 2 + 1 / 2)) =
        2 * t ^ 3 / (3 * (1 + 2 * t ^ 2 + 9 * t ^ 4)) := by
      dsimp only [t]
      have hd1 : y ^ 2 + 1 / 2 ≠ 0 := by positivity
      have hd2 : (y + 1) ^ 2 + 1 / 2 ≠ 0 := by positivity
      have hd3 : (2 * y + 1 : ℝ) ≠ 0 := by linarith
      field_simp [hd1, hd2, hd3]
      ring
    have hineq := log_ratio_gt ht0 ht1
    rw [← hrat_arg, log_div (by linarith) hy.ne', ← hinv_eq, ← hdiff_eq] at hineq
    dsimp only [ζ]
    rw [hψ]
    linarith
  have hiter : ∀ (n : ℕ), ζ (w + 1 + n) ≤ ζ (w + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (hstep (by linarith [Nat.cast_nonneg (α := ℝ) n])).le.trans ih
  have hlower : ∀ {y : ℝ}, 1 < y → -(1 / (2 * (y - 1 / 2)) + 1 / (24 * y ^ 2)) ≤ ζ y := by
    intro y hy
    have h1 : log (y - 1 / 2) ≤ ψ (y + 1 / 2) := by
      have := log_sub_one_le_ψ (show (1 : ℝ) < y + 1 / 2 by linarith)
      rwa [show y + 1 / 2 - 1 = y - 1 / 2 by ring] at this
    have h2 : log y - log (y - 1 / 2) = log (y / (y - 1 / 2)) :=
      (log_div (by linarith) (by linarith)).symm
    have h3 : log (y / (y - 1 / 2)) ≤ y / (y - 1 / 2) - 1 :=
      log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have h4 : y / (y - 1 / 2) - 1 = 1 / (2 * (y - 1 / 2)) := by
      have hd : y - 1 / 2 ≠ 0 := by linarith
      rw [div_sub_one hd, show y - (y - 1 / 2) = 1 / 2 by ring, div_div]
    have h5 : 1 / (24 * (y ^ 2 + 1 / 2)) ≤ 1 / (24 * y ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    dsimp only [ζ]
    linarith
  have hζ : 0 < ζ w := by
    by_contra hle
    push Not at hle
    have hneg : ζ (w + 1) < 0 := lt_of_lt_of_le (hstep hw) hle
    have hpos : 0 < -ζ (w + 1) := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (-ζ (w + 1)))
    set y : ℝ := w + 1 + (n : ℝ)
    have hy1 : 1 < y := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlow := hlower hy1
    have hle1 : -(1 / (2 * (y - 1 / 2)) + 1 / (24 * y ^ 2)) ≤ ζ (w + 1) :=
      hlow.trans (hiter n)
    have hsmall1 : 1 / (2 * (y - 1 / 2)) < (-ζ (w + 1)) / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      have h1 : 2 / (-ζ (w + 1)) < y - 1 / 2 := by linarith
      have h2 := (div_lt_iff₀ hpos).mp h1
      linarith
    have hsmall2 : 1 / (24 * y ^ 2) < (-ζ (w + 1)) / 2 := by
      have h2 : 1 / (24 * y ^ 2) ≤ 1 / (2 * (y - 1 / 2)) :=
        one_div_le_one_div_of_le (by linarith) (by nlinarith)
      linarith
    linarith
  dsimp only [ζ] at hζ
  linarith

lemma f_pos {x : ℝ} (hx : -1 < x) : 0 < f x := by
  unfold f
  have hΓ : 0 < Gamma ((x + 1) / 2) := Gamma_pos_of_pos (by linarith)
  have h1 : 0 < π ^ ((x + 1) / 2) := rpow_pos_of_pos pi_pos _
  have h2 : 0 < (180 / π) ^ x := rpow_pos_of_pos (by positivity) _
  positivity

lemma log_f_eq {x : ℝ} (hx : -1 < x) :
    log (f x) = log 2 + ((x + 1) / 2) * log π - log (Gamma ((x + 1) / 2)) + x * log (180 / π) := by
  unfold f
  have hΓ : 0 < Gamma ((x + 1) / 2) := Gamma_pos_of_pos (by linarith)
  have h1 : 0 < π ^ ((x + 1) / 2) := rpow_pos_of_pos pi_pos _
  have h2 : 0 < (180 / π) ^ x := rpow_pos_of_pos (by positivity) _
  rw [log_mul (by positivity) h2.ne', log_div (by positivity) hΓ.ne',
    log_mul (by norm_num) h1.ne', log_rpow pi_pos, log_rpow (by positivity)]

lemma log_const_identity : (1 / 2 : ℝ) * log π + log (180 / π) = log (32400 / π) / 2 := by
  have h1 : log (180 / π) = log 180 - log π := log_div (by norm_num) pi_pos.ne'
  have h2 : log (32400 / π) = log 32400 - log π := log_div (by norm_num) pi_pos.ne'
  have h3 : log 32400 = 2 * log 180 := by
    rw [show (32400 : ℝ) = 180 ^ (2 : ℕ) by norm_num, log_pow]
    norm_num
  linarith

lemma hasDerivAt_log_f {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t => log (f t)) ((log (32400 / π) - ψ ((x + 1) / 2)) / 2) x := by
  have hlin : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) x :=
    ((hasDerivAt_id x).add_const (1 : ℝ)).div_const (2 : ℝ)
  have hΓ : HasDerivAt (fun t : ℝ => log (Gamma ((t + 1) / 2))) (ψ ((x + 1) / 2) * (1 / 2)) x :=
    (differentiableAt_log_Gamma (by linarith)).hasDerivAt.comp x hlin
  have hterm1 : HasDerivAt (fun t : ℝ => log 2 + ((t + 1) / 2) * log π) ((1 / 2) * log π) x :=
    (hlin.mul_const (log π)).const_add (log 2)
  have hterm2 : HasDerivAt (fun t : ℝ => t * log (180 / π)) (log (180 / π)) x := by
    have h1 : HasDerivAt (fun t : ℝ => t * log (180 / π)) (1 * log (180 / π)) x :=
      (hasDerivAt_id x).mul_const (log (180 / π))
    rwa [one_mul] at h1
  have hsum : HasDerivAt
      (fun t : ℝ => log 2 + ((t + 1) / 2) * log π - log (Gamma ((t + 1) / 2)) + t * log (180 / π))
      ((1 / 2) * log π - ψ ((x + 1) / 2) * (1 / 2) + log (180 / π)) x :=
    (hterm1.sub hΓ).add hterm2
  have heq : (fun t => log (f t)) =ᶠ[nhds x]
      (fun t => log 2 + ((t + 1) / 2) * log π - log (Gamma ((t + 1) / 2)) + t * log (180 / π)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact log_f_eq ht
  have hres := hsum.congr_of_eventuallyEq heq
  have hval : (1 / 2) * log π - ψ ((x + 1) / 2) * (1 / 2) + log (180 / π) =
      (log (32400 / π) - ψ ((x + 1) / 2)) / 2 := by
    linarith [log_const_identity]
  rwa [hval] at hres

lemma hasDerivAt_f {x : ℝ} (hx : -1 < x) :
    HasDerivAt f (f x * ((log (32400 / π) - ψ ((x + 1) / 2)) / 2)) x := by
  have hexp : HasDerivAt (fun t => exp (log (f t)))
      (exp (log (f x)) * ((log (32400 / π) - ψ ((x + 1) / 2)) / 2)) x :=
    (hasDerivAt_log_f hx).exp
  rw [exp_log (f_pos hx)] at hexp
  have heq : f =ᶠ[nhds x] (fun t => exp (log (f t))) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (exp_log (f_pos ht)).symm
  exact hexp.congr_of_eventuallyEq heq

lemma deriv_log_f_pos_at_lo :
    let x_lo : ℝ := 64800 / π - π / 388800 - (1 : ℝ) / 10 ^ 11
    0 < x_lo ∧ ψ ((x_lo + 1) / 2) < log (32400 / π) := by
  dsimp only
  set L : ℝ := 64800 / π
  set shift : ℝ := π / 388800
  set eps : ℝ := (1 : ℝ) / 10 ^ 11
  set x_lo : ℝ := L - shift - eps
  have hpi1 : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi2 : π < 3.1416 := pi_lt_d4
  have hL_lo : 20626 < L := by
    rw [show (20626 : ℝ) < 64800 / π ↔ 20626 * π < 64800 from lt_div_iff₀ pi_pos]
    nlinarith
  have hL_hi : L < 20627 := by
    rw [show 64800 / π < (20627 : ℝ) ↔ 64800 < 20627 * π from div_lt_iff₀ pi_pos]
    nlinarith
  have hshift_eq : 6 * L * shift = 1 := by
    dsimp only [L, shift]
    field_simp [pi_pos.ne']
    ring
  have hshift_pos : 0 < shift := by positivity
  have hshift_lt : shift < 1 / 100000 := by
    dsimp only [shift]
    linarith
  have hxlo_gt : 20625 < x_lo := by
    dsimp only [x_lo, eps]
    linarith
  have hxlo_pos : 0 < x_lo := by linarith
  refine ⟨hxlo_pos, ?_⟩
  have hψ : ψ ((x_lo + 1) / 2) < log (x_lo / 2) + 1 / (6 * x_lo ^ 2) := by
    have := ψ_half_lt (show (0 : ℝ) < x_lo / 2 by positivity)
    convert this using 1
    · congr 1; ring
    · congr 1; ring
  have hlog_bound : (shift + eps) / L ≤ log (L / 2) - log (x_lo / 2) := by
    have hL_ne : L ≠ 0 := by linarith
    have h1 : log (x_lo / L) ≤ x_lo / L - 1 := log_le_sub_one_of_pos (by positivity)
    have h2 : log (L / 2) - log (x_lo / 2) = -log (x_lo / L) := by
      rw [log_div hL_ne (by norm_num : (2 : ℝ) ≠ 0),
        log_div hxlo_pos.ne' (by norm_num : (2 : ℝ) ≠ 0),
        log_div hxlo_pos.ne' hL_ne]
      ring
    have h3 : x_lo / L - 1 = -((shift + eps) / L) := by
      rw [← neg_div]
      dsimp only [x_lo]
      field_simp [hL_ne]
      ring
    linarith
  have halg : 1 / (6 * x_lo ^ 2) < (shift + eps) / L := by
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    have heps_pos : 0 < eps := by dsimp only [eps]; positivity
    have hdiff : L - x_lo = shift + eps := by dsimp only [x_lo]; ring
    have h6Lshift : 6 * L * shift = 1 := hshift_eq
    have hL_sq : L ^ 2 - x_lo ^ 2 = (shift + eps) * (L + x_lo) := by nlinarith
    have h1 : (shift + eps) * (L + x_lo) < 6 * eps * x_lo ^ 2 * L := by
      have hse : shift + eps < 1 / 100000 := by dsimp only [shift, eps]; linarith
      have hsum : L + x_lo < 41254 := by linarith
      have hprod1 : (shift + eps) * (L + x_lo) < 1 := by
        have hm : (shift + eps) * (L + x_lo) < (1 / 100000 : ℝ) * 41254 :=
          mul_lt_mul'' hse hsum (by linarith) (by linarith)
        exact hm.trans (by norm_num)
      have hprod2 : (1 : ℝ) < 6 * eps * x_lo ^ 2 * L := by
        dsimp only [eps]
        nlinarith [sq_nonneg x_lo]
      linarith
    nlinarith
  have hL2 : L / 2 = 32400 / π := by dsimp only [L]; ring
  rw [← hL2]
  linarith

lemma deriv_log_f_neg_at_hi :
    let x_hi : ℝ := 64800 / π - π / 388800 + (1 : ℝ) / 10 ^ 11
    0 < x_hi ∧ log (32400 / π) < ψ ((x_hi + 1) / 2) := by
  dsimp only
  set L : ℝ := 64800 / π
  set shift : ℝ := π / 388800
  set eps : ℝ := (1 : ℝ) / 10 ^ 11
  set x_hi : ℝ := L - shift + eps
  have hpi1 : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi2 : π < 3.1416 := pi_lt_d4
  have hL_lo : 20626 < L := by
    rw [show (20626 : ℝ) < 64800 / π ↔ 20626 * π < 64800 from lt_div_iff₀ pi_pos]
    nlinarith
  have hL_hi : L < 20627 := by
    rw [show 64800 / π < (20627 : ℝ) ↔ 64800 < 20627 * π from div_lt_iff₀ pi_pos]
    nlinarith
  have hshift_eq : 6 * L * shift = 1 := by
    dsimp only [L, shift]
    field_simp [pi_pos.ne']
    ring
  have hshift_lt : shift < 1 / 100000 := by
    dsimp only [shift]
    linarith
  have hxhi_gt : 20625 < x_hi := by
    dsimp only [x_hi, eps]
    linarith
  have hxhi_lt : x_hi < L := by
    dsimp only [x_hi, shift, eps]
    linarith
  have hxhi_pos : 0 < x_hi := by linarith
  refine ⟨hxhi_pos, ?_⟩
  have hψ : log (x_hi / 2) + 1 / (6 * x_hi ^ 2 + 12) < ψ ((x_hi + 1) / 2) := by
    have := ψ_half_gt (show (0 : ℝ) < x_hi / 2 by positivity)
    convert this using 1
    · congr 1; ring
    · congr 1; ring
  have hlog_bound : log (L / 2) - log (x_hi / 2) ≤ (shift - eps) / x_hi := by
    have hL_ne : L ≠ 0 := by linarith
    have h1 : log (L / x_hi) ≤ L / x_hi - 1 := log_le_sub_one_of_pos (by positivity)
    have h2 : log (L / 2) - log (x_hi / 2) = log (L / x_hi) := by
      rw [log_div hL_ne (by norm_num : (2 : ℝ) ≠ 0),
        log_div hxhi_pos.ne' (by norm_num : (2 : ℝ) ≠ 0),
        log_div hL_ne hxhi_pos.ne']
      ring
    have h3 : L / x_hi - 1 = (shift - eps) / x_hi := by
      field_simp [hxhi_pos.ne']
      dsimp only [x_hi]
      ring
    linarith
  have halg : (shift - eps) / x_hi < 1 / (6 * x_hi ^ 2 + 12) := by
    rw [div_lt_div_iff₀ hxhi_pos (by positivity), one_mul]
    have hdiff : L - x_hi = shift - eps := by dsimp only [x_hi]; ring
    have hgoal_mul : (1 - 6 * L * eps) * (6 * x_hi ^ 2 + 12) < 6 * L * x_hi := by
      have h1 : 6 * L * x_hi - 6 * x_hi ^ 2 = 6 * x_hi * (shift - eps) := by nlinarith
      have h2 : 0 < 6 * x_hi * (shift - eps) := by
        have : 0 < shift - eps := by dsimp only [shift, eps]; linarith
        positivity
      have h3 : (12 : ℝ) < 36 * L * eps * x_hi ^ 2 := by
        dsimp only [eps]
        nlinarith [sq_nonneg x_hi]
      have h4 : 0 < 72 * L * eps := by positivity
      nlinarith
    have hLpos : 0 < 6 * L := by linarith
    nlinarith [hshift_eq]
  have hL2 : L / 2 = 32400 / π := by dsimp only [L]; ring
  rw [← hL2]
  linarith

lemma f_20627_lt_f_20626 : f 20627 < f 20626 := by
  let q : ℝ → ℝ := fun s => log (f (20626.5 + s)) - log (f (20626.5 - s))
  have hq_deriv : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt q
        (log (32400 / π) - (ψ ((20627.5 + s) / 2) + ψ ((20627.5 - s) / 2)) / 2) s := by
    intro s hs
    have h1 : HasDerivAt (fun t : ℝ => 20626.5 + t) 1 s := (hasDerivAt_id s).const_add 20626.5
    have h2 : HasDerivAt (fun t : ℝ => 20626.5 - t) (-1) s :=
      ((hasDerivAt_id s).neg.const_add (20626.5 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => sub_eq_add_neg 20626.5 t)
    have hd1 : HasDerivAt (fun t : ℝ => log (f (20626.5 + t)))
        ((log (32400 / π) - ψ ((20626.5 + s + 1) / 2)) / 2 * 1) s :=
      (hasDerivAt_log_f (show (-1 : ℝ) < 20626.5 + s by linarith [hs.1])).comp s h1
    have hd2 : HasDerivAt (fun t : ℝ => log (f (20626.5 - t)))
        ((log (32400 / π) - ψ ((20626.5 - s + 1) / 2)) / 2 * (-1)) s :=
      (hasDerivAt_log_f (show (-1 : ℝ) < 20626.5 - s by linarith [hs.2])).comp s h2
    have hsub : HasDerivAt q
        ((log (32400 / π) - ψ ((20626.5 + s + 1) / 2)) / 2 * 1 -
          (log (32400 / π) - ψ ((20626.5 - s + 1) / 2)) / 2 * (-1)) s :=
      hd1.sub hd2
    have e1 : (20626.5 + s + 1) / 2 = (20627.5 + s) / 2 := by ring
    have e2 : (20626.5 - s + 1) / 2 = (20627.5 - s) / 2 := by ring
    have hval : (log (32400 / π) - ψ ((20626.5 + s + 1) / 2)) / 2 * 1 -
        (log (32400 / π) - ψ ((20626.5 - s + 1) / 2)) / 2 * (-1) =
        log (32400 / π) - (ψ ((20627.5 + s) / 2) + ψ ((20627.5 - s) / 2)) / 2 := by
      rw [e1, e2]; ring
    rwa [hval] at hsub
  have hq_cont : ContinuousOn q (Icc 0 (1 / 2)) := by
    intro s hs
    have hc1 : ContinuousAt (fun t : ℝ => log (f (20626.5 + t))) s :=
      ((hasDerivAt_log_f (by linarith [hs.1])).continuousAt).comp
        (continuous_const.add continuous_id).continuousAt
    have hc2 : ContinuousAt (fun t : ℝ => log (f (20626.5 - t))) s :=
      ((hasDerivAt_log_f (by linarith [hs.2])).continuousAt).comp
        (continuous_const.sub continuous_id).continuousAt
    exact (hc1.sub hc2).continuousWithinAt
  have hq_anti : StrictAntiOn q (Icc 0 (1 / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2)) hq_cont
    intro s hs
    rw [interior_Icc] at hs
    rw [(hq_deriv s hs).deriv]
    have hψ1 : log ((20626.5 + s) / 2) < ψ ((20627.5 + s) / 2) := by
      have h := ψ_half_gt (show (0 : ℝ) < (20626.5 + s) / 2 by linarith [hs.1])
      have hpos : (0 : ℝ) < 1 / (24 * (((20626.5 + s) / 2) ^ 2 + 1 / 2)) := by positivity
      have heq : (20626.5 + s) / 2 + 1 / 2 = (20627.5 + s) / 2 := by ring
      rw [heq] at h
      linarith
    have hψ2 : log ((20626.5 - s) / 2) < ψ ((20627.5 - s) / 2) := by
      have h := ψ_half_gt (show (0 : ℝ) < (20626.5 - s) / 2 by linarith [hs.2])
      have hpos : (0 : ℝ) < 1 / (24 * (((20626.5 - s) / 2) ^ 2 + 1 / 2)) := by positivity
      have heq : (20626.5 - s) / 2 + 1 / 2 = (20627.5 - s) / 2 := by ring
      rw [heq] at h
      linarith
    have hprod_gt : (32400 / π) ^ 2 < ((20626.5 + s) / 2) * ((20626.5 - s) / 2) := by
      have hpi : (3.141592 : ℝ) < π := pi_gt_d6
      have hsq : (32400 / π) ^ 2 < (32400 / 3.141592) ^ 2 := by
        apply sq_lt_sq'
        · linarith [div_pos (show (0 : ℝ) < 32400 by norm_num) pi_pos]
        · exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
      have hs2 : s ^ 2 < (1 / 2) ^ 2 := by nlinarith [hs.1, hs.2]
      have hnum : (32400 / (3.141592 : ℝ)) ^ 2 < ((20626.5 + s) / 2) * ((20626.5 - s) / 2) := by
        nlinarith
      linarith
    have hlog_lt : 2 * log (32400 / π) < log ((20626.5 + s) / 2) + log ((20626.5 - s) / 2) := by
      rw [← log_mul (by linarith [hs.1]) (by linarith [hs.2])]
      have h2 : 2 * log (32400 / π) = log ((32400 / π) ^ (2 : ℕ)) := by
        rw [log_pow]; norm_num
      rw [h2]
      exact log_lt_log (by positivity) hprod_gt
    linarith
  have hlt : q (1 / 2) < q 0 := hq_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hq0 : q 0 = 0 := by dsimp only [q]; ring
  have hq12 : q (1 / 2) = log (f 20627) - log (f 20626) := by
    dsimp only [q]
    norm_num
  rw [hq0, hq12] at hlt
  have hlog : log (f 20627) < log (f 20626) := by linarith
  exact (log_lt_log_iff (f_pos (by norm_num)) (f_pos (by norm_num))).mp hlog

lemma f_zero_lt_f_one : f 0 < f 1 := by
  have hf0 : f 0 = 2 := by
    unfold f
    rw [zero_add, rpow_zero, mul_one, Gamma_one_half_eq, ← sqrt_eq_rpow]
    have hsq : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp [hsq]
  have hf1 : f 1 = 360 := by
    unfold f
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, rpow_one, rpow_one, Gamma_one, div_one]
    field_simp [pi_pos.ne']
    ring
  linarith

end OMA.P_oeis_a325629_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a325629_c3.main := by
  open Real Set OMA.S_oeis_a325629_c3 OMA.P_oeis_a325629_c3 in
  set x_lo : ℝ := 64800 / π - π / 388800 - (1 : ℝ) / 10 ^ 11
  set x_hi : ℝ := 64800 / π - π / 388800 + (1 : ℝ) / 10 ^ 11
  have hlo := deriv_log_f_pos_at_lo
  have hhi := deriv_log_f_neg_at_hi
  have hlo2 : ψ ((x_lo + 1) / 2) < log (32400 / π) := hlo.2
  have hhi2 : log (32400 / π) < ψ ((x_hi + 1) / 2) := hhi.2
  have hxlo_pos : 0 < x_lo := hlo.1
  have hxhi_pos : 0 < x_hi := hhi.1
  have hlo_lt_hi : x_lo < x_hi := by
    dsimp only [x_lo, x_hi]
    linarith
  have hconv_img : Convex ℝ (deriv (fun t => log (f t)) '' Icc x_lo x_hi) :=
    (convex_Icc x_lo x_hi).image_deriv
      (fun x hx => (hasDerivAt_log_f (by linarith [hx.1])).differentiableAt)
  have hd_lo : 0 < deriv (fun t => log (f t)) x_lo := by
    rw [(hasDerivAt_log_f (by linarith)).deriv]
    linarith [hlo2]
  have hd_hi : deriv (fun t => log (f t)) x_hi < 0 := by
    rw [(hasDerivAt_log_f (by linarith)).deriv]
    linarith [hhi2]
  have h0_mem : (0 : ℝ) ∈ deriv (fun t => log (f t)) '' Icc x_lo x_hi := by
    have hmem_lo : deriv (fun t => log (f t)) x_lo ∈ deriv (fun t => log (f t)) '' Icc x_lo x_hi :=
      ⟨x_lo, ⟨le_rfl, hlo_lt_hi.le⟩, rfl⟩
    have hmem_hi : deriv (fun t => log (f t)) x_hi ∈ deriv (fun t => log (f t)) '' Icc x_lo x_hi :=
      ⟨x_hi, ⟨hlo_lt_hi.le, le_rfl⟩, rfl⟩
    exact hconv_img.ordConnected.out hmem_hi hmem_lo ⟨hd_hi.le, hd_lo.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_deriv⟩ := h0_mem
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hxlo_pos hx₀_mem.1
  have hψ_eq : ψ ((x₀ + 1) / 2) = log (32400 / π) := by
    rw [(hasDerivAt_log_f (by linarith)).deriv] at hx₀_deriv
    linarith
  have hx₀_gt_lo : x_lo < x₀ := by
    rcases lt_or_eq_of_le hx₀_mem.1 with h | h
    · exact h
    · subst h; linarith [hlo2]
  have hx₀_lt_hi : x₀ < x_hi := by
    rcases lt_or_eq_of_le hx₀_mem.2 with h | h
    · exact h
    · subst h; linarith [hhi2]
  have hlog_mono : StrictMonoOn (fun t => log (f t)) (Ioc 0 x₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 x₀)
    · intro t ht
      exact (hasDerivAt_log_f (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hasDerivAt_log_f (by linarith [ht.1])).deriv]
      have hψlt : ψ ((t + 1) / 2) < ψ ((x₀ + 1) / 2) :=
        strictMonoOn_ψ (mem_Ioi.mpr (by linarith [ht.1])) (mem_Ioi.mpr (by linarith)) (by linarith [ht.2])
      linarith
  have hlog_anti : StrictAntiOn (fun t => log (f t)) (Ici x₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici x₀)
    · intro t ht
      have ht' : x₀ ≤ t := mem_Ici.mp ht
      exact (hasDerivAt_log_f (by linarith)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : x₀ < t := mem_Ioi.mp ht
      rw [(hasDerivAt_log_f (by linarith)).deriv]
      have hψgt : ψ ((x₀ + 1) / 2) < ψ ((t + 1) / 2) :=
        strictMonoOn_ψ (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith)
      linarith
  have hf_mono : StrictMonoOn f (Ioc 0 x₀) := by
    intro a ha b hb hab
    have hlt := hlog_mono ha hb hab
    exact (log_lt_log_iff (f_pos (by linarith [ha.1])) (f_pos (by linarith [hb.1]))).mp hlt
  have hf_anti : StrictAntiOn f (Ici x₀) := by
    intro a ha b hb hab
    have ha' : x₀ ≤ a := mem_Ici.mp ha
    have hb' : x₀ ≤ b := mem_Ici.mp hb
    have hlt := hlog_anti ha hb hab
    exact (log_lt_log_iff (f_pos (by linarith)) (f_pos (by linarith))).mp hlt
  have hf_max : ∀ x : ℝ, 0 < x → x ≠ x₀ → f x < f x₀ := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hf_mono ⟨hx, hlt.le⟩ ⟨hx₀_pos, le_rfl⟩ hlt
    · exact hf_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
  have hderiv_f : deriv f x₀ = 0 := by
    rw [(hasDerivAt_f (by linarith)).deriv, hψ_eq]
    ring
  have hpi1 : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi2 : π < 3.1416 := pi_lt_d4
  have hbound_lo : 64800 / π - 1 / 100000 < x₀ := by
    dsimp only [x_lo] at hx₀_gt_lo
    linarith
  have hbound_hi : x₀ < 64800 / π := by
    dsimp only [x_hi] at hx₀_lt_hi
    linarith
  have hbound_abs : |x₀ - (64800 / π - π / 388800)| < (1 : ℝ) / 10 ^ 11 := by
    rw [abs_lt]
    dsimp only [x_lo, x_hi] at hx₀_gt_lo hx₀_lt_hi
    constructor <;> linarith
  have h20626_lt : (20626 : ℝ) < x₀ := by
    have hL : (20626.4 : ℝ) < 64800 / π := by
      rw [lt_div_iff₀ pi_pos]
      nlinarith
    linarith
  have hx₀_lt_20627 : x₀ < 20627 := by
    have hL : 64800 / π < (20627 : ℝ) := by
      rw [div_lt_iff₀ pi_pos]
      nlinarith
    linarith
  refine ⟨⟨x₀, hx₀_pos, hf_mono, hf_anti, hf_max, hderiv_f, hψ_eq, hbound_lo, hbound_hi, hbound_abs⟩, ?_⟩
  intro n
  apply Nat.floor_mono
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.cast_zero]
    have h1 : f 1 ≤ f 20626 :=
      hf_mono.monotoneOn ⟨by norm_num, by linarith⟩ ⟨by norm_num, h20626_lt.le⟩ (by norm_num)
    linarith [f_zero_lt_f_one]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    by_cases hle : n ≤ 20626
    · have hle' : (n : ℝ) ≤ 20626 := by exact_mod_cast hle
      exact hf_mono.monotoneOn ⟨hn_pos, by linarith⟩ ⟨by norm_num, h20626_lt.le⟩ hle'
    · have hge : (20627 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 20627 ≤ n by omega)
      have h1 : f n ≤ f 20627 :=
        hf_anti.antitoneOn hx₀_lt_20627.le (hx₀_lt_20627.le.trans hge) hge
      linarith [f_20627_lt_f_20626]
